// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/construct/planning.hpp"
#include "routing/refine/forest_trial.hpp"
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/layout.hpp"
#include "routing/core/verify.hpp"
#include "routing/parallel/team.hpp"
#include "routing/refine/regional.hpp"
#include "routing/schedule/clock.hpp"

namespace routing {

// Disjoint XY tiles share only fixed crossing edges. Each root/exit component
// represents part of its original tree and carries its downstream sink weights.
namespace region {
struct Route { Edges edges; int cost=0; };
struct Piece {
 int net, parent, root;
 vector<pair<int,int>> exits;
 vector<Route> menu;
 int chosen=0,load=0;
};
struct Patch {
 vector<int> erased;
 vector<pair<int,Edges>> replacements;
 int windows=0,moves=0,joint=0,gain=0,jointGain=0,orders=0,soloGain=0,selective=0,beneficiaries=0;
};
struct Window {
 const Layout &board;
 int x0,y0,width,height,stride,plane,size;
 vector<int> global,initial,port,used,fixed,dist,pred,physical,marks;
 array<int,6> dirs;
 vector<Piece> pieces;
 vector<vector<int>> buckets;
 mt19937 rng;
 Patch patch;
 Window(const Layout &b,int x,int y,int w,int h,uint32_t seed):
   board(b),x0(x),y0(y),width(w),height(h),stride(w+2),plane(stride*(h+2)),size(plane*(L+2)),
   global(size,-1),initial(size,-1),port(size,-1),used(size,-1),fixed(size,-1),
   dist(size),pred(size),physical(size),marks(size),dirs{-1,1,-stride,stride,-plane,plane},rng(seed) {}
 int index(int v)const{return (pz[v]+1)*plane+(py[v]-y0+1)*stride+px[v]-x0+1;}
 bool inside(int v)const{return v>=0 && px[v]>=x0 && px[v]<x0+width && py[v]>=y0 && py[v]<y0+height;}
 void extract(){
   for(int z=0;z<L;z++)for(int y=y0;y<y0+height;y++)for(int x=x0;x<x0+width;x++){
     int v=z*WH+y*W+x,u=index(v),n=board.owner[v];global[u]=v;
     if(n<0 || inside(board.parent[v]))continue;
     int id=pieces.size();pieces.push_back({n,board.parent[v],u,{}, {Route{}}});
     auto &piece=pieces.back();auto &old=piece.menu[0];port[u]=id;old.edges.emplace_back(u,-1);
     for(size_t i=0;i<old.edges.size();i++){
       int at=old.edges[i].first; // The padded vertex map is still being filled.
       int layer=at/plane-1,row=at%plane/stride-1,col=at%stride-1;
       int g=layer*WH+(y0+row)*W+x0+col;
       initial[at]=id;int weight=terminal[g]==n;
       for(int child:adj[g])if(child>=0 && board.owner[child]==n && board.parent[child]==g){
         if(inside(child))old.edges.emplace_back(index(child),at);
         else {weight+=board.load[child];port[at]=id;}
       }
       if(weight || (at!=u && port[at]==id)){
         port[at]=id;piece.exits.emplace_back(at,weight);piece.load+=weight;
         old.cost+=weight*(board.depth[g]-board.depth[v]);
       }
     }
   }
 }
 // With one exit the exact physical lower bound is a consistent A* heuristic.
 // Multiple exits use one rooted shortest-path tree. Friction is paid only for
 // the present proposal's overlap with a still-unassigned incumbent path.
 Route route(int id,const vector<int> &occupied,int fee){
   const auto &p=pieces[id];int root=p.root;
   if(p.menu[0].edges.size()==1)return p.menu[0];
   fill(dist.begin(),dist.end(),INT_MAX);fill(marks.begin(),marks.end(),0);
   for(auto &b:buckets)b.clear();
   for(auto [u,weight]:p.exits)marks[u]=1;
   int dest=p.exits.size()==1?global[p.exits[0].first]:-1;
   auto heuristic=[&](int u){return dest<0?0:lower(global[u],dest);};
   auto push=[&](int u,int f){if(f>=int(buckets.size()))buckets.resize(f+32);buckets[f].push_back(u);};
   int lo=heuristic(root),hi=lo,todo=p.exits.size(),rotation=rng()%6;
   dist[root]=physical[root]=0;push(root,lo);
   for(int f=lo;f<=hi && todo;f++)while(todo && !buckets[f].empty()){
     int u=buckets[f].back();buckets[f].pop_back();
     if(dist[u]+heuristic(u)!=f)continue;
     if(marks[u] && --todo==0)break;
     for(int j=0;j<6;j++){
       int v=u+dirs[(rotation+j)%6],g=global[v];
       if(g<0 || (port[v]>=0 && port[v]!=id) || (pin[g]>=0 && pin[g]!=p.net) ||
          (occupied[v]>=0 && occupied[v]!=id))continue;
       int step=delay(global[u],g);
       int d=dist[u]+step+(initial[v]>=0 && initial[v]!=id?fee:0);
       if(d>=dist[v])continue;
       dist[v]=d;physical[v]=physical[u]+step;pred[v]=u;
       int key=d+heuristic(v);hi=max(hi,key);push(v,key);
     }
   }
   Route out;if(todo)return out;
   fill(marks.begin(),marks.end(),0);marks[root]=1;out.edges.emplace_back(root,-1);
   for(auto [t,w]:p.exits){
     out.cost+=w*physical[t];
     size_t begin=out.edges.size();
     for(int v=t;!marks[v];v=pred[v]){marks[v]=1;out.edges.emplace_back(v,pred[v]);}
     reverse(out.edges.begin()+begin,out.edges.end());
   }
   return out;
 }
 int add(int id,Route path){
   if(path.edges.empty())return -1;
   auto &menu=pieces[id].menu;
   for(int k=0;k<int(menu.size());k++)if(menu[k].edges==path.edges)return k;
   menu.push_back(move(path));return int(menu.size())-1;
 }
 void alternatives(){
   vector<int> order(pieces.size()),rank(pieces.size());iota(order.begin(),order.end(),0);
   for(int round=0;round<6;round++){
     fill(used.begin(),used.end(),-1);
     shuffle(order.begin(),order.end(),rng);
     for(int i:order)rank[i]=(pieces[i].load+1)*(1+int(rng()%8));
     if(round%2==0)stable_sort(order.begin(),order.end(),[&](int i,int j){return rank[i]>rank[j];});
     int fee=round%3==0?0:round%3==1?2:6;
     for(int i:order){
       int k=add(i,route(i,used,fee));
       if(k>=0)for(auto [u,p]:pieces[i].menu[k].edges)used[u]=i;
     }
     patch.orders++;
   }
   used=initial;
   for(int i:order)add(i,route(i,used,0)); // independent alternative on the same board
   // Isolate a few actual incumbent crossings. A free-interior shortest tree
   // often demands many unrelated tracks and has no feasible repair order.
   for(int i:order){
     auto &p=pieces[i];int bound=0;
     for(auto [u,w]:p.exits)bound+=w*lower(global[p.root],global[u]);
     if(bound>=p.menu[0].cost)continue;
     vector<int> hits(pieces.size()),rivals;
     for(const Route &path:p.menu)if(path.cost<p.menu[0].cost){
       for(auto [u,prev]:path.edges){
         int j=initial[u];if(j>=0 && j!=i)++hits[j];
       }
     }
     for(int j=0;j<int(hits.size());j++)if(hits[j])rivals.push_back(j);
     stable_sort(rivals.begin(),rivals.end(),[&](int a,int b){return hits[a]>hits[b];});
     if(rivals.size()>6)rivals.resize(6);
     auto open=[&](int j){for(auto edge:pieces[j].menu[0].edges)used[edge.first]=-1;};
     auto close=[&](int j){for(auto edge:pieces[j].menu[0].edges)used[edge.first]=j;};
     for(int k=0;k<int(rivals.size());k++){
       int j=rivals[k];open(j);
       add(i,route(i,used,0));++patch.selective;
       if(k && k<=3){
         open(rivals[0]);add(i,route(i,used,0));close(rivals[0]);++patch.selective;
       }
       close(j);
     }
   }
 }
 vector<pair<int,int>> edits,bestEdits;
 vector<int> pending,assigned;
 int bestDelta=0,limit=0;
 void branch(int id,int option,int delta,int &nodes){
   if(nodes--<=0)return;
   auto &p=pieces[id];auto &replacement=p.menu[option];
   for(auto [u,h]:replacement.edges)if(fixed[u]>=0)return;
   vector<int> hits;
   for(auto [u,h]:replacement.edges){
     fixed[u]=id;
     int j=used[u];if(j>=0 && j!=id){hits.push_back(j);++pending[j];}
   }
   delta+=replacement.cost-p.menu[p.chosen].cost;
   edits.emplace_back(id,option);assigned[id]=1;
   vector<int> todo;
   for(int j=0;j<int(pieces.size());j++)if(pending[j] && !assigned[j])todo.push_back(j);
   if(todo.empty()){
     if(delta<bestDelta){bestDelta=delta;bestEdits=edits;}
   }else if(edits.size()+todo.size()<=size_t(limit) && nodes>0){
     stable_sort(todo.begin(),todo.end(),[&](int i,int j){return pending[i]*pieces[i].load>pending[j]*pieces[j].load;});
     // Try the most constrained piece first, then an alternate repair order.
     for(int t=0;t<min(2,int(todo.size())) && nodes>0;t++){
       int j=todo[t];auto &other=pieces[j];
       vector<pair<int,int>> feasible;
       auto examine=[&](int k){
         if(k<0)return;
         const auto &r=other.menu[k];int collisions=0;
         for(auto [u,h]:r.edges){
           if(fixed[u]>=0)return;
           if(used[u]>=0 && used[u]!=j && !assigned[used[u]] && !pending[used[u]])collisions++;
         }
         feasible.emplace_back(r.cost+3*collisions,k);
       };
       for(int k=0;k<int(other.menu.size());k++)examine(k);
       // Complete a displaced owner against all seated routes, including
       // unaffected incumbent pieces. Also allow a short ejection cascade.
       if(feasible.empty() || edits.size()==1){
         vector<int> hard=fixed;
         for(int u=0;u<size;u++)if(hard[u]<0 && used[u]>=0 && used[u]!=j &&
             !assigned[used[u]] && !pending[used[u]])hard[u]=used[u];
         examine(add(j,route(j,hard,0)));
         if(feasible.empty())examine(add(j,route(j,fixed,3)));
       }
       sort(feasible.begin(),feasible.end());feasible.erase(unique(feasible.begin(),feasible.end()),feasible.end());
       for(int k=0;k<min(4,int(feasible.size())) && nodes>0;k++)branch(j,feasible[k].second,delta,nodes);
     }
   }
   edits.pop_back();assigned[id]=0;
   for(auto [u,h]:p.menu[option].edges)fixed[u]=-1;
   for(int j:hits)--pending[j];
 }
 void optimize(){
   pending.resize(pieces.size());assigned.resize(pieces.size());
   struct Start{int delta,id,k;};vector<Start> starts;
   for(int i=0;i<int(pieces.size());i++){
     auto &p=pieces[i];
     for(int k=1;k<int(p.menu.size());k++)if(p.menu[k].cost<p.menu[0].cost)
       starts.push_back({p.menu[k].cost-p.menu[0].cost,i,k});
   }
   patch.beneficiaries=starts.size();
   stable_sort(starts.begin(),starts.end(),[](const Start&a,const Start&b){return a.delta<b.delta;});
   for(auto s:starts){
     auto &p=pieces[s.id];if(p.menu[s.k].cost>=p.menu[p.chosen].cost)continue;
     int nodes=24;bestEdits.clear();bestDelta=0;branch(s.id,s.k,0,nodes);
     if(bestEdits.empty())continue;
     bool trade=false;
     for(auto [i,k]:bestEdits)for(auto [u,h]:pieces[i].menu[k].edges)
       if(used[u]>=0 && pieces[used[u]].net!=pieces[i].net)trade=true;
     for(auto [i,k]:bestEdits)for(auto [u,h]:pieces[i].menu[pieces[i].chosen].edges)used[u]=-1;
     for(auto [i,k]:bestEdits){
       pieces[i].chosen=k;for(auto [u,h]:pieces[i].menu[k].edges)used[u]=i;
     }
     patch.moves++;patch.gain-=bestDelta;
     if(trade){patch.joint++;patch.jointGain-=bestDelta;}
   }
 }
 Patch solve(int maxPieces){
   limit=maxPieces;extract();
   if(pieces.empty())return {};
   alternatives();
   // On precisely these candidates, compare with moves that can seat just one
   // component at a time. Keep the better legal sequence for this tile.
   limit=1;optimize();
   int soloGain=patch.gain,soloMoves=patch.moves;
   vector<int> single;
   for(auto &p:pieces){single.push_back(p.chosen);p.chosen=0;}
   used=initial;patch.gain=patch.moves=0;
   limit=maxPieces;optimize();
   if(soloGain>patch.gain){
     for(int i=0;i<int(pieces.size());i++)pieces[i].chosen=single[i];
     patch.gain=soloGain;patch.moves=soloMoves;patch.joint=patch.jointGain=0;
   }
   patch.soloGain=soloGain;patch.windows=1;
   for(auto &p:pieces)if(p.chosen){
     for(auto [u,h]:p.menu[0].edges)patch.erased.push_back(global[u]);
     Edges e;for(auto [u,h]:p.menu[p.chosen].edges)e.emplace_back(global[u],h<0?p.parent:global[h]);
     patch.replacements.emplace_back(p.net,move(e));
   }
   return move(patch);
 }
};

void profile(FILE *metrics,const char *label,const Layout &a){
 vector<int> cells(L),wire(L);int away=0,vias=0;
 for(int n=0;n<N;n++){
   auto pins=nets[n].sink;pins.push_back(nets[n].root);int span=0;
   for(int v:pins)for(int u:pins)span=max(span,abs(px[u]-px[v])+abs(py[u]-py[v]));
   for(auto [v,p]:a.trees[n]->edges){
     cells[pz[v]]++;
     if(p<0)continue;
     if(pz[v]!=pz[p]){vias+=a.load[v];continue;}
     wire[pz[v]]+=a.load[v];
     if(span>16 && (pz[v]==0 || pz[v]==L-1) && envelopes[n].pinDistance[v%WH]>2)away+=a.load[v];
   }
 }
 fprintf(metrics,"profile %s score=%d away=%d vias=%d cells=",label,a.score,away,vias);
 for(int v:cells)fprintf(metrics,"%d,",v);
 fprintf(metrics," wire=");for(int v:wire)fprintf(metrics,"%d,",v);fputc('\n',metrics);
}
// Crossing edges, port coordinates, and the downstream groups attached at
// each exit stay fixed. Thus scores of disjoint tiles add even on the same net.
bool merge(Layout &board,const vector<Patch> &patches){
 vector<char> erased(V),changed(N);vector<Edges> added(N);int gain=0;
 for(auto &patch:patches){
   gain+=patch.gain;
   for(int u:patch.erased)erased[u]=1;
   for(auto &[n,e]:patch.replacements){changed[n]=1;added[n].insert(added[n].end(),e.begin(),e.end());}
 }
 if(!gain)return true;
 ForestTrial trial(board);auto parents=board.parent;
 vector<int> owner(V,-1); // Ownership after replacing every edited interior.
 for(int v=0;v<V;v++)if(!erased[v])owner[v]=board.owner[v];
 for(int n=0;n<N;n++)for(auto [u,p]:added[n]){
   if(owner[u]>=0)return false;
   owner[u]=n;parents[u]=p;
 }
 for(int n=0;n<N;n++)if(changed[n])board.remove(n);
 vector<int> depth(V);
 for(int n=0;n<N;n++)if(changed[n]){
   auto tree=make_shared<Tree>();tree->edges.emplace_back(nets[n].root,-1);
   for(size_t i=0;i<tree->edges.size();i++){
     auto [v,p]=tree->edges[i];
     if(p>=0){depth[v]=depth[p]+delay(p,v);tree->space+=spaceCost(p,v);}
     if(terminal[v]==n)tree->score+=depth[v];
     for(int u:adj[v])if(u>=0 && owner[u]==n && parents[u]==v)tree->edges.emplace_back(u,v);
   }
   board.put(n,tree);
 }
 return trial.applyIf(trial.delta()==-gain && checkedRoute(board),loadSnapshot);
}
void sweep(FILE *metrics,Layout &board,int threads,uint64_t seed,int rounds,int baseSide,int hot){
 mt19937 rng(uint32_t(seed)^uint32_t(seed>>32)^0xb629cbabu);
 const int maxPieces=clamp(config.RS_PIECES,1,12);
 const int cheapest=*min_element(ld.begin(),ld.end());
 for(int pass=0;pass<rounds;pass++){
   const int side=clamp(baseSide>0?baseSide:gridLength(10+4*(pass%3)),3,max(3,min(W,H)/2));
   int offsetX=rng()%side,offsetY=rng()%side;
   struct Tile{int x,y,w,h,heat;uint32_t seed;};vector<Tile> tiles;
   for(int y=-offsetY;y<H;y+=side)for(int x=-offsetX;x<W;x+=side){
     int x0=max(0,x),y0=max(0,y),w=min(W,x+side)-x0,h=min(H,y+side)-y0;
     if(w<3 || h<3)continue;
     int heat=0;
     for(int j=y0;j<y0+h;j++)for(int i=x0;i<x0+w;i++)for(int z=0;z<L;z++){
       int weight=hot==2?ld[z]-cheapest:int(z==0 || z==L-1);
       int v=z*WH+j*W+i,p=board.parent[v];
       if(weight && board.owner[v]>=0 && p>=0 && pz[p]==z)heat+=weight*board.load[v];
     }
     tiles.push_back({x0,y0,w,h,heat*1024/(w*h),uint32_t(rng())});
   }
   // Alternating complete passes preserve coverage of low-heat regions.
   if(hot && pass%2 && tiles.size()>1){
     stable_sort(tiles.begin(),tiles.end(),[](const Tile&a,const Tile&b){return a.heat>b.heat;});
     tiles.resize((tiles.size()+1)/2);
   }
   vector<Patch> patches(tiles.size());
   #pragma omp parallel for num_threads(threads) schedule(dynamic,1)
   for(size_t i=0;i<tiles.size();i++){
     auto t=tiles[i];Window window(board,t.x,t.y,t.w,t.h,t.seed);
     patches[i]=window.solve(maxPieces);
   }
   int moves=0,joint=0,gain=0,jointGain=0,windows=0,orders=0,soloGain=0,selective=0,beneficiaries=0;
   for(auto &p:patches){moves+=p.moves;joint+=p.joint;gain+=p.gain;jointGain+=p.jointGain;windows+=p.windows;orders+=p.orders;soloGain+=p.soloGain;selective+=p.selective;beneficiaries+=p.beneficiaries;}
   bool ok=merge(board,patches);
   fprintf(metrics,"rs pass=%d side=%d hot=%d windows=%d orders=%d moves=%d joint=%d gain=%d jointGain=%d soloGain=%d selective=%d beneficiaries=%d committed=%d score=%d\n",
            pass,side,hot && pass%2,windows,orders,moves,joint,gain,jointGain,soloGain,selective,beneficiaries,ok,board.score);
   if(!ok)break;
 }
}
}

} // namespace routing
