// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "routing/config/config.hpp"
#include "routing/construct/planning.hpp"
#include "routing/construct/skeleton.hpp"
#include "routing/core/geometry.hpp"
#include "routing/search/cut.hpp"

namespace routing {

int SkeletonBuilder::waypoint(int n,Waypoint g){
   int best=-1,penalty=1000000;
   for(int y=max(0,g.y-2);y<=min(H-1,g.y+2);y++)for(int x=max(0,g.x-2);x<=min(W-1,g.x+2);x++)
     for(int z=0;z<L;z++){
       int v=(z*H+y)*W+x;
       if(excluded(v,n) || (a.owner[v]>=0 && a.owner[v]!=n))continue;
       int val=abs(g.y-y)*9+abs(g.x-x)*9+ld[z]*4;
       for(int u:adj[v])if(u<0 || (a.owner[u]>=0 && a.owner[u]!=n))val+=3;
       if(val<penalty){best=v;penalty=val;}
     }
   return best;
 }

bool SkeletonBuilder::embed(int n,int id,bool soft){
   const auto &groups=(family?spatialTopology:topology)[n];if(groups.empty())return false;
   int root=nets[n].root,x0=px[root],x1=x0,y0=py[root],y1=y0;
   for(int v:nets[n].sink){x0=min(x0,px[v]);x1=max(x1,px[v]);y0=min(y0,py[v]);y1=max(y1,py[v]);}
   int span=x1-x0+y1-y0;
   int reach=max(1,(W+H)/8);
   int spanFactor=min(16,16*span/reach);
   int pad=building?4:4+rnd(8);
   x0=max(0,x0-pad);x1=min(W-1,x1+pad);y0=max(0,y0-pad);y1=min(H-1,y1+pad);
   vector<int> cells;
   ++zoneId;
   for(int z=0;z<L;z++)for(int y=y0;y<=y1;y++)for(int x=x0;x<=x1;x++){
     int v=(z*H+y)*W+x,m=a.owner[v];
     if(excluded(v,n) || (m>=0 && m!=n && (!soft || !a.interior(v))))continue;
     zone[v]=zoneId;local[v]=cells.size();cells.push_back(v);
   }
   gd.resize(groups.size());gp.resize(groups.size());
   int dirPhase=building?(phase^int(reverseEmbedding)):rnd(2);
   int footprint=building?1+(id%6):rnd(4),anis=building?5+(id%7)*3:rnd(8);
   int viaCost=building?(id%4)*5:rnd(7);
   int unit=building?3:4;
   int softUnit=soft?2+rnd(18):0;
   for(int gi=0;gi<(int)groups.size();gi++){
     const auto g=groups[gi];q.reset();
     if(g.a<0)q.push(g.tip,-1,0,0);
     else{
       auto &a1=gd[g.a],&a2=gd[g.b];
       for(size_t j=0;j<cells.size();j++)if(a1[j]<10000000 && a2[j]<10000000)
         q.push(cells[j],-1,a1[j]+a2[j],0);
     }
     int u;
     int step[6][3];
     for(int z=0;z<L;z++)for(int d=0;d<3;d++){
       int physical=(d==2?via:ld[z]);
       step[z][d]=physical*(g.k*unit+footprint)+(d==2?viaCost:(((z+dirPhase)%2==d)?0:anis));
       if(building && d!=2){
         if(accessLayer(z))step[z][d]=physical*(g.k*unit+footprint);
         if(dieLayer(z))step[z][d]+=surface/3;
       }
     }
     while((u=q.pop())>=0){
       if(gi+1==(int)groups.size() && u==root)break;
       int z=pz[u],du=q.d[u];
       for(int k=0;k<6;k++){
         int v=adj[u][k];if(v<0 || zone[v]!=zoneId || q.closed[v]==q.epoch)continue;
         int cost=step[z][k/2];
         if(relieved && k<4){
           int cell=u%WH;
           if(!accessLayer(z) && !dieLayer(z) && (z+dirPhase)%2!=k/2)
             cost-=min(anis,anis*turnRelief[cell][k/2]*spanFactor*pilotStrength/(256*256));
           if(dieLayer(z))
             cost+=min(4,int(envelopes[n].pinDistance[cell]))*spanFactor*pilotStrength/(8*256);
         }
         if(building && family){
           cost+=cellRent[u]+crossing[u];
           cost+=spatialFee(n,u,v,k,q.par[u]);
           if(geom && k<4 && !dieLayer(z) && !accessLayer(z) && (z+dirPhase)%2!=k/2 &&
              rim[u%WH]<min(W,H)/5)cost-=anis/2;
           if(k>=4 && (q.par[u]<0 || pz[q.par[u]]==z))cost+=3;
         }
         if(building && k<4)cost+=demand[u%WH][k/2]*(id%4)/12;
         if(soft && a.owner[u]>=0 && a.owner[u]!=n)cost+=1+softUnit*a.load[u]*(a.owner[v]==a.owner[u]?1:3);
         q.push(v,u,du+cost,0);
       }
     }
     gd[gi].resize(cells.size());gp[gi].resize(cells.size());
     for(size_t j=0;j<cells.size();j++){int v=cells[j];gd[gi][j]=q.stamp[v]==q.epoch?q.d[v]:10000000;gp[gi][j]=q.par[v];}
     if(gd[gi][local[root]]>=10000000)return false;
   }
   vector<int> touched;
   auto trace=[&](auto &&self,int gi,int v)->void{
     while(true){
       int p=gp[gi][local[v]],ki=0;
       if(!unionMask[v])touched.push_back(v);
       if(p<0)break;
       while(adj[v][ki]!=p)++ki;
       unionMask[v]|=1<<ki;
       if(!unionMask[p])touched.push_back(p);
       unionMask[p]|=1<<(ki^1);v=p;
     }
     if(groups[gi].a>=0){self(self,groups[gi].a,v);self(self,groups[gi].b,v);}
   };
   trace(trace,groups.size()-1,root);
   // Two independently embedded stems can meet. Extract a shortest-path tree
   // of their union and retain precisely the sink paths before reserving it.
   q.reset();q.push(root,-1,0,0);vector<int> visited;int u;
   while((u=q.pop())>=0){
     visited.push_back(u);
     for(int k=0;k<6;k++)if(unionMask[u]&(1<<k)){
       int v=adj[u][k];q.push(v,u,q.d[u]+delay(u,v),0);
     }
   }
   for(int v:touched)unionMask[v]=0;
   ++sseq;for(int t:nets[n].sink)sub[t]=sseq;
   Edges e;
   for(auto it=visited.rbegin();it!=visited.rend();it++){
     int v=*it;if(sub[v]!=sseq)continue;int p=q.par[v];
     if(p>=0)sub[p]=sseq;e.emplace_back(v,p);
   }
   reverse(e.begin(),e.end());
   if(!building){
     int before=a.score;active=n;save(n);a.remove(n);++lseq;
     for(auto [v,p]:e)locked[v]=lseq;
     for(auto [v,p]:e)if(a.owner[v]>=0 && !displace(v,a.owner[v],recursive)){rollback();return false;}
     replace(n,move(e));
     if(a.score>=before){rollback();return false;}
   }else replace(n,move(e));
   return true;
 }

SkeletonBuilder::Forecast SkeletonBuilder::forecast(int n,int t){
   int src=nets[n].root;
   q.reset();q.push(src,-1,0,4*lower(src,t));int u;
   while((u=q.pop())>=0 && u!=t){
     for(int k=0;k<6;k++){
       int v=adj[u][k];if(v<0 || q.closed[v]==q.epoch || excluded(v,n) || (a.owner[v]>=0 && a.owner[v]!=n))continue;
       int z=pz[u],cost=4*delay(u,v)+(k>=4?5:3+(!accessLayer(z) && dirPlan[z]!=k/2?11:0)+(dieLayer(z)?surface/3:0));
       q.push(v,u,q.d[u]+cost,4*lower(v,t));
     }
   }
   Forecast result{n,t,100000,{}};
   if(u>=0){
     result.cost=q.d[t];
     for(int v=t;v>=0;v=q.par[v]){
       result.path.push_back(v);
       if(q.par[v]>=0)result.physical+=delay(v,q.par[v]);
     }
   }else result.physical=100000;
   return result;
 }

int SkeletonBuilder::spatialFee(int n,int u,int v,int k,int prev)const{
   if(!geom)return 0;
   int c=u%WH,z=pz[u];const auto &b=envelopes[n];
   if(k>=4)return (prev<0 || pz[prev]==z?viaWeight:0)+min(6,int(b.pinDistance[c]))/3;
   int axis=k/2,lo=axis?b.x0:b.y0,hi=axis?b.x1:b.y1,pos=axis?px[u]:py[u];
   int fee=(px[u]<b.x0 || px[u]>b.x1 || py[u]<b.y0 || py[u]>b.y1)?boxWeight:0;
   if(!dieLayer(z) && !accessLayer(z) && hi>lo+3){
     int in=clamp(pos,lo,hi)-lo;
     if(lo+hi>=(axis?W:H)-1)in=hi-lo-in;
     fee+=sideWeight*in/(hi-lo);
   }
   return fee;
 }

void SkeletonBuilder::planArms(){
   fill(gates.begin(),gates.end(),-1);gateRoutes.assign(N,{});
   struct Arm{double key;int n,t;};
   vector<Arm> arms;
   for(int n=0;n<N;n++){
     int root=nets[n].root;Arm best{-1,n,-1};
     for(int t:nets[n].sink){
       int d=lower(root,t),shared=0;
       for(int other:nets[n].sink)if(other!=t){
         int joint=(d+lower(root,other)-lower(t,other))/2;
         shared+=max(0,joint);
       }
       double key=(d+10.)/(1+.03*shared)*(.75+.005*rnd(101))*(1+.004*envelopes[n].overlap);
       if(key>best.key)best={key,n,t};
     }
     arms.push_back(best);
   }
   sort(arms.begin(),arms.end(),[](auto &a,auto &b){return a.key>b.key;});
   arms.resize(max(1,int(arms.size())*config.ARMPCT/100));
   shuffle(arms.begin(),arms.end(),rng);
   for(auto arm:arms){
     int n=arm.n,t=arm.t,r=nets[n].root,rot=rnd(6),shoulder=4+rnd(7);
     q.reset();q.push(r,-1,0,6*lower(r,t));int u;
     while((u=q.pop())>=0 && u!=t)for(int j=0;j<6;j++){
       int k=(rot+j)%6,v=adj[u][k];
       if(v<0 || q.closed[v]==q.epoch || excluded(v,n))continue;
       int z=pz[u],c=6*delay(u,v)+spatialFee(n,u,v,k,q.par[u]);
       if(k<4)c+=dieLayer(z)?40:accessLayer(z)?1:shoulder+(dirPlan[z]!=k/2?11:0);
       q.push(v,u,q.d[u]+c,6*lower(v,t));
     }
     if(u!=t)continue;
     auto &path=gateRoutes[n];
     for(int v=t;v>=0;v=q.par[v]){gates[v]=n;path.push_back(v);}
     reverse(path.begin(),path.end());
   }
   int hold=config.PINRUN,fee=config.ARMFEE;
   for(auto arm:arms){
     auto &path=gateRoutes[arm.n];
     for(int i=0;i<int(path.size());i++){
       int v=path[i];crossing[v]=fee;
       if(min(i,int(path.size())-1-i)>=hold)gates[v]=-1;
     }
   }
 }

} // namespace routing
