// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#include "brx/embedding.hpp"

// ------------------------------------------------------------------ global plan (congestion-aware, pattern
// only) A coarse plan before detailed routing: per net a Manhattan MST over the pin gcells; each MST edge
// takes the cheapest straight / L / Z shape (Z rows / columns anywhere inside the edge's box, plus
// GPDET gcells outside it) under the demand committed so far plus a predicted demand of the nets
// not yet planned (their bounding-box share, RUDY-like). Nets in order of increasing size; one pass,
// no maze search, no re-planning. The detailed stage uses a net's planned rows / columns as the
// preferred tracks of its horizontal / vertical runs (Req.gH / Req.gV), which spreads horizontal
// runs across rows instead of piling them onto the straight line.
struct GRun {
  int f, a, b;
}; // gcell row (H) or column (V) f, span a..b (gcells)
static constexpr int GPDET = 2;
static int GPC = 8000; // gcellSize, set in globalPlan
static constexpr double GPDER = 0.5, GPPRED = 1.0;
static vector<vector<GRun>> GH, GV; // per net: planned H runs (row, x-span) and V runs (column, y-span)

void globalPlan() {
  double t0 = now();
  GPC = gcellSize;
  int NX = DIEX / GPC + 1, NY = DIEY / GPC + 1;

  double trkH = 0, trkV = 0;
  for (int L = 0; L <= MAXL; L++)
    (LI[L].vert ? trkV : trkH) += (double)GPC / LI[L].tp;
  // pins use metal2/metal3 locally: each pin costs about one H and one V track of its gcell
  vector<float> pin((size_t)NX * NY, 0);
  for (auto &N : NETS)
    for (auto &T : N.terms)
      pin[(size_t)min(NY - 1, termY(T, 0) / GPC) * NX + min(NX - 1, termX(T, 0) / GPC)] += 1;
  vector<float> cH((size_t)NX * NY), cV((size_t)NX * NY), dH((size_t)NX * NY, 0), dV((size_t)NX * NY, 0);
  vector<float> pH((size_t)NX * NY, 0), pV((size_t)NX * NY, 0);
  for (int y = 0; y < NY; y++)
    for (int x = 0; x < NX; x++) {
      size_t i = (size_t)y * NX + x;
      cH[i] = max(2.0, trkH * GPDER - 0.5 * pin[i]);
      cV[i] = max(2.0, trkV * GPDER - 0.5 * pin[i]);
    }
  // per net pin gcells and MST
  int nn = (int)NETS.size();
  vector<vector<pair<int, int>>> pg(nn);
  vector<int> order;
  vector<long long> sz(nn, 0);
  for (int ni = 0; ni < nn; ni++) {
    auto &N = NETS[ni];
    if (N.terms.size() < 2)
      continue;
    auto &v = pg[ni];
    for (auto &T : N.terms)
      v.push_back({min(NX - 1, termX(T, 0) / GPC), min(NY - 1, termY(T, 0) / GPC)});
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
    if (v.size() < 2)
      continue;
    int x0 = INT_MAX, x1 = INT_MIN, y0 = INT_MAX, y1 = INT_MIN;
    for (auto &p : v) {
      x0 = min(x0, p.first);
      x1 = max(x1, p.first);
      y0 = min(y0, p.second);
      y1 = max(y1, p.second);
    }
    sz[ni] = (long long)(x1 - x0) + (y1 - y0);
    order.push_back(ni);
    // predicted demand: the net's expected wire spread over its box (RUDY)
    double w = x1 - x0 + 1, h = y1 - y0 + 1;
    double eh = (x1 - x0) / (w * h) * 1.0, ev = (y1 - y0) / (w * h) * 1.0; // per gcell
    if (v.size() > 2) {
      eh *= 1.0 + 0.1 * (v.size() - 2);
      ev *= 1.0 + 0.1 * (v.size() - 2);
    }
    for (int y = y0; y <= y1; y++)
      for (int x = x0; x <= x1; x++) {
        pH[(size_t)y * NX + x] += eh;
        pV[(size_t)y * NX + x] += ev;
      }
  }
  stable_sort(order.begin(), order.end(), [&](int a, int b) { return sz[a] < sz[b]; });
  auto cst = [](double d, double cap) {
    return 1.0 + (d + 1 > cap ? 6.0 * (d + 1 - cap) : 0.0) + 0.5 * d / cap;
  };
  auto costH = [&](int y, int xa, int xb) {
    if (xa > xb)
      swap(xa, xb);
    double c = 0;
    size_t b = (size_t)y * NX;
    for (int x = xa; x < xb; x++)
      c += cst(dH[b + x] + GPPRED * pH[b + x], cH[b + x]);
    return c;
  };
  auto costV = [&](int x, int ya, int yb) {
    if (ya > yb)
      swap(ya, yb);
    double c = 0;
    for (int y = ya; y < yb; y++) {
      size_t i = (size_t)y * NX + x;
      c += cst(dV[i] + GPPRED * pV[i], cV[i]);
    }
    return c;
  };
  auto addH = [&](int ni, int y, int xa, int xb) {
    if (xa > xb)
      swap(xa, xb);
    if (xa == xb)
      return;
    for (int x = xa; x < xb; x++)
      dH[(size_t)y * NX + x] += 1;
    GH[ni].push_back({y, xa, xb});
  };
  auto addV = [&](int ni, int x, int ya, int yb) {
    if (ya > yb)
      swap(ya, yb);
    if (ya == yb)
      return;
    for (int y = ya; y < yb; y++)
      dV[(size_t)y * NX + x] += 1;
    GV[ni].push_back({x, ya, yb});
  };
  GH.assign(nn, {});
  GV.assign(nn, {});
  long long nEdge = 0, nDet = 0;
  for (int ni : order) {
    auto &v = pg[ni];
    // remove this net's own prediction
    {
      int x0 = INT_MAX, x1 = INT_MIN, y0 = INT_MAX, y1 = INT_MIN;
      for (auto &p : v) {
        x0 = min(x0, p.first);
        x1 = max(x1, p.first);
        y0 = min(y0, p.second);
        y1 = max(y1, p.second);
      }
      double w = x1 - x0 + 1, h = y1 - y0 + 1;
      double eh = (x1 - x0) / (w * h), ev = (y1 - y0) / (w * h);
      if (v.size() > 2) {
        eh *= 1.0 + 0.1 * (v.size() - 2);
        ev *= 1.0 + 0.1 * (v.size() - 2);
      }
      for (int y = y0; y <= y1; y++)
        for (int x = x0; x <= x1; x++) {
          pH[(size_t)y * NX + x] -= eh;
          pV[(size_t)y * NX + x] -= ev;
        }
    }
    // Prim MST (Manhattan) over pin gcells
    int n = (int)v.size();
    vector<int> par(n, -1), in(n, 0);
    vector<long long> best(n, LLONG_MAX);
    best[0] = 0;
    for (int it = 0; it < n; it++) {
      int u = -1;
      for (int i = 0; i < n; i++)
        if (!in[i] && (u < 0 || best[i] < best[u]))
          u = i;
      in[u] = 1;
      for (int i = 0; i < n; i++)
        if (!in[i]) {
          long long d = llabs(v[i].first - v[u].first) + llabs(v[i].second - v[u].second);
          if (d < best[i]) {
            best[i] = d;
            par[i] = u;
          }
        }
    }
    for (int i = 1; i < n; i++) {
      int ax = v[i].first, ay = v[i].second, bx = v[par[i]].first, by = v[par[i]].second;
      nEdge++;
      if (ay == by) {
        addH(ni, ay, ax, bx);
        continue;
      }
      if (ax == bx) {
        addV(ni, ax, ay, by);
        continue;
      }
      // V-H-V: horizontal run at row y (Z; y = ay or by are the L shapes)
      double bc = 1e30;
      int bk = 0, bf = 0;
      int ylo = max(0, min(ay, by) - GPDET), yhi = min(NY - 1, max(ay, by) + GPDET);
      for (int y = ylo; y <= yhi; y++) {
        double c = costV(ax, ay, y) + costH(y, ax, bx) + costV(bx, y, by);
        if (c < bc) {
          bc = c;
          bk = 0;
          bf = y;
        }
      }
      // H-V-H: vertical run at column x
      int xlo = max(0, min(ax, bx) - GPDET), xhi = min(NX - 1, max(ax, bx) + GPDET);
      for (int x = xlo; x <= xhi; x++) {
        double c = costH(ay, ax, x) + costV(x, ay, by) + costH(by, x, bx);
        if (c < bc) {
          bc = c;
          bk = 1;
          bf = x;
        }
      }
      if (bk == 0) {
        if (bf < min(ay, by) || bf > max(ay, by))
          nDet++;
        addV(ni, ax, ay, bf);
        addH(ni, bf, ax, bx);
        addV(ni, bx, bf, by);
      } else {
        if (bf < min(ax, bx) || bf > max(ax, bx))
          nDet++;
        addH(ni, ay, ax, bf);
        addV(ni, bf, ay, by);
        addH(ni, by, bf, bx);
      }
    }
  }
  // Coarse edges whose planned demand exceeds capacity can use the
  // upper stack immediately. Delaying all such branches until completion
  // can surround a reserved M3 landing before its sink is attached.
  for (int id : order) {
    bool overflow = false;
    for (auto h : GH[id])
      for (int x = h.a; x < h.b && !overflow; ++x) {
        size_t i = size_t(h.f) * NX + x;
        overflow = dH[i] > cH[i];
      }
    for (auto v : GV[id])
      for (int y = v.a; y < v.b && !overflow; ++y) {
        size_t i = size_t(y) * NX + v.f;
        overflow = dV[i] > cV[i];
      }
    if (overflow)
      NETS[id].routingTop = MAXL;
  }
  long long ovH = 0, ovV = 0;
  for (size_t i = 0; i < dH.size(); i++) {
    ovH += dH[i] > cH[i];
    ovV += dV[i] > cV[i];
  }
  fprintf(stderr,
          "[gplan] %.2fs gcells %dx%d (%d dbu) edges %lld detours %lld ; over-capacity edges H %lld V %lld\n",
          now() - t0, NX, NY, GPC, nEdge, nDet, ovH, ovV);
}

// planned row (H) / column (V) for a connection of net ni from (sx,sy) to (ex,ey): the planned run of
// the net that best covers the connection's span; INT_MIN if none
int guideRow(int ni, int sx, int sy, int ex, int ey) {
  if (ni >= (int)GH.size())
    return INT_MIN;
  int xa = min(sx, ex) / GPC, xb = max(sx, ex) / GPC, ya = min(sy, ey) / GPC - GPDET,
      yb = max(sy, ey) / GPC + GPDET;
  if (xb - xa < 2)
    return INT_MIN;
  int best = 0, bf = INT_MIN;
  for (auto &r : GH[ni]) {
    if (r.f < ya || r.f > yb)
      continue;
    int ov = min(r.b, xb) - max(r.a, xa);
    if (ov > best) {
      best = ov;
      bf = r.f;
    }
  }
  if (bf == INT_MIN || best * 2 < xb - xa)
    return INT_MIN;
  return bf * GPC + GPC / 2;
}
int guideCol(int ni, int sx, int sy, int ex, int ey) {
  if (ni >= (int)GV.size())
    return INT_MIN;
  int ya = min(sy, ey) / GPC, yb = max(sy, ey) / GPC, xa = min(sx, ex) / GPC - GPDET,
      xb = max(sx, ex) / GPC + GPDET;
  if (yb - ya < 2)
    return INT_MIN;
  int best = 0, bf = INT_MIN;
  for (auto &r : GV[ni]) {
    if (r.f < xa || r.f > xb)
      continue;
    int ov = min(r.b, yb) - max(r.a, ya);
    if (ov > best) {
      best = ov;
      bf = r.f;
    }
  }
  if (bf == INT_MIN || best * 2 < yb - ya)
    return INT_MIN;
  return bf * GPC + GPC / 2;
}
