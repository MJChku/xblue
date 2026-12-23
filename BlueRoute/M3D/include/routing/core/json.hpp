// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"
namespace routing {

struct J { int t = 0; long long n = 0; string s; vector<J> a; vector<pair<string, J>> o;
  const J& operator[](const string& k) const { for (auto& p : o) if (p.first == k) return p.second; static J z; return z; } };
struct P { const char* p; void ws() { while (*p && isspace((unsigned char)*p)) p++; }
  J v() { ws(); J r;
    if (*p == '{') { r.t = 4; p++; ws(); if (*p == '}') { p++; return r; }
      while (1) { ws(); J k = v(); ws(); p++; r.o.push_back({k.s, v()}); ws(); if (*p == ',') { p++; continue; } p++; break; } }
    else if (*p == '[') { r.t = 3; p++; ws(); if (*p == ']') { p++; return r; }
      while (1) { r.a.push_back(v()); ws(); if (*p == ',') { p++; continue; } p++; break; } }
    else if (*p == '"') { r.t = 2; p++; while (*p != '"') { if (*p == '\\') p++; r.s += *p++; } p++; }
    else if (*p == '-' || isdigit((unsigned char)*p)) { r.t = 1; char* e; double d = strtod(p, &e); r.n = (long long)d; p = e; }
    else { while (isalpha((unsigned char)*p)) p++; }
    return r; } };

} // namespace routing
