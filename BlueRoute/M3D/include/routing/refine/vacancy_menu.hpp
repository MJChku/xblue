// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"
namespace routing {
struct VacancyMenu {
    int generation=0;
    vector<int> releaseCost=vector<int>(V,INT_MAX), owner=vector<int>(V,-1);
    struct Offer { Ptr tree; vector<int> path; int saving; };
    vector<vector<Offer>> offers=vector<vector<Offer>>(N);
    vector<vector<Ptr>> sampled=vector<vector<Ptr>>(N);
    vector<vector<pair<int,Ptr>>> responses=vector<vector<pair<int,Ptr>>>(N);
    struct Claim {int net, option;};
    vector<vector<Claim>> claims=vector<vector<Claim>>(N);
    struct Request {vector<int> path;int length;};
    vector<vector<Request>> requests;
    bool replaySample(Worker& w,int n,int slack,vector<int>& exposed)const;
    void indexClaims(const Layout& base);
    bool assistCompatible(Worker& w,int n,int slack) const;
    bool assist(Worker& w,int n,int slack) const;
    void prepareOffers(Worker& w,int n);
    bool cachedExchange(Worker& w,int n,int slack) const;
    bool findPath(Worker& w,int n,vector<int>& path,int& saving) const;
    void sample(Worker& w);
    void sampleNet(Worker& w,int n,int tries);
    bool exchange(Worker& w,int n,int slack) const;
};
}
