// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"

namespace routing {
// The frozen-board jobs have disjoint outputs. Give each job its own
// reproducible random stream so idle workers can take the next net.
struct JobTimes {double compute=0,span=0;};
template<class Job>
void runMenuJobs(Worker& w,const vector<int>& order,int epoch,unsigned phase,JobTimes& times,Job&& job){
    auto saved=w.rng;
    double begin=omp_get_wtime();
    #pragma omp for schedule(dynamic,1)
    for(int i=0;i<N;++i){
        int n=order[i];
        uint32_t stream=uint32_t(config.SEED) ^ (uint32_t(n)+1)*2246822519u ^
            (uint32_t(epoch)+1)*3266489917u ^ phase*2654435761u;
        stream^=stream>>16;stream*=0x85ebca6bu;stream^=stream>>13;
        w.rng.seed(stream);
        double t=omp_get_wtime();job(n);times.compute+=omp_get_wtime()-t;
    }
    times.span+=omp_get_wtime()-begin;
    w.rng=saved;
}
}
