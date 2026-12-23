// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/parallel/worker.hpp"

namespace routing {
struct VacancyWishes {
    struct Wish {int buyer, donor, enter, leave, before, after, gain;};
    vector<vector<Wish>> byBuyer=vector<vector<Wish>>(N),byDonor=vector<vector<Wish>>(N);
    void probe(Worker& w,int n);
    void index();
    bool donate(Worker& w,int n,int slack) const;
};
}
