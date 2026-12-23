// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/refine/vacancy_menu.hpp"
#include "routing/parallel/exchange.hpp"
namespace routing {
struct VacancyChoices {
    struct Clash { int net; uint64_t mask; };
    struct Choice { Ptr tree; uint64_t fingerprint; vector<Clash> conflicts; };
    vector<vector<Choice>> rows=vector<vector<Choice>>(N);
    vector<vector<Clash>> cells=vector<vector<Clash>>(V);
    void build(const VacancyMenu& menu,const Forest& base);
    void conflicts(int n);
    Forest walk(Worker& w,const Forest& base,long long& tried,long long& kept) const;
};
}
