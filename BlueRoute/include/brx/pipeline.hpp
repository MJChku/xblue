// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/layout.hpp"
#include "brx/io/design.hpp"
void assignAccess();
void construct(int);
void complete(const vector<int> &);
void fixMinArea();
void fixR2();
void writeDef(const brx::io::Document &, const string &);
void refine(unsigned);
