// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/construct/scaffold.hpp"

namespace routing {
struct SkeletonBuilder;
struct Worker;

struct CompletionRequest {
    int workerId, attempt, mode;
    double deadline;
    const vector<shared_ptr<const Scaffold>>& ranked;
    const Scaffold* pilot;
};

// A constructor fills the worker-local builder layout and reports whether
// the following completion/verification stages have a candidate to inspect.
class Constructor {
public:
    virtual ~Constructor() = default;
    virtual bool complete(SkeletonBuilder&, Worker&, CompletionRequest&) const = 0;
};

const Constructor& directConstructor();
const Constructor& rankedConstructor();
}
