// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "brx/tech.hpp"

// Track and cut buckets keep their usual linear indices. Allocate pages on
// first insertion on a large die. Separate nets may first touch different
// buckets in the same page concurrently.
template <class T> class BucketGrid {
  using Bucket = vector<T>;
  static constexpr size_t shift = 6, width = 1u << shift;
  using Page = array<Bucket, width>;
  size_t count = 0;
  vector<Bucket> dense;
  unique_ptr<atomic<Page *>[]> pages;

public:
  ~BucketGrid() { reset(0); }
  size_t size() const { return count; }
  void reset(size_t n) {
    if (pages) {
      for (size_t i = 0; i < (count + width - 1) / width; ++i)
        delete pages[i].load(memory_order_relaxed);
      pages.reset();
    }
    dense.clear();
    count = n;
    if (n <= (1u << 22)) {
      dense.resize(n);
      return;
    }
    size_t np = (n + width - 1) / width;
    pages = make_unique<atomic<Page *>[]>(np);
    for (size_t i = 0; i < np; ++i)
      pages[i].store(nullptr, memory_order_relaxed);
  }
  inline static const Bucket empty{};
  [[gnu::always_inline]] const Bucket &operator[](size_t i) const {
    if (!pages)
      return dense[i];
    auto *page = pages[i >> shift].load(memory_order_acquire);
    return page ? (*page)[i % width] : empty;
  }
  Bucket &write(size_t i) {
    if (!pages)
      return dense[i];
    auto &slot = pages[i >> shift];
    auto *page = slot.load(memory_order_acquire);
    if (!page) {
      auto incoming = make_unique<Page>();
      if (slot.compare_exchange_strong(page, incoming.get(), memory_order_acq_rel))
        page = incoming.release();
    }
    return (*page)[i % width];
  }
  template <class F> void visit(size_t first, size_t last, F fn) const {
    if (!pages) {
      for (size_t i = first; i < last; ++i)
        if (!dense[i].empty())
          fn(i, dense[i]);
      return;
    }
    while (first < last) {
      size_t end = min(last, (first | (width - 1)) + 1);
      auto *p = pages[first >> shift].load(memory_order_acquire);
      if (p)
        for (size_t i = first; i < end; ++i)
          if (!(*p)[i % width].empty())
            fn(i, (*p)[i % width]);
      first = end;
    }
  }
  void clearBuckets() {
    visit(0, count, [&](size_t i, const Bucket &) { write(i).clear(); });
  }
};
