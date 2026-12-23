// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/core/types.hpp"

namespace routing {
// Six-neighbor relaxations reserve their entire batch before inserting.
// Tickets survive decreases, including stale tickets in their original bucket.
struct TicketBuckets {
    struct Item {int cell,next;};
    vector<Item> items;
    vector<int> head;
    int used=0,low=INT_MAX,high=-1;
    void reset(int cap){
        if(low<=high)fill(head.begin()+low,head.begin()+high+1,-1);
        if(cap>=int(head.size()))head.resize(cap+1,-1);
        used=0;low=INT_MAX;high=-1;
    }
    void reserveBatch(size_t count){
        size_t required=size_t(used)+count;
        if(required>items.size())items.resize(max(required,2*items.size()));
    }
    void push(int cell,int key){
        if(key>=int(head.size()))head.resize(max(key+1,2*int(head.size())),-1);
        items[used]={cell,head[key]};head[key]=used++;
        high=max(high,key);low=min(low,key);
    }
    int pop(){
        while(low<=high && head[low]<0)++low;
        if(low>high)return -1;
        Item item=items[head[low]];head[low]=item.next;return item.cell;
    }
};
}
