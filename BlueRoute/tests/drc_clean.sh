#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# drc_clean.sh REPORT: exit 0 only when REPORT, an OpenROAD drt::check_drc
# output file, exists, can be read and lists no marker. A missing or
# unreadable report, or any "violation type" line, exits 1 with a message.
set -u
r=${1:?usage: drc_clean.sh REPORT}
[ -f "$r" ] || { echo "check_drc: no report $r"; exit 1; }
[ -r "$r" ] || { echo "check_drc: cannot read $r"; exit 1; }
n=$(grep -c 'violation type' "$r")
case $? in
0) echo "check_drc: $n markers in $r"; grep 'violation type' "$r" | sort | uniq -c; exit 1 ;;
1) exit 0 ;;
*) echo "check_drc: cannot read $r"; exit 1 ;;
esac
