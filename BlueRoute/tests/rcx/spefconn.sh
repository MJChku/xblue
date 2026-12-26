#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# tools/spefconn.py --def on a real extraction (OpenROAD RCX of the jog_attach
# DEF, 3 nets, 7 ports: jog_attach.def / jog_attach.spef) and mutations of it.
# A SPEF that lost a net, a terminal or a whole net's pins, or holds a net
# twice, is incomplete (rc 2), whatever the net count; a split net is rc 1.
set -u
H=$(cd "$(dirname "$0")" && pwd); C=$H/../../tools/spefconn.py; D=$H/jog_attach.def; S=$H/jog_attach.spef
T=$(mktemp -d "${TMPDIR:-/tmp}/spefconn.XXXXXX") || exit 1
trap 'rm -rf -- "$T"' EXIT
fail=0
case_() { # name expected-rc python-mutation-of-text
  python3 -I -c "import sys; t=open(sys.argv[1],encoding='utf-8').read(); $3; open(sys.argv[2],'w',encoding='utf-8').write(t)" "$S" "$T/$1.spef"
  out=$(python3 -I "$C" "$T/$1.spef" --def "$D" --min-nets 3); r=$?
  if [ $r = "$2" ]; then echo "ok   spefconn $1 (rc $r)"; else echo "FAIL spefconn $1: rc $r, want $2: $(echo "$out" | tail -2 | tr '\n' ' ')"; fail=1; fi; }
case_ clean 0 "pass"
# the real CONN row of one port gone (the net count unchanged)
case_ no-conn 2 "t=t.replace('*P loop_1 I\n','',1)"
# a whole net gone, and a copy of another in its place: still 3 nets
case_ dup-net 2 "a=t.index('*D_NET *2 '); b=t.index('*END',a)+5; c=t.index('*D_NET *1 '); e=t.index('*END',c)+5; t=t[:a]+t[c:e]+t[b:]"
# a net under another name (NAME_MAP)
case_ renamed 2 "t=t.replace('*3 twocut\n','*3 twocutx\n',1)"
# the header and two pin-less copies of one net (count 2, no CONN at all)
case_ empty-nets 2 "t=t[:t.index('*D_NET')]+'*D_NET *1 0\n*END\n\n*D_NET *1 0\n*END\n'"
# one RES of the two-cut net gone: twocut split, complete otherwise
case_ split 1 "import re; a=t.index('*D_NET *3 '); r=t.index('*RES',a); l=t.index('\n',r)+1; e=t.index('\n',l)+1; t=t[:l]+t[e:]"
exit $fail
