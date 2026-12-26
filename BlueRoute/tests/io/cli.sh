#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
set -eu
root=$PWD
work="$root/build/reader-tests"
mkdir -p "$work"
tech="${ASAP7_LEF_DIR:?set ASAP7_LEF_DIR to the ASAP7 LEF directory}/asap7_tech_1x_201209.lef"
cells="$root/tests/io/cells.lef"
placed="$root/tests/io/placed.def"
cd "$work"
# Start the binary with no tool search path in a directory without an instance export.
extra=()
route() {
  PATH=/nonexistent "$root/brx" --lef "$tech" --lef "$cells" --def "$1" --out "$2" --threads 1 --seed 701 ${extra[@]+"${extra[@]}"}
}
route "$placed" output.def >log 2>&1
grep -q '^\[input\] .* s, 1 nets' log
grep -q '^  + ROUTED' output.def
# Recover every original byte from the output by removing the insertion at the signal terminator.
perl -0777 -pe 's/("two terminals; keep # verbatim" )\n  \+ ROUTED .*? ;/$1;/s or die "missing route"' output.def >recovered.def
cmp "$placed" recovered.def
reject() {
  printf 'previous output\n' >protected.def
  if route "$1" protected.def >log 2>&1; then echo "accepted invalid input $1" >&2; exit 1; fi
  grep -Fq -- "$2" log
  printf 'previous output\n' | cmp - protected.def
}
reject output.def 'signal net link has existing ROUTED geometry'
sed 's/+ USE SIGNAL/+ FIXED M2 ( 45 45 ) ( 81 45 ) + USE SIGNAL/' "$placed" >partial.def
reject partial.def 'signal net link has existing FIXED geometry'
sed 's/+ USE SIGNAL/+ NONDEFAULTRULE power + USE SIGNAL/' "$placed" >unsupported-rule.def
reject unsupported-rule.def 'in NDR power on link'
sed 's/NETS 1 ;$/NETS 2 ;/' "$placed" >wrong-count.def
reject wrong-count.def 'expected -'
sed 's/fixed45 N DO/noSuchVia N DO/' "$placed" >unknown-via.def
reject unknown-via.def 'unknown fixed via noSuchVia on special net VDD'
echo 'native CLI preservation and error handling passed'
# Comments naming COMPONENTS and NETS before UNITS do not end the units
# scan: the DEF tokenizer skips them.
{ printf '# COMPONENTS are listed below the units\n'; sed 's/^DESIGN \(.*\)$/DESIGN \1 # NETS follow/' "$placed"; } >comment.def
grep -q 'NETS follow' comment.def
route comment.def comment-out.def >log 2>&1
grep -q '^  + ROUTED' comment-out.def
echo 'DEF units read past comments and quoted words'
route "$root/tests/io/detour.def" detour.def >log 2>&1
# Each M4 signal centerline and via landing clears the immutable vertical PG stripe.
awk '
  /^NETS / {signal=1}
  signal && ($1=="NEW" || $2=="ROUTED") {
    sub(/^.*(NEW|ROUTED) /,"")
    if ($1!="M4") next
    ++segments
    x=$3; y=$4; x2=($6=="(" ? $7 : x); y2=($6=="(" ? $8 : y)
    if (x2<x){tmp=x; x=x2; x2=tmp}
    if (y2<y){tmp=y; y=y2; y2=tmp}
    if (x-12<1980 && x2+12>1860 && y-12<2784 && y2+12>1248) failed=1
  }
  END { exit (failed || segments<2) }
' detour.def
echo 'IO-to-IO route clears fixed PG stripe'
# A rule brx does not model must be diagnosed before routing, naming the
# rule and its layer, when the layer is in the requested routing range.
original_tech=$tech
awk '/^LAYER M4$/{layer=1} /^END M4$/{layer=0}
     layer && !changed && /^[[:space:]]*SPACING /{print " MINSTEP 0.01 ;"; changed=1}
     {print} END{if(!changed) exit 1}' "$tech" >changed.lef
tech=$work/changed.lef
extra=(--layers M2:M7)
reject "$placed" 'unsupported LEF rule on M4'
grep -Fq 'MINSTEP 0.01' log
extra=(--layers M2:M8)
reject "$placed" 'unsupported LEF rule on M4'
tech=$original_tech
reject "$placed" 'unsupported LEF rule on M8'
extra=()
sed 's/0.054 0.018 0.054 0.171/0.055 0.018 0.054 0.171/' "$cells" >diagonal.lef
cells=$work/diagonal.lef
reject "$placed" 'non-Manhattan polygon on M1'
echo 'unsupported technology rule and diagonal pin rejected'
