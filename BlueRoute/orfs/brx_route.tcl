# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#
# OpenROAD-flow-scripts hook: route with blue-route instead of TritonRoute.
#
# Add to a design's config.mk (or pass on the make command line):
#   export BRX = /path/to/BlueRoute/brx
#   export PRE_DETAIL_ROUTE_TCL = /path/to/BlueRoute/orfs/brx_route.tcl
#
# ORFS sources this file in step 5_2_route, after it loads 5_1_grt.odb
# (placed, timing-repaired, globally routed). The hook writes the design as
# DEF, routes it with brx, builds results/5_2_route.odb from the routed DEF in
# a separate OpenROAD process, and ends the step before TritonRoute runs.
# ORFS then continues with fill and final as usual.

set brx_bin $::env(BRX)
if { ![file executable $brx_bin] } {
  error "BRX=$brx_bin is not an executable brx binary"
}
set brx_in  $::env(RESULTS_DIR)/5_2_brx_placed.def
set brx_out $::env(RESULTS_DIR)/5_2_brx_routed.def
set brx_log $::env(LOG_DIR)/5_2_brx.log
set brx_lefs [concat $::env(TECH_LEF) $::env(SC_LEF) \
  [expr { [info exists ::env(ADDITIONAL_LEFS)] ? $::env(ADDITIONAL_LEFS) : "" }]]

set brx_args [list --def $brx_in --out $brx_out --seed 701 \
  --threads [expr { min(128, max(1, $::env(NUM_CORES))) }]]
foreach lef $brx_lefs {
  lappend brx_args --lef $lef
}

write_def $brx_in
puts "brx: routing (log: $brx_log)"
set brx_start [clock milliseconds]
if { [catch { exec $brx_bin {*}$brx_args 2> $brx_log } brx_error] } {
  error "brx failed; see $brx_log\n$brx_error"
}
puts [format "brx: routed in %.1f s" [expr { ([clock milliseconds] - $brx_start) / 1000.0 }]]

# OpenROAD cannot replace the wires of a loaded design from a DEF, so build
# the routed database in a fresh process.
set brx_tcl $::env(RESULTS_DIR)/5_2_brx_load.tcl
set f [open $brx_tcl w]
foreach lef $brx_lefs {
  puts $f [list read_lef $lef]
}
puts $f [list read_def $brx_out]
puts $f [list write_db $::env(RESULTS_DIR)/5_2_route.odb]
close $f
if { [catch { exec $::env(OPENROAD_EXE) -no_init -exit $brx_tcl >> $brx_log 2>@1 } brx_error] } {
  error "loading the brx route failed; see $brx_log\n$brx_error"
}
file delete $brx_in $brx_tcl
puts "brx: wrote $::env(RESULTS_DIR)/5_2_route.odb"
exit
