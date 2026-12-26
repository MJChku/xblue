# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Source from the lane root before launching any full router or sign-off job.
mkdir -p build/tmp
# A sequential batch can hold one lock across its child commands. Only
# reuse a descriptor referring to an actual locked slot in this lane.
if [[ ${BRX_JOB_SLOT_FD:-} =~ ^[0-9]+$ ]]; then
  for slot in 1 2 3; do
    if [[ "/proc/$$/fd/$BRX_JOB_SLOT_FD" -ef "build/tmp/job-$slot.lock" ]] &&
       flock -n "$BRX_JOB_SLOT_FD"; then
      return 0
    fi
  done
fi
# Queue new contenders at one admission lock. After admission they race only
# for the next free slot, preventing a multi-stage checker from starving a
# router that has been waiting since an earlier stage.
exec {admissionfd}>"build/tmp/admission.lock"
flock "$admissionfd"
while true; do
  for slot in 1 2 3; do
    exec {slotfd}>"build/tmp/job-$slot.lock"
    if flock -n "$slotfd"; then break 2; fi
    exec {slotfd}>&-
  done
  sleep 1
done
exec {admissionfd}>&-

export BRX_JOB_SLOT_FD="$slotfd"
