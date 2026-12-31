#!/bin/bash
# prove.sh jobs log limit file... : checks each file, `jobs` at a time, with one line in the log for each.  A proof counts only if
# Lean ends with 0 and its last line names the axioms, and they are Lean's three.
export LOG=$2 LIM=$3; J=$1; shift 3
export T=$(command -v timeout || command -v gtimeout || true)      # macOS has none: then there is no limit
one() {
  b=$(date +%s); ${T:+"$T" "$LIM"} lean -o "$1.olean" "$1.lean" > "$1.out" 2>&1; e=$?
  if [ $e = 0 ] && ! grep -qE 'sorry|error' "$1.out" && grep -qE "depends on axioms: \[(propext|Classical.choice|Quot.sound|, )*\]" "$1.out"; then r=proved; else r=FAILED; fi
  echo "$1 $r exit=$e secs=$(( $(date +%s) - b ))" >> "$LOG"
}; export -f one
printf '%s\n' "$@" | xargs -P"$J" -I{} bash -c 'one {}'
