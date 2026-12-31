#!/bin/bash
# certsat.sh <question.cnf> : CaDiCaL answers, and "no" counts only if cake_lpr (verified in CakeML) accepts the proof.  A log line for each question goes to $CERTLOG.
q=$1; p=$(mktemp /dev/shm/certXXXXXX); a=$(cadical -q --lrat=1 --binary=0 "$q" "$p" | grep '^s ')
if [ "$a" = "s UNSATISFIABLE" ]; then
  if /tmp/cake_lpr/cake_lpr --CML_HEAP_SIZE=300 --CML_STACK_SIZE=100 "$q" "$p" 2>/dev/null | grep -q '^s VERIFIED UNSAT'; then echo "s UNSATISFIABLE"; echo "certified $(wc -c < "$q") $(wc -c < "$p")" >> "$CERTLOG"; else echo "s UNKNOWN"; echo "REJECTED $q" >> "$CERTLOG"; fi
else echo "$a"; echo "sat" >> "$CERTLOG"; fi
rm -f "$p"
