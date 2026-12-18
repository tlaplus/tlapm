---- MODULE octal_overflow_test ----

EXTENDS Integers, TLAPS

THEOREM \o400000000000000000000 = -(\o200000000000000000000 * 2)
BY SMT

====
parser: tlapm
result: 3
stderr: Integer literal out of range
