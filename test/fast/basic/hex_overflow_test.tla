---- MODULE hex_overflow_test ----

N == \h10000000000000000

====
parser: tlapm
result: 3
stderr: Integer literal out of range
