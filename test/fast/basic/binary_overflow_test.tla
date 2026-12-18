---- MODULE binary_overflow_test ----

N == \b100000000000000000000000000000000000000000000000000000000000000

====
parser: tlapm
result: 3
stderr: Integer literal out of range
