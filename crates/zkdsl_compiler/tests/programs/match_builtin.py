# A `match` whose lambda arms are a builtin, `const(...)`, not a call of a
# source function: each arm is lowered in place, with no dispatch to a
# function. 36893488147419103233 = 2^65 + 1, a word past `u64`.
# Published: (2^65 + 1, 2^65 + 1).
# public_input: 36893488147419103233, 36893488147419103233
from snark_lib import *


def main():
    r = match(log(GEN), range(0, 2), lambda j: const(36893488147419103233))
    p = GEN ** 0
    p[1] = r
    p[GEN] = r
    return
