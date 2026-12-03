# expect: compile-error non-ASCII
# public_input: GEN, 0
# A non-ASCII identifier: refused with an error, where a char boundary slice would panic in a byte-indexed lexer.
from snark_lib import *

def main():
    é = GEN
    p = GEN ** 0
    p[1] = é
    return
