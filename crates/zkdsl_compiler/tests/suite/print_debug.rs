//! `print(...)`: a prover-side debug print: must compile, execute during
//! witness generation, and leave proving/verification untouched.

use crate::common::prove_and_verify;
use primitives::field::{F64, F128};

#[test]
fn print_is_constraint_free() {
    let src = "\
def main():
    x = 5
    y = x * GEN
    print(y)
    print(\"the product\", y * y)
    b = HeapBuf(2)
    b[1] = 3
    print(b[1])
    p = 1
    p[1] = y
    p[GEN] = b[1]
    return
";
    let want = [F128::from(F64(5) * primitives::field::g_pow(1)), F128::from(F64(3))];
    prove_and_verify(src, &[], want);
}
