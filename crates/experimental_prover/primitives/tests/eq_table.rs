//! The parallel `eq` table must be bit-identical to the serial one.
extern crate experimental_primitives as primitives;
use primitives::field::F128;
use primitives::multilinear::{eq_table, eq_table_serial, fill_eq_table};
use rand::{Rng, SeedableRng, rngs::StdRng};

/// Sizes on both sides of the parallel threshold, plain and seeded.
#[test]
fn parallel_eq_table_matches_serial() {
    let mut rng = StdRng::seed_from_u64(21);
    for n in [0usize, 1, 6, 15, 16, 17] {
        let point: Vec<F128> = (0..n).map(|_| rng.random()).collect();
        let serial = eq_table_serial(&point);
        assert_eq!(eq_table(&point), serial, "mismatch at n={n}");
        let g = rng.random();
        // SAFETY: `fill_eq_table` writes every element.
        let seeded = unsafe { primitives::filled_vec(1 << n, |out| fill_eq_table(&point, g, out)) };
        let scaled: Vec<F128> = serial.iter().map(|&e| g * e).collect();
        assert_eq!(seeded, scaled, "seeded mismatch at n={n}");
    }
}
