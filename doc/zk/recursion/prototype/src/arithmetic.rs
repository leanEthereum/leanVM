//! The active part of the large memory placement. All positions and challenges
//! used here are public. Rows of the rank tests are in wide-active.md and early.md.

use super::*;
use crate::wide::Arithmetic;

fn pointer(c: &Tape, pattern: &Arithmetic) -> bool {
    let rows = pattern
        .pointer_differences
        .iter()
        .enumerate()
        .map(|(i, &d)| {
            let x = at(&c.chi[1..], 128 + i) * d;
            vec![x.c0, x.c1, x.c2]
        })
        .collect();
    crate::weights::rank(rows) == 192
}

fn shifts(c: &Tape) -> bool {
    let [x, y] = c.address;
    x != Z && y != Z && x * conjugate(y) != conjugate(x) * y
}

// For all memory addresses and any value of the high limb, test that
// each count translate avoids the span of the two limb coefficients.
fn orbits(c: &Tape) -> bool {
    let lambda = c.a[0];
    if lambda == Z {
        return false;
    }
    let norm = lambda.inv();
    let h = c.a[1] * norm;
    let quotient = |v: E| K(v.c1) * K(h.c2) + K(v.c2) * K(h.c1);
    let address = quotient(c.address[0] * norm);
    let count = c.address[1] * norm;
    if address == K::ZERO || count.c0 == 0 {
        return false;
    }
    let scale = address.inv();
    let roots = [I, E::GEN, E::GEN.square()].map(|x| (quotient(c.memory_tag * norm + count * x) * scale).0);
    if roots.contains(&0) {
        return false;
    }
    // Compare the three excluded values with the whole public address range.
    let mut power = 1u64;
    for _ in 0..1 << 27 {
        if roots.contains(&power) {
            return false;
        }
        power = (power << 1) ^ (0x1b & 0u64.wrapping_sub(power >> 63));
    }
    assert_eq!(power, isa::g_pow(1 << 27));
    true
}

fn mul_ratio(c: &Tape, layout: &Layout) -> Option<E> {
    let sizes: Vec<_> = [0, 27, 24]
        .into_iter()
        .chain(layout.push.iter().map(|b| b.log_rows))
        .collect();
    let (offsets, height) = verifier::stack_offsets(&sizes);
    assert_eq!(height, 29);
    let mut selectors = Vec::new();
    let mut mul = Vec::new();
    for (i, b) in layout.push.iter().enumerate() {
        let w = at(&c.bus[b.log_rows..], (offsets[3 + i] >> b.log_rows) as usize);
        if w == Z || selectors.contains(&(b.log_rows, w)) {
            return None;
        }
        selectors.push((b.log_rows, w));
        if b.owner == OP_MUL {
            mul.push(w);
        }
    }
    assert_eq!(mul.len(), 5);
    Some(mul[2] * mul[4].inv())
}

// In a split component a stronger test suffices. Append all 57 novel
// profiles to the 34 field rows. The other two tests follow by conjugation.
fn reserved(c: &Tape, q: &[Vec<K>], ratio: E) -> bool {
    let mut sets: [Vec<usize>; 40] = std::array::from_fn(|_| Vec::new());
    let mut b = vec![I; 1 << 16];
    for i in 0..4096 {
        let reserve = i < 640 && i % 64 < 16;
        let group = if reserve {
            4 * (i / 64) + i % 64 / 4
        } else {
            (17 * i + 41 * (i / 40)) % 40
        };
        for (k, fresh) in positions(i).into_iter().enumerate() {
            if fresh || reserve {
                let j = 16 * i + k;
                b[j] = Z;
                sets[group].push(j);
            }
        }
    }
    let mut rows = mul_profiles(c, ratio, 16, b);
    rows.extend(q.iter().map(|x| novel(&x[4..20])));
    assert_eq!(rows.len(), 91);
    for (g, set) in sets.iter().enumerate() {
        // Try a short list including the reserved 64 positions. If necessary
        // use the whole set. The probability estimate applies to the latter.
        let start = 1024 * (g / 4) + 64 * (g % 4);
        let check = |idx: &[usize]| full(rows.iter().map(|r| idx.iter().map(|&j| r[j]).collect()).collect());
        let sample: Vec<_> = set
            .iter()
            .copied()
            .filter(|&j| (start..start + 64).contains(&j))
            .chain(
                set.iter()
                    .copied()
                    .filter(|&j| !(start..start + 64).contains(&j))
                    .take(80),
            )
            .collect();
        assert_eq!(sample[..64], (start..start + 64).collect::<Vec<_>>());
        if !check(&sample) && !check(set) {
            return false;
        }
    }
    true
}

fn unused(c: &Tape, q: &[Vec<K>]) -> bool {
    let mut rows: Matrix = q.iter().map(|p| novel(&p[..7])).collect();
    for digit in 0..4 {
        let row: Vec<_> = (0..128)
            .map(|i| if i % 4 == digit { at(&c.bus[2..7], i / 4) } else { Z })
            .collect();
        rows.extend(conjugates(&row));
    }
    full(rows)
}

fn additions(c: &Tape, q: &[Vec<K>]) -> bool {
    let mut rows: Matrix = q.iter().map(|p| novel(&p[..8])).collect();
    rows.extend(conjugates(&eq(&c.bus[..8])));
    rows.extend(conjugates(&eq(&c.chi[..8])));
    full(rows)
}

fn locals(c: &Tape, q: &[Vec<K>]) -> bool {
    let mut sites: Vec<usize> = (0..57).collect();
    for u in [0, 5, 40] {
        let start = (1 << 20) + u;
        sites.extend((0..=20).map(|k| start ^ ((1 << k) - 1)));
        let end = start ^ ((1 << 21) - 1);
        sites.extend((0..4).map(|i| end ^ i));
    }
    assert_eq!(sites.len(), 132);
    let mut rows: Matrix = q
        .iter()
        .map(|p| {
            sites
                .iter()
                .map(|&j| {
                    let mut acc = K::ONE;
                    for (i, &w) in p[..21].iter().enumerate() {
                        if j >> i & 1 != 0 {
                            acc = acc * w;
                        }
                    }
                    E::from(acc)
                })
                .collect()
        })
        .collect();
    for j in 0..=20 {
        rows.extend(coefficients(
            &[&c.bus[..j], &c.chi[j..21]].concat(),
            sites.iter().copied(),
        ));
    }
    for k in 0..4 {
        let row: Vec<_> = sites
            .iter()
            .map(|&i| if i % 4 == k { at(&c.bus[2..21], i >> 2) } else { Z })
            .collect();
        rows.extend(conjugates(&row));
    }
    assert_eq!(rows.len(), 132);
    full(rows)
}

fn smaller(c: &Tape, pattern: &Arithmetic) -> bool {
    for arm in &pattern.products {
        for set in arm {
            assert_eq!(set.len(), 240);
            for triple in set.as_chunks::<3>().0 {
                if !full(coefficients(&c.chi[4..20], triple.iter().copied())) {
                    return false;
                }
            }
        }
    }
    let start = pattern.first_jump_group;
    let mut rows = coefficients(&c.chi[4..13], start..start + 6);
    rows.extend(coefficients(&c.bus[4..13], start..start + 6));
    full(rows)
}

pub(super) fn check(c: &Tape, q: &[Vec<K>], layout: &Layout, pattern: &Arithmetic) -> bool {
    let _stage = tracing::info_span!("large_arithmetic").entered();
    if !c.ordinary || !shifts(c) || c.bus.iter().zip(&c.chi).any(|(&x, &y)| x == y || I + x == y) {
        return false;
    }
    let Some(ratio) = mul_ratio(c, layout) else {
        return false;
    };
    let o = orbits(c);
    let p = pointer(c, pattern);
    let u = unused(c, q);
    let d = locals(c, q);
    let x = additions(c, q);
    let v = smaller(c, pattern);
    let r = reserved(c, q, ratio);
    println!(
        "large orbits {o}, pointer {p}, unused {u}, locals {d}, additions {x}, products and jumps {v}, forty sets {r}"
    );
    o && p && u && d && x && v && r
}

pub(super) fn controls(c: &mut Tape, pattern: &Arithmetic) {
    c.memory_tag = c.address[0] * K(isa::g_pow(557)) + c.address[1] * E::GEN + c.a[1] * E::GEN;
    assert!(!orbits(c));
    c.address[1] = c.a[0] * E::new(0, 1, 0);
    assert!(!orbits(c));
    c.address[0] = c.address[1] * E::GEN;
    assert!(!shifts(c));
    c.chi.fill(E::GEN);
    assert!(!pointer(c, pattern));
    assert!(!smaller(c, pattern));
}
