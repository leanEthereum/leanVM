//! Reproducible public constants. Their use is conditional on the certificate passing.
//! Nothing here generates private coins.

pub type Input = [u64; 25];
pub const ZERO: Input = [0; 25];
pub const COMMON: usize = 61;
pub const TOTAL: usize = 376;
pub const BASIS: usize = 50;

/// Slots of the public basis used by the projected opening test.
pub const PROJECTED: [usize; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 20, 24, 25, 26, 27];
pub const INITIAL: [usize; 9] = [0, 42, 8, 16, 24, 32, 48, 56, 128];

#[derive(Clone, Copy)]
pub struct Edge {
    pub ends: [Input; 2],
    pub cell: Option<usize>,
}

pub struct Constants(pub u64);

impl Constants {
    pub fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn input(&mut self) -> Input {
        std::array::from_fn(|_| self.word())
    }

    fn single(&mut self, cell: usize) -> Edge {
        let a = self.input();
        let mut b = a;
        let index = 2 * cell - usize::from(cell > 8);
        b[index] = self.word();
        if cell != 8 {
            b[index + 1] = self.word();
        }
        Edge {
            ends: [a, b],
            cell: Some(cell),
        }
    }
}

pub fn common() -> Vec<Edge> {
    let mut c = Constants(1);
    (0..TOTAL)
        .map(|i| {
            if i < COMMON {
                Edge {
                    ends: [ZERO, c.input()],
                    cell: None,
                }
            } else {
                c.single(i % 4)
            }
        })
        .collect()
}

pub fn basis() -> Vec<Edge> {
    let mut c = Constants(2);
    let mut bytes = INITIAL.to_vec();
    for k in 0..25 {
        if !INITIAL.iter().any(|&b| b / 8 == k) {
            bytes.push(8 * k);
        }
    }
    assert_eq!(bytes.len(), 25);
    (0..BASIS)
        .map(|i| {
            if i < bytes.len() {
                let byte = bytes[i];
                let mut b = ZERO;
                b[byte / 8] = 1 << (8 * (byte % 8));
                let cell = if byte < 136 { byte / 16 } else { 9 + (byte - 136) / 16 };
                Edge {
                    ends: [ZERO, b],
                    cell: Some(cell),
                }
            } else {
                c.single(i % 4)
            }
        })
        .collect()
}
