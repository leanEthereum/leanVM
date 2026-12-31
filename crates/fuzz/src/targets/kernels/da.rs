//! LeanDA: the encoding of a blob of few novel-basis coefficients against their naive evaluation, the commitment
//! against SHAKE256-320 trees built here, every opening it gives verified, and forged openings refused.

use super::reference::{Novel, shake_root, shake40};
use super::{check, refuse};
use crate::{Ctx, Outcome, Source};
use lean_da::{
    BLOB_SYMBOLS, Blob, BlobMatrix, CELL_SYMBOLS, CELLS_PER_ROW, CODEWORD_SYMBOLS, DA_MAX_ROWS, Symbol, verify_cell,
};
use std::sync::OnceLock;
use verifier::K;

/// `X_k` at every point of the codeword's domain, `k < BLOB_SYMBOLS`.
fn basis_column(k: usize) -> Vec<K> {
    static W: OnceLock<Vec<Vec<u64>>> = OnceLock::new();
    let w = W.get_or_init(|| {
        let novel = Novel::get();
        (0..BLOB_SYMBOLS.ilog2() as usize)
            .map(|j| {
                let mut column = vec![0; CODEWORD_SYMBOLS];
                for b in 0..CODEWORD_SYMBOLS.ilog2() {
                    for x in 0..1 << b {
                        column[x | 1 << b] = column[x] ^ novel.w(j, 1 << b);
                    }
                }
                column
            })
            .collect()
    });
    (0..CODEWORD_SYMBOLS)
        .map(|x| {
            (0..w.len())
                .filter(|j| k >> j & 1 == 1)
                .fold(K::ONE, |acc, j| acc * K(w[j][x]))
        })
        .collect()
}

/// The codeword of a few novel-basis coefficients, each a symbol whose two limbs are two lanes.
fn sparse_codeword(terms: &[(usize, Symbol)]) -> Vec<Symbol> {
    let mut out = vec![0; CODEWORD_SYMBOLS];
    for &(k, c) in terms {
        for (o, x) in out.iter_mut().zip(basis_column(k)) {
            let (lo, hi) = ((K(c as u64) * x).0, (K((c >> 64) as u64) * x).0);
            *o ^= u128::from(hi) << 64 | u128::from(lo);
        }
    }
    out
}

/// The root of a codeword's tree: SHAKE256-320 of each cell's symbols, little-endian, then of each pair.
fn blob_root(codeword: &[Symbol]) -> [u8; 40] {
    let cells = codeword.chunks(CELL_SYMBOLS);
    shake_root(
        cells
            .map(|c| shake40(&c.iter().flat_map(|s| s.to_le_bytes()).collect::<Vec<_>>()))
            .collect(),
    )
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = if src.chance(1, 16) {
        src.range(5, DA_MAX_ROWS)
    } else {
        src.range(1, 4)
    };
    let terms: Vec<(usize, Symbol)> = (0..src.range(1, 3))
        .map(|_| {
            let k = match src.below(3) {
                0 => *src.pick(&[0, 1, BLOB_SYMBOLS - 1]),
                _ => src.below(BLOB_SYMBOLS),
            };
            (k, u128::from(src.edgy_u64()) << 64 | u128::from(src.edgy_u64()))
        })
        .collect();
    let sparse = sparse_codeword(&terms);
    let mut blobs: Vec<Blob> = vec![sparse[..BLOB_SYMBOLS].try_into().unwrap()];
    for _ in 1..n {
        let bytes = src.bulk(16 * BLOB_SYMBOLS);
        blobs.push(std::array::from_fn(|i| {
            u128::from_le_bytes(bytes[16 * i..][..16].try_into().unwrap())
        }));
    }
    if n > 1 && src.chance(1, 4) {
        ctx.note("a repeated blob");
        blobs[n - 1] = blobs[0];
    }
    let Ok(matrix) = BlobMatrix::build(&blobs) else {
        return Err(crate::Finding::high(
            "BlobMatrix::build refuses 1 to 32 blobs",
            format!("{n} blobs"),
        ));
    };
    check!(BlobMatrix::build(&[]).is_err(), "BlobMatrix::build of no blob", "");
    check!(matrix.n_blobs() == n, "BlobMatrix::n_blobs", "{n} blobs");
    check!(
        matrix.row(0).unwrap()[..] == sparse[..],
        "lean_da's encoding",
        "coefficients {terms:x?}"
    );
    for (i, blob) in blobs.iter().enumerate() {
        check!(
            matrix.row(i).unwrap()[..BLOB_SYMBOLS] == blob[..],
            "lean_da's systematic encoding",
            "blob {i}"
        );
    }

    // The commitment: the blob roots, padded with the zero codeword's, then the count.
    static PADDING: OnceLock<[u8; 40]> = OnceLock::new();
    let padding = *PADDING.get_or_init(|| blob_root(&[0; CODEWORD_SYMBOLS]));
    check!(lean_da::root_of_padding_blob() == padding, "root_of_padding_blob", "");
    let mut roots: Vec<[u8; 40]> = (0..n).map(|i| blob_root(matrix.row(i).unwrap())).collect();
    roots.resize(DA_MAX_ROWS, padding);
    let mut count = [0; 32];
    count[0] = n as u8;
    let root = shake40(&[&shake_root(roots)[..], &count].concat());
    check!(
        matrix.commitment() == root,
        "BlobMatrix::commitment",
        "{n} blobs, coefficients {terms:x?}"
    );

    // An opening of a cell, then a forgery of it.
    let (i, any) = (src.below(n), src.below(CELLS_PER_ROW));
    let j = *src.pick(&[0, CELLS_PER_ROW - 1, any]);
    let cell = *matrix.cell(i, j).unwrap();
    check!(
        cell[..] == matrix.row(i).unwrap()[j * CELL_SYMBOLS..][..CELL_SYMBOLS],
        "BlobMatrix::cell",
        "{i} {j}"
    );
    let column: Vec<_> = matrix.column(j).unwrap().copied().collect();
    check!(column.len() == n && column[i] == cell, "BlobMatrix::column", "{j}");
    let path = matrix.merkle_path_for_cell(i, j).unwrap();
    check!(
        verify_cell(&root, n, i, j, &cell, &path),
        "verify_cell of an honest opening",
        "blob {i} cell {j}"
    );
    let none = matrix.cell(n, 0).is_none() && matrix.merkle_path_for_cell(n, 0).is_none();
    check!(
        none && matrix.cell(0, CELLS_PER_ROW).is_none(),
        "BlobMatrix out of range",
        "{n} blobs"
    );

    let (mut root2, mut n2, mut i2, mut j2, mut cell2, mut path2) = (root, n, i, j, cell, path);
    match src.below(6) {
        0 => root2[src.below(40)] ^= 1 << src.below(8),
        1 => n2 = src.range(i + 1, DA_MAX_ROWS + 1),
        2 => i2 = src.below(n),
        3 => j2 = src.below(CELLS_PER_ROW),
        4 => cell2[src.below(CELL_SYMBOLS)] ^= 1 << src.below(128),
        _ => path2[src.below(path.len())][src.below(40)] ^= 1 << src.below(8),
    }
    // A true statement may verify: the claimed cell is the one at the claimed place, under the same root and count.
    let true_statement = root2 == root && n2 == n && path2 == path && matrix.cell(i2, j2) == Some(&cell2);
    let accepted = !true_statement && verify_cell(&root2, n2, i2, j2, &cell2, &path2);
    refuse!(
        accepted,
        "LeanDA cell forgery",
        "blob {i}->{i2} cell {j}->{j2} of {n}->{n2}"
    );
    Ok(())
}
