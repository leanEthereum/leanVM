//! `decode-lean-da`: LeanDA's commitment and cell proofs. An honest cell and its path verify; the same with one edit
//! to the cell, a sibling, an index, the blob count or the root does not (Critical); two different blob lists commit
//! to different roots (Critical); the encoding is systematic (High); a count outside 1 to `DA_MAX_ROWS` is an error.

use crate::{Ctx, Finding, Outcome, Source, catch};
use lean_da::{BLOB_SYMBOLS, Blob, BlobMatrix, CELLS_PER_ROW, DA_MAX_ROWS, verify_cell};

fn blob(src: &mut Source) -> Blob {
    let words = src.bulk_u64(2 * BLOB_SYMBOLS);
    std::array::from_fn(|i| u128::from(words[2 * i]) | u128::from(words[2 * i + 1]) << 64)
}

fn build(blobs: &[Blob]) -> Result<Result<BlobMatrix, lean_da::BlobCountError>, Finding> {
    catch(|| BlobMatrix::build(blobs)).map_err(|(m, l)| Finding::panic(&m, &l))
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = match src.below(4) {
        0 => src.below(DA_MAX_ROWS + 3),
        _ => src.range(1, 3),
    };
    let blobs: Vec<Blob> = (0..n).map(|_| blob(src)).collect();
    let matrix = match build(&blobs)? {
        Err(_) if !(1..=DA_MAX_ROWS).contains(&n) => {
            ctx.note("blob count refused");
            return Ok(());
        }
        Err(e) => return Err(Finding::high("lean_da: a valid blob count is refused", e.to_string())),
        Ok(_) if !(1..=DA_MAX_ROWS).contains(&n) => {
            return Err(Finding::high(
                "lean_da: an invalid blob count is accepted",
                format!("{n} blobs"),
            ));
        }
        Ok(matrix) => matrix,
    };
    let root = matrix.commitment();
    let (b, c) = (src.below(n), src.below(CELLS_PER_ROW));
    if matrix.row(b).map(|row| &row[..BLOB_SYMBOLS]) != Some(&blobs[b][..]) {
        return Err(Finding::high(
            "lean_da: the encoding is not systematic",
            format!("blob {b} of {n}"),
        ));
    }
    let mut cell = *matrix.cell(b, c).expect("a cell in range");
    let mut path = matrix.merkle_path_for_cell(b, c).expect("a cell in range");
    let (mut root_edit, mut n_edit, mut b_edit, mut c_edit) = (root, n, b, c);
    let verify = |root: &_, n, b, c, cell: &_, path: &_| {
        catch(|| verify_cell(root, n, b, c, cell, path)).map_err(|(m, l)| Finding::panic(&m, &l))
    };
    if !verify(&root, n, b, c, &cell, &path)? {
        return Err(Finding::high(
            "lean_da: an honest cell is refused",
            format!("cell {c} of blob {b} of {n}"),
        ));
    }
    let what = match src.below(6) {
        0 => {
            let i = src.below(cell.len());
            cell[i] ^= 1 << src.below(128);
            "cell"
        }
        1 => {
            let i = src.below(path.len());
            path[i][src.below(lean_da::DIGEST_BYTES)] ^= 1 << src.below(8);
            "sibling"
        }
        2 => {
            root_edit[src.below(lean_da::DIGEST_BYTES)] ^= 1 << src.below(8);
            "root"
        }
        3 => {
            n_edit = src.edgy_usize(DA_MAX_ROWS + 2);
            "count"
        }
        4 => {
            b_edit = src.edgy_usize(DA_MAX_ROWS + 2);
            "blob index"
        }
        _ => {
            c_edit = src.edgy_usize(2 * CELLS_PER_ROW);
            "cell index"
        }
    };
    let original = (
        root,
        n,
        b,
        c,
        *matrix.cell(b, c).unwrap(),
        matrix.merkle_path_for_cell(b, c).unwrap(),
    );
    if (root_edit, n_edit, b_edit, c_edit, cell, path) == original {
        return Ok(());
    }
    // An edit can leave a true statement: a cell equal to the one at the edited index, in a blob list with repeats.
    let true_statement = root_edit == root && n_edit == n && matrix.cell(b_edit, c_edit) == Some(&cell);
    if !true_statement && verify(&root_edit, n_edit, b_edit, c_edit, &cell, &path)? {
        return Err(Finding::critical(
            format!("lean_da: a cell verifies with an edited {what}"),
            format!("cell {c} of blob {b} of {n} blobs, edited to cell {c_edit} of blob {b_edit} of {n_edit}"),
        ));
    }
    ctx.note(format!("edited {what} refused"));
    // Another list: one blob changed in one symbol, or one blob more or fewer.
    let mut other = blobs.clone();
    match src.below(3) {
        0 => other[b][src.below(BLOB_SYMBOLS)] ^= 1 << src.below(128),
        1 if n < DA_MAX_ROWS => other.push(if src.bool() { [0; BLOB_SYMBOLS] } else { blob(src) }),
        _ if n > 1 => drop(other.pop()),
        _ => return Ok(()),
    }
    if other != blobs && build(&other)?.is_ok_and(|m| m.commitment() == root) {
        return Err(Finding::critical(
            "lean_da: two blob lists commit alike",
            format!("{n} and {} blobs", other.len()),
        ));
    }
    ctx.note("another blob list commits apart");
    Ok(())
}
