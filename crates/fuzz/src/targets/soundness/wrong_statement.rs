//! `soundness-wrong-statement`: an honest proof checked against a statement it does not prove: a changed public
//! input, another program, or the program's bytecode with one word edited. Each must be rejected.

use super::draw;
use crate::honest::fixtures;
use crate::mutate_proof::judge_forgery;
use crate::{Ctx, Outcome, Source};
use verifier::Bytecode;

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let program = &honest.fixture.program;
    let mut public_input = honest.public_input;
    let edited;
    let (bytecode, what) = match src.below(4) {
        0 => {
            let bit = src.below(256);
            public_input[bit / 8] ^= 1 << (bit % 8);
            (program.bytecode(), "public input bit")
        }
        1 => {
            public_input = lean_vm_core::cpu::public_input_bytes(&src.public_input());
            (program.bytecode(), "public input drawn")
        }
        2 => {
            let other = src.pick(fixtures(ctx));
            if other.program.stacked_bytecode() == program.stacked_bytecode() {
                return Ok(());
            }
            (other.program.bytecode(), "another program")
        }
        _ => {
            let mut words = program.stacked_bytecode().to_vec();
            let i = src.below(words.len());
            match src.below(3) {
                0 => words[i] ^= 1 << src.below(64),
                1 => words[i] = src.edgy_u64(),
                _ => {
                    let j = src.below(words.len());
                    words.swap(i, j);
                }
            }
            if words == program.stacked_bytecode() {
                return Ok(());
            }
            match Bytecode::new(&words) {
                Ok(bytecode) => edited = bytecode,
                Err(e) => {
                    ctx.note(format!("edited bytecode refused {e:?}"));
                    return Ok(());
                }
            }
            (&edited, "edited bytecode")
        }
    };
    if what.starts_with("public") && public_input == honest.public_input {
        return Ok(());
    }
    let context = format!(
        "fixture {} at rate {}: {what}",
        honest.fixture.name, honest.log_inv_rate
    );
    let error = judge_forgery(bytecode, &public_input, honest.proof, &context)?;
    ctx.note(format!("{what} rejected {error:?}"));
    Ok(())
}
