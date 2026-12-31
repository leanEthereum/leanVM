//! `isa-random`: functions, then `main`, which runs straight-line steps and calls them, each in a static frame or a
//! buffer, now and then a last call that halts from its own frame; bytecode and memory sized near powers of two.

use super::asm::{Frame, Info, Prog, addr, function, garbage, jump, set, word};
use super::{Case, STATIC_BASE};
use crate::Source;
use isa::Op;
use primitives::field::F192;

/// `main`'s frame pointer cell, which holds `g^0`, and the cell the entry jump reads its target from.
pub const ONE: u32 = 2;
const ENTRY_TARGET: u32 = 3;

/// The program's start: with functions, a jump past them to `main`. Returns `main`'s frame, its first cells written.
/// With `nested`, the last function runs a loop.
pub fn start(src: &mut Source, prog: &mut Prog, public_input: [F192; 2], funcs: usize, nested: bool) -> Frame {
    if funcs > 0 {
        prog.code.extend([
            set(ONE, F192::ONE),
            set(ENTRY_TARGET, F192::ZERO),
            jump(ONE, ENTRY_TARGET, ONE),
        ]);
        for i in 0..funcs {
            let entry = prog.code.len() as u32;
            let steps = src.size(40);
            let f = function(src, prog, entry, steps, false, nested && i + 1 == funcs);
            prog.funcs.push(f);
        }
        prog.code[1] = set(ENTRY_TARGET, addr(prog.code.len() as u32));
    }
    let mut main = Frame::new(prog.code.len() as u32, 4, ONE, STATIC_BASE);
    main.wrote(0, Info::of(public_input[0]));
    main.wrote(1, Info::of(public_input[1]));
    if funcs > 0 {
        main.wrote(ONE, Info::of(F192::ONE));
        main.wrote(ENTRY_TARGET, Info::of(addr(main.base)));
    } else {
        main.set_at(ONE, F192::ONE);
    }
    main
}

/// A call from `main` to function `f`: in a static frame or a buffer.
pub fn call(src: &mut Source, prog: &mut Prog, main: &mut Frame, f: usize) {
    let base = src.bool().then(|| prog.static_frame(prog.funcs[f].frame));
    main.call(src, prog, f, base);
}

/// End `main` and lay the program out: a jump to the halt pc over dead code, or a fall through padding `SET`s of one
/// cell. The length is a power of two past the code, at least a drawn one. `main_frame` is chosen near a power of two past every
/// cell `main` and its static frames use.
pub fn finish(src: &mut Source, mut prog: Prog, mut main: Frame, public_input: [F192; 2], halted: bool) -> Case {
    let halt_jump = halted || src.chance(1, 3);
    if halt_jump && !halted {
        main.halt(ONE);
    }
    let pad_cell = main.fresh(1);
    let per_run = std::mem::take(&mut main.per_run);
    prog.flush(&mut main);
    prog.draw_run(&per_run, src);
    let min = 1usize << src.below(13);
    let len = (prog.code.len() + 1).next_power_of_two().max(min);
    let pad_word = word(src.u64());
    let dead: Vec<Op> = (0..len).map(|_| garbage(src)).collect();
    prog.finish(len, |i| if halt_jump { dead[i] } else { set(pad_cell, pad_word) });
    let used = if prog.static_next == STATIC_BASE {
        main.next
    } else {
        main.next.max(prog.static_next)
    };
    let main_frame = match src.below(5) {
        0 => used,
        1 => {
            let p = used.next_power_of_two();
            match src.below(3) {
                0 => p - 1,
                1 => p,
                _ => p + 1,
            }
            .max(used)
        }
        2 => used + src.below(1 << 12) as u32,
        _ => used + src.below(16) as u32,
    };
    super::case(prog, main_frame, public_input, true)
}

pub fn build(src: &mut Source) -> Case {
    let public_input = src.public_input();
    let mut prog = Prog::new(STATIC_BASE);
    let funcs = src.below(5);
    let mut main = start(src, &mut prog, public_input, funcs, false);
    let steps = src.size(160);
    for _ in 0..steps {
        if main.full() {
            break;
        }
        if funcs > 0 && src.chance(1, 8) {
            let f = src.below(funcs);
            call(src, &mut prog, &mut main, f);
        } else {
            main.step(src, &mut prog);
        }
    }
    // A last call that halts the machine from its own frame.
    let halted = src.chance(1, 8);
    if halted {
        // `main` jumps over the halting function, which goes after its code so far, then calls it.
        let (at, skip) = main.later();
        let set_pc = main.base as usize + at;
        main.op(jump(ONE, skip, ONE));
        prog.flush(&mut main);
        let entry = prog.code.len() as u32;
        let steps = src.size(20);
        let f = function(src, &mut prog, entry, steps, true, false);
        prog.funcs.push(f);
        let after = prog.code.len() as u32;
        prog.code[set_pc] = set(skip, addr(after));
        main.wrote(skip, Info::of(addr(after)));
        main.base = after;
        let f = prog.funcs.len() - 1;
        call(src, &mut prog, &mut main, f);
        return finish(src, prog, main, public_input, true);
    }
    finish(src, prog, main, public_input, false)
}
