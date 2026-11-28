# Unfinished proof files

Each file here is a proof module that was being written when the campaign stopped. They sit outside `Rv64mc/` so that the library's build (which builds every file under `Rv64mc/`) ignores them. To resume one, copy it to the same path under `formal/rv64mc/` in your worktree, finish it, and commit it there; delete it here in the same commit.


## `Rv64mc/Proof/MainT/S14.lean` (`main` (7), part `S14`)

`main`'s labels 14 to 27 (`I14` to `I28`, `Proof/MainT/Cuts.lean`): the executor steps it with no leftover besides two goals, `Bytecode::new`'s precondition (closed, `newPre`, fast) and the continuation into `I28`. The continuation elaborates, but the kernel reports "deep recursion" (130 s, 26 GB) once the reader's two slots are read back after the call (`hq0`, `hl0`, through `slot2_fst`/`slot2_snd` and `call_at`'s `rd`); with those two facts `sorry`ed it checks in under 4 s. Not the register reads by `rfl` or `change` alone (bisected). Suspect: a term the proof builds (the slot stores' memory, by `MemOk.slot` inside `hcall`, or the out-predicate's register file) that is only defeq, not syntactically equal, to the executor's, so the kernel unfolds `BitVec` arithmetic on a symbolic word. Next step: seal the reader's two stores (an `@[irreducible]` memory, as `walk`'s `NewPre`), or state `I28`'s reader through a hypothesis the executor produces. The second `rd` call's `nout` proof also has an `omega` failure (the address `top + ...280` needs `simp only [BitVec.toNat_add, BitVec.toNat_ofNat]` on `ho`).
