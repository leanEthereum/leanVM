/-
  Rv64mc.Final.Complete

  **Completeness on programs' bytecodes from the Model's.** `CompleteVerdict image` (`EndStatement.lean`) follows from
  `ModelComplete`, a statement about the Model and the statement's verifier only: on a program's bytecode,
  wherever `verify` accepts, `main`'s Model verdict `Model.mainVerdictRust` accepts. The machine side is
  `mainWRT_image` (`Final/MainSpecWRProof.lean`, no hypothesis): on a decodable input of fewer than `maxInputWords`
  words `main` returns, never aborts, and `a0 = 0` exactly where `MainW.MainAcc`, which `ModelComplete` gives.

  `Start.totalPost` and `halts_of_main_post` are `Start.totalWith` and `halts_of_main_with` (`Final/StartT.lean`)
  over any postcondition of `main` that fixes the exit code's property `V`, on one input, rather than over
  `MainPostT`, whose `0 ∨ 1` loses which. `rv64_halts_post` is their instance at the image.

  ## Main definitions

  * `ModelComplete`

  ## Main results

  * `Start.totalPost`, `halts_of_main_post`, `rv64_halts_post`, `rv64_completeVerdict_of`
-/

import Rv64mc.Final.MainSpecWRProof
import Rv64mc.Proof.Walk.Verdict

namespace Rv64mc

open RiscvZkvm.Rv64 MachineChecked.RiscV MachineChecked.RiscV.Lift Lprog Lprog.RiscV Tools.ToLean
open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- **The Model is complete on programs' bytecodes**: wherever the statement's `verify` accepts a program's
    bytecode (`bytecodeWords`), a public input and a proof whose leaf indices are words, `main`'s verdict in the
    Model (`Bytecode::new`, then `verify_execution`, `Model.mainVerdictRust`) accepts. The converse of
    `Model.mainVerdictRust_sound` on these inputs. The leaf-index hypothesis, which an accepting run implies anyway,
    is for convenience: the Model's transcript invariant (`Model.TState.Inv`) carries it. Not proved. -/
def ModelComplete : Prop :=
  ∀ (program : LeanIsaProgram) (publicInput : Digest) (proof : Proof),
    (∀ phase ∈ proof.openings, ∀ o ∈ phase, o.leafIndex < 2 ^ 64) →
    verify (bytecodeWords program) publicInput proof = true →
    Model.mainVerdictRust ((bytecodeWords program).map BF64.toBitVec) (Model.digestBits publicInput) proof = true

namespace Start

/-- **`_start` is total**, at Lprog, from a total contract of `main` on the input `words` with postcondition `Post`
    and stopping set `Stop`: the run ends inside the program with `a0` in `V`, where `V` holds of `a0` wherever
    `main` returns (`hPV`) or may stop (`hV`). `totalWith` with `MainPostT` generalised. -/
theorem totalPost (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Start.Link)
    (hp : p[i]? = some (Gen.Start.tmpl L)) (hL : Gen.Start.Link.WF p L) {need : Nat}
    (hstack : env.stackLimit.toNat + need ≤ stackTop.toNat) (hheap : heapStart.toNat ≤ env.heapEnd.toNat)
    {words : List Word} {Post Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {V : Word → Prop} (hPV : ∀ regs m r' m', Post regs m r' m' → V (r' .x10))
    (hV : ∀ regs m r' m', Stop regs m r' m' → V (r' .x10))
    (hmain : HoldsT env p L.main.idx need (MainPre env words) Post (Stop := Stop))
    {regs : Reg → Word} {m : MachineState} (hst : env.Static m) (hpre : MainPre env words regs m)
    (hwin : Windows env stackTop m) {ret top : Word} :
    rvIsa.Total p stmtCtx (WinOk p) (EndsWith V) ⟨[⟨i, 0, ret, top⟩], regs, m⟩ := by
  obtain ⟨h10, hcap, hin, hnx⟩ := hpre
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
  refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
  refine HoldsT.call hmain hp rfl (callee_site hL.main hL.s0 (by simp [updReg_apply, Expr.eval]))
    ?_ hst (by rw [hnx]; exact hheap) ⟨by simpa [updReg_apply] using h10, hcap, hin, hnx⟩ ?_ ?_
    (fun _ _ _ _ hs _ => ⟨nofun, hV _ _ _ _ hs⟩) ?_
  · simp only [lsym_simp]
    exact hstack
  · simp only [lsym_simp]
    decide
  · simp only [lsym_simp]
    exact hwin
  · intro r' m' _ _ _ _ hret
    refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
    refine Total.set hp rfl (WinOk.of_set hp rfl) ?_
    refine Total.label hp rfl (WinOk.of_ne hp rfl nofun) ?_
    refine Total.ext_done hp rfl (by simp [stmtCtx, updReg_apply, Expr.eval, BinOp.eval])
      (WinOk.of_ne hp rfl nofun) ⟨nofun, ?_⟩
    simpa [updReg_apply] using hPV _ _ _ _ hret

end Start

/-- **The run on `words` ends with `a0` in `V`**, from a total contract of `main` on `words` whose postcondition and
    stopping set fix `V` of `a0`, with `halts_of_main_with`'s facts about the image. -/
theorem halts_of_main_post {img : Image} {fns : List Fn} {env : Env} {need gs : Nat} {fn : Fn}
    {L : Gen.Start.Link} (hok : ProgOk fns) (hfns : FnsIn img fns) (hg : fns[gs]? = some fn)
    (hstart : (liftProg fns)[gs]? = some (Gen.Start.tmpl L)) (hentry : L.base = img.entry)
    (hL : Gen.Start.Link.WF (liftProg fns) L)
    (hstatic : ∀ m : MachineState, (∀ p ∈ img.data, m.getMem p.1 = p.2) → env.Static m)
    (hnext : (env.nextAddr, heapStart) ∈ img.data) (hheap : heapStart.toNat ≤ env.heapEnd.toNat)
    (hstack : env.stackLimit.toNat + need ≤ stackTop.toNat)
    (henv : 0xa0000000 ≤ env.nextAddr.toNat ∧ env.nextAddr.toNat % 8 = 0 ∧ env.heapEnd.toNat ≤ 0x78000000 ∧
      ∀ q ∈ env.data, inWindow q.1 8 = true ∧ q.1.toNat % 8 = 0)
    (hcode : ∀ a, img.codeAt a ≠ none → 0x78000000 ≤ a.toNat ∧ a.toNat < 0xa0000000)
    {words : List Word} {Post Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {V : Word → Prop} (hPV : ∀ regs m r' m', Post regs m r' m' → V (r' .x10))
    (hSV : ∀ regs m r' m', Stop regs m r' m' → V (r' .x10))
    (hmain : HoldsT env (liftProg fns) L.main.idx need (MainPre env words) Post (Stop := Stop))
    {s : MachineState} (hl : Loaded img words s) :
    ∃ n v, Halts s n v ∧ V v := by
  have ⟨hpc, hc, hdata, hin, h10, hcap⟩ := hl
  have hwin : Windows env stackTop s :=
    ⟨by decide, henv.1, henv.2.1, by rw [show env.next s = heapStart from hdata _ hnext]; decide, henv.2.2.1,
      henv.2.2.2, fun a ha => hcode a (by rw [← hc]; exact ha)⟩
  have hbase : fn.base = L.base := by
    rw [getElem?_liftProg hg] at hstart
    exact congrArg Lfundef.addr (Option.some.inj hstart)
  exact halts_of_lift hok hg (by rw [hpc, hbase, hentry]) (codeAt_of_loaded hfns hl) (fun _ h => h)
    (Start.totalPost env (liftProg fns) gs L hstart hL hstack hheap hPV hSV hmain (hstatic s hdata)
      ⟨h10, hcap, hin, hdata _ hnext⟩ hwin)

/-- **The image's run on `words` ends with `a0` in `V`**, if `main` keeps a total contract on `words` whose
    postcondition and stopping set fix `V` of `a0`. -/
theorem rv64_halts_post {words : List Word}
    {Post Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {V : Word → Prop} (hPV : ∀ regs m r' m', Post regs m r' m' → V (r' .x10))
    (hSV : ∀ regs m r' m', Stop regs m r' m' → V (r' .x10))
    (hmain : HoldsT env (liftProg Gen.fns) Gen.Start.link.main.idx need (MainPre env words) Post (Stop := Stop))
    {s : MachineState} (hl : Loaded image words s) :
    ∃ n v, Halts s n v ∧ V v := by
  have hwi := wordsIn_of_check words_in_check
  have := Gen.Start.tmpl_eq
  simp only [liftProg, List.getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨fn, hg, -⟩ := this
  have hlf := layout_facts
  exact halts_of_main_post (fns := Gen.fns) (env := env) (need := need) (by rw [fns_eq]; exact progOk_of_wordsIn hwi)
    (by rw [fns_eq]; exact fnsIn_of_wordsIn hwi) hg Gen.Start.tmpl_eq (by simpa using entry_check) Gen.Start.wf
    (fun _ h p hp _ => h p hp) (by simpa [env] using next_check) hlf.2.2.2
    (by simp only [env, need]; omega) env_windows (fun _ h => code_between h) hPV hSV hmain hl

/-- **Completeness on programs' bytecodes from the Model's**: if `ModelComplete`, then on every input of fewer than
    `maxInputWords` words that decodes to a program's bytecode, a public input and a proof `verify`
    accepts, the loaded image halts with exit code `0`. -/
theorem rv64_completeVerdict_of (hM : ModelComplete) : CompleteVerdict image := by
  intro words s hlen hl program publicInput proof hd hv
  have hacc : Proof.MainW.MainAcc words :=
    ⟨_, _, _, hd, hM program publicInput proof (Proof.Walk.decodeInput_leafIndex hd) hv⟩
  obtain ⟨n, v, hh, hv0⟩ := rv64_halts_post (V := fun v => v = 0 ↔ Proof.MainW.MainAcc words)
    (fun _ _ _ _ h => h.2) (fun _ _ _ _ h => h.elim) (mainWRT_image words hlen (by rw [hd]; nofun)) hl
  exact ⟨n, hv0.2 hacc ▸ hh⟩

end Rv64mc

/-- info: 'Rv64mc.Start.totalPost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Start.totalPost

/-- info: 'Rv64mc.halts_of_main_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.halts_of_main_post

/-- info: 'Rv64mc.rv64_halts_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_halts_post

/-- info: 'Rv64mc.rv64_completeVerdict_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_completeVerdict_of
