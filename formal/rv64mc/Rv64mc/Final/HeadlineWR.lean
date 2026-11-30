/-
  Rv64mc.Final.HeadlineWR

  The headline theorems from `main`'s windowed contract on the headline's inputs (`MainSpecWR`), beside
  `Final/HeadlineW.lean`. `Sound` quantifies over every input that fits, so `rv64_sound_w`'s route does not apply;
  `soundR_of_main_wr` is `sound_of_main_w` for inputs of fewer than `maxInputWords` words (`Start.okWR`: `_start`
  safe for the verdict on such an input), which is all `SafeVerdict` and `BoolVerdict` ask of `Sound`.
  `rv64_safeVerdict_wr`: `SafeVerdict image` from `MainSpecWR` and `HaltsSafely image` (`rv64_haltsSafely_image`, no
  hypothesis). `rv64_boolVerdict_wr`: `BoolVerdict image` from `MainSpecWR` and `MainSpecB` at the image
  (`mainSpecB_image`, no hypothesis). `MainSpecW` implies `MainSpecWR` (`MainSpecW.mainSpecWR`), so these are no
  weaker than `rv64_safeVerdict_w` and `rv64_boolVerdict_of_w`.

  ## Main results

  * `Start.okWR`, `soundR_of_main_wr`, `rv64_soundR_wr`, `rv64_safeVerdict_wr`, `rv64_boolVerdict_wr`
-/

import Rv64mc.Final.MainSpecWR
import Rv64mc.Final.MainSpecBProof

namespace Rv64mc

open RiscvZkvm.Rv64 MachineChecked.RiscV MachineChecked.RiscV.Lift Lprog Lprog.RiscV Lprog.RiscV.Machine
open Tools.ToLean

namespace Start

/-- **`_start` is safe for the verdict** on an input of fewer than `maxInputWords` words, from `MainSpecWR`:
    `Start.okW` with the restricted contract. -/
theorem okWR (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Start.Link) (hp : p[i]? = some (Gen.Start.tmpl L))
    (hL : Gen.Start.Link.WF p L)
    {need : Nat} (hstack : env.stackLimit.toNat + need ≤ stackTop.toNat)
    (hheap : heapStart.toNat ≤ env.heapEnd.toNat) (hmain : MainSpecWR env p L.main.idx need) {words : List Word}
    (hlen : words.length < maxInputWords)
    {regs : Reg → Word} {m : MachineState} (hst : env.Static m) (hpre : MainPre env words regs m)
    (hwin : Windows env stackTop m) {G : State rvIsa → Prop} {k : Nat} {ret top : Word} :
    rvIsa.SafeN p sp1Ctx G k (fun _ => Verdict words) ⟨[⟨i, 0, ret, top⟩], regs, m⟩ := by
  obtain ⟨h10, hcap, hin, hnx⟩ := hpre
  lsym hp with [Lprog.Isa.addrAt, hL.main, hL.s0, Holds.post, AbiRegs]
    using [(hmain words hlen).contract]
  -- `main`'s precondition, at `sp = stackTop`
  · refine ⟨⟨by simp [updReg_apply], by simp [updReg_apply]⟩, ?_, hst, by rw [hnx]; exact hheap,
      ⟨⟨by simpa [updReg_apply] using h10, hcap, hin, hnx⟩, ?_⟩, by simp only [lsym_simp]; decide⟩
    · simp only [lsym_simp]
      exact hstack
    · simp only [lsym_simp]
      exact hwin
  -- the halt: accepting only where `main` returned `0`, and no state after it
  · refine SafeN.ext hp rfl (fun ha => ?_) sp1Ctx_ext_ne_wrong fun r'' m'' es he => ?_
    · simp only [sp1Ctx, getReg_ofParts, updReg_apply] at ha
      exact hret.2.2.2 (by simpa using ha.2)
    · obtain ⟨u, hag, hc, hu⟩ := he
      have h5 : u.getReg .x5 = 0 := by
        rw [← hag.regs .x5]; simp [getReg_ofParts, updReg_apply]
      rw [sp1Ecall_halt hc h5] at hu
      cases hu

end Start

/-- **`Sound` on the headline's inputs if `main` keeps `MainSpecWR`**: a halt with exit code `0` on an input of
    fewer than `maxInputWords` words read an input that decodes to an accepted proof. `sound_of_main_w`'s hypotheses
    about the image and the windows. -/
theorem soundR_of_main_wr {img : Image} {fns : List Fn} {env : Env} {need gs : Nat} {fn : Fn}
    {L : Gen.Start.Link}
    (hok : ProgOk fns) (hfns : FnsIn img fns) (hg : fns[gs]? = some fn)
    (hstart : (liftProg fns)[gs]? = some (Gen.Start.tmpl L)) (hentry : L.base = img.entry)
    (hL : Gen.Start.Link.WF (liftProg fns) L)
    (hstatic : ∀ m : MachineState, (∀ p ∈ img.data, m.getMem p.1 = p.2) → env.Static m)
    (hnext : (env.nextAddr, heapStart) ∈ img.data) (hheap : heapStart.toNat ≤ env.heapEnd.toNat)
    (hstack : env.stackLimit.toNat + need ≤ stackTop.toNat)
    (henv : 0xa0000000 ≤ env.nextAddr.toNat ∧ env.nextAddr.toNat % 8 = 0 ∧ env.heapEnd.toNat ≤ 0x78000000 ∧
      ∀ q ∈ env.data, inWindow q.1 8 = true ∧ q.1.toNat % 8 = 0)
    (hcode : ∀ a, img.codeAt a ≠ none → 0x78000000 ≤ a.toNat ∧ a.toNat < 0xa0000000)
    (hmain : MainSpecWR env (liftProg fns) L.main.idx need) :
    ∀ words s n, words.length < maxInputWords → Loaded img words s → Halts s n 0 →
      ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
        verify bytecode publicInput proof = true := by
  intro words s n hlen hl hh
  obtain ⟨t, hrun, ha⟩ := accepted_of_halts hh
  refine SafeN.of_accepted ?_ hrun (Nat.lt_succ_self n) ha
  have ⟨hpc, hc, hdata, hin, h10, hcap⟩ := hl
  have hwin : Windows env stackTop s :=
    ⟨by decide, henv.1, henv.2.1, by rw [show env.next s = heapStart from hdata _ hnext]; decide, henv.2.2.1,
      henv.2.2.2, fun a ha => hcode a (by rw [← hc]; exact ha)⟩
  have hbase : fn.base = L.base := by
    rw [getElem?_liftProg hg] at hstart
    exact congrArg Lfundef.addr (Option.some.inj hstart)
  exact SafeN.of_lift (Q := fun _ => Verdict words) hok hg (by rw [hpc, hbase, hentry])
    (codeAt_of_loaded hfns hl)
    (fun _ => Start.okWR env (liftProg fns) gs L hstart hL hstack hheap hmain hlen (hstatic s hdata)
      ⟨h10, hcap, hin, hdata _ hnext⟩ hwin)
    (fun _ _ h => h) (fun _ _ _ _ _ h => SafeN.of_true h _)

/-- **The image is sound on the headline's inputs** if `main` keeps `MainSpecWR`. -/
theorem rv64_soundR_wr (hmain : MainSpecWR env (liftProg Gen.fns) Gen.Start.link.main.idx need) :
    ∀ words s n, words.length < maxInputWords → Loaded image words s → Halts s n 0 →
      ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
        verify bytecode publicInput proof = true := by
  have hw := wordsIn_of_check words_in_check
  obtain ⟨fn, hg⟩ : ∃ fn, Gen.fns[0]? = some fn := by
    have := Gen.Start.tmpl_eq
    simp only [liftProg, List.getElem?_map, Option.map_eq_some_iff] at this
    obtain ⟨fn, h, -⟩ := this
    exact ⟨fn, h⟩
  have hl := layout_facts
  exact soundR_of_main_wr (fns := Gen.fns) (env := env) (need := need) (by rw [fns_eq]; exact progOk_of_wordsIn hw)
    (by rw [fns_eq]; exact fnsIn_of_wordsIn hw) hg Gen.Start.tmpl_eq (by simpa using entry_check) Gen.Start.wf
    (fun _ h p hp _ => h p hp) (by simpa [env] using next_check) hl.2.2.2
    (by simp only [env, need]; omega) env_windows (fun _ h => code_between h) hmain

/-- **The headline** from `main`'s windowed contract on the headline's inputs. -/
theorem rv64_safeVerdict_wr (hmain : MainSpecWR env (liftProg Gen.fns) Gen.Start.link.main.idx need) :
    SafeVerdict image := by
  intro words s hlen hl
  obtain ⟨n, v, hh, hv⟩ := rv64_haltsSafely_image words s hlen hl
  exact ⟨n, v, hh, hv, fun h => rv64_soundR_wr hmain words s n hlen hl (h ▸ hh)⟩

/-- **The targeted headline** from `main`'s windowed contract on the headline's inputs (`MainSpecB` at the image,
    `mainSpecB_image`, needs no hypothesis). -/
theorem rv64_boolVerdict_wr (hmain : MainSpecWR env (liftProg Gen.fns) Gen.Start.link.main.idx need) :
    BoolVerdict image := by
  intro words s hlen hl
  obtain ⟨n, v, hh, hv⟩ := rv64_halts_with (Stop := MainStopB)
    (V := fun words v => v = 0 ∨ v = 1 ∨ (v = 2 ∧ decodeInput words = none))
    (fun _ => ⟨.inl rfl, .inr (.inl rfl)⟩) (fun _ _ _ _ _ h => .inr (.inr h)) mainSpecB_image hlen hl
  exact ⟨n, v, hh, hv, fun h => rv64_soundR_wr hmain words s n hlen hl (h ▸ hh)⟩

end Rv64mc

/-- info: 'Rv64mc.Start.okWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Start.okWR

/-- info: 'Rv64mc.soundR_of_main_wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.soundR_of_main_wr

/-- info: 'Rv64mc.rv64_soundR_wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_soundR_wr

/-- info: 'Rv64mc.rv64_safeVerdict_wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_safeVerdict_wr

/-- info: 'Rv64mc.rv64_boolVerdict_wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_boolVerdict_wr
