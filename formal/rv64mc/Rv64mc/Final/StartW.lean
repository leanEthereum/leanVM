/-
  Rv64mc.Final.StartW

  `Final/Start.lean` and `Final/Sound.lean` over `MainSpecW`: `_start` is safe for the verdict from `main`'s windowed
  contract, given `Windows` at `stackTop` in the loaded memory, and `Sound` follows with `sound_of_main`'s facts about
  the image plus where the windows lie (`haltsSafely_of_main`'s `henv`, `hcode`), which give that `Windows` as they
  do for `HoldsT` (`halts_of_main_with`).

  ## Main results

  * `Start.okW`, `sound_of_main_w`
-/

import Rv64mc.Final.MainSpecW
import Rv64mc.Final.Sound

namespace Rv64mc

open RiscvZkvm.Rv64 MachineChecked.RiscV MachineChecked.RiscV.Lift Lprog Lprog.RiscV Lprog.RiscV.Machine

namespace Start

/-- **`_start` is safe for the verdict**, at Lprog, from `main`'s windowed contract: `Start.ok`'s hypotheses, and
    `Windows` at `stackTop`. -/
theorem okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Start.Link) (hp : p[i]? = some (Gen.Start.tmpl L))
    (hL : Gen.Start.Link.WF p L)
    {need : Nat} (hstack : env.stackLimit.toNat + need ≤ stackTop.toNat)
    (hheap : heapStart.toNat ≤ env.heapEnd.toNat) (hmain : MainSpecW env p L.main.idx need) {words : List Word}
    {regs : Reg → Word} {m : MachineState} (hst : env.Static m) (hpre : MainPre env words regs m)
    (hwin : Windows env stackTop m) {G : State rvIsa → Prop} {k : Nat} {ret top : Word} :
    rvIsa.SafeN p sp1Ctx G k (fun _ => Verdict words) ⟨[⟨i, 0, ret, top⟩], regs, m⟩ := by
  obtain ⟨h10, hcap, hin, hnx⟩ := hpre
  lsym hp with [Lprog.Isa.addrAt, hL.main, hL.s0, Holds.post, AbiRegs]
    using [(hmain words).contract]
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

/-- **The image is sound if `main` keeps its windowed contract**, with `sound_of_main`'s facts about the image and
    where the windows lie. -/
theorem sound_of_main_w {img : Image} {fns : List Fn} {env : Env} {need gs : Nat} {fn : Fn} {L : Gen.Start.Link}
    (hok : ProgOk fns) (hfns : FnsIn img fns) (hg : fns[gs]? = some fn)
    (hstart : (liftProg fns)[gs]? = some (Gen.Start.tmpl L)) (hentry : L.base = img.entry)
    (hL : Gen.Start.Link.WF (liftProg fns) L)
    (hstatic : ∀ m : MachineState, (∀ p ∈ img.data, m.getMem p.1 = p.2) → env.Static m)
    (hnext : (env.nextAddr, heapStart) ∈ img.data) (hheap : heapStart.toNat ≤ env.heapEnd.toNat)
    (hstack : env.stackLimit.toNat + need ≤ stackTop.toNat)
    (henv : 0xa0000000 ≤ env.nextAddr.toNat ∧ env.nextAddr.toNat % 8 = 0 ∧ env.heapEnd.toNat ≤ 0x78000000 ∧
      ∀ q ∈ env.data, inWindow q.1 8 = true ∧ q.1.toNat % 8 = 0)
    (hcode : ∀ a, img.codeAt a ≠ none → 0x78000000 ≤ a.toNat ∧ a.toNat < 0xa0000000)
    (hmain : MainSpecW env (liftProg fns) L.main.idx need) : Sound img := by
  apply sound_of_safe
  intro words s hl N
  have ⟨hpc, hc, hdata, hin, h10, hcap⟩ := hl
  have hwin : Windows env stackTop s :=
    ⟨by decide, henv.1, henv.2.1, by rw [show env.next s = heapStart from hdata _ hnext]; decide, henv.2.2.1,
      henv.2.2.2, fun a ha => hcode a (by rw [← hc]; exact ha)⟩
  have hbase : fn.base = L.base := by
    rw [getElem?_liftProg hg] at hstart
    exact congrArg Lfundef.addr (Option.some.inj hstart)
  exact SafeN.of_lift (Q := fun _ => Verdict words) hok hg (by rw [hpc, hbase, hentry])
    (codeAt_of_loaded hfns hl)
    (fun _ => Start.okW env (liftProg fns) gs L hstart hL hstack hheap hmain (hstatic s hdata)
      ⟨h10, hcap, hin, hdata _ hnext⟩ hwin)
    (fun _ _ h => h) (fun _ _ _ _ _ h => SafeN.of_true h _)

end Rv64mc

/-- info: 'Rv64mc.Start.okW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Start.okW

/-- info: 'Rv64mc.sound_of_main_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.sound_of_main_w
