/-
  Rv64mc.Proof.Whir.NovelBasisW.Fin

  `novel_basis`'s exit with values (`finW`): past the `assert!`, the basis's header is copied into the slot with the
  length `count`, so the slot holds the basis truncated to `count`, which is `Model.novelBasisRust`'s answer
  (`post_of`), in a vector allocated since the entry.

  ## Main definitions

  * `PostW`

  ## Main results

  * `post_of`, `finW`
-/

import Rv64mc.Proof.Whir.NovelBasisW.Inv

namespace Rv64mc.Proof.Whir.NovelBasisW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Whir.NovelBasisT
open Rv64mc.Proof.Whir.VecWordT (vecT_stores)
open Rv64mc.Gen.Verifier.Whir.NovelBasis (Link tmpl)

/-- The postcondition: `NovelBasisT.PostT`, the partial contract's `Subspace.BasisPost`, the model's answer exists
    (a return passed the `assert!`), and the vector has a capacity (its pointer is a block's, even with no element). -/
def PostW (env : Env) (what : List K) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Whir.Subspace.BasisPost env what regs m r' m' ∧
    (∃ b, Model.novelBasisRust what (regs .x13).toNat = some b) ∧ 1 ≤ (vecCap m' (regs .x10)).toNat

/-- **The vector the exit writes**: the header `(c, q, count)` stored into the slot `a`, the buffer holding the
    whole loop's basis `bs`, fresh, so the slot holds `Model.novelBasisRust`'s answer wherever it has one. -/
theorem post_of {env : Env} {m M : MachineState} {top a c q l : Word} {r' : Reg → Word} {regs : Reg → Word}
    {what bs : List K} (hw : InWin env a 24) (ha : a.toNat % 8 = 0) (ho : env.Owned m top a 24)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hc : c.toNat * 8 < 2 ^ 63) (hbc : bs.length ≤ c.toNat)
    (hq : (env.next m).toNat ≤ q.toNat) (hqn : q.toNat + 8 * c.toNat ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hwb : WordsAt M q (kWords bs))
    (he : Model.novelBasisLoop l.toNat what [1] = bs) (ha10 : regs .x10 = a) (hl13 : regs .x13 = l) :
    Spec.Whir.Subspace.BasisPost env what regs m r' (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) := by
  intro b hb
  rw [hl13] at hb
  rw [ha10]
  have hcl : l.toNat ≤ bs.length := by
    by_contra h; simp [Model.novelBasisRust, he, h] at hb
  have hbe : b = bs.take l.toNat := by simp [Model.novelBasisRust, he, hcl] at hb; exact hb.symm
  subst hbe
  have hlt := hw.lt
  have hlay := env.layout
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have n1 : a ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e16]; omega)
  have n2 : a ≠ a + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have n3 : a + 8#64 ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e8, e16]; omega)
  have hna : ∀ x : Word, x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 → x ≠ env.nextAddr :=
    fun x hx => hw.ne_next (by omega) (by omega)
  have hnn : env.next (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) = env.next M := by
    rw [Tactic.next_setMem (hna _ (by omega)), Tactic.next_setMem (hna _ (by omega)),
      Tactic.next_setMem (hna _ (by omega))]
  have hlen : (kWords (bs.take l.toNat)).length = l.toNat := by
    rw [kWords_length, List.length_take]; omega
  -- the buffer lies apart from the slot: the slot is below `NEXT` at the entry or on the caller's stack
  have hk : ∀ (x v : Word) (N : MachineState), x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 →
      Keeps N (N.setMem x v) q (8 * (kWords (bs.take l.toNat)).length) := by
    intro x v N hx
    refine Keeps.setMem fun hr => ?_
    unfold InRange at hr
    rw [hlen] at hr
    rcases ho.1 with h1 | h1 <;> omega
  have hwt : WordsAt M q (kWords (bs.take l.toNat)) := by
    have := Runtime.WBufW.take hwb l.toNat
    simpa [kWords, List.map_take] using this
  refine ⟨q, c.toNat, ⟨?_, ?_, ?_, by rw [hlen]; omega, by omega,
    ((hwt.keep (hk _ _ _ (by omega))).keep (hk _ _ _ (by omega))).keep (hk _ _ _ (by omega))⟩, ?_⟩
  · simp only [vecPtr, Layouts.Vec.ptr]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
  · simp only [vecCap, Layouts.Vec.cap]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, MachineState.getMem_setMem_ne n1,
      MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [vecLen, Layouts.Vec.len, hlen]
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl, MachineState.getMem_setMem_eq, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · refine .inr ⟨hq, ?_⟩
    rw [hnn]; simp only [Layouts.K.byteSize]; omega

set_option rv_sym.heap true in
/-- **The exit with values**: the `assert!` (`panic_fmt` when the basis is shorter than `count`), then the basis's
    header copied into the slot with the length `count`, the epilogue, the return. -/
theorem finW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needQ : Nat} (hnQ : 144 + needQ ≤ need) (hpf : Aborts env p L.panicFmt.idx needQ)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {what : List K}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostW env what) (SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) :
    ∀ R M, FinInvW env ret top regs m what R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hIW
  obtain ⟨hinv, bs, hwb, hbl, he⟩ := hIW
  obtain ⟨-, -, -, -, -, -, ⟨hF, -, -, -⟩, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hinv
  have hlS := hwS.lt
  have hlay := env.layout
  have hpost := post_of (r' := fun _ => 0#64) (regs := regs) (c := M.getMem (top + 18446744073709551480#64))
    hwS haS hoS (by omega) (by omega) (by omega) hb4 hb6 hF.2.1 hwb he rfl rfl
  have hX : True → _ := fun _ => And.intro hpost he
  clear hpost hwb he
  rv_introT hinv
  rv_symT hp with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hpf]
  · have o : ∀ k : Nat, k < 24 → SretOut Layouts.Vec.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  all_goals
    have hB : BufT env M (M.getMem (top + 18446744073709551480#64)) (M.getMem (top + 18446744073709551488#64)) 8 :=
      .inr ⟨hb5, by unfold Env.Live; omega, hb7⟩
    have hl : (regs .x13).toNat ≤ (M.getMem (top + 18446744073709551480#64)).toNat := by
      have := BitVec.le_def.1 hc; omega
  · exact (vecT_stores hwS haS hB hb3 hl).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hB hb3 hl).1.2.1.2.2.2
  · exact .inr hb4
  · exact (hX trivial).1
  · exact ⟨_, rust_eq (hX trivial).2 (by rw [hbl]; exact BitVec.le_def.1 hc)⟩

end Rv64mc.Proof.Whir.NovelBasisW
