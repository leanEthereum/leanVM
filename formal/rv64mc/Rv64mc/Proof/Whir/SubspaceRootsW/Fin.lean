/-
  Rv64mc.Proof.Whir.SubspaceRootsW.Fin

  `subspace_roots`' exit and push with values. The exit (`finW`) copies `roots`' header into the slot, so the slot
  holds the model's answer in a vector allocated since the entry (`fresh_of`); the push (`pushW`) stores the layer's
  first word after the roots (`WBufW.push`), apart from the layer, then goes on to the next pass or the exit.

  ## Main definitions

  * `PostW`

  ## Main results

  * `fresh_of`, `finW`, `pushW`
-/

import Rv64mc.Proof.Whir.SubspaceRootsW.Inv

namespace Rv64mc.Proof.Whir.SubspaceRootsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Whir.SubspaceRootsT
open Rv64mc.Proof.Whir.VecWordT (vecT_stores)
open Rv64mc.Proof.Whir.NovelBasisW (kWords_length kWords_append)
open Rv64mc.Gen.Verifier.Whir.SubspaceRoots (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The postcondition: `SubspaceRootsT.PostT`, the partial contract's `Subspace.RootsPost`, and the model's answer
    exists. -/
def PostW (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Whir.Subspace.RootsPost env regs m r' m' ∧
    ∃ rs, Model.subspaceRootsRust (regs .x11).toNat = some rs

/-- **The vector the exit writes**: the header `(c, q, l)` stored into the slot `a`, the buffer `q` holding `rs`
    (`l` of them, at most `c`), allocated since the entry. -/
theorem fresh_of {env : Env} {m M : MachineState} {top a c q l : Word} {rs : List K} (hw : InWin env a 24)
    (ho : env.Owned m top a 24) (hlim : env.stackLimit.toNat ≤ top.toNat) (hc : c.toNat * 8 < 2 ^ 63)
    (hlc : l.toNat ≤ c.toNat) (hq : (env.next m).toNat ≤ q.toNat) (hqn : q.toNat + 8 * c.toNat ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hwb : WordsAt M q (kWords rs)) (hl : rs.length = l.toNat) :
    FreshVecW env m (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) a (kWords rs) := by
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
  have hlen : (kWords rs).length = l.toNat := by rw [kWords_length, hl]
  have hk : ∀ (x v : Word) (N : MachineState), x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 →
      Keeps N (N.setMem x v) q (8 * (kWords rs).length) := by
    intro x v N hx
    refine Keeps.setMem fun hr => ?_
    unfold InRange at hr
    rw [hlen] at hr
    rcases ho.1 with h1 | h1 <;> omega
  refine ⟨q, c.toNat, ⟨?_, ?_, ?_, by rw [hlen]; omega, by omega,
    ((hwb.keep (hk _ _ _ (by omega))).keep (hk _ _ _ (by omega))).keep (hk _ _ _ (by omega))⟩, ?_⟩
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
/-- **The exit with values**: `roots`' header copied into the slot, the epilogue, the return. -/
theorem finW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 192 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostW env) (SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) :
    ∀ R M, FinInvW env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 278, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, rs, hR, hrs⟩
  obtain ⟨-, -, hlen, ⟨hF, -, -, -⟩, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hinv
  have hlS := hwS.lt
  have hfr := fresh_of (top := top) hwS hoS (by omega) hb3 hb2 hb4 hb6 hF.2.1 hR.1 hR.2
  have hX : True → _ := fun _ => And.intro hfr hrs
  clear hfr hR hrs
  rv_introT hinv
  rv_symT hp stop [] with [(by omega : env.stackLimit.toNat + 192 ≤ top.toNat)]
  all_goals try rw [hinv_2]
  · have o : ∀ k : Nat, k < 24 → SretOut Layouts.Vec.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  all_goals
    have hB : BufT env M (M.getMem (top + 18446744073709551464#64)) (M.getMem (top + 18446744073709551472#64)) 8 :=
      .inr ⟨hb5, by unfold Env.Live; omega, hb7⟩
  · exact (vecT_stores hwS haS hB hb3 hb2).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hB hb3 hb2).1.2.1.2.2.2
  · rw [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]; exact hb2
  · rw [(vecT_stores hwS haS hB hb3 hb2).2]; exact hlen
  · exact .inr (by rw [MachineState.getMem_setMem_eq]; exact hb4)
  · intro rs' h'
    obtain ⟨hfr, hrs⟩ := hX trivial
    rw [hrs, Option.some.injEq] at h'
    subst h'
    exact hfr
  · exact ⟨_, (hX trivial).2⟩

/-- **The values across the push**: the word `v = f` stored after `roots`' `len` elements (below its capacity), the
    length raised: `roots` one more, still apart from the layer, whose words are kept. -/
theorem push_vals {env : Env} {ret top lp v x8 : Word} {regs : Reg → Word} {m M : MachineState} {rs rst : List K}
    {f : K} (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hM : MemOk env ret top regs m M) (hB : RV env m top M)
    (hlt : (M.getMem (top + 18446744073709551480#64)).toNat < (M.getMem (top + 18446744073709551464#64)).toNat)
    (hLay : Lay env m (regs .x11).toNat lp M) (hR : Rts top rs M) (hS : Sep top lp (regs .x11).toNat M)
    (hL : WordsAt M lp (kWords rst)) (hrl : rst.length ≤ (regs .x11).toNat)
    (h8 : x8.toNat = 8 * (M.getMem (top + 18446744073709551480#64)).toNat) (hv : v = f.toBitVec) :
    Rts top (rs ++ [f]) ((M.setMem (M.getMem (top + 18446744073709551472#64) + x8) v).setMem
      (top + 18446744073709551480#64) (M.getMem (top + 18446744073709551480#64) + 1#64)) ∧
    Sep top lp (regs .x11).toNat ((M.setMem (M.getMem (top + 18446744073709551472#64) + x8) v).setMem
      (top + 18446744073709551480#64) (M.getMem (top + 18446744073709551480#64) + 1#64)) ∧
    WordsAt ((M.setMem (M.getMem (top + 18446744073709551472#64) + x8) v).setMem
      (top + 18446744073709551480#64) (M.getMem (top + 18446744073709551480#64) + 1#64)) lp (kWords rst) := by
  have hlay := env.layout
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hB
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hLay
  unfold Sep at hS
  have hnM := hM.1.2.1
  have hrl' := hR.2
  have hA : (M.getMem (top + 18446744073709551472#64) + x8).toNat =
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551480#64)).toNat := by
    rw [BitVec.toNat_add, h8]; omega
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
  have rd : ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 → q ≠ 136 →
      ((M.setMem (M.getMem (top + 18446744073709551472#64) + x8) v).setMem (top + 18446744073709551480#64)
        (M.getMem (top + 18446744073709551480#64) + 1#64)).getMem (top + c) = M.getMem (top + c) := by
    intro c q hc hq h1
    have e : (top + c).toNat = top.toNat - q := by rw [BitVec.toNat_add]; omega
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hw1 := Runtime.WBufW.push hR.1 v (b := M.getMem (top + 18446744073709551472#64) + x8)
    (by rw [hA, kWords_length, hrl']) (by rw [kWords_length]; omega)
  refine ⟨⟨?_, ?_⟩, Sep.keep (by unfold Sep; exact hS) (rd 18446744073709551464#64 152 rfl (by omega) (by omega))
    (rd 18446744073709551472#64 144 rfl (by omega) (by omega)), ?_⟩
  · rw [rd 18446744073709551472#64 144 rfl (by omega) (by omega), kWords_append]
    rw [show kWords [f] = [v] by simp [kWords, hv]]
    exact words_store hw1
      (.inr (by simp only [List.length_append, kWords_length, List.length_singleton, e136]; omega))
  · rw [MachineState.getMem_setMem_eq, List.length_append, List.length_singleton, toNat_add_ofNat (by omega), hrl']
  · refine words_store (words_store hL ?_) (.inr (by rw [kWords_length]; omega))
    rw [hA, kWords_length]; omega

set_option rv_sym.heap true in
/-- **The push with values**: the layer's first word stored after `roots`' elements, its length raised; then the
    passes' head, one word fewer, or the exit. -/
theorem pushW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 192 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {lp : Word} {k : Nat}
    (hfin : ∀ R M, FinInvW env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 278, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, 2 ≤ k → OInvW env ret top regs m lp (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInvW env ret top regs m lp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 168, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, rs, f, rst, hR, hS, h9, hL, hrl, he⟩
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h26, h27, h8, hlk, hk1, hlt, h448, h432, h424, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hA : (M.getMem (top + 18446744073709551472#64) + R .x8).toNat =
      (M.getMem (top + 18446744073709551472#64)).toNat + 8 * (M.getMem (top + 18446744073709551480#64)).toNat := by
    rw [BitVec.toNat_add, h8]; omega
  have hw : (M.getMem (top + 18446744073709551480#64) + 1#64).toNat =
      (M.getMem (top + 18446744073709551480#64)).toNat + 1 := toNat_add_ofNat (by omega)
  have hV := push_vals hlim hM hB hlt hLay hR hS hL (by omega) h8 h9
  have hX : True → _ := fun _ => And.intro hV he
  clear hV he hR hS hL h9
  rv_introT hI
  rv_symT hp stop [184, 278] with [hlim]
  all_goals
    obtain ⟨hM2, hB2, hnx, rdh⟩ := push_ok (v := R .x9) hlim hM hB hlt hA hw
    obtain ⟨⟨hR2, hS2, hL2⟩, he⟩ := hX trivial
  · have hk : k = 1 := by
      have h48 := congrArg BitVec.toNat hc
      omega
    refine hfin _ _ ⟨⟨rfl, ?_, ?_, hM2, hB2⟩, rs ++ [f], hR2, ?_⟩
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rdh 18446744073709551424#64 (by tn)]
      exact h424
    · have h48 := congrArg BitVec.toNat hc
      rw [MachineState.getMem_setMem_eq, hw]; omega
    · rw [he, hk]; rfl
  · have hk2 : 2 ≤ k := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      omega
    refine hloop _ _ hk2 ⟨⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, hn63,
      hLay.mono (by rw [hnx]), hM2, hB2⟩, rs ++ [f], rst, hR2, hS2, hL2, hrl, he⟩
    all_goals try simp only [Tactic.rf]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rdh 18446744073709551472#64 (by tn)]
    · rw [MachineState.getMem_setMem_eq]
    · rw [BitVec.toNat_add, h26, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_add, h27, BitVec.toNat_ofNat]; omega
    · omega
    · rw [MachineState.getMem_setMem_eq, hw]; omega
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rdh 18446744073709551432#64 (by tn)]
      exact h432
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), rdh 18446744073709551424#64 (by tn)]
      exact h424

end Rv64mc.Proof.Whir.SubspaceRootsW
