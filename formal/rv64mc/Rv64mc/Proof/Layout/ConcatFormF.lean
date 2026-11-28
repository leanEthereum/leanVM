/-
  Rv64mc.Proof.Layout.ConcatFormF

  `<[&[Form]] as Concat<Form>>::concat` concatenates its three slices: `ConcatFormT`'s total contract with the
  slices' `Form`s `fs0`, `fs1`, `fs2` in its precondition (`SliceV`: each slice's length and its `Form`s, every buffer
  below `NEXT`) and the result holding `fs0 ++ fs1 ++ fs2` in its postcondition, as a `Vec<Form>` whose buffer and
  `Form`s lie in `[NEXT at entry, NEXT)` (`FormInKeep.CoordsIn`, what `Flushes::pair` takes as a held vector). The
  proof is `ConcatFormT`'s run with each `spec_extend` taken by its functional contract (`SpecExtendFormF`): the
  vector at `sp + 8` holds the `Form`s pushed so far, each in the region above its buffer (`AccV`), which no later
  call writes.

  ## Main definitions

  * `SliceV`, `SlicesV`, `PreF`, `PostF`, `SpecF`, `specW`, `AccV`

  ## Main results

  * `srcEx_of`, `accV_step`, `coordsIn_fin`, `totalF`
-/

import Rv64mc.Proof.Layout.ConcatFormT
import Rv64mc.Proof.Layout.SpecExtendFormF

namespace Rv64mc.Proof.Layout.ConcatFormF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn formIn_keep coordsIn_move)
open Rv64mc.Proof.Layout.AddScaledVals (add_add formIn_mono)
open Rv64mc.Proof.Layout.ConcatFormT
open Rv64mc.Gen.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (Link tmpl d_c8_d6dfd6bc_words)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-- **A slice of `l` `Form`s at `q` holding `fs`**, every buffer below `NEXT`. -/
def SliceV (env : Env) (m : MachineState) (q l : Word) (fs : List Form) : Prop :=
  l.toNat = fs.length ∧ ElemsAt 24 (FormIn 0#64 (env.next m)) m q fs

/-- The three slices of the array at `regs .x11` holding `fs0`, `fs1`, `fs2`, sealed for the executor. -/
@[irreducible] def SlicesV (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  SliceV env m (m.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64)) fs0 ∧
    SliceV env m (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64)) fs1 ∧
    SliceV env m (m.getMem (regs .x11 + 32#64)) (m.getMem (regs .x11 + 40#64)) fs2

theorem slicesV_elim {fs0 fs1 fs2 : List Form} {regs : Reg → Word} {m : MachineState}
    (h : SlicesV env fs0 fs1 fs2 regs m) :
    SliceV env m (m.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64)) fs0 ∧
      SliceV env m (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64)) fs1 ∧
      SliceV env m (m.getMem (regs .x11 + 32#64)) (m.getMem (regs .x11 + 40#64)) fs2 := by
  unfold SlicesV at h; exact h

/-- **The functional precondition**: `PreT`, the slices holding `fs0`, `fs1`, `fs2`. -/
def PreF (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ SlicesV env fs0 fs1 fs2 regs m

/-- **The functional postcondition**: `PostT`, the result holding `fs0 ++ fs1 ++ fs2` in `[NEXT at entry, NEXT)`. -/
def PostF (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ CoordsIn (env.next m) (env.next m') m' (regs .x10) (fs0 ++ fs1 ++ fs2)

/-- **The functional total contract of `<[&[Form]] as Concat<Form>>::concat`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs0 fs1 fs2, HoldsT env p i need (PreF env fs0 fs1 fs2) (PostF env fs0 fs1 fs2) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fs0 fs1 fs2, HoldsW env p i need (PreF env fs0 fs1 fs2) (PostF env fs0 fs1 fs2) SretVecOut

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fs0 fs1 fs2 => (h fs0 fs1 fs2).holds_abort_code

/-! ## The vector at `sp + 8` -/

/-- **A `Form` in a region with a lower start.** -/
theorem formIn_lo {lo lo' hi a : Word} {M : MachineState} {f : Form} (h : FormIn lo hi M a f)
    (hl : lo'.toNat ≤ lo.toNat) : FormIn lo' hi M a f := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, ⟨hv.ptr_eq, hv.cap_eq, hv.len_eq, hv.len_le, hv.cap_lt, hv.elems.1,
    fun k hk => Layout.SpecExtendFormVals.termIn_lo (hv.elems.2 k hk) hl⟩, ?_⟩
  rcases hb with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨by omega, h2⟩

/-- **The vector at `H` holds `acc`**, each `Form`'s buffers above the vector's buffer of `c`. -/
def AccV (env : Env) (M : MachineState) (H : Word) (c : Nat) (acc : List Form) : Prop :=
  ElemsAt 24 (FormIn (vecPtr M H + BitVec.ofNat 64 (24 * c)) (env.next M)) M (vecPtr M H) acc

/-- **A slice's values kept**: its headers below `NEXT` at entry or at or above `top`, its buffers below `NEXT`. -/
theorem sliceV_keep {m M : MachineState} {top q l : Word} {fs : List Form} (hs : SliceFT env m top q l)
    (hv : SliceV env m q l fs)
    (hkM : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M.getMem x = m.getMem x) :
    ElemsAt 24 (FormIn 0#64 (env.next m)) M q fs := by
  obtain ⟨hl, hE⟩ := hv
  refine ⟨hE.1, fun k hk => ?_⟩
  rcases hs with h0 | ⟨hw, hq, -⟩
  · omega
  unfold InWin at hw
  refine formIn_keep (hE.2 k hk) (fun j hj => hkM _ ?_) fun x _ h2 => hkM x (.inl h2)
  rw [add_add, toNat_add_ofNat (by omega)]
  rcases hq with h | h
  · left; have := Nat.mul_le_mul_left 24 (show k + 1 ≤ l.toNat by omega); omega
  · right; omega

/-- **`spec_extend`'s source at a call**: the slice's `Form`s, below `NEXT` at entry, so below the vector's spare
    slots (allocated since the entry), or none. -/
theorem srcEx_of {m M : MachineState} {top H q l : Word} {n c : Nat} {R : Reg → Word} {fs : List Form}
    (hA : Acc env m M H n c) (hs : SliceFT env m top q l) (hv : SliceV env m q l fs)
    (hkM : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M.getMem x = m.getMem x)
    (hnM : (env.next m).toNat ≤ (env.next M).toNat) (hroom : n + l.toNat ≤ c)
    (hcnt : SpecExtendFormT.cnt R = l.toNat) (r10 : R .x10 = H) (r11 : R .x11 = q) :
    SpecExtendFormF.SrcEx env fs R M := by
  unfold SpecExtendFormF.SrcEx
  obtain ⟨hV, hn, hc, hc0, -, -⟩ := hA
  have hl := hv.1
  rcases Nat.eq_zero_or_pos l.toNat with h0 | h0
  · have : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    refine ⟨0#64, 0#64, by simp [hcnt, h0], ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩,
      by simp, .inl ?_⟩
    simp
  · refine ⟨0#64, env.next m, by omega, by rw [r11]; exact sliceV_keep hs hv hkM, hnM, .inl ?_⟩
    unfold SpecExtendFormT.spareLo
    rw [r10]
    rcases hc0 with h | h
    · omega
    · omega

/-- **After a `spec_extend`** of the vector at `H = sp + 8` by `fs`: the vector holds `acc ++ fs`. -/
theorem accV_step {m M M' : MachineState} {top H : Word} {n c : Nat} {R r' : Reg → Word} {acc fs : List Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hA : Acc env m M H n c) (hV : AccV env M H c acc) (hacc : acc.length = n) (hH : H.toNat = top.toNat - 88)
    (r10 : R .x10 = H) (hcnt : SpecExtendFormT.cnt R = fs.length) (hroom : n + fs.length ≤ c)
    (hF : env.Frame top Tactic.F m M)
    (hFs : env.Frame (top + 18446744073709551520#64) (SpecExtendFormT.OutT R M) M M')
    (hP : SpecExtendFormF.PostF env fs R M r' M') : AccV env M' H c (acc ++ fs) := by
  have hout := out_cases hA (by omega) hH r10
  rw [hcnt] at hout
  obtain ⟨hV0, hn, hc, hc0, -, -⟩ := hA
  obtain ⟨⟨-, -, -, hp', -, -, -⟩, hnew⟩ := hP
  rw [r10] at hp' hnew
  rw [hn] at hnew
  have hlay := env.layout
  have := hW.top_le
  have hx := hW.next_ge
  have e96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
    Runtime.CloneT.toNat_add_neg (k := 96) rfl (by omega)
  have hbl := buf_live hV0
  rw [hc] at hbl
  have nM := hF.1
  have xM := hF.2.1
  have nM' := hFs.1
  have xM' := hFs.2.1
  have kS : ∀ x : Word, x.toNat < (env.next M).toNat → ¬ ((vecPtr M H).toNat + 24 * n ≤ x.toNat ∧
      x.toNat < (vecPtr M H).toNat + 24 * (n + fs.length)) → M'.getMem x = M.getMem x :=
    fun x hx' hx2 => hFs.2.2 x fun hw => by
      rcases hw with hw | hw | hw | hw
      · rw [e96] at hw; omega
      · omega
      · rw [hw] at hx'; omega
      · rcases hout x hw with h | h
        · omega
        · exact hx2 h
  unfold AccV
  rw [hp']
  rcases Nat.eq_zero_or_pos c with c0 | c0
  · have : acc = [] ∧ fs = [] := ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩
  rcases hbl with h0 | ⟨hb1, hb2⟩
  · omega
  have eC : (vecPtr M H + BitVec.ofNat 64 (24 * c)).toNat = (vecPtr M H).toNat + 24 * c := toNat_add_ofNat (by omega)
  have hlen : (acc ++ fs).length = n + fs.length := by simp [hacc]
  refine ⟨by rw [hlen]; omega, fun k hk => ?_⟩
  rw [hlen] at hk
  rcases Nat.lt_or_ge k n with hk' | hk'
  · rw [List.getElem_append_left (by omega)]
    have hk2 : k < acc.length := by omega
    refine formIn_mono (formIn_keep (hV.2 k hk2) (fun j hj => kS _ ?_ ?_) fun x h1 h2 => kS x h2 ?_) nM'
    · rw [add_add, toNat_add_ofNat (by omega)]; omega
    · rw [add_add, toNat_add_ofNat (by omega)]; omega
    · omega
  · rw [List.getElem_append_right (by omega)]
    have hk2 : k - acc.length < fs.length := by omega
    have h2 := hnew.2 (k - acc.length) hk2
    rw [add_add, ← Nat.mul_add, show n + (k - acc.length) = k by omega] at h2
    exact formIn_lo h2 (by rw [eC]; omega)

/-- `spec_extend`'s count at a call: the slice's length. -/
theorem cnt_of {R : Reg → Word} {q l : Word} (r11 : R .x11 = q) (r12 : R .x12 = q + (l <<< 4 + l <<< 3))
    (hb : q.toNat + 24 * l.toNat < 2 ^ 64) : SpecExtendFormT.cnt R = l.toNat := by
  unfold SpecExtendFormT.cnt
  rw [r12, r11, sh24 hb]
  omega

/-! ## The return -/

/-- **The vector at `H` as a held vector**: its buffer of `c` allocated since the entry, its `Form`s above it. -/
theorem coordsIn_of {m M : MachineState} {H : Word} {c : Nat} {acc : List Form} (hA : Acc env m M H acc.length c)
    (hV : AccV env M H c acc) : CoordsIn (env.next m) (env.next M) M H acc := by
  obtain ⟨hV0, hn, hc, hc0, -, -⟩ := hA
  have hbl := buf_live hV0
  rw [hc] at hbl
  have hcl := PairFormT.vecT_bufCap hV0
  have h63 : c < 2 ^ 63 := by have := hV0.2.1.2.2.2; rw [rvCapAt_eq, ← vecCap_eq, hc] at this; omega
  have hle : acc.length ≤ c := by have := hV0.2.2; omega
  refine ⟨vecPtr M H, c, ⟨rfl, ?_, ?_, hle, h63, ⟨hV.1, fun k hk => ?_⟩⟩, ?_⟩
  · rw [← hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rcases hc0 with h | h
    · omega
    rcases hbl with h' | ⟨h1, h2⟩
    · omega
    exact formIn_lo (hV.2 k hk) (by rw [toNat_add_ofNat (by have := (env.next M).isLt; omega)]; omega)
  · rcases hc0 with h | h
    · exact .inl h
    rcases hbl with h' | ⟨h1, h2⟩
    · exact .inl h'
    · exact .inr ⟨h, h2⟩

/-- The memory after the header's copy to `sret` (`ConcatFormT.fin_post`). -/
abbrev M3of (M : MachineState) (top a : Word) : MachineState :=
  ((M.setMem a (M.getMem (top + 18446744073709551528#64))).setMem (a + 8#64)
    (M.getMem (top + 18446744073709551536#64))).setMem (a + 16#64) (M.getMem (top + 18446744073709551544#64))

/-- **The result's value after the copy to `sret`.** -/
theorem fin_vals {m M : MachineState} {top : Word} {regs : Reg → Word} {acc : List Form} (h2 : regs .x2 = top)
    (hpre : PreT env regs m) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) (hA : Acc env m M (top + 18446744073709551528#64) acc.length acc.length)
    (hV : AccV env M (top + 18446744073709551528#64) acc.length acc) :
    CoordsIn (env.next m) (env.next (M3of M top (regs .x10))) (M3of M top (regs .x10)) (regs .x10) acc := by
  obtain ⟨hsret, hwin, hal, -⟩ := hpre
  have hlay := env.layout
  have := hW.nextAddr_ge
  have := hW.top_le
  have nM := hF.1
  have xM := hF.2.1
  have hown' : env.Owned m top (regs .x10) 24 := by rw [← h2]; exact hsret
  have ho := hown'.1
  have h24 := hown'.2
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hwin' := hwin
  unfold InWin at hwin'
  have hnx : ∀ k, k ≤ 16 → ∀ b : Word, b.toNat = (regs .x10).toNat + k → b ≠ env.nextAddr := fun k hk b hb e => by
    rw [e] at hb; rcases hwin' with h | h <;> omega
  have hN : env.next (M3of M top (regs .x10)) = env.next M := by
    simp only [M3of]
    rw [Tactic.next_setMem (hnx 16 (by omega) _ e16), Tactic.next_setMem (hnx 8 (by omega) _ e8),
      Tactic.next_setMem (hnx 0 (by omega) _ rfl)]
  have hs8 : top + 18446744073709551528#64 + 8#64 = top + 18446744073709551536#64 := by rw [BitVec.add_assoc]; rfl
  have hs16 : top + 18446744073709551528#64 + 16#64 = top + 18446744073709551544#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hN]
  refine coordsIn_move (coordsIn_of hA hV) (fun j hj => ?_) fun x l1 l2 => ?_
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · show (M3of M top (regs .x10)).getMem (regs .x10 + 0#64) = M.getMem (top + 18446744073709551528#64 + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero]
      simp only [M3of]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_eq]
    · show (M3of M top (regs .x10)).getMem (regs .x10 + 8#64) = M.getMem (top + 18446744073709551528#64 + 8#64)
      simp only [M3of]
      rw [hs8, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    · show (M3of M top (regs .x10)).getMem (regs .x10 + 16#64) = M.getMem (top + 18446744073709551528#64 + 16#64)
      simp only [M3of]
      rw [hs16, MachineState.getMem_setMem_eq]
  · simp only [M3of]
    rw [MachineState.getMem_setMem_ne (ne _ _ (by rcases ho with h | h <;> omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rcases ho with h | h <;> omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rcases ho with h | h <;> omega))]

/-- The functional postcondition, sealed so that the executor keeps it as one goal at the return. -/
@[irreducible] def PostFS (env : Env) (fs0 fs1 fs2 : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostF env fs0 fs1 fs2 regs m r' m'

theorem postFS_eq {fs0 fs1 fs2 : List Form} : PostFS env fs0 fs1 fs2 = PostF env fs0 fs1 fs2 := by
  unfold PostFS; rfl

set_option rv_sym.heap true in
/-- **The return**, from instruction 128: `ConcatFormT.fin` with the result's value. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {fs0 fs1 fs2 : List Form}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs0 fs1 fs2) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (htot : (fs0 ++ fs1 ++ fs2).length = tot m (regs .x11)) :
    ∀ R M, (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ Saved regs R) → Slots M top ret regs →
      env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      Acc env m M (top + 18446744073709551528#64) (tot m (regs .x11)) (tot m (regs .x11)) →
      AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) (fs0 ++ fs1 ++ fs2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hA hV
  have hlay := env.layout
  have := hW.nextAddr_ge
  obtain ⟨hPost, hF', hS', hk3⟩ := fin_post (r := fun _ => 0#64) h2 hpre hW hlim hF hS hA
  rw [← htot] at hA hV
  have hval := fin_vals h2 hpre hW hlim hF hA hV
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := hsl
  obtain ⟨hsret, hwin, hal, -⟩ := hpre
  obtain ⟨-, -, -, -, -⟩ := hR.2.2
  have hwin' := hwin
  unfold InWin at hwin'
  have := hsret.2
  have hW1 := hW.heapEnd_le
  have w0 : inWindow (regs .x10) 8 = true := by rw [inWindow_iff]; omega
  have w8 : inWindow (regs .x10 + 8#64) 8 = true := by rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  have w16 : inWindow (regs .x10 + 16#64) 8 = true := by rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega
  clear hA hk3 hV
  rw [← postFS_eq] at hk
  have hPost' : True → PostF env fs0 fs1 fs2 regs m (fun _ => 0#64) (M3of M top (regs .x10)) :=
    fun _ => ⟨hPost, hval⟩
  clear hPost hval
  rv_introT hR
  rv_symT hp with [_hL]
  rw [postFS_eq]
  exact hPost' trivial

/-! ## The calls to `spec_extend` -/

/-- `spec_extend`'s functional precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def SEPreF (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  SpecExtendFormF.PreF env fs regs m

/-- `spec_extend`'s functional postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def SEPostF (env : Env) (fs : List Form) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  SpecExtendFormF.PostF env fs regs m r' m'

theorem se_specF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecExtendFormF.SpecF env p i need) (fs : List Form) :
    HoldsT env p i need (SEPreF env fs) (SEPostF env fs) SpecExtendFormT.OutT AbortStop := by
  unfold SEPreF SEPostF; exact h fs

/-- **A slice's `spec_extend`**: its functional precondition. -/
theorem call_preF {m M : MachineState} {top q l : Word} {n c : Nat} {R : Reg → Word} {fs : List Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M) (hA : Acc env m M (top + 18446744073709551528#64) n c)
    (hs : SliceFT env m top q l) (hv : SliceV env m q l fs) (hroom : n + l.toNat ≤ c)
    (r2 : R .x2 = top + 18446744073709551520#64) (r10 : R .x10 = top + 18446744073709551528#64)
    (r11 : R .x11 = q) (r12 : R .x12 = q + (l <<< 4 + l <<< 3)) : SEPreF env fs R M := by
  have hT := call_pre hW hlim hF hA hs hroom r2 r10 r11 r12
  unfold SEPre at hT
  unfold SEPreF
  exact ⟨hT, srcEx_of hA hs hv (keepM (by omega) hF) hF.1 hroom (cnt_of r11 r12 (slice_lt hs hW.heapEnd_le)) r10
    r11⟩

/-- **After a slice's `spec_extend`**: `ConcatFormT.call_post` and the vector's values. -/
theorem call_postF {m M m1 : MachineState} {top ret q l : Word} {n c : Nat} {regs R r1 : Reg → Word}
    {acc fs : List Form} (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hsl : Slots M top ret regs) (hF : env.Frame top Tactic.F m M)
    (hA : Acc env m M (top + 18446744073709551528#64) n c) (hV : AccV env M (top + 18446744073709551528#64) c acc)
    (hacc : acc.length = n) (hl : l.toNat = fs.length) (hroom : n + l.toNat ≤ c)
    (hb : q.toNat + 24 * l.toNat < 2 ^ 64)
    (hFs : env.Frame (top + 18446744073709551520#64) (SpecExtendFormT.OutT R M) M m1)
    (hP : SEPostF env fs R M r1 m1) (r10 : R .x10 = top + 18446744073709551528#64) (r11 : R .x11 = q)
    (r12 : R .x12 = q + (l <<< 4 + l <<< 3)) :
    Acc env m m1 (top + 18446744073709551528#64) (n + l.toNat) c ∧ env.Frame top Tactic.F m m1 ∧
      Slots m1 top ret regs ∧ AccV env m1 (top + 18446744073709551528#64) c (acc ++ fs) := by
  unfold SEPostF at hP
  have hP0 : SEPost env R M r1 m1 := by unfold SEPost; exact hP.1
  obtain ⟨hA1, hF1, hsl1⟩ := call_post hW hlim hsl hF hA hroom hb hFs hP0 r10 r11 r12
  have := hW.top_le
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 :=
    Runtime.CloneT.toNat_add_neg (k := 88) rfl (by omega)
  have hcnt : SpecExtendFormT.cnt R = fs.length := by rw [cnt_of r11 r12 hb, hl]
  exact ⟨hA1, hF1, hsl1, accV_step hW hlim hA hV hacc e88 r10 hcnt (by omega) hF hFs hP⟩

/-- The slice `k` of the array, read in `M`, holding `fs`. -/
theorem slice_vals {m M : MachineState} {top : Word} {regs : Reg → Word} {fs : List Form} {k : Nat}
    (hlim : env.stackLimit.toNat ≤ top.toNat) (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (hF : env.Frame top Tactic.F m M) (hk : k < 48)
    (hv : SliceV env m (m.getMem (regs .x11 + BitVec.ofNat 64 k)) (m.getMem (regs .x11 + BitVec.ofNat 64 (k + 8)))
      fs) :
    SliceV env m (M.getMem (regs .x11 + BitVec.ofNat 64 k)) (m.getMem (regs .x11 + BitVec.ofNat 64 (k + 8))) fs := by
  rwa [arr_keep hlim h2 hpre hF hk]

section Slices

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 96 + needS ≤ need)
    (hse : ∀ fs, HoldsT env p L.specExtend.idx needS (SEPreF env fs) (SEPostF env fs) SpecExtendFormT.OutT
      AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs0 fs1 fs2 : List Form}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs0 fs1 fs2) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hv : SlicesV env fs0 fs1 fs2 regs m)
include hp hL hnS hse hk hstop hneed hW h16 h2 hpre hv

set_option rv_sym.heap true in
/-- **The third slice**, from instruction 112: `ConcatFormT.at112` with the values. -/
theorem at112F :
    ∀ R M, (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
        R .x18 = m.getMem (regs .x11 + 40#64) ∧ Saved regs R) → Slots M top ret regs →
      env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      Acc env m M (top + 18446744073709551528#64)
        ((m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat) (tot m (regs .x11)) →
      AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) (fs0 ++ fs1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨v0, v1, v2⟩ := slicesV_elim hv
  have htot : (fs0 ++ fs1 ++ fs2).length = tot m (regs .x11) := by
    unfold tot; simp only [List.length_append]; rw [← v0.1, ← v1.1, ← v2.1]
  have hfin := finF hp hL hk hW h2 hpre (by omega) h16 htot
  intro R M hR hsl hF hS hcd hA hV
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hs : True → SliceFT env m top (M.getMem (regs .x11 + 32#64)) (m.getMem (regs .x11 + 40#64)) := fun _ => by
    have := hpre.2.2.2.2.2.2.2.2
    rwa [h2, ← arr_keep (by omega) h2 hpre hF (k := 32) (by omega)] at this
  have hsv : True → SliceV env m (M.getMem (regs .x11 + 32#64)) (m.getMem (regs .x11 + 40#64)) fs2 := fun _ =>
    slice_vals (k := 32) (by omega) h2 hpre hF (by omega) v2
  have hroom : (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat +
      (m.getMem (regs .x11 + 40#64)).toNat ≤ tot m (regs .x11) := by unfold tot; omega
  have hacc : (fs0 ++ fs1).length = (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat := by
    simp only [List.length_append]; rw [← v0.1, ← v1.1]
  have hl := v2.1
  have hV' : True → AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) (fs0 ++ fs1) := fun _ => hV
  clear hV v0 v1 v2 hv
  rv_introT hR
  rv_symT hp stop [128] with [hL] using [hse fs2]
  · exact call_preF hW hlim hF hA (hs trivial) (hsv trivial) hroom rfl rfl rfl rfl
  · obtain ⟨hA1, hF1, hsl1, hV1⟩ := call_postF hW hlim hsl hF hA (hV' trivial) hacc hl hroom
      (slice_lt (hs trivial) hW.heapEnd_le) hret1_14 hret1_16 rfl rfl rfl
    have e : (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat +
        (m.getMem (regs .x11 + 40#64)).toNat = tot m (regs .x11) := rfl
    rw [e] at hA1
    exact hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15 (hret1_17.trans hcd) hA1 hV1

set_option rv_sym.heap true in
/-- **The second slice**, from instruction 96: `ConcatFormT.at96` with the values. -/
theorem at96F :
    ∀ R M, (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
        R .x19 = m.getMem (regs .x11 + 24#64) ∧ R .x18 = m.getMem (regs .x11 + 40#64) ∧ Saved regs R) →
      Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      Acc env m M (top + 18446744073709551528#64) (m.getMem (regs .x11 + 8#64)).toNat (tot m (regs .x11)) →
      AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) fs0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  have h112 := at112F hp hL hnS hse hk hstop hneed hW h16 h2 hpre hv
  obtain ⟨v0, v1, -⟩ := slicesV_elim hv
  intro R M hR hsl hF hS hcd hA hV
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hs : True → SliceFT env m top (M.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64)) := fun _ => by
    have := hpre.2.2.2.2.2.2.2.1
    rwa [h2, ← arr_keep (by omega) h2 hpre hF (k := 16) (by omega)] at this
  have hsv : True → SliceV env m (M.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 24#64)) fs1 := fun _ =>
    slice_vals (k := 16) (by omega) h2 hpre hF (by omega) v1
  have hroom : (m.getMem (regs .x11 + 8#64)).toNat + (m.getMem (regs .x11 + 24#64)).toNat ≤ tot m (regs .x11) := by
    unfold tot; omega
  have hacc : fs0.length = (m.getMem (regs .x11 + 8#64)).toNat := v0.1.symm
  have hl := v1.1
  have hV' : True → AccV env M (top + 18446744073709551528#64) (tot m (regs .x11)) fs0 := fun _ => hV
  clear hV v0 v1 hv
  rv_introT hR
  rv_symT hp stop [112] with [hL] using [hse fs1]
  · exact call_preF hW hlim hF hA (hs trivial) (hsv trivial) hroom rfl rfl rfl rfl
  · obtain ⟨hA1, hF1, hsl1, hV1⟩ := call_postF hW hlim hsl hF hA (hV' trivial) hacc hl hroom
      (slice_lt (hs trivial) hW.heapEnd_le) hret1_14 hret1_16 rfl rfl rfl
    exact h112 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15 (hret1_17.trans hcd) hA1 hV1

set_option rv_sym.heap true in
/-- **From the join after `alloc`** (instruction 74): `ConcatFormT.at74` with the values, the header's vector
    holding none. -/
theorem at74F :
    ∀ R M, (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
        R .x20 = m.getMem (regs .x11 + 8#64) ∧ R .x19 = m.getMem (regs .x11 + 24#64) ∧
        R .x18 = m.getMem (regs .x11 + 40#64) ∧ Saved regs R) →
      Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      (R .x21).toNat = tot m (regs .x11) → (R .x21).toNat * 24 < 2 ^ 63 →
      ((R .x21).toNat = 0 ∨ (env.Fresh m M (R .x10) ((R .x21).toNat * 24) ∧ (R .x10).toNat % 8 = 0)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  have h96 := at96F hp hL hnS hse hk hstop hneed hW h16 h2 hpre hv
  obtain ⟨v0, -, -⟩ := slicesV_elim hv
  intro R M hR hsl hF hS hcd hc hc63 hB
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  obtain ⟨hA0, hF0, hS0, hk0⟩ := hdr_ok hlim h16 hW hF hS hc63 hB
  have hsl0 := hsl.keep (by omega) hk0
  rw [hc] at hA0
  have hV0 : AccV env (hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64) (tot m (regs .x11)) [] :=
    ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩
  have hs : True → SliceFT env m top (M.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64)) := fun _ => by
    have := hpre.2.2.2.2.2.2.1
    have hk := arr_keep (by omega) h2 hpre hF (k := 0) (by omega)
    rw [BitVec.add_zero] at hk
    rwa [h2, ← hk] at this
  have hsv : True → SliceV env m (M.getMem (regs .x11)) (m.getMem (regs .x11 + 8#64)) fs0 := fun _ => by
    have := slice_vals (k := 0) (fs := fs0) (by omega) h2 hpre hF (by omega) (by simpa using v0)
    simpa using this
  have hroom : 0 + (m.getMem (regs .x11 + 8#64)).toNat ≤ tot m (regs .x11) := by unfold tot; omega
  have hc0 : (hdr M top (R .x21) (R .x10)).code = m.code := by simp only [hdr, MachineState.code_setMem]; exact hcd
  have hl := v0.1
  have hV' : True → AccV env (hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64) (tot m (regs .x11)) [] :=
    fun _ => hV0
  clear hk0 hsl hB hc hc63 hV0 v0 hv
  rv_introT hR
  rv_symT hp stop [96] with [hL] using [hse fs0]
  · exact call_preF hW hlim hF0 hA0 (hs trivial) (hsv trivial) hroom rfl rfl rfl rfl
  · obtain ⟨hA1, hF1, hsl1, hV1⟩ := call_postF hW hlim hsl0 hF0 hA0 (hV' trivial) rfl hl hroom
      (slice_lt (hs trivial) hW.heapEnd_le) hret1_14 hret1_16 rfl rfl rfl
    rw [Nat.zero_add] at hA1
    rw [List.nil_append] at hV1
    exact h96 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl1 hF1 hret1_15 (hret1_17.trans hc0) hA1 hV1

end Slices

set_option rv_sym.heap true in
/-- **`<[&[Form]] as Concat<Form>>::concat` concatenates its slices**: the result holds `fs0 ++ fs1 ++ fs2`, its
    buffer and `Form`s in `[NEXT at entry, NEXT)`. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words)])
    {need needA needS needH : Nat} (hnA : 96 + needA ≤ need) (hnS : 96 + needS ≤ need) (hnH : 96 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hse : SpecExtendFormF.SpecF env p L.specExtend.idx needS)
    (hhe : Aborts env p L.handleError.idx needH) : SpecF env p i need := by
  intro fs0 fs1 fs2
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hse' := se_specF hse
  have hw1 := hd.words (List.mem_cons_self ..)
  rv_autoT hp stop [74] with [hL, hw1] using [hal', hhe]
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_19 hd (List.mem_cons_self ..) (by decide)).1
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_19 hd (List.mem_cons_self ..) (by decide)).2
  all_goals
    have hpre : PreT env regs m :=
      ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, ⟨hpre_10, hpre_11⟩, hpre_12, hpre_13, hpre_14, hpre_15, hpre_16⟩
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    obtain ⟨hsum, hlt⟩ := sum_ok hpre hpre_19.heapEnd_le
    obtain ⟨h24, h63⟩ := sz24 hc_1
    obtain ⟨hsl0, hF0, hS0, hc0, hn0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hsl0 hF0 hS0 hc0 hn0
    have h74 := at74F hp hL hnS hse' hk hstop hpre_3 hpre_19 hpre_18 hpre_2 hpre hpre_17
  · have h0 : tot m (regs .x11) = 0 := by
      have := congrArg BitVec.toNat hc
      rw [h24, hsum, BitVec.toNat_ofNat] at this
      omega
    refine h74 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl0 hF0 hS0 hc0 ?_ ?_ (.inl ?_)
    · simp only [Tactic.rf]; rw [h0]; rfl
    · simp only [Tactic.rf]; simp
    · simp only [Tactic.rf]; rfl
  · show (_ : Word).toNat < 2 ^ 63
    rw [h24]; omega
  · have e96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 :=
      Runtime.CloneT.toNat_add_neg (k := 96) rfl (by omega)
    have hk1 := fun (x : Word) (l1 : top.toNat - 64 ≤ x.toNat) (_ : x.toNat < top.toNat) =>
      keep1_1 x (by rw [BitVec.le_def, e96]; omega)
    rw [h24] at hret1_18
    refine h74 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hsl0.keep (by omega) hk1)
      (hF0.trans hret1_14 (by rw [e96]; omega) fun b hb => hb.elim) hret1_15 (hret1_19.trans hc0) ?_ ?_
      (.inr ⟨⟨?_, ?_⟩, ?_⟩)
    · simp only [Tactic.rf]; exact hsum
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; omega
    · simp only [Tactic.rf]; exact hret1_17


end Rv64mc.Proof.Layout.ConcatFormF

/-- info: 'Rv64mc.Proof.Layout.ConcatFormF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ConcatFormF.totalF
