/-
  Rv64mc.Proof.Bus.BusBalT.Cl1

  From the claims' closure (instruction 164) of `verify_bus_balance` to the third claim (instruction 182): the
  closure `claim` at `sp + 0x3d0` over `memory_low` and `memory`, `[MEMORY_0, MEMORY_1].map(...)` (`try_map`, into
  `sp + 0x2c8`) and its `Vec` (`From`, into `sp + 0x1f8`), whose two claims' points are vectors (`copy_vecT`: the
  claims' bytes copied from the array).

  ## Main definitions

  * `TmPre`, `TmPost`, `FrPre`, `FrPost`, `C1Inv`

  ## Main results

  * `copy_vecT`, `tm_sealed`, `fr_sealed`, `cl1_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Sc
import Rv64mc.Proof.Bus.TryMapT
import Rv64mc.Proof.Bus.ClaimsFromT
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A vector's header copied byte by byte** from `s + o` to `d + o`, both aligned, is a vector where it lands
    in a window. -/
theorem copy_vecT {X : MachineState} {d s : Word} {n o : Nat}
    (hb : ∀ k, k < n → X.getByte (d + BitVec.ofNat 64 k) = M.getByte (s + BitVec.ofNat 64 k))
    (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0) (ho : o + 24 ≤ n) (ho8 : o % 8 = 0)
    (hdn : d.toNat + n < 2 ^ 64) (hsn : s.toNat + n < 2 ^ 64)
    (hV : VecT env M (s + BitVec.ofNat 64 o) 16) (hw : InWin env (d + BitVec.ofNat 64 o) 24)
    (hnx : (env.next M).toNat ≤ (env.next X).toNat) : VecT env X (d + BitVec.ofNat 64 o) 16 := by
  have ed : (d + BitVec.ofNat 64 o).toNat = d.toNat + o := toNat_add_ofNat (by omega)
  have es : (s + BitVec.ofNat 64 o).toNat = s.toNat + o := toNat_add_ofNat (by omega)
  have w : ∀ j, j < 3 →
      X.getMem (d + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j)) =
        M.getMem (s + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    have e1 : ∀ a : Word, ∀ k, k < 8 →
        a + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k =
          a + BitVec.ofNat 64 (o + 8 * j + k) := fun a k _ => by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
    refine Transcript.getMem_of_bytes ?_ ?_ fun k hk => ?_
    · rw [toNat_add_ofNat (by omega), ed]; omega
    · rw [toNat_add_ofNat (by omega), es]; omega
    · rw [e1 d k hk, e1 s k hk]; exact hb _ (by omega)
  have v := GkrT.vecOk_of hV
  have w0 := w 0 (by omega)
  have w1 := w 1 (by omega)
  have w2 := w 2 (by omega)
  simp only [Nat.mul_zero, Nat.reduceMul, BitVec.add_zero] at w0 w1 w2
  exact GkrT.vecT_of hw (by rw [ed]; omega) w0 w1 w2 (v.mono hnx)

/-- `try_map`'s arguments, sealed: the stack pointer, the result's slot (`a0`) 96 bytes of the frame, the closure
    (`a1`) 32 bytes of the frame whose point (`+ 8`, `+ 16`) is a buffer and whose values (`+ 24`) are a vector in
    the frame; `BaseM`. -/
@[irreducible] def TmPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 96 ∧ FSlot top (r .x11) 32 ∧
    BufT env M' (M'.getMem (r .x11 + 16#64)) (M'.getMem (r .x11 + 8#64)) 16 ∧
    FSlot top (M'.getMem (r .x11 + 24#64)) 24 ∧ VecT env M' (M'.getMem (r .x11 + 24#64)) 16 ∧
    BaseM env ret top regs m M'

/-- After `try_map`, sealed: `BaseM`, the frame but the slot and the function's heap kept, both claims' points
    vectors. -/
@[irreducible] def TmPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 96) M' m' ∧ HKeep env m M' m' ∧
    VecT env m' (r .x10) 16 ∧ VecT env m' (r .x10 + 48#64) 16

/-- **`try_map`'s contract at its call**, from `TmPre` to `TmPost`. -/
theorem tm_sealed {p : Lprog (Op Reg) Reg} {j needT : Nat} (htm : TryMapT.SpecT env p j needT)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needT (TmPre env ret top regs m) (TmPost env ret top regs m)
      (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize)) (Stop := AbortStop) := by
  refine Isa.TContract.mono htm (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold TmPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨c1, c2, ca⟩, hb, ⟨v1, v2, -⟩, hv, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 96) l1 (by omega)
    obtain ⟨hwC, hoC, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 32) c1 (by omega)
    obtain ⟨-, hoV, -, -⟩ := frs hO hB hlim htop (a := M'.getMem (r .x11 + 24#64)) (n := 24) v1 (by omega)
    unfold TryMapT.PreT TryMapT.ClosureT
    rw [e2]
    exact ⟨hoS, hwS, al, hwC, ca, hoC, hb, hv, hoV⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold TmPre at hcp
    obtain ⟨e2, hS, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold TmPost
    unfold TryMapT.PostT TryMapT.ClaimT at hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 96) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    exact ⟨b, k1, k2, hP.1.1, hP.2.1⟩

/-- `From`'s arguments, sealed: the stack pointer, the result's slot (`a0`) 24 bytes of the frame, the array
    (`a1`) 96 bytes of the frame, `BaseM`. -/
@[irreducible] def FrPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ FSlot top (r .x10) 24 ∧ FSlot top (r .x11) 96 ∧
    BaseM env ret top regs m M'

/-- After `From`, sealed: `BaseM`, the frame but the slot and the function's heap kept, the result a vector of two
    48-byte claims in a fresh block holding the array's bytes. -/
@[irreducible] def FrPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (r .x10).toNat ((r .x10).toNat + 24) M' m' ∧ HKeep env m M' m' ∧
    VecT env m' (r .x10) 48 ∧ vecLen m' (r .x10) = 2#64 ∧ env.Fresh M' m' (vecPtr m' (r .x10)) 96 ∧
    ∀ k, k < 96 → m'.getByte (vecPtr m' (r .x10) + BitVec.ofNat 64 k) = M'.getByte (r .x11 + BitVec.ofNat 64 k)

/-- **`From`'s contract at its call**, from `FrPre` to `FrPost`. -/
theorem fr_sealed {p : Lprog (Op Reg) Reg} {j needF : Nat} (hfr : ClaimsFromT.FromSpecT env p j needF)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needF (FrPre env ret top regs m) (FrPost env ret top regs m) SretVecOut
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hfr (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold FrPre at hcp
    obtain ⟨e2, ⟨l1, l2, al⟩, ⟨c1, c2, -⟩, hB⟩ := hcp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 24) l1 (by omega)
    obtain ⟨hwC, hoC, -, -⟩ := frs hO hB hlim htop (a := r .x11) (n := 96) c1 (by omega)
    unfold ClaimsFromT.FromPreT SretPre
    rw [e2]
    exact ⟨hoS, hwS, al, hwC, hoC⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold FrPre at hcp
    obtain ⟨e2, hS, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold FrPost
    unfold ClaimsFromT.FromPostT at hP
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 24) hO hB hlim
      hf hc hst (by have := hS.1; omega) (by have := hS.2.1; omega) fun a h => h
    exact ⟨b, k1, k2, hP⟩

/-- At the third claim (instruction 182): `SInv`'s registers, the point's pointer in `x9`; `BaseM`, `BL3`, the
    weights, `PtOk`, the values (pointer at `sp + 0xe0`, length at `sp + 0xa0`) `SlOk`, `memory`, the claims at
    `sp + 0x1f8` `ClaimsT` of length `2`, its buffer allocated since the entry. -/
def C1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x9 = M.getMem (top + 18446744073709550704#64) ∧
    BaseM env ret top regs m M ∧ BL3 env top m M (regs .x11) ∧
    VecT env M (top + 18446744073709550920#64) 16 ∧ vecLen M (top + 18446744073709550920#64) = 16#64 ∧
    PtOk env top m M (regs .x11) ∧
    SlOk env M (M.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709550624#64)) ∧
    VecT env M (top + 18446744073709550944#64) 16 ∧ ClaimsT env M (top + 18446744073709550968#64) ∧
    vecLen M (top + 18446744073709550968#64) = 2#64 ∧
    (env.next m).toNat ≤ (vecPtr M (top + 18446744073709550968#64)).toNat

set_option rv_sym.heap true in
/-- **From the claims' closure to the third claim**: `try_map`, `From`, `C1Inv`. -/
theorem cl1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT needF : Nat} (hnT : 1152 + needT ≤ need) (hnF : 1152 + needF ≤ need)
    (htm : TryMapT.SpecT env p L.tryMapNeverShortCircuitCH2be087e3.idx needT)
    (hfr : ClaimsFromT.FromSpecT env p L.«from».idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, C1Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 364, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htm' := tm_sealed (ret := ret) htm hC.tO hlim hW.top_le
  have hfr' := fr_sealed (ret := ret) hfr hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 := ⟨h2, h8, h22, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hL3 (And.intro hWv (And.intro hWl (And.intro hPt
    (And.intro hVa hMe))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe
  rv_introT hR
  rv_symT hp stop [364] with [hL, hlim] using [htm', hfr']
  · unfold TmPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
      Transcript.getMem_setMem_off]
    obtain ⟨hB, -, -, -, ⟨⟨hb, hl, -⟩, h19', -⟩, -, hMe⟩ := hX.down
    refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ?_,
      ⟨by tn, by tn, slot_al h16 (by decide)⟩, ?_, ?_⟩
    · rw [hY.down.1]
      exact (Runtime.DropSliceT.BufT.of_le hb (by omega)).mono (by nxf; exact Nat.le_refl _)
    · exact (((((((FR.refl (a := top.toNat - 1152 + 480) (b := top.toNat - 1152 + 504)).set (by tn)).set
        (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn) |>.vecT hMe
        (by nxf; exact Nat.le_refl _) (by tn) (by tn)
    · repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
      exact hB
  · unfold TmPost at hret1_16
    unfold FrPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      hret1_16.1⟩
  · unfold TmPost at hret1_16
    unfold FrPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨-, hF1, -, hT0, hT1⟩ := hret1_16
    obtain ⟨hB2, hF2, -, hV2, hl2, hfr2, hby⟩ := hret2_16
    obtain ⟨-, hL3, hWv, hWl, ⟨hpv, h19', h18'⟩, ⟨c, hva⟩, hMe⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have ns : (env.next M).toNat ≤ (env.next m1).toNat := by
      have e : env.next (((((((M.setMem (top + 18446744073709550648#64) (R .x12)).setMem
          (top + 18446744073709550656#64) (R .x11)).setMem (top + 18446744073709550624#64) (R .x9)).setMem
          (top + 18446744073709551440#64) (top + 18446744073709551511#64)).setMem (top + 18446744073709551448#64)
          (M.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551456#64) (R .x19)).setMem
          (top + 18446744073709551464#64) (top + 18446744073709550944#64)) = env.next M := by nxf
      rw [e] at n1; exact n1
    have nM : (env.next M).toNat ≤ (env.next m2).toNat := by omega
    have kA : ∀ a b : Nat, top.toNat - 1152 + 216 ≤ a → b ≤ top.toNat - 1152 + 504 → FR a b M m2 :=
      fun a b ha hb => ((((((((FR.refl.set (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn)).set
        (by tn)).set (by tn)).fk hF1 (by omega) (by omega) (.inl (by tn))).fk hF2 (by omega) (by omega)
        (.inl (by tn))
    have kV : m2.getMem (top + 18446744073709550624#64) = R .x9 := by
      rw [hF2 _ (by tn) (by tn) (.inl (by tn)), hF1 _ (by tn) (by tn) (.inl (by tn))]
      simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
    have rd : ∀ c : Word, top.toNat - 1152 + 216 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 1152 + 248 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => kA _ _ (Nat.le_refl _) (by omega) _ h1 h2
    have p0 := rd 18446744073709550680#64 (by tn) (by tn)
    have p1 := rd 18446744073709550704#64 (by tn) (by tn)
    have p2 := rd 18446744073709550696#64 (by tn) (by tn)
    have p3 := rd 18446744073709550688#64 (by tn) (by tn)
    have hb2 := Layout.FormReprT.vecT_buf hV2
    rw [hl2] at hb2
    obtain ⟨hq1, hq2, hq3⟩ := hb2.1.resolve_left (by decide)
    unfold Env.Live at hq2
    have hnx2 := hret2_14.2.1
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, p1.symm, hB2,
      bl3_keep hL3 (kA _ _ (by omega) (by omega)) nM hlim,
      (kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).vecT hWv nM (by tn) (by tn),
      by rw [(kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).len
        (Layout.FormReprT.vecT_lt hWv) (by tn) (by tn)]; exact hWl,
      ⟨by rw [p0, p1, p2]; exact hpv.mono nM, by rw [p2]; exact h19', by rw [p2]; exact h18'⟩,
      ⟨c, by rw [p3, kV]; exact hva.mono nM⟩,
      (kA (top.toNat - 1152 + 480) (top.toNat - 1152 + 504) (by omega) (by omega)).vecT hMe nM (by tn) (by tn),
      ⟨hV2, fun j hj => ?_⟩, hl2, by have := hfr2.1; omega⟩
    have e2 : (2#64).toNat = 2 := rfl
    rw [hl2, e2] at hj
    rw [e2] at hq2
    have hT : VecT env m1 (top + 18446744073709551176#64 + BitVec.ofNat 64 (48 * j)) 16 := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simpa using hT0
      · exact hT1
    have hlay := env.layout
    have hhe := env.heapEnd.isLt
    have e48 : (vecPtr m2 (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)).toNat =
        (vecPtr m2 (top + 18446744073709550968#64)).toNat + 48 * j := toNat_add_ofNat (by omega)
    exact copy_vecT hby hq3 (slot_al h16 (by decide)) (by omega) (by omega) (by omega) (by tn) hT
      (.inl ⟨by omega, by omega⟩) n2

end Rv64mc.Proof.Bus.BusBalT
