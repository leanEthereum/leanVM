/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Head

  **The pass head** (labels 116 to 149, the stubs 997 to 1009), `HeadGoal`: the slice's bound `2 << k ≤ 2^n` and the
  shift's checks `k ≠ 63`, `k ≤ 59` (never failing: `k < n ≤ 26`, `n_le`), then `Scaler::new(point[k], 1 << k)`
  into the slot at `0x1a0`, its tag copied to `0x168`, `k` and the point's cursor to `0x40`, `0x48`. A `Plain` scaler
  (`2^k < 256`) goes to the plain pass's spread (`PlAt`), a `Table` (one fresh block `bT`) to the table loop (`TlAt`,
  `j = 0`). `Scaler::new` stops only without `Room` for its table at `τ + D`, so without `Room` for `eqKernelP n` at
  `τ`.

  ## Main results

  * `head`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.HeadKeep
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Table

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH eqKernelD eqKernelP)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerAtH ScalerNewOut scalerP)

/-! ## Shifts -/

theorem amt {k : Nat} (hk : k < 64) : (BitVec.ofNat 64 k &&& 63#64).toNat = k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shl_amt {c k : Nat} (hk : k < 64) (hc : c * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 c <<< (BitVec.ofNat 64 k &&& 63#64).toNat = BitVec.ofNat 64 (c * 2 ^ k) := by
  have hc' : c < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right c (Nat.two_pow_pos k)) hc
  apply BitVec.eq_of_toNat_eq
  rw [amt hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hc]

/-- `a6`: `max(t1 >> 4, 1) << 4` at `t1 = 16 · 2^k`. -/
theorem a6_eq {k : Nat} (hk : k < 60) :
    (BitVec.ofNat 64 (16 * 2 ^ k) >>> 4 + BinOp.ult.eval (BitVec.ofNat 64 (16 * 2 ^ k) >>> 4) 1#64) <<< 4 =
      BitVec.ofNat 64 (16 * 2 ^ k) := by
  have h1 : 2 ^ k < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) hk
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e : BitVec.ofNat 64 (16 * 2 ^ k) >>> 4 = BitVec.ofNat 64 (2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]
  have e2 : BinOp.ult.eval (BitVec.ofNat 64 (2 ^ k)) 1#64 = 0#64 := by
    simp only [BinOp.eval]
    have : (BitVec.ofNat 64 (2 ^ k)).ult 1#64 = false := by
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp
    simp [this]
  rw [e2, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## The head's facts -/

variable {X : Ctx} {bO : Hole}

/-- **At most `26` coordinates at the image**: the result's `16 · 2^n` bytes lie below the heap's top. -/
theorem n_le {M : MachineState} (ht : X.env.alloc.top ≤ 2013265920) (hOb : Ob X bO M) : X.n ≤ 26 := by
  obtain ⟨-, -, -, -, -, h, -⟩ := hOb
  simp only [Ctx.N, GenF.Layouts.E.byteSize] at h
  by_contra hc
  have : 2 ^ 27 ≤ 2 ^ X.n := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **`Scaler::new`'s stop is `eq_kernel`'s**: its peak at `τ + D` is within `eqKernelP n` at `τ`. -/
theorem room_tr {ae : AllocEnv} {τ n k : Nat} (hk : k < n) (hk60 : k < 60)
    (h : Room ae τ (eqKernelP n)) :
    Room ae (τ + eqKernelD n) (if 256 ≤ 2 ^ k then alignSize (16 * 1408) else 0) := by
  unfold Room eqKernelP at *
  by_cases h256 : 256 ≤ 2 ^ k
  · have : 8 ≤ k := by
      by_contra hc
      have : 2 ^ k < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    simp only [h256, show 9 ≤ n by omega, ↓reduceIte, GenF.Layouts.E.byteSize] at h ⊢
    omega
  · simp only [h256, ↓reduceIte] at h ⊢
    omega

/-- The callee's write set is the head's. -/
theorem hdW_call {R : Reg → Word} {M : MachineState} (hsl : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat)
    (h2 : R .x2 = X.sp) (h10 : R .x10 = X.sp + 416#64) {a : Word}
    (h : HeapW X.env (bO :: X.live) [] ScalerNewOut R M a) : HdW X bO a := by
  have hs := sp_toNat (X := X) (by omega)
  have e : (X.sp + 416#64).toNat = X.sp.toNat + 416 := by rw [fr_toNat (by omega) (by norm_num)]; omega
  unfold HeapW MayWriteH at h
  rw [h2] at h
  rcases h with h | h | h | h
  · exact .inl h
  · unfold ScalerNewOut at h
    rw [h10, e] at h
    exact .inr (.inr (.inl ⟨by omega, by simp only [GenF.Layouts.Scaler.byteSize] at h; omega⟩))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- The memory after the head's three stores (`0x168`, `0x48`, `0x40`). -/
def hdMem (X : Ctx) (m1 : MachineState) (k : Nat) : MachineState :=
  ((m1.setMem (X.at_ 0x168) (m1.getMem (X.at_ 0x1a0))).setMem (X.at_ 0x48)
    (X.regs .x11 + BitVec.ofNat 64 (16 * k))).setMem (X.at_ 0x40) (BitVec.ofNat 64 k)

/-- The three stores' write set. -/
def W3 (X : Ctx) (a : Word) : Prop := X.sp.toNat + 0x40 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x170

theorem at_toNat (htop : 0x220 ≤ X.top.toNat) {o : Nat} (ho : o < 0x220) : (X.at_ o).toNat = X.sp.toNat + o := by
  rw [sp_toNat htop]; exact fr_toNat htop ho

theorem at_ne (htop : 0x220 ≤ X.top.toNat) {o o' : Nat} (h : o ≠ o') (ho : o < 0x220) (ho' : o' < 0x220) :
    X.at_ o ≠ X.at_ o' := fun e => h (by
  have := congrArg BitVec.toNat e
  rw [at_toNat htop ho, at_toNat htop ho'] at this
  omega)

/-- **After `Scaler::new` and the three stores**: the cut's words kept, the blocks in use, the three stored words. -/
theorem after_call {need : Nat} {ret : Word} {k : Nat} {r : Reg → Word} {M m1 : MachineState} {g h' : LHeap}
    {live' : List Hole} (hE : Entry X need ret) (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat) (hFr : Fr X r M) (hIn : In X M) (hFix : Fix X bO M)
    (hOb : Ob X bO M) (hel : EListAtH M (pw bO) ((outAt X.pt k).map Model.limbs)) (hn : X.n < 64)
    (hA : AllocAt X.env.alloc M g (bO :: X.live)) (hF1 : FrameW (HdW X bO) M m1) (hst : X.env.Static m1)
    (hcd : m1.code = X.m.code) (hA1 : AllocAt X.env.alloc m1 h' live') :
    (∀ r' : Reg → Word, r' .x2 = X.sp → Fr X r' (hdMem X m1 k)) ∧ In X (hdMem X m1 k) ∧
      Fix X bO (hdMem X m1 k) ∧ Ob X bO (hdMem X m1 k) ∧
      EListAtH (hdMem X m1 k) (pw bO) ((outAt X.pt k).map Model.limbs) ∧
      AllocAt X.env.alloc (hdMem X m1 k) h' live' ∧ (hdMem X m1 k).getMem (X.at_ 0x40) = BitVec.ofNat 64 k ∧
      (hdMem X m1 k).getMem (X.at_ 0x48) = X.regs .x11 + BitVec.ofNat 64 (16 * k) ∧
      (hdMem X m1 k).getMem (X.at_ 0x168) = m1.getMem (X.at_ 0x1a0) ∧ FrameW (W3 X) m1 (hdMem X m1 k) := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have htop : 0x220 ≤ X.top.toNat := by omega
  have hs := sp_toNat (X := X) htop
  have hF3 : FrameW (W3 X) m1 (hdMem X m1 k) := by
    unfold hdMem
    refine (((FrameW.refl _ _).setMem ?_).setMem ?_).setMem ?_ <;>
      (unfold W3; rw [at_toNat htop (by norm_num)]; constructor <;> omega)
  have hFM : FrameW (HdW X bO) M (hdMem X m1 k) := hF1.trans hF3 fun a h => .inr (.inl h)
  have hst' : X.env.Static (hdMem X m1 k) := by
    unfold hdMem
    refine EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack hst ?_) ?_) ?_ <;>
      (rw [at_toNat htop (by norm_num)]; omega)
  have hcd' : (hdMem X m1 k).code = X.m.code := by
    unfold hdMem; simp only [MachineState.code_setMem]; exact hcd
  have hxs : ((outAt X.pt k).map Model.limbs).length = X.N := by
    rw [List.length_map, outAt_length, show X.pt.length % 64 = X.n from Nat.mod_eq_of_lt hn]; rfl
  obtain ⟨-, hIn', hFix', hOb', hel'⟩ :=
    hd_keep (r' := fun _ => X.sp) hE hW hsl hFr hIn hFix hOb hel hxs hA hFM rfl hst' hcd'
  refine ⟨fun r' h2 => (hd_keep hE hW hsl hFr hIn hFix hOb hel hxs hA hFM h2 hst' hcd').1, hIn', hFix', hOb', hel',
    Rv64mc.ProofF.Heap.allocAt_keep hA1 hF3 fun a h => ⟨by unfold W3 at h; omega, by unfold W3 at h; omega⟩,
    ?_, ?_, ?_, hF3⟩
  · unfold hdMem; exact MachineState.getMem_setMem_eq
  · unfold hdMem
    rw [MachineState.getMem_setMem_ne (at_ne htop (by decide) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_eq]
  · unfold hdMem
    rw [MachineState.getMem_setMem_ne (at_ne htop (by decide) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (at_ne htop (by decide) (by norm_num) (by norm_num)), MachineState.getMem_setMem_eq]

/-- A frame word at or above `0x170` is not one of the three stores'. -/
theorem w3_hi (htop : 0x220 ≤ X.top.toNat) {o : Nat} (h1 : 0x170 ≤ o) (h2 : o < 0x220) : ¬ W3 X (X.at_ o) := by
  unfold W3; rw [at_toNat htop h2]; omega

/-- A frame word below `0x40` is not one of the three stores'. -/
theorem w3_lo (htop : 0x220 ≤ X.top.toNat) {o : Nat} (h : o < 0x40) : ¬ W3 X (X.at_ o) := by
  unfold W3; rw [at_toNat htop (by omega)]; omega

/-- A frame access's side goals: its window, its alignment, no code at a store; never the main goal. -/
macro "head_side" htop:term:max hwin:term:max hcode:term:max : tactic => `(tactic|
  (fail_if_success show rvIsa.Total _ _ _ _ _) <;> first
  | (rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega)
  | (rw [fr_toNat $htop (by norm_num)]; omega)
  | (refine WindowsH.noCodeAt (WindowsH.after $hwin ?_) ?_ (by decide)
     · first | (simp only [MachineState.code_setMem]; with_reducible exact $hcode) | with_reducible exact $hcode
     · rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega))

/-! ## The part -/

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

set_option rv_sym.heap true in
theorem head : HeadGoal env p i L nN nM need := by
  intro X Q ret rest bO k r M he F hE hst hH kT kP
  obtain ⟨hFr, hIn, hFix, hOb, hMk, hk, h24, h25, hel, g, hA, hhi⟩ := hH
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomN
  rw [← he] at hroom
  have hsl : X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat := by omega
  have hn := hE.n_lt
  have hn26 : X.n ≤ 26 := n_le hwf.2.2.2.2.2.2.1 hOb
  have hkn : k < X.n := hk
  have hpk : 2 ^ k ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpn : 2 ^ X.n ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hn26
  have hkn2 : 2 * 2 ^ k ≤ 2 ^ X.n := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) hkn
  have e2 : 2#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat = BitVec.ofNat 64 (2 * 2 ^ k) :=
    shl_amt (by omega) (by omega)
  have e1 : 1#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat = BitVec.ofNat 64 (2 ^ k) := by
    rw [shl_amt (by omega) (by omega), Nat.one_mul]
  have e16 : 16#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat = BitVec.ofNat 64 (16 * 2 ^ k) :=
    shl_amt (by omega) (by omega)
  have t2k : (BitVec.ofNat 64 (2 ^ k)).toNat = 2 ^ k := by rw [BitVec.toNat_ofNat]; omega
  have hIn' : ESliceH X.env (X.regs .x2) (X.regs .x11) (X.regs .x12) X.pt M := hIn
  have hkl : k < X.pt.length := hk
  have h0 : ∀ w : Word, w + BitVec.ofNat 64 0 = w := fun w => BitVec.add_zero w
  have hpt := hIn'.2.1.2 k (by simpa using hkl)
  simp only [List.getElem_map, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, h0] at hpt
  have hgd : X.pt.getD k 0 = X.pt[k] := by simp [hkl]
  have w8 : M.getMem (X.sp + 56#64) = BitVec.ofNat 64 X.N := hFix.2.2.2.2.2.2.2.1
  unfold AtO at kT kP ⊢
  have hR := And.intro h2 (And.intro h24 h25)
  rv_introT hR
  rv_symTH hp stop [300, 360, 334, 1994, 2006] with [hL]
    using [he ▸ F.hN (X.pt.getD k 0) (bO :: X.live) [] (X.τ + X.D)]
  · head_side htop hwin hcode
  · head_side htop hwin hcode
  -- pc 1994: `2 << k ≤ 2^n`
  · exfalso
    rw [w8, e2, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    simp only [Ctx.N] at hc
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
    omega
  -- pc 2006: `k ≠ 63`
  · exfalso
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  · have := hIn'.win hkl 0 (by omega); rwa [h0] at this
  · have := hIn'.al hkl 0 (.inl rfl); rwa [h0] at this
  · exact hIn'.win hkl 8 (by omega)
  · exact hIn'.al hkl 8 (.inr rfl)
  · rw [sp_toNat htop]; omega
  · rw [hgd]; exact hpt.1
  · rw [hgd]; exact hpt.2
  · show (X.sp + 416#64).toNat % 8 = 0
    rw [fr_toNat htop (by norm_num)]; omega
  · show X.sp.toNat ≤ (X.sp + 416#64).toNat
    rw [fr_toNat htop (by norm_num), sp_toNat htop]; omega
  · show (X.sp + 416#64).toNat + GenF.Layouts.Scaler.byteSize ≤ 3221225472
    rw [fr_toNat htop (by norm_num)]; simp only [GenF.Layouts.Scaler.byteSize]; omega
  · exact ⟨g, hA, by simp, hhi⟩
  · show X.sp.toNat % 16 = 0
    rw [sp_toNat htop]; omega
  · show WindowsH X.env X.sp M
    exact (hwin.after hcode).callee (by rw [sp_toNat htop]; omega)
  -- `Scaler::new`'s stop
  · intro fr st r' m' hS hacc
    unfold HeapStop at hS
    refine hst fr st r' m' ?_ hacc
    unfold HeapStop
    refine ⟨hS.1, fun hR => hS.2 ?_⟩
    unfold scalerP
    show Room _ _ (if 256 ≤ (1#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat).toNat then _ else 0)
    rw [e1, t2k]
    exact room_tr hk (by omega) hR
  iterate 11 head_side htop hwin (hret1_17.trans hcode)
  -- pc 334: `k ≤ 59`
  · exfalso
    simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hc
    omega
  iterate 6 head_side htop hwin (hret1_17.trans hcode)
  -- pc 360: a `Plain` scaler
  · obtain ⟨h', live', hA1, hPR, bufs, hlv, hfr, hSc⟩ := hret1_16
    change ScalerAtH m1 (X.at_ 0x1a0) (Model.Scaler.new (X.pt.getD k 0)
      (1#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat).toNat) bufs at hSc
    change PostRel (bO :: X.live) [] (X.τ + X.D) (if 256 ≤ (1#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat).toNat
      then alignSize (16 * 1408) else 0) live' at hPR
    rw [e1, t2k] at hSc hPR
    have hF1 : FrameW (HdW X bO) M m1 := fun a ha => hret1_14 a fun h => ha (hdW_call hsl rfl rfl h)
    obtain ⟨hK, hIn1, hFix1, hOb1, hel1, hA1', r40, r48, -, -⟩ :=
      after_call (k := k) hE hwin hsl hFr hIn hFix hOb hel hn hA hF1 hret1_15 (hret1_17.trans hcode) hA1
    have hhi' := ExtendClaims.hi_after hA hhi hA1 hPR
    by_cases h256 : 256 ≤ 2 ^ k
    · exfalso
      simp only [Model.Scaler.new, h256, ↓reduceIte, ScalerAtH, EVecAtH, PVecAtH] at hSc
      obtain ⟨cap, -, hc0, -, -, hend, -, -⟩ := VecAtH.header hSc
      simp only [Ctx.at_, GenF.Layouts.Scaler.Table.f0, GenF.Layouts.Vec.cap, h0,
        GenF.Layouts.E.byteSize] at hc0 hend
      have := congrArg BitVec.toNat (hc0.symm.trans hc)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    · have hk8 : k < 8 := by
        by_contra hc8
        exact h256 (le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [Model.Scaler.new, h256, ↓reduceIte, ScalerAtH] at hSc
      obtain ⟨rfl, -, hr⟩ := hSc
      simp only [EAtH, Ctx.at_, GenF.Layouts.Scaler.Plain.f0, GenF.Layouts.E.c0, GenF.Layouts.E.c1,
        BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hr
      simp only [h256, ↓reduceIte, Nat.add_zero] at hhi'
      rw [hlv, List.nil_append] at hA1'
      refine kP _ _ ⟨⟨hK _ rfl, hIn1, hFix1, hOb1, hMk, hk, r40, r48, hel1⟩, hk8, hr.1, hr.2, e16, ?_, h', hA1',
        hhi'⟩
      show (16#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat >>> 4 +
        BinOp.ult.eval (16#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat >>> 4) 1#64) <<< 4 = _
      rw [e16]
      exact a6_eq (by omega)
  iterate 2 head_side htop hwin (hret1_17.trans hcode)
  -- pc 300: a `Table` scaler
  · obtain ⟨h', live', hA1, hPR, bufs, hlv, hfr, hSc⟩ := hret1_16
    change ScalerAtH m1 (X.at_ 0x1a0) (Model.Scaler.new (X.pt.getD k 0)
      (1#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat).toNat) bufs at hSc
    rw [e1, t2k] at hSc
    have hF1 : FrameW (HdW X bO) M m1 := fun a ha => hret1_14 a fun h => ha (hdW_call hsl rfl rfl h)
    obtain ⟨hK, hIn1, hFix1, hOb1, hel1, hA1', r40, r48, r168, hF3⟩ :=
      after_call (k := k) hE hwin hsl hFr hIn hFix hOb hel hn hA hF1 hret1_15 (hret1_17.trans hcode) hA1
    by_cases h256 : 256 ≤ 2 ^ k
    · have hk8 : 8 ≤ k := by
        by_contra hc8
        have : 2 ^ k < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      simp only [Model.Scaler.new, h256, ↓reduceIte, ScalerAtH] at hSc
      have hSc' := hSc
      unfold EVecAtH PVecAtH at hSc'
      obtain ⟨cap, -, hc0, hle, hlt, -, -, -⟩ := VecAtH.header hSc'
      obtain ⟨buf, hbuf, rfl⟩ := PVecAtH.blocks hSc
      rw [hc0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hbuf
      rw [ScalerNew.scaledNewE_length] at hle
      rcases hbuf with ⟨hz, -⟩ | ⟨-, bT, rfl, -, -⟩
      · simp only [GenF.Layouts.E.byteSize] at hz; omega
      have hbT : bT ∈ live' := by rw [hlv]; simp
      obtain ⟨b1, b2, -⟩ := allocAt_block hA1 hbT
      obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
      have hScf : ScalerAtH (hdMem X m1 k) (X.at_ 0x1a0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] := by
        simp only [ScalerAtH]
        refine EVecAtH.keep hSc hF3 ⟨?_, ?_, ?_⟩ ?_
        · simp only [GenF.Layouts.Scaler.Table.f0, GenF.Layouts.Vec.cap, h0]
          exact w3_hi htop (by norm_num) (by norm_num)
        · simp only [Ctx.at_, GenF.Layouts.Scaler.Table.f0, GenF.Layouts.Vec.ptr, h0,
            BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          exact w3_hi (o := 0x1a8) htop (by norm_num) (by norm_num)
        · simp only [Ctx.at_, GenF.Layouts.Scaler.Table.f0, GenF.Layouts.Vec.len, h0,
            BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          exact w3_hi (o := 0x1b0) htop (by norm_num) (by norm_num)
        · intro b hb x h1 h3
          simp only [List.mem_singleton] at hb
          subst hb
          unfold W3
          rw [sp_toNat htop]
          omega
      have hnot : bT ∉ bO :: X.live := (hfr bT (by simp)).resolve_right (by simp)
      have e0 : (hdMem X m1 k).getMem (X.at_ 0x1a0) = m1.getMem (X.at_ 0x1a0) :=
        hF3 _ (w3_hi htop (by norm_num) (by norm_num))
      have e18 : m1.getMem (X.sp + 24#64) = pw bO + 8#64 :=
        (hF3 _ (w3_lo (o := 0x18) htop (by norm_num))).symm.trans hFix1.2.2.2.1
      rw [hlv] at hA1'
      refine kT bT _ _ ⟨⟨hK _ rfl, hIn1, hFix1, hOb1, hMk, hk, r40, r48, hel1⟩, hk8, Nat.two_pow_pos k, hScf,
        r168.trans e0.symm, ?_, ?_, ?_, ?_, ?_, hnot, h', hA1'⟩
      · exact (hF3 _ (w3_hi (o := 0x1a8) htop (by norm_num) (by norm_num))).symm
      · exact (hF3 _ (w3_hi (o := 0x1b0) htop (by norm_num) (by norm_num))).symm
      · show m1.getMem (X.sp + 24#64) = pw bO + BitVec.ofNat 64 (8 + 16 * 0)
        rw [e18]
      · show m1.getMem (X.sp + 24#64) + 16#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat =
          pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + 0))
        rw [e18, e16, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_zero]
      · show m1.getMem (X.sp + 24#64) + 16#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat +
          (16#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat >>> 4 +
            BinOp.ult.eval (16#64 <<< (BitVec.ofNat 64 k &&& 63#64).toNat >>> 4) 1#64) <<< 4 =
          pw bO + BitVec.ofNat 64 (8 + 32 * 2 ^ k)
        rw [e18, e16, a6_eq (by omega), BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
          BitVec.ofNat_add_ofNat, show 8 + (16 * 2 ^ k + 16 * 2 ^ k) = 8 + 32 * 2 ^ k by omega]
    · exfalso
      simp only [Model.Scaler.new, h256, ↓reduceIte, ScalerAtH] at hSc
      obtain ⟨-, htag, -⟩ := hSc
      simp only [Ctx.at_, GenF.Layouts.Scaler.tagOffset, h0] at htag
      exact hc htag

end Rv64mc.ProofF.Multilinear.EqKernel

/-- info: 'Rv64mc.ProofF.Multilinear.EqKernel.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.head
