/-
  Rv64mcFaithful.ProofF.Keccak.Open.PInnerClose

  **The end of one position of `keccak::open`'s inner loop** (`InnerGoal`), as facts the executor's run leaves: the
  memory changed only in the scratch and the row's word pair `z` (`ScratchZ`), that pair the row's position `z` plus
  `scale * weight`, the cursors stepped. `inner_back` gives the head of position `z + 1` (`InnerAt`) where the
  branch at label 1801 is taken, `inner_latch` the lane's latch (`LatchAt`) where it is not.

  ## Main definitions

  * `ScratchZ`

  ## Main results

  * `inner_back`, `inner_latch`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Keep
import Rv64mcFaithful.ProofF.Keccak.Open.ModelC
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)

/-- **What one position stores into**: the frame's scratch `[sp + 0x250, sp + 0x298)` and the row's word pair
`z`. -/
def ScratchZ (X : Ctx) (z : Nat) (a : Word) : Prop :=
  (X.sp.toNat + 0x250 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x298) ∨
    (X.sp.toNat + 0x2f0 + 16 * z ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x300 + 16 * z)

variable {X : Ctx} {need : Nat} {ret : Word} {slot : List E} {v' : E} {t' : Model.TState} {seg lane z : Nat}
  {r R : Reg → Word} {M M' : MachineState}

/-- What both ends share: `Loop` kept, the frame's words outside the scratch and pair `z`, the row's other pairs. -/
theorem inner_common (G : Geo X) (hTK : TrKeepT) (hI : InnerAt X slot v' t' seg lane z r M)
    (hF : FrameW (ScratchZ X z) M M') (hc : M'.code = M.code)
    (hr : R .x2 = X.sp ∧ R .x7 = 0x8888888888888888#64 ∧ R .x23 = 0x4444444444444444#64 ∧
      R .x24 = 0x2222222222222222#64 ∧ R .x25 = 0x1111111111111111#64)
    (hv : EAtH M' (X.at_ 0x2f0 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * z))
      (Model.limbs ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane z).getD z 0 +
        scaleOf X.S (Model.eqKernelRust slot) X.first seg lane * X.W.getD (64 * lane + z) 0))) :
    Loop X slot v' t' R M' ∧
      (∀ o, o < 0x250 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      EListAtH M' (X.at_ 0x2f0)
        ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane (z + 1)).map Model.limbs) := by
  obtain ⟨hLp, -, -, hz, -, -, -, -, -, -, -, -, -, -, hrow⟩ := hI
  have hL0 := hLp
  have htop : 0x770 ≤ X.top.toNat := by have := G.lo; omega
  have hz64 : z < 64 := lt_of_lt_of_le hz (chunk_length_le X.W lane)
  have hspN := sp_toNat htop
  have htl := X.top.isLt
  have hsub : ∀ a, ScratchZ X z a → FrR X a := fun a hz' => by
    have e1 := G.at (o := 0x98) (by norm_num)
    have e2 := G.at (o := 0xa0) (by norm_num)
    have e3 := G.at (o := 0x180) (by norm_num)
    unfold ScratchZ at hz'
    rcases hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨by omega, h2, fun e => by rw [e] at h1; omega, fun e => by rw [e] at h1; omega,
        fun e => by rw [e] at h1; omega⟩
    · exact .inr ⟨by omega, by omega⟩
  obtain ⟨⟨h2, -⟩, -, -, -, ⟨-, -, -, -, -, -, -, -, -, h7, h23, h24, h25⟩, -⟩ := hLp
  refine ⟨Loop.keep G hTK hL0 (hF.mono hsub) hc hr.1 (hr.2.1.trans h7.symm) (hr.2.2.1.trans h23.symm)
      (hr.2.2.2.1.trans h24.symm) (hr.2.2.2.2.trans h25.symm), fun o ho => hF _ fun hz' => ?_, ?_⟩
  · unfold ScratchZ Ctx.at_ at hz'
    rw [fr_toNat htop (by omega)] at hz'
    omega
  -- the row: pair `z` replaced, the others kept
  obtain ⟨hkW, hch⟩ := chunk_getD X.W hz
  rw [rowInner_succ, List.map_set, hch]
  refine elistAtH_update hrow (by simp [rowInner_length]; omega) ?_ fun j hj hjz => ?_
  · have := hv
    simpa [List.getD_eq_getElem?_getD] using this
  · have hj64 : j < 64 := by simpa [rowInner_length] using hj
    refine EAtH.keep (fun w hw1 hw2 => hF w fun hz' => ?_) (hrow.2 j hj) ?_
    · simp only [GenF.Layouts.E.byteSize, Ctx.at_] at hw1 hw2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, fr_toNat htop (by norm_num)] at hw1 hw2
      unfold ScratchZ at hz'
      rcases Nat.lt_or_gt_of_ne hjz with h | h <;> omega
    · simp only [GenF.Layouts.E.byteSize, Ctx.at_]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, fr_toNat htop (by norm_num)]
      omega

/-- Two constant offsets in one, without unfolding to numbers. -/
theorem add_ofNat_ofNat (x : Word) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The weights' pointer's bounds and the chunk's, as the cursors need them. -/
theorem cursor_facts (hE : Entry X need ret) (hI : InnerAt X slot v' t' seg lane z r M) :
    (M.getMem (X.at_ 0x70)).toNat + 16 * X.W.length ≤ X.env.alloc.top ∧ X.env.alloc.top ≤ 0x78000000 ∧
      64 * lane + (X.chunk lane).length ≤ X.W.length := by
  obtain ⟨⟨-, -, -, ⟨-, -, hWt, -⟩, -⟩, -, hlane, -⟩ := hI
  refine ⟨hWt, ?_, chunk_end_le X.W hlane⟩
  have hf := hE.2.winFacts
  unfold WinFacts at hf
  omega

/-- **Position `z + 1`**: the branch at label 1801 taken (the cursor not at the chunk's end). -/
theorem inner_back (hE : Entry X need ret) (G : Geo X) (hTK : TrKeepT)
    (hI : InnerAt X slot v' t' seg lane z r M) (hF : FrameW (ScratchZ X z) M M') (hc : M'.code = M.code)
    (hr : R .x2 = X.sp ∧ R .x7 = 0x8888888888888888#64 ∧ R .x23 = 0x4444444444444444#64 ∧
      R .x24 = 0x2222222222222222#64 ∧ R .x25 = 0x1111111111111111#64)
    (h13 : R .x13 = X.at_ (760 + 16 * z) + 16#64)
    (h11 : R .x11 = M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) + 16#64)
    (hbr : ¬ M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) + 16#64 =
      M'.getMem (X.sp + 392#64))
    (hv : EAtH M' (X.at_ 0x2f0 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * z))
      (Model.limbs ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane z).getD z 0 +
        scaleOf X.S (Model.eqKernelRust slot) X.first seg lane * X.W.getD (64 * lane + z) 0))) :
    InnerAt X slot v' t' seg lane (z + 1) R M' := by
  obtain ⟨hL, hk, hrow⟩ := inner_common G hTK hI hF hc hr hv
  obtain ⟨hPt, htop', hce⟩ := cursor_facts hE hI
  obtain ⟨-, hseg, hlane, hz, h88, h90, hpS, h168, h170, h178, h188, hpT, -, -, -⟩ := hI
  have htop : 0x770 ≤ X.top.toNat := by have := G.lo; omega
  have hz64 : z < 64 := lt_of_lt_of_le hz (chunk_length_le X.W lane)
  have hspN := sp_toNat htop
  have htl := X.top.isLt
  have k70 := hk 0x70 (by norm_num)
  have hPl := (M.getMem (X.at_ 0x70)).isLt
  rw [show M'.getMem (X.sp + 392#64) = M.getMem (X.at_ 392) from hk 392 (by norm_num), h188] at hbr
  have hz1 : z + 1 < (X.chunk lane).length := by
    by_contra hn
    apply hbr
    have e : (X.chunk lane).length = z + 1 := by omega
    rw [e]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨hL, hseg, hlane, hz1, (hk _ (by norm_num)).trans h88, (hk _ (by norm_num)).trans h90,
    fun j hj => (hk _ (by omega)).trans (hpS j hj), by rw [hk _ (by norm_num), k70]; exact h168,
    (hk _ (by norm_num)).trans h170, (hk _ (by norm_num)).trans h178, by rw [hk _ (by norm_num), k70]; exact h188,
    fun j hj => (hk _ (by omega)).trans (hpT j hj), ?_, ?_, hrow⟩
  · rw [h13, Ctx.at_, Ctx.at_, add_ofNat_ofNat]
    congr 2
  · rw [h11, k70, add_ofNat_ofNat]
    congr 2

/-- **The lane's latch**: the branch at label 1801 not taken (the cursor at the chunk's end). -/
theorem inner_latch (hE : Entry X need ret) (G : Geo X) (hTK : TrKeepT)
    (hI : InnerAt X slot v' t' seg lane z r M) (hF : FrameW (ScratchZ X z) M M') (hc : M'.code = M.code)
    (hr : R .x2 = X.sp ∧ R .x7 = 0x8888888888888888#64 ∧ R .x23 = 0x4444444444444444#64 ∧
      R .x24 = 0x2222222222222222#64 ∧ R .x25 = 0x1111111111111111#64)
    (hbr : M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) + 16#64 =
      M'.getMem (X.sp + 392#64))
    (hv : EAtH M' (X.at_ 0x2f0 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * z))
      (Model.limbs ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane z).getD z 0 +
        scaleOf X.S (Model.eqKernelRust slot) X.first seg lane * X.W.getD (64 * lane + z) 0))) :
    LatchAt X slot v' t' seg lane R M' := by
  obtain ⟨hL, hk, hrow⟩ := inner_common G hTK hI hF hc hr hv
  obtain ⟨hPt, htop', hce⟩ := cursor_facts hE hI
  obtain ⟨-, hseg, hlane, hz, h88, h90, hpS, h168, h170, h178, h188, -, -, -, -⟩ := hI
  have htop : 0x770 ≤ X.top.toNat := by have := G.lo; omega
  have hPl := (M.getMem (X.at_ 0x70)).isLt
  have k70 := hk 0x70 (by norm_num)
  rw [show M'.getMem (X.sp + 392#64) = M.getMem (X.at_ 392) from hk 392 (by norm_num), h188] at hbr
  have hlen : (X.chunk lane).length = z + 1 := by
    have := congrArg BitVec.toNat hbr
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  refine ⟨hL, hseg, hlane, (hk _ (by norm_num)).trans h88, (hk _ (by norm_num)).trans h90,
    fun j hj => (hk _ (by omega)).trans (hpS j hj), by rw [hk _ (by norm_num), k70]; exact h168,
    (hk _ (by norm_num)).trans h170, (hk _ (by norm_num)).trans h178, ?_⟩
  rw [rowLane_succ _ _ _ _ _ _ hlane]
  change EListAtH M' _ ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane (X.chunk lane).length).map _)
  rw [hlen]
  exact hrow

/-- **The row's pair `z` as the last two stores leave it**: the code's words (`row_c0`, `row_c1`) are the row's
position `z` plus `scale * weight`. -/
theorem inner_hv {M7 : MachineState} {v0 v1 : Word}
    (hrow : EListAtH M (X.at_ 752) ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane z).map Model.limbs))
    (htop : 0x770 ≤ X.top.toNat) (hz64 : z < 64) (hk : 64 * lane + z < X.W.length)
    (h0 : v0 = M.getMem (X.at_ (760 + 16 * z) + 18446744073709551608#64) ^^^
      (Model.eMul ((Model.limbs (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)).1,
        (Model.limbs (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)).2)
        ((Model.limbs X.W[64 * lane + z]).1, (Model.limbs X.W[64 * lane + z]).2)).1)
    (h1 : v1 = M.getMem (X.at_ (760 + 16 * z)) ^^^
      (Model.eMul ((Model.limbs (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)).1,
        (Model.limbs (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane)).2)
        ((Model.limbs X.W[64 * lane + z]).1, (Model.limbs X.W[64 * lane + z]).2)).2) :
    EAtH ((M7.setMem (X.at_ (760 + 16 * z) + 18446744073709551608#64) v0).setMem (X.at_ (760 + 16 * z)) v1)
      (X.at_ 0x2f0 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * z))
      (Model.limbs ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane z).getD z 0 +
        scaleOf X.S (Model.eqKernelRust slot) X.first seg lane * X.W.getD (64 * lane + z) 0)) := by
  have r0 : (X.at_ (760 + 16 * z) + 18446744073709551608#64).toNat = X.top.toNat - 0x770 + (752 + 16 * z) := by
    rw [Rv64mc.ProofF.Heap.toNat_neg (k := 8) rfl (by rw [Ctx.at_, fr_toNat htop (by omega)]; omega),
      Ctx.at_, fr_toNat htop (by omega)]
    omega
  have r1 : (X.at_ (760 + 16 * z)).toNat = X.top.toNat - 0x770 + (760 + 16 * z) := by
    rw [Ctx.at_, fr_toNat htop (by omega)]
  have o0 : 0x2f0 + (GenF.Layouts.E.byteSize * z + GenF.Layouts.E.c0) = 752 + 16 * z := by
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0]; omega
  have o1 : 0x2f0 + (GenF.Layouts.E.byteSize * z + GenF.Layouts.E.c1) = 760 + 16 * z := by
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1]; omega
  have e0 : X.at_ 0x2f0 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * z) + BitVec.ofNat 64 GenF.Layouts.E.c0 =
      X.at_ (760 + 16 * z) + 18446744073709551608#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [r0, Ctx.at_, add_ofNat_ofNat, add_ofNat_ofNat, o0, fr_toNat htop (by omega)]
  have e1 : X.at_ 0x2f0 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * z) + BitVec.ofNat 64 GenF.Layouts.E.c1 =
      X.at_ (760 + 16 * z) := by
    rw [Ctx.at_, Ctx.at_, add_ofNat_ofNat, add_ofNat_ofNat, o1]
  have hne : X.at_ (760 + 16 * z) + 18446744073709551608#64 ≠ X.at_ (760 + 16 * z) := by
    intro e
    have := congrArg BitVec.toNat e
    rw [r0, r1] at this
    omega
  have hz' : z < ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane z).map Model.limbs).length := by
    simp [rowInner_length]; omega
  have hr := hrow.2 z hz'
  rw [← e0, ← e1] at hne
  unfold EAtH at hr ⊢
  rw [e0, e1] at hr
  rw [e0, e1, MachineState.getMem_setMem_ne (by rw [← e0, ← e1]; exact hne), MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_eq, h0, h1, hr.1, hr.2]
  simp only [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (by simpa [rowInner_length] using hz64 : z < (rowInner X.S (Model.eqKernelRust slot)
      X.W X.first seg lane z).length), Option.getD_some, ← Model.eMul_eq, ← Model.eAdd_eq]
  exact ⟨rfl, rfl⟩

end Rv64mc.ProofF.Keccak.Open
