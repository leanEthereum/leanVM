/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Head

  **The pass head** (labels 111 to 137), `HeadGoal`: `r = point[k]`, the point's cursor and the pass's length to
  `0x48`, `0x40`, then `Scaler::new(r, len / 2)` into the slot at `0x1e0`, its tag and the half length to `0x50`,
  `0x58` (the half's zero test never taken: `len = 2^(n - k) ≥ 2`). A `Plain` scaler (half below `256`) goes to the
  plain pass's spread (`PlAt`), a `Table` (one fresh block `bT`) to the table loop (`TlAt`, `i = 0`). `Scaler::new`
  stops only without `Room` for its table at `τ + D`, so without `Room` for `multilinearEvalEP` at `τ`.

  ## Main results

  * `HdW`, `hd_keep`, `room_tr`, `head`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Keep
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Table

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH multilinearEvalEP)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerAtH ScalerNewOut scalerP)

/-! ## The head's write set -/

/-- **The pass head's write set**: the stack below the frame, the frame's words `0x40 .. 0x60` and `0x1d8 .. 0x1f8`,
the allocator's static, the heap outside `bO :: live`. -/
def HdW (X : Ctx) (bO : Hole) (x : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < X.sp.toNat) ∨
    (X.sp.toNat + 0x40 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 0x60) ∨
    (X.sp.toNat + 0x1d8 ≤ x.toNat ∧ x.toNat < X.sp.toNat + 0x1f8) ∨
    (X.env.alloc.heap ≤ x.toNat ∧ x.toNat < X.env.alloc.heap + X.env.alloc.statSize) ∨
    (X.env.alloc.bottom ≤ x.toNat ∧ x.toNat < X.env.alloc.top ∧ ¬ Prot (bO :: X.live) [] x.toNat)

variable {X : Ctx} {bO : Hole}

/-- **The head's writes are the entry's.** -/
theorem hdW_wr {need : Nat} {ret : Word} (hE : Entry X need ret)
    (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) {x : Word} (h : HdW X bO x) : X.Wr x := by
  have hs := sp_toNat (X := X) (by omega)
  unfold Ctx.Wr HeapW MayWriteH
  rw [hE.x2]
  rcases h with h | h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, ho, hm⟩ => hp ⟨b, List.mem_cons_of_mem _ hb, ho, hm⟩⟩))

/-- **The frame's kept words** are not written. -/
theorem hdW_fr (hW : WindowsH X.env X.top X.m) (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) (o : Nat)
    (ho : o < 0x40 ∨ (0x60 ≤ o ∧ o < 0x1d8) ∨ (0x1f8 ≤ o ∧ o < 0x260)) : ¬ HdW X bO (X.at_ o) := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have hs := sp_toNat (X := X) (by omega)
  have e : (X.at_ o).toNat = X.top.toNat - 0x260 + o := fr_toNat (X := X) (by omega) (by omega)
  unfold HdW
  rw [e, hs]
  omega

/-- **A word inside a block in use** is not written. -/
theorem hdW_blk {M : MachineState} {g : LHeap} (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) (hA : AllocAt X.env.alloc M g (bO :: X.live)) {b : Hole}
    (hb : b ∈ bO :: X.live) {x : Word} (hm : b.Mem x.toNat) : ¬ HdW X bO x := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  obtain ⟨b1, b2, -⟩ := allocAt_block hA hb
  have hs := sp_toNat (X := X) (by omega)
  have hm' := hm
  simp only [Hole.Mem, Hole.stop] at hm'
  rintro (h | h | h | h | ⟨-, -, h⟩)
  · omega
  · omega
  · omega
  · omega
  · exact h ⟨b, hb, List.not_mem_nil, hm⟩

/-- **The head's frame keeps the cut's words**: the saves, the slices, the prologue's words, the copy. -/
theorem hd_keep {need : Nat} {ret : Word} {r r' : Reg → Word} {M M' : MachineState} {g : LHeap}
    {xs : List (Word × Word)} (hE : Entry X need ret) (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) (hFr : Fr X r M) (hIn : In X M) (hFix : Fix X bO M)
    (hOb : Ob X bO) (hel : EListAtH M (pw bO) xs) (hxs : xs.length ≤ X.t)
    (hA : AllocAt X.env.alloc M g (bO :: X.live)) (hf : FrameW (HdW X bO) M M') (h2 : r' .x2 = X.sp)
    (hst : X.env.Static M') (hcd : M'.code = X.m.code) :
    Fr X r' M' ∧ In X M' ∧ Fix X bO M' ∧ EListAtH M' (pw bO) xs := by
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have htop : 0x260 ≤ X.top.toNat := by omega
  have hk : ∀ o, (o < 0x40 ∨ (0x60 ≤ o ∧ o < 0x1d8) ∨ (0x1f8 ≤ o ∧ o < 0x260)) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hf _ (hdW_fr hW hsl o ho)
  refine ⟨Fr.keep hFr hf (fun a h => hdW_wr hE hsl h) (fun o h1 h3 => hk o (by omega)) h2 hst hcd,
    In.keep hE hIn hf (fun a h => hdW_wr hE hsl h), Fix.keep hFix fun o ho => hk o (by omega), ?_⟩
  exact elist_frame hel hf fun a h1 h3 =>
    hdW_blk hW hsl hA List.mem_cons_self (ob_mem hOb (by omega) h1 (by omega))

/-! ## The budget -/

/-- **`Scaler::new`'s stop is `multilinear_eval`'s**: its peak at `τ + D` is within `multilinearEvalEP` at `τ`, since
a table pass's half length is at most the first's. -/
theorem room_tr {ae : AllocEnv} {τ n k : Nat} (hk : k < n) (hn : n < 64)
    (h : Room ae τ (multilinearEvalEP (2 ^ n) n)) :
    Room ae (τ + alignSize (GenF.Layouts.E.byteSize * 2 ^ n))
      (if 256 ≤ 2 ^ (n - k - 1) then alignSize (16 * 1408) else 0) := by
  have hle : 2 ^ (n - k - 1) ≤ 2 ^ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide), ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold Room multilinearEvalEP at *
  simp only [hn, true_and, ↓reduceIte, GenF.Layouts.E.byteSize] at h ⊢
  by_cases h256 : 256 ≤ 2 ^ (n - k - 1)
  · have h2 : 256 ≤ 2 ^ n / 2 := le_trans h256 hle
    simp only [h256, h2, ↓reduceIte] at h ⊢
    omega
  · simp only [h256, ↓reduceIte] at h ⊢
    split_ifs at h <;> omega

/-! ## Words -/

theorem shr1 {n k : Nat} (hk : k < n) (hn : n < 64) :
    BitVec.ofNat 64 (2 ^ (n - k)) >>> 1 = BitVec.ofNat 64 (2 ^ (n - k - 1)) := by
  have h1 : 2 ^ (n - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 := pow_half (n := n) hk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  omega

theorem shl1 (a : Nat) : BitVec.ofNat 64 a <<< 1 = BitVec.ofNat 64 (2 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [pow_one]
  omega

theorem even_up {n k : Nat} (hk : k < n) (hn : n < 64) :
    (BitVec.ofNat 64 (2 ^ (n - k)) + 1#64) >>> 1 <<< 1 = BitVec.ofNat 64 (2 ^ (n - k)) := by
  have h1 : 2 ^ (n - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 := pow_half (n := n) hk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt h1]
  omega

/-! ## The call -/

/-- The memory at `Scaler::new`'s call: the point's cursor and the pass's length at `0x48`, `0x40`. -/
def hd0 (X : Ctx) (M : MachineState) (k : Nat) : MachineState :=
  (M.setMem (X.sp + 72#64) (X.regs .x13 + BitVec.ofNat 64 (16 * k))).setMem (X.sp + 64#64)
    (BitVec.ofNat 64 (2 ^ (X.n - k)))

/-- The frame's words `0x40 .. 0x60`. -/
def W3 (X : Ctx) (a : Word) : Prop := X.sp.toNat + 0x40 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x60

theorem hd0_w3 (htop : 0x260 ≤ X.top.toNat) {M : MachineState} {k : Nat} : FrameW (W3 X) M (hd0 X M k) := by
  unfold hd0
  refine ((FrameW.refl _ _).setMem ?_).setMem ?_ <;>
    exact (by unfold W3; rw [← Ctx.at_, at_toNat htop (by norm_num)]; omega)

theorem hd0_frame (htop : 0x260 ≤ X.top.toNat) {M : MachineState} {k : Nat} : FrameW (HdW X bO) M (hd0 X M k) :=
  (hd0_w3 htop).mono fun _ h => .inr (.inl h)

/-- The callee's write set is the head's. -/
theorem hdW_call {R : Reg → Word} {M : MachineState} (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat)
    (h2 : R .x2 = X.sp) (h10 : R .x10 = X.sp + 480#64) {a : Word}
    (h : HeapW X.env (bO :: X.live) [] ScalerNewOut R M a) : HdW X bO a := by
  have hs := sp_toNat (X := X) (by omega)
  have e : (X.sp + 480#64).toNat = X.sp.toNat + 480 := by rw [fr_toNat (by omega) (by norm_num)]; omega
  unfold HeapW MayWriteH at h
  rw [h2] at h
  rcases h with h | h | h | h
  · exact .inl h
  · unfold ScalerNewOut at h
    rw [h10, e] at h
    exact .inr (.inr (.inl ⟨by omega, by simp only [GenF.Layouts.Scaler.byteSize] at h; omega⟩))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- **After the call**: the head's frame since the cut, and the two words stored before it. -/
theorem after_call {R : Reg → Word} {M m1 : MachineState} {k : Nat} (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) (h2 : R .x2 = X.sp) (h10 : R .x10 = X.sp + 480#64)
    (hf : FrameW (HeapW X.env (bO :: X.live) [] ScalerNewOut R (hd0 X M k)) (hd0 X M k) m1) :
    FrameW (HdW X bO) M m1 ∧ m1.getMem (X.at_ 0x40) = BitVec.ofNat 64 (2 ^ (X.n - k)) ∧
      m1.getMem (X.at_ 0x48) = X.regs .x13 + BitVec.ofNat 64 (16 * k) := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have htop : 0x260 ≤ X.top.toNat := by omega
  have hs := sp_toNat (X := X) htop
  have hF : FrameW (HdW X bO) (hd0 X M k) m1 := fun a ha => hf a fun h => ha (hdW_call hsl h2 h10 h)
  have e480 : (X.sp + 480#64).toNat = X.sp.toNat + 480 := at_toNat htop (o := 480) (by norm_num)
  have hnc : ∀ o, 0x40 ≤ o → o < 0x60 →
      ¬ HeapW X.env (bO :: X.live) [] ScalerNewOut R (hd0 X M k) (X.at_ o) := by
    intro o h1 h3 h
    have e := at_toNat (X := X) htop (o := o) (by omega)
    unfold HeapW MayWriteH ScalerNewOut at h
    rw [h2, h10, e, e480] at h
    simp only [GenF.Layouts.Scaler.byteSize] at h
    omega
  refine ⟨(hd0_frame htop).trans hF fun a h => h, ?_, ?_⟩
  · rw [hf _ (hnc 0x40 (by norm_num) (by norm_num))]
    exact MachineState.getMem_setMem_eq
  · rw [hf _ (hnc 0x48 (by norm_num) (by norm_num))]
    unfold hd0
    rw [MachineState.getMem_setMem_ne (show X.at_ 0x48 ≠ X.sp + 64#64 from
      at_ne htop (by decide) (by norm_num) (by norm_num))]
    exact MachineState.getMem_setMem_eq

/-- The words stored after the call: `0x50 .. 0x60` and `0x1d8`. -/
def W4 (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x50 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x60) ∨
    (X.sp.toNat + 0x1d8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1e0)

theorem w4_at (htop : 0x260 ≤ X.top.toNat) {o : Nat}
    (ho : (0x50 ≤ o ∧ o < 0x60) ∨ (0x1d8 ≤ o ∧ o < 0x1e0)) : W4 X (X.at_ o) := by
  unfold W4; rw [at_toNat htop (by omega)]; omega

theorem w4_not (htop : 0x260 ≤ X.top.toNat) {o : Nat} (ho : o < 0x50 ∨ (0x60 ≤ o ∧ o < 0x1d8) ∨ 0x1e0 ≤ o)
    (ho' : o < 0x260) : ¬ W4 X (X.at_ o) := by
  unfold W4; rw [at_toNat htop ho']; omega

/-- **After the stores that follow the call**: the cut's words, the allocator, the frame's other words. -/
theorem tail_keep {need : Nat} {ret : Word} {r : Reg → Word} {M m1 M' : MachineState} {g h' : LHeap}
    {lv' : List Hole} {xs : List (Word × Word)} (hE : Entry X need ret) (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) (hFr : Fr X r M) (hIn : In X M) (hFix : Fix X bO M)
    (hOb : Ob X bO) (hel : EListAtH M (pw bO) xs) (hxs : xs.length ≤ X.t)
    (hA : AllocAt X.env.alloc M g (bO :: X.live)) (hF1 : FrameW (HdW X bO) M m1) (hst1 : X.env.Static m1)
    (hA1 : AllocAt X.env.alloc m1 h' lv') (hF2 : FrameW (W4 X) m1 M') (hcd : M'.code = X.m.code) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → Fr X r' M') ∧ In X M' ∧ Fix X bO M' ∧ EListAtH M' (pw bO) xs ∧
      AllocAt X.env.alloc M' h' lv' ∧
      ∀ o, (o < 0x50 ∨ (0x60 ≤ o ∧ o < 0x1d8) ∨ 0x1e0 ≤ o) → o < 0x260 →
        M'.getMem (X.at_ o) = m1.getMem (X.at_ o) := by
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hlay := X.env.layout
  have htop : 0x260 ≤ X.top.toNat := by omega
  have hs := sp_toNat (X := X) htop
  have hF : FrameW (HdW X bO) M M' := hF1.trans hF2 fun a h => by
    unfold W4 at h
    exact h.elim (fun h => .inr (.inl ⟨by omega, h.2⟩)) fun h => .inr (.inr (.inl ⟨h.1, by omega⟩))
  have hst : X.env.Static M' := EnvH.static_frameW hst1 hF2 fun a h => .inr (by unfold W4 at h; omega)
  obtain ⟨-, k2, k3, k4⟩ := hd_keep (r' := fun _ => X.sp) hE hW hsl hFr hIn hFix hOb hel hxs hA hF rfl hst hcd
  exact ⟨fun r' h2 => (hd_keep hE hW hsl hFr hIn hFix hOb hel hxs hA hF h2 hst hcd).1, k2, k3, k4,
    Rv64mc.ProofF.Heap.allocAt_keep hA1 hF2 fun a h => by unfold W4 at h; omega,
    fun o ho ho' => hF2 _ (w4_not htop ho ho')⟩

/-! ## The part -/

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
  {nN nM need : Nat}

-- the executor's run through `Scaler::new` and both arms
set_option maxHeartbeats 390000 in
set_option rv_sym.heap true in
theorem head : HeadGoal env p i L nN nM need := by
  intro X Q ret rest bO k r M he F hE hst hH kT kP
  obtain ⟨hFr, hIn, hSz, hFix, hOb, hk, h20, h24, hel, g, hA, hhi⟩ := hH
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hlay := X.env.layout
  have hroom := F.roomN
  rw [← he] at hroom
  have hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat := by omega
  have hs := sp_toNat (X := X) htop
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have hn := hSz.1
  have hkl : k < X.pt.length := hk
  have hP : 2 ^ (X.n - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hph := pow_half (n := X.n) hk
  have eh := shr1 hk hn
  have th : (BitVec.ofNat 64 (2 ^ (X.n - k - 1))).toNat = 2 ^ (X.n - k - 1) := by
    rw [BitVec.toNat_ofNat]; omega
  have h0 : ∀ w : Word, w + BitVec.ofNat 64 0 = w := fun w => BitVec.add_zero w
  have hpt := hIn.2.2.1.2 k (by simpa using hkl)
  simp only [List.getElem_map, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, h0] at hpt
  have hgd : X.pt.getD k 0 = X.pt[k] := by simp [hkl]
  have hne := (hIn.2.ne hkl).2.2
  rw [hE.x2] at hne
  have hpe := hIn.2.toNat_elem hkl 8 (by omega)
  have hc0 : (hd0 X M k).code = X.m.code := by unfold hd0; simp only [MachineState.code_setMem]; exact hcode
  have hA0 : AllocAt X.env.alloc (hd0 X M k) g (bO :: X.live) :=
    Rv64mc.ProofF.Heap.allocAt_keep hA (hd0_w3 htop) fun a h => by unfold W3 at h; omega
  have hel' : ((curAt X.mle X.pt k).map Model.limbs).length ≤ X.t := by
    rw [List.length_map, curAt_length hSz hk.le, hSz.2]; exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold AtO at kT kP ⊢
  have hR := And.intro h2 (And.intro h20 h24)
  rv_introT hR
  rv_symTH hp stop [276, 322, 1892] with [hL]
    using [he ▸ F.hN (X.pt.getD k 0) (bO :: X.live) [] (X.τ + X.D)]
  · have := hIn.2.win hkl 0 (by omega); rwa [h0] at this
  · have := hIn.2.al hkl 0 (.inl rfl); rwa [h0] at this
  · exact hIn.2.win hkl 8 (by omega)
  · exact hIn.2.al hkl 8 (.inr rfl)
  · rw [hgd]; exact hpt.1
  · rw [hgd]; exact hpt.2
  · exact ⟨g, hA0, by simp, hhi⟩
  -- `Scaler::new`'s stop
  · intro fr st r' m' hS hacc
    refine hst fr st r' m' ⟨hS.1, fun hR => hS.2 ?_⟩ hacc
    show Room _ _ (if 256 ≤ (BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1).toNat then _ else 0)
    rw [eh, th]
    have := room_tr (ae := X.env.alloc) (τ := X.τ) hk hn (by rw [← hSz.2]; exact hR)
    rwa [← hSz.2] at this
  -- label 123: the half is not zero
  · exfalso
    rw [eh] at hc
    have := congrArg BitVec.toNat hc
    rw [th] at this
    simp at this
  -- label 134 taken: a `Plain` scaler
  · obtain ⟨h', live', hA1, hPR, bufs, hlv, hfr, hSc⟩ := hret1_16
    change ScalerAtH m1 (X.at_ 0x1e0) (Model.Scaler.new (X.pt.getD k 0)
      (BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1).toNat) bufs at hSc
    change PostRel (bO :: X.live) [] (X.τ + X.D) (if 256 ≤ (BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1).toNat
      then alignSize (16 * 1408) else 0) live' at hPR
    rw [eh, th] at hSc hPR
    obtain ⟨hF1, m40, m48⟩ := after_call (k := k) hwin hsl rfl rfl hret1_14
    have hhi' := ExtendClaims.hi_after hA0 hhi hA1 hPR
    by_cases h256 : 256 ≤ 2 ^ (X.n - k - 1)
    · exfalso
      simp only [Model.Scaler.new, h256, ↓reduceIte, ScalerAtH, EVecAtH, PVecAtH] at hSc
      obtain ⟨cap, -, hcap, -, -, hend, -, -⟩ := VecAtH.header hSc
      simp only [Ctx.at_, GenF.Layouts.Scaler.Table.f0, GenF.Layouts.Vec.cap, h0,
        GenF.Layouts.E.byteSize] at hcap hend
      have := congrArg BitVec.toNat (hcap.symm.trans hc)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    · simp only [Model.Scaler.new, h256, ↓reduceIte, ScalerAtH] at hSc
      obtain ⟨rfl, -, hr⟩ := hSc
      simp only [EAtH, Ctx.at_, GenF.Layouts.Scaler.Plain.f0, GenF.Layouts.E.c0, GenF.Layouts.E.c1,
        BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hr
      simp only [h256, ↓reduceIte, Nat.add_zero] at hhi'
      rw [hlv, List.nil_append] at hA1
      have hF2 : FrameW (W4 X) m1 ((m1.setMem (X.sp + 80#64) (m1.getMem (X.sp + 480#64))).setMem (X.sp + 88#64)
          (BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1)) :=
        ((FrameW.refl _ _).setMem (w4_at htop (o := 0x50) (by omega))).setMem (w4_at htop (o := 0x58) (by omega))
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := tail_keep hE hwin hsl hFr hIn hFix hOb hel hel' hA hF1 hret1_15 hA1 hF2
        (by simp only [MachineState.code_setMem]; exact hret1_17.trans hc0)
      refine kP _ _ ⟨⟨k1 _ rfl, k2, hSz, k3, hOb, hk,
        (k6 0x40 (by omega) (by omega)).trans m40, (k6 0x48 (by omega) (by omega)).trans m48, ?_, k4⟩, by omega,
        ?_, hr.1, hr.2, ?_, ?_, h', k5, hhi'⟩
      · rw [← eh]; exact MachineState.getMem_setMem_eq
      · show MachineState.getMem _ (X.sp + 80#64) = _
        rw [MachineState.getMem_setMem_ne (show X.sp + 80#64 ≠ X.sp + 88#64 from
          at_ne htop (o := 0x50) (o' := 0x58) (by decide) (by norm_num) (by norm_num)), MachineState.getMem_setMem_eq]
        exact hc
      · show BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1 <<< 1 = _
        rw [eh, shl1]
      · show (m1.getMem (X.sp + 64#64) + 1#64) >>> 1 <<< 1 = _
        rw [show m1.getMem (X.sp + 64#64) = _ from m40, even_up hk hn]
  -- label 134 not taken: a `Table`
  · obtain ⟨h', live', hA1, hPR, bufs, hlv, hfr, hSc⟩ := hret1_16
    change ScalerAtH m1 (X.at_ 0x1e0) (Model.Scaler.new (X.pt.getD k 0)
      (BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1).toNat) bufs at hSc
    rw [eh, th] at hSc
    obtain ⟨hF1, m40, m48⟩ := after_call (k := k) hwin hsl rfl rfl hret1_14
    by_cases h256 : 256 ≤ 2 ^ (X.n - k - 1)
    · simp only [Model.Scaler.new, h256, ↓reduceIte, ScalerAtH] at hSc
      have hSc' := hSc
      unfold EVecAtH PVecAtH at hSc'
      obtain ⟨cap, -, hcap, hle, hlt, -, -, -⟩ := VecAtH.header hSc'
      obtain ⟨buf, hbuf, rfl⟩ := PVecAtH.blocks hSc
      rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hbuf
      rw [ScalerNew.scaledNewE_length] at hle
      rcases hbuf with ⟨hz, -⟩ | ⟨-, bT, rfl, -, -⟩
      · simp only [GenF.Layouts.E.byteSize] at hz; omega
      have hbT : bT ∈ live' := by rw [hlv]; simp
      obtain ⟨b1, b2, -⟩ := allocAt_block hA1 hbT
      have hF2 : FrameW (W4 X) m1 (((m1.setMem (X.sp + 80#64) (m1.getMem (X.sp + 480#64))).setMem (X.sp + 88#64)
          (BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1)).setMem (X.sp + 472#64) 0#64) :=
        (((FrameW.refl _ _).setMem (w4_at htop (o := 0x50) (by omega))).setMem
          (w4_at htop (o := 0x58) (by omega))).setMem (w4_at htop (o := 0x1d8) (by omega))
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := tail_keep hE hwin hsl hFr hIn hFix hOb hel hel' hA hF1 hret1_15 hA1 hF2
        (by simp only [MachineState.code_setMem]; exact hret1_17.trans hc0)
      have hScf : ScalerAtH (((m1.setMem (X.sp + 80#64) (m1.getMem (X.sp + 480#64))).setMem (X.sp + 88#64)
          (BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1)).setMem (X.sp + 472#64) 0#64) (X.at_ 0x1e0)
          (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] := by
        simp only [ScalerAtH]
        refine EVecAtH.keep hSc hF2 ⟨?_, ?_, ?_⟩ ?_
        · simp only [GenF.Layouts.Scaler.Table.f0, GenF.Layouts.Vec.cap, h0]
          exact w4_not htop (by omega) (by omega)
        · simp only [Ctx.at_, GenF.Layouts.Scaler.Table.f0, GenF.Layouts.Vec.ptr, h0, BitVec.add_assoc,
            BitVec.ofNat_add_ofNat]
          exact w4_not (o := 0x1e8) htop (by omega) (by omega)
        · simp only [Ctx.at_, GenF.Layouts.Scaler.Table.f0, GenF.Layouts.Vec.len, h0, BitVec.add_assoc,
            BitVec.ofNat_add_ofNat]
          exact w4_not (o := 0x1f0) htop (by omega) (by omega)
        · intro b hb x h1 h3
          simp only [List.mem_singleton] at hb
          subst hb
          unfold W4
          omega
      have hnot : bT ∉ bO :: X.live := (hfr bT (by simp)).resolve_right (by simp)
      have hst0 : stepAt X.mle X.pt k 0 = curAt X.mle X.pt k := rfl
      rw [hlv] at k5
      have e18 : m1.getMem (X.sp + 24#64) = pw bO + 16#64 :=
        (hF1 _ (hdW_fr hwin hsl 0x18 (by omega))).trans hFix.2.2.2.1
      have e20 : m1.getMem (X.sp + 32#64) = pw bO + 8#64 :=
        (hF1 _ (hdW_fr hwin hsl 0x20 (by omega))).trans hFix.2.2.2.2.1
      refine kT bT _ _ ⟨⟨k1 _ rfl, k2, hSz, k3, hOb, hk, (k6 0x40 (by omega) (by omega)).trans m40,
        (k6 0x48 (by omega) (by omega)).trans m48, ?_, by rw [hst0]; exact k4⟩, h256, Nat.two_pow_pos _, hScf,
        ?_, (k6 0x1e8 (by omega) (by omega)).symm, (k6 0x1f0 (by omega) (by omega)).symm, ?_, ?_,
        MachineState.getMem_setMem_eq, e20, e18, hnot, h', k5⟩
      · show MachineState.getMem _ (X.sp + 88#64) = _
        rw [MachineState.getMem_setMem_ne (show X.sp + 88#64 ≠ X.sp + 472#64 from
          at_ne htop (o := 0x58) (o' := 0x1d8) (by decide) (by norm_num) (by norm_num)),
          MachineState.getMem_setMem_eq, eh]
      · show MachineState.getMem _ (X.sp + 80#64) = MachineState.getMem _ (X.sp + 480#64)
        rw [MachineState.getMem_setMem_ne (show X.sp + 80#64 ≠ X.sp + 472#64 from
            at_ne htop (o := 0x50) (o' := 0x1d8) (by decide) (by norm_num) (by norm_num)),
          MachineState.getMem_setMem_ne (show X.sp + 80#64 ≠ X.sp + 88#64 from
            at_ne htop (o := 0x50) (o' := 0x58) (by decide) (by norm_num) (by norm_num)),
          MachineState.getMem_setMem_eq]
        exact (k6 0x1e0 (by omega) (by omega)).symm
      · show BitVec.ofNat 64 (2 ^ (X.n - k)) >>> 1 <<< 1 = _
        rw [eh, shl1]
      · show (m1.getMem (X.sp + 64#64) + 1#64) >>> 1 <<< 1 = _
        rw [show m1.getMem (X.sp + 64#64) = _ from m40, even_up hk hn]
    · exfalso
      simp only [Model.Scaler.new, h256, ↓reduceIte, ScalerAtH] at hSc
      obtain ⟨-, htag, -⟩ := hSc
      simp only [Ctx.at_, GenF.Layouts.Scaler.tagOffset, h0] at htag
      exact hc htag

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/-- info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.head
