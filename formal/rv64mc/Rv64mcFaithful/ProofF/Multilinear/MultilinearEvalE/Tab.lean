/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Tab

  **The table loop** (labels 138 to 160, then 946 to 958 after the last step), `TabGoal`: one step
  `cur[i] = cur[2i] + Scaled::mul(table, cur[2i] + cur[2i + 1])`, `0x1d8 += 2`; after the last step the table's
  capacity is positive, so `deallocate(ALLOCATOR + 8, ptr, 8, cap << 4)` frees `bT` and `used -= size`, to the latch
  with the copy `curAt (k + 1)` and the allocator's top back within `τ + D`.

  ## Main results

  * `PW`, `Pass.keep`, `elist_take`, `stepAt_succ`, `step_post`, `free`, `tab`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Head
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerAtH scaledNewList scaledNewList_limbs scaledNewList_length)
open Rv64mc.ProofF.Alloc.Hyps (DeallocW DeallocPost)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Heap (toNat_neg allocAt_keep' hole_free)

/-! ## What a step or the free may change -/

/-- **The words a step or the free may change**: the stack below the frame, the loop's index at `0x1d8`, the
allocator's static, heap words in no block of the entry's live set. -/
def PW (X : Ctx) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
    (X.sp.toNat + 0x1d8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1e0) ∨
    (X.env.alloc.heap ≤ a.toNat ∧ a.toNat < X.env.alloc.heap + X.env.alloc.statSize) ∨
    (X.env.alloc.bottom ≤ a.toNat ∧ a.toNat < X.env.alloc.top ∧ ∀ c ∈ X.live, ¬ c.Mem a.toNat)

/-- **The words a step writes**: the stack below the frame (`Scaled::mul`'s), the copy's elements, the index. -/
def Rg (X : Ctx) (bO : Hole) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
    (bO.addr ≤ a.toNat ∧ a.toNat < bO.addr + 16 * X.t) ∨
    (X.sp.toNat + 0x1d8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x1e0)

variable {X : Ctx} {bO : Hole}

theorem pw_wr {need : Nat} {ret : Word} (hE : Entry X need ret)
    (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) {a : Word} (h : PW X a) : X.Wr a := by
  have hs := sp_toNat (X := X) (by omega)
  unfold Ctx.Wr HeapW MayWriteH
  rw [hE.x2]
  rcases h with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 b hb hm⟩))

/-- **`Pass` but the copy's elements is kept** under a change in `PW`, with `sp` in the new registers and the new
elements given. -/
theorem Pass.keep {need : Nat} {ret : Word} (hE : Entry X need ret) (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat) {k : Nat} {xs ys : List E} {r r' : Reg → Word}
    {M M' : MachineState} (hP : Pass X bO k xs r M) (hF : FrameW (PW X) M M') (hc : M'.code = X.m.code)
    (hst : X.env.Static M') (h2 : r' .x2 = X.sp) (hel : EListAtH M' (pw bO) (ys.map Model.limbs)) :
    Pass X bO k ys r' M' := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have htop : 0x260 ≤ X.top.toNat := by omega
  have hs := sp_toNat (X := X) htop
  obtain ⟨hFr, hIn, hSz, hFix, hOb, hk, h40, h48, h58, -⟩ := hP
  have kA : ∀ o, (o < 0x1d8 ∨ 0x1e0 ≤ o) → o < 0x260 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho ho' => hF _ fun h => by unfold PW at h; rw [at_toNat htop ho'] at h; omega
  exact ⟨Fr.keep hFr hF (fun a h => pw_wr hE hsl h) (fun o h1 h3 => kA o (by omega) h3) h2 hst hc,
    In.keep hE hIn hF fun a h => pw_wr hE hsl h, hSz, Fix.keep hFix fun o ho => kA o (by omega) (by omega), hOb, hk,
    (kA _ (by omega) (by omega)).trans h40, (kA _ (by omega) (by omega)).trans h48,
    (kA _ (by omega) (by omega)).trans h58, hel⟩

/-- **A step's writes are in `PW`**: the copy is a block in use, so in no block of the entry's. -/
theorem rg_pw (hOb : Ob X bO) {M : MachineState} {h : LHeap} {lv : List Hole}
    (hA : AllocAt X.env.alloc M h lv) (hbO : bO ∈ lv) (hlv : ∀ c ∈ X.live, c ∈ lv) :
    ∀ a, Rg X bO a → PW X a := by
  rintro a (ha | ⟨h1, h2⟩ | ha)
  · exact .inl ha
  · have hsz := le_alignSize (GenF.Layouts.E.byteSize * X.t)
    obtain ⟨o1, o2, -, -, o5, o6⟩ := hOb
    simp only [Ctx.D, GenF.Layouts.E.byteSize] at o1 o6 hsz
    refine .inr (.inr (.inr ⟨by omega, by omega, fun c hc hm => o2 ?_⟩))
    have := Canon.eq_of_mem hA.1.2.2.1 (List.mem_append_right _ (hlv c hc))
      (List.mem_append_right _ hbO) hm (x := a.toNat) (e := bO) ⟨h1, by simp only [Hole.stop]; omega⟩
    exact this ▸ hc
  · exact .inr (.inl ha)

/-! ## Lists in memory -/

theorem elist_keep {M M' : MachineState} {p : Word} {xs : List (Word × Word)} (h : EListAtH M p xs)
    (hk : ∀ a : Word, p.toNat ≤ a.toNat → a.toNat < p.toNat + 16 * xs.length → M'.getMem a = M.getMem a) :
    EListAtH M' p xs := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  refine ⟨h.1, fun k hk' => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk'
  have h1 := h.1
  simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, h64] at h1 e0 e1 ⊢
  refine ⟨(hk _ ?_ ?_).trans e0, (hk _ ?_ ?_).trans e1⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64] <;> omega

/-- **One element written**: its two limbs stored at `p + 16 idx` and `p + 16 idx + 8`. -/
theorem elist_set {M : MachineState} {p a0 a1 : Word} {xs : List (Word × Word)} {idx : Nat} (e : Word × Word)
    (h : EListAtH M p xs) (hi : idx < xs.length) (h0 : a0.toNat = p.toNat + 16 * idx)
    (h1 : a1.toNat = p.toNat + 16 * idx + 8) :
    EListAtH ((M.setMem a0 e.1).setMem a1 e.2) p (xs.set idx e) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨hb, hel⟩ := h
  simp only [GenF.Layouts.E.byteSize, h64] at hb
  refine ⟨by rw [List.length_set]; simpa only [GenF.Layouts.E.byteSize, h64] using hb, fun k hk => ?_⟩
  rw [List.length_set] at hk
  have q0 : (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.E.c0).toNat =
      p.toNat + 16 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, h64]; omega
  have q1 : (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat =
      p.toNat + 16 * k + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, h64]; omega
  obtain ⟨e0, e1⟩ := hel k hk
  unfold EAtH
  by_cases hki : k = idx
  · subst hki
    rw [List.getElem_set_self, BitVec.eq_of_toNat_eq (q0.trans h0.symm), BitVec.eq_of_toNat_eq (q1.trans h1.symm),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩
  · rw [List.getElem_set_ne (Ne.symm hki),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q0, h1]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q0, h0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q1, h1]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q1, h0]; omega))]
    exact ⟨e0, e1⟩

/-- **A list's prefix** in memory. -/
theorem elist_take {M : MachineState} {p : Word} {xs : List (Word × Word)} (h : EListAtH M p xs) (n : Nat) :
    EListAtH M p (xs.take n) := by
  have h1 := h.1
  have := Nat.min_le_right n xs.length
  simp only [GenF.Layouts.E.byteSize] at h1
  refine ⟨by rw [List.length_take]; simp only [GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  rw [List.length_take] at hk
  rw [List.getElem_take]
  exact h.2 k (by omega)

/-! ## The Model's steps -/

theorem stepAt_succ (mle pt : List E) (k j : Nat) :
    stepAt mle pt k (j + 1) =
      Model.mleStep (Model.Scaler.new (pt.getD k 0) ((curAt mle pt k).length / 2)) (stepAt mle pt k j) j := by
  unfold stepAt
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **A step on limbs**: element `j` becomes `cur[2j] + (cur[2j] + cur[2j + 1]) · r`, the product as the table's. -/
theorem step_limbs (r : E) (u : Nat) (xs : List E) {j : Nat} (hj : 2 * j + 1 < xs.length) :
    (Model.mleStep (Model.Scaler.new r u) xs j).map Model.limbs =
      (xs.map Model.limbs).set j
        (Model.eAdd (Model.limbs xs[2 * j])
          (Model.scaledMul ((scaledNewList r).map Model.limbs)
            (Model.eAdd (Model.limbs xs[2 * j]) (Model.limbs xs[2 * j + 1])))) := by
  have e : Model.scaledMul ((scaledNewList r).map Model.limbs)
      (Model.eAdd (Model.limbs xs[2 * j]) (Model.limbs xs[2 * j + 1])) =
      Model.limbs ((xs[2 * j] + xs[2 * j + 1]) * r) := by
    rw [scaledNewList_limbs, Model.eAdd_eq, ← Model.scaledMulE_eq r, Model.scaledMulE, Model.limbs_ofLimbsW]
  unfold Model.mleStep
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj, List.map_set, Model.Scaler.mul_new, e,
    Model.eAdd_eq]

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
  {nN nM need : Nat} {ret : Word}

/-! ## A step -/

/-- **A step's addresses**: element `j` at `s8 - 8`, `s8`, elements `2j`, `2j + 1` at `s10 - 16 .. s10 + 8`, all in
the copy, inside the heap. -/
theorem tl_addrs (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {bT : Hole} {k j : Nat} {r : Reg → Word}
    {M : MachineState} (hT : TlAt X bO bT k j r M) :
    (r .x24 + 18446744073709551608#64).toNat = bO.addr + 16 * j ∧ (r .x24).toNat = bO.addr + 16 * j + 8 ∧
      (r .x26 + 18446744073709551600#64).toNat = bO.addr + 16 * (2 * j) ∧
      (r .x26 + 18446744073709551608#64).toNat = bO.addr + 16 * (2 * j) + 8 ∧
      (r .x26).toNat = bO.addr + 16 * (2 * j + 1) ∧ (r .x26 + 8#64).toNat = bO.addr + 16 * (2 * j + 1) + 8 ∧
      (pw bO).toNat = bO.addr ∧ 0x10000000 ≤ bO.addr ∧ bO.addr % 8 = 0 ∧
      bO.addr + 16 * X.t ≤ X.env.alloc.top ∧ X.env.alloc.top ≤ 0x78000000 ∧ 2 * j + 2 ≤ 2 ^ (X.n - k) ∧
      2 ^ (X.n - k) ≤ X.t := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨hP, -, hj, -, -, -, -, -, -, -, h24, h26, -⟩ := hT
  obtain ⟨-, -, hSz, -, hOb, hk, -⟩ := hP
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  obtain ⟨-, -, -, o4, o5, o6⟩ := hOb
  simp only [GenF.Layouts.E.byteSize] at o6
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  have hph := pow_half (n := X.n) hk
  have hle : 2 ^ (X.n - k) ≤ X.t := by rw [hSz.2]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx24 : (r .x24).toNat = bO.addr + 16 * j + 8 := by
    rw [h24]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega
  have hx26 : (r .x26).toNat = bO.addr + 16 * (2 * j + 1) := by
    rw [h26]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega
  refine ⟨by rw [toNat_neg (k := 8) (by decide) (by omega), hx24]; omega, hx24,
    by rw [toNat_neg (k := 16) (by decide) (by omega), hx26]; omega,
    by rw [toNat_neg (k := 8) (by decide) (by omega), hx26]; omega, hx26, ?_, hpw, by omega, o4, o6, by omega,
    by omega, hle⟩
  rw [BitVec.toNat_add, hx26]; simp only [BitVec.toNat_ofNat, h64]; omega

/-- The table's product of `cur[2j] + cur[2j + 1]`, read at `s10 - 16 .. s10 + 8`. -/
def prodOf (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Word × Word :=
  Model.scaledMul ((scaledNewList (X.pt.getD k 0)).map Model.limbs)
    (M.getMem (r .x26) ^^^ M.getMem (r .x26 + 18446744073709551600#64),
      M.getMem (r .x26 + 8#64) ^^^ M.getMem (r .x26 + 18446744073709551608#64))

/-- The memory after a step's stores from `m1`: element `j`'s limbs at `a - 8`, `a`, then `0x1d8 += 2`. -/
def stMem (X : Ctx) (m1 : MachineState) (a w1 w2 : Word) : MachineState :=
  ((m1.setMem (a + 18446744073709551608#64) w1).setMem a w2).setMem (X.sp + 472#64)
    (((m1.setMem (a + 18446744073709551608#64) w1).setMem a w2).getMem (X.sp + 472#64) + 2#64)

/-- **What a step keeps of `TlAt`**, its cursors aside. -/
def Post (X : Ctx) (bO bT : Hole) (k j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (stepAt X.mle X.pt k j) r M ∧
    ScalerAtH M (X.at_ 0x1e0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] ∧
    M.getMem (X.at_ 0x50) = M.getMem (X.at_ 0x1e0) ∧ r .x18 = M.getMem (X.at_ 0x1e8) ∧
    r .x25 = M.getMem (X.at_ 0x1f0) ∧ M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 (2 * j) ∧
    ∃ h, AllocAt X.env.alloc M h (bT :: bO :: X.live)

/-- **The index after a step**, as the loop's test reads it. -/
theorem idx_val (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {bT : Hole} {k j : Nat} {r : Reg → Word}
    {M m1 : MachineState} (hT : TlAt X bO bT k j r M)
    (hm1 : ∀ a, ¬ StackW env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) {w1 w2 : Word} :
    ((m1.setMem (r .x24 + 18446744073709551608#64) w1).setMem (r .x24) w2).getMem (X.sp + 472#64) + 2#64 =
      BitVec.ofNat 64 (2 * (j + 1)) := by
  obtain ⟨b0, b1, -, -, -, -, -, -, -, ho6, hat, hj2, hlet⟩ := tl_addrs he F hT
  have hlay := X.env.layout
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hroom := F.roomD
  rw [← he] at hroom
  have e := fr_toNat (X := X) htop (o := 472) (by norm_num)
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hns : ¬ StackW env X.sp (fun _ => False) (X.sp + 472#64) := fun hw => by
    rcases hw with hw | hw
    · rw [← he, e, sp_toNat htop] at hw; omega
    · exact hw
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e, b1]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e, b0]; omega)), hm1 _ hns]
  rw [show M.getMem (X.sp + 472#64) = BitVec.ofNat 64 (2 * j) from hT.2.2.2.2.2.2.2.2.2.1, BitVec.ofNat_add_ofNat]
  rfl

/-- **A step**: from `TlAt` at `j`, the call's frame `m1` and the registers it returns, `Post` at `j + 1` in the
memory after the stores. -/
theorem step_post (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {bT : Hole}
    {k j : Nat} {r R : Reg → Word} {M m1 : MachineState} (hT : TlAt X bO bT k j r M)
    (hm1 : ∀ a, ¬ StackW env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    (R2 : R .x2 = X.sp) (R18 : R .x18 = r .x18) (R25 : R .x25 = r .x25) :
    Post X bO bT k (j + 1) R (stMem X m1 (r .x24)
      ((prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64))
      ((prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64))) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨b0, b1, c0, c1, c2, c3, hpw, hbot, -, ho6, hat, hj2, hlet⟩ := tl_addrs he F hT
  have hidx := idx_val he F hT hm1 (w1 := (prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64))
    (w2 := (prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64))
  obtain ⟨hP, h256, -, hSc, h50, h18, h25, -, -, -, -, -, hbT, h, hA⟩ := hT
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hlay := X.env.layout
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hroom := F.roomD
  rw [← he] at hroom
  have hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat := by omega
  have hs := sp_toNat (X := X) htop
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, hcode⟩ := hP.1
  have hel := hP.2.2.2.2.2.2.2.2.2
  have hk := hP.2.2.2.2.2.1
  have hSz := hP.2.2.1
  have hOb := hP.2.2.2.2.1
  have hsz : 16 * X.t ≤ bO.size := by rw [hOb.1]; exact le_alignSize _
  have hlen0 : (stepAt X.mle X.pt k j).length = 2 ^ (X.n - k) := by
    rw [stepAt_length, curAt_length hSz hk.le]
  have hlen : ((stepAt X.mle X.pt k j).map Model.limbs).length = 2 ^ (X.n - k) := by rw [List.length_map, hlen0]
  have e472 := fr_toNat (X := X) htop (o := 472) (by norm_num)
  -- the copy is off the call's stack
  have hm1' : ∀ a : Word, a.toNat < X.env.alloc.top → m1.getMem a = M.getMem a := fun a ha =>
    hm1 a fun hw => by
      rcases hw with hw | hw
      · rw [← he] at hw; omega
      · exact hw
  have e1 := elist_keep hel fun a h1 h2 => hm1' a (by rw [hlen, hpw] at h2; omega)
  -- the elements read
  have rd : ∀ (q : Nat) (hq : q < (stepAt X.mle X.pt k j).length) (w w' : Word),
      w.toNat = bO.addr + 16 * q → w'.toNat = bO.addr + 16 * q + 8 →
      M.getMem w = (Model.limbs (stepAt X.mle X.pt k j)[q]).1 ∧
        M.getMem w' = (Model.limbs (stepAt X.mle X.pt k j)[q]).2 := by
    intro q hq w w' hw hw'
    obtain ⟨s0, s1⟩ := hel.2 q (by rw [List.length_map]; exact hq)
    rw [List.getElem_map] at s0 s1
    rw [hlen0] at hq
    refine ⟨Eq.trans (congrArg M.getMem (BitVec.eq_of_toNat_eq ?_)) s0,
      Eq.trans (congrArg M.getMem (BitVec.eq_of_toNat_eq ?_)) s1⟩
    · rw [hw]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, hpw, h64]
      omega
    · rw [hw']; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, hpw, h64]
      omega
  obtain ⟨r0, r1⟩ := rd (2 * j) (by omega) _ _ c0 c1
  obtain ⟨r2, r3⟩ := rd (2 * j + 1) (by omega) _ _ c2 c3
  -- the new element and the list
  have hval : ((prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64),
      (prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64)) =
      Model.eAdd (Model.limbs (stepAt X.mle X.pt k j)[2 * j])
        (Model.scaledMul ((scaledNewList (X.pt.getD k 0)).map Model.limbs)
          (Model.eAdd (Model.limbs (stepAt X.mle X.pt k j)[2 * j])
            (Model.limbs (stepAt X.mle X.pt k j)[2 * j + 1]))) := by
    simp only [prodOf, Model.eAdd, r0, r1, r2, r3]
    generalize Model.limbs (stepAt X.mle X.pt k j)[2 * j] = a
    generalize Model.limbs (stepAt X.mle X.pt k j)[2 * j + 1] = b
    rw [BitVec.xor_comm b.1 a.1, BitVec.xor_comm b.2 a.2]
    exact Prod.ext (BitVec.xor_comm _ _) (BitVec.xor_comm _ _)
  have hlist : (stepAt X.mle X.pt k (j + 1)).map Model.limbs =
      ((stepAt X.mle X.pt k j).map Model.limbs).set j
        ((prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64),
          (prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64)) := by
    rw [stepAt_succ, step_limbs _ _ _ (by omega), hval]
  have e2 := elist_set (idx := j) ((prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64),
    (prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64)) e1 (by rw [hlen]; omega)
    (by rw [b0, hpw]) (by rw [b1, hpw])
  have e3 : EListAtH (stMem X m1 (r .x24) ((prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64))
      ((prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64))) (pw bO)
      ((stepAt X.mle X.pt k (j + 1)).map Model.limbs) := by
    rw [hlist]
    refine elist_keep e2 fun a h1 h2 => ?_
    rw [List.length_set, hlen, hpw] at h2
    unfold stMem
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e472]; omega))
  -- what the stores change
  have hF : FrameW (Rg X bO) M (stMem X m1 (r .x24)
      ((prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64))
      ((prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64))) := by
    intro a ha
    have hne : ∀ w : Word, Rg X bO w → a ≠ w := fun w hw e => ha (e ▸ hw)
    unfold stMem
    rw [MachineState.getMem_setMem_ne (hne _ (.inr (.inr (by rw [e472]; omega)))),
      MachineState.getMem_setMem_ne (hne _ (.inr (.inl (by rw [b1]; omega)))),
      MachineState.getMem_setMem_ne (hne _ (.inr (.inl (by rw [b0]; omega))))]
    exact hm1 a fun hw => by
      rcases hw with hw | hw
      · exact ha (.inl (by rw [he]; exact hw))
      · exact hw
  have hnr : ∀ o, (o < 0x1d8 ∨ 0x1e0 ≤ o) → o < 0x260 → ¬ Rg X bO (X.at_ o) := fun o ho ho' h => by
    unfold Rg at h; rw [at_toNat htop ho'] at h; omega
  have hst : X.env.Static (stMem X m1 (r .x24)
      ((prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64))
      ((prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64))) :=
    EnvH.static_frameW hS hF fun a ha => by unfold Rg at ha; omega
  have hc : (stMem X m1 (r .x24) ((prodOf X k r M).1 ^^^ M.getMem (r .x26 + 18446744073709551600#64))
      ((prodOf X k r M).2 ^^^ M.getMem (r .x26 + 18446744073709551608#64))).code = X.m.code := by
    unfold stMem; simp only [MachineState.code_setMem]; exact hc1.trans hcode
  have hbk := allocAt_block hA List.mem_cons_self
  have hmO : bO ∈ h.list.holes ++ bT :: bO :: X.live := List.mem_append_right _ (by simp)
  refine ⟨Pass.keep hE hwin hsl hP (hF.mono (rg_pw hOb hA (by simp) fun c hc => by simp [hc])) hc hst R2 e3,
    ?_, ?_, ?_, ?_, ?_, h, allocAt_keep' hA hF fun a ha => ⟨by unfold Rg at ha; omega, fun g hg hm => ?_⟩⟩
  · simp only [ScalerAtH] at hSc ⊢
    refine EVecAtH.keep hSc hF ?_ fun b hb x h1 h2 hr => ?_
    · have hdr : ∀ c, X.at_ 0x1e0 + BitVec.ofNat 64 GenF.Layouts.Scaler.Table.f0 + BitVec.ofNat 64 c =
          X.at_ (0x1e0 + c) := fun c => by
        simp only [Ctx.at_, BitVec.add_assoc, BitVec.ofNat_add_ofNat, GenF.Layouts.Scaler.Table.f0]
      refine ⟨?_, ?_, ?_⟩ <;> (rw [hdr]; exact hnr _ (by norm_num) (by norm_num))
    · rw [List.mem_singleton] at hb
      subst hb
      rcases hr with hr | ⟨r1', r2'⟩ | hr
      · omega
      · have := Canon.eq_of_mem hA.1.2.2.1 (List.mem_append_right _ List.mem_cons_self) hmO (x := x.toNat)
          ⟨h1, by simp only [Hole.stop]; omega⟩ ⟨r1', by simp only [Hole.stop]; omega⟩
        exact hbT (this ▸ List.mem_cons_self)
      · omega
  · rw [hF _ (hnr _ (by norm_num) (by norm_num)), hF _ (hnr _ (by norm_num) (by norm_num))]; exact h50
  · rw [hF _ (hnr _ (by norm_num) (by norm_num)), R18]; exact h18
  · rw [hF _ (hnr _ (by norm_num) (by norm_num)), R25]; exact h25
  · unfold stMem; exact MachineState.getMem_setMem_eq.trans hidx
  · obtain ⟨hb1, hb2, hb3⟩ := hole_free hA.1 hg hm
    rcases ha with ha | ⟨r1', r2'⟩ | ha
    · omega
    · exact hb3 bO (by simp) ⟨r1', by simp only [Hole.stop]; omega⟩
    · omega

/-- **After the last step** (label 946): the pass's last copy, the table still in use. -/
def FAt (X : Ctx) (bO bT : Hole) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (stepAt X.mle X.pt k (2 ^ (X.n - k - 1))) r M ∧
    ScalerAtH M (X.at_ 0x1e0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] ∧
    M.getMem (X.at_ 0x50) = M.getMem (X.at_ 0x1e0) ∧ bT ∉ bO :: X.live ∧
    ∃ h, AllocAt X.env.alloc M h (bT :: bO :: X.live)

/-- **A step back to the head** (label 138), the index short of `2 · half`. -/
theorem step_tl {bT : Hole} {k j : Nat} {r R : Reg → Word} {M M' : MachineState} (hT : TlAt X bO bT k j r M)
    (hP : Post X bO bT k (j + 1) R M') (R19 : R .x19 = r .x19) (R20 : R .x20 = r .x20)
    (R24 : R .x24 = r .x24 + 16#64) (R26 : R .x26 = r .x26 + 32#64)
    (hne : ¬ r .x19 = BitVec.ofNat 64 (2 * (j + 1))) : TlAt X bO bT k (j + 1) R M' := by
  obtain ⟨hP', hSc, h50, h18, h25, h1d8, hA⟩ := hP
  obtain ⟨-, h256, hj, -, -, -, -, h19, h20, -, h24, h26, hbT, -⟩ := hT
  have hk := hP'.2.2.2.2.2.1
  have hn := hP'.2.2.1.1
  have hP2 : 2 ^ (X.n - k - 1) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hj1 : j + 1 < 2 ^ (X.n - k - 1) := by
    rcases Nat.lt_or_ge (j + 1) (2 ^ (X.n - k - 1)) with h | h
    · exact h
    · exact absurd (by rw [h19]; congr 1; omega) hne
  refine ⟨hP', h256, hj1, hSc, h50, h18, h25, R19.trans h19, R20.trans h20, h1d8, ?_, ?_, hbT, hA⟩
  · rw [R24, h24, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · rw [R26, h26, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2

/-- **The last step**, to label 946. -/
theorem step_fat {bT : Hole} {k j : Nat} {r R : Reg → Word} {M M' : MachineState} (hT : TlAt X bO bT k j r M)
    (hP : Post X bO bT k (j + 1) R M') (heq : r .x19 = BitVec.ofNat 64 (2 * (j + 1))) : FAt X bO bT k R M' := by
  obtain ⟨hP', hSc, h50, -, -, -, hA⟩ := hP
  obtain ⟨-, -, hj, -, -, -, -, h19, -, -, -, -, hbT, -⟩ := hT
  have hk := hP'.2.2.2.2.2.1
  have hn := hP'.2.2.1.1
  have hP2 : 2 ^ (X.n - k - 1) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hj1 : j + 1 = 2 ^ (X.n - k - 1) := by
    have := congrArg BitVec.toNat (h19.symm.trans heq)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  rw [hj1] at hP'
  exact ⟨hP', hSc, h50, hbT, hA⟩

/-! ## The free -/

/-- **The table's `Vec`**: its capacity at `0x1e0` at least its `1408` elements, the block `bT` at its pointer
(`0x1e8`) of `alignSize (16 cap)` bytes, its length at `0x1f0`, its elements. -/
theorem tab_vec {k : Nat} {bT : Hole} {M : MachineState}
    (hSc : ScalerAtH M (X.at_ 0x1e0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT]) :
    ∃ cap, M.getMem (X.at_ 0x1e0) = BitVec.ofNat 64 cap ∧ 1408 ≤ cap ∧
      (M.getMem (X.at_ 0x1e8)).toNat + 16 * cap < 2 ^ 64 ∧ (M.getMem (X.at_ 0x1e8)).toNat = bT.addr ∧
      bT.size = alignSize (16 * cap) ∧ M.getMem (X.at_ 0x1f0) = BitVec.ofNat 64 1408 ∧
      EListAtH M (M.getMem (X.at_ 0x1e8)) (Model.scaledNewE (X.pt.getD k 0)) := by
  have hdr : ∀ c, X.at_ 0x1e0 + BitVec.ofNat 64 GenF.Layouts.Scaler.Table.f0 + BitVec.ofNat 64 c =
      X.at_ (0x1e0 + c) := fun c => by
    simp only [Ctx.at_, BitVec.add_assoc, BitVec.ofNat_add_ofNat, GenF.Layouts.Scaler.Table.f0]
  have hlen := ScalerNew.scaledNewE_length (X.pt.getD k 0)
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, -, hw, hb, hebs, he, hbs⟩ := hSc
  rw [hdr] at hc hp hl
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    GenF.Layouts.E.byteSize] at hc hp hl hw hb
  rw [hlen] at hl hle
  rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · omega
  · simp only [List.singleton_append, List.cons.injEq] at hbs
    obtain ⟨rfl, -⟩ := hbs
    refine ⟨cap, hc, hle, by rw [hp]; exact hw, by rw [hp, hba], hbs', hl, ?_, ?_⟩
    · rw [hp, hlen]; simp only [GenF.Layouts.E.byteSize]; omega
    · intro j hj
      have := (he j hj (by omega)).1
      rw [hp]
      simpa only [GenF.Layouts.E.byteSize] using this

/-- A frame slot above the call's stack is not `deallocate`'s. -/
theorem dw_above {env : EnvH} {h : LHeap} {lv : List Hole} {b : Hole} {regs : Reg → Word} {M : MachineState}
    (hat : AllocAt env.alloc M h lv) (hb : b ∈ lv) (hx11 : (regs .x11).toNat = b.addr)
    (hx13 : alignSize (regs .x13).toNat = b.size) {a : Word} (ha1 : (regs .x2).toNat ≤ a.toNat)
    (ha2 : env.alloc.top ≤ a.toNat) (ha3 : a ≠ regs .x10 + 8) : ¬ DeallocW env h.list regs M a := by
  intro hw
  have hg := hat.1
  obtain ⟨h', hd, hg', -⟩ := ghost_dealloc_raw (τ := 0) (own := [b]) (s₀ := (regs .x13).toNat) hg
    (List.mem_singleton_self b) (fun c hc => (List.mem_singleton.1 hc) ▸ hb) hx13
  unfold LHeap.dealloc at hd
  obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.1 hd
  rw [hx13] at hl hg'
  rcases dw_cases hg hb hx11 hx13 hl hg' hw with h | h | h
  · omega
  · exact ha3 h
  · omega

theorem pass_lt {k : Nat} {xs : List E} {r : Reg → Word} {M : MachineState} (hP : Pass X bO k xs r M)
    (hel : EListAtH M (pw bO) ((curAt X.mle X.pt (k + 1)).map Model.limbs)) (hH : Hp X M (bO :: X.live) X.D) :
    LtAt X bO k r M :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1, hel,
    hH⟩

set_option rv_sym.heap true in
/-- **The free** (labels 946 to 958): the table's capacity is positive, so `deallocate(ALLOCATOR + 8, ptr, 8,
cap << 4)` frees `bT` and `used -= size`; the latch, the allocator's top back within `τ + D`. -/
theorem free (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    {Q : State rvIsa → Prop} {rest : List Frame} {bT : Hole} {k : Nat} {r : Reg → Word} {M : MachineState}
    (hT : FAt X bO bT k r M) (kL : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 210 r' M') :
    AtO p i Q ret X.top rest 1892 r M := by
  obtain ⟨hP, hSc, h50, hbT, h, hA⟩ := hT
  obtain ⟨cap, hcap, hcap1, hcap2, hptr, hsz, -, -⟩ := tab_vec hSc
  have hFix := hP.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, hcode⟩ := hP.1
  have h2 := hP.1.1
  have hp := F.hp
  have hL := F.hL
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hsl : X.env.stackLimit.toNat + 0x260 ≤ X.top.toNat := by omega
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  have hD : DeallocSpecTC X.env p L.deallocate.idx 80 := he ▸ F.hD
  have hsl' := X.env.stat_le_stack
  rw [hae] at hsl'
  simp only [AllocEnv.image] at hsl'
  have h13 : alignSize (M.getMem (X.sp + 80#64) <<< 4).toNat = bT.size := by
    rw [show M.getMem (X.sp + 80#64) = M.getMem (X.at_ 0x50) from rfl, h50, hcap, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat, hsz]
    congr 1; omega
  have h30 : M.getMem (X.sp + 48#64) = 0xa0002010#64 := hFix.2.2.2.2.2.2.1
  have hne : X.sp + 40#64 ≠ M.getMem (X.sp + 48#64) + 8 := Tactic.ne_of_toNat (by
    rw [h30, fr_toNat htop (by norm_num), show (0xa0002010#64 + 8 : Word).toNat = 0xa0002018 from rfl]
    omega)
  unfold AtO at kL ⊢
  rv_introT h2
  rv_symTH hp stop [210] with [hL, hroom] using [free_contract hae hD h (bT :: bO :: X.live) bT]
  iterate 2 fr_side htop hwin hcode
  · -- `bge 0 x13` is not taken: the capacity is positive
    exfalso
    rw [show M.getMem (X.sp + 80#64) = M.getMem (X.at_ 0x50) from rfl, h50, hcap] at hc
    simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc
    split_ifs at hc <;> omega
  iterate 4 fr_side htop hwin hcode
  · rw [sp_toNat htop]; omega
  · exact freePre_intro hA (List.mem_cons_self ..) h30 hptr rfl h13
  · show X.sp.toNat % 16 = 0
    rw [sp_toNat htop]; omega
  · exact (hwin.callee (by show X.sp.toNat ≤ _; rw [sp_toNat htop]; omega)).after hcode
  iterate 2 fr_side htop hwin hcode
  all_goals
    have hm40 : m1.getMem (X.sp + 40#64) = 0xa0002008#64 := by
      rw [hret1_14 _ ?_]
      · exact hFix.2.2.2.2.2.1
      refine dw_above hA (List.mem_cons_self ..) ?_ ?_ ?_ ?_ ?_
      · simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hptr
      · simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13
      · show X.sp.toNat ≤ _
        rw [sp_toNat htop, fr_toNat htop (by norm_num)]; omega
      · rw [fr_toNat htop (by norm_num)]; omega
      · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact hne
    rw [hm40]
  iterate 4 decide
  · exact (WindowsH.after hwin (by simp only [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · -- the latch: `bT` freed, the copy and the frame kept
    have hfs := free_step hae hA (List.mem_cons_self ..) (by exact h30) (by exact hptr) (by exact h13) hret1_14
      hret1_16
    simp only [List.erase_cons_head, Tactic.rf_set_x1, Tactic.rf_get_x2] at hfs
    obtain ⟨⟨h', hA'⟩, hw'⟩ := hfs
    have hS' := hP.2.2.1
    have hk := hP.2.2.2.2.2.1
    have hOb := hP.2.2.2.2.1
    have ht64 : X.env.alloc.top < 2 ^ 64 := by rw [hae]; simp only [AllocEnv.image]; omega
    have hFW : FrameW (PW X) M (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)) :=
      fun a ha => by
        by_contra hne
        rcases hw' a hne with h1 | h1 | ⟨h1, h2, h3⟩
        · exact ha (.inl h1)
        · exact ha (.inr (.inr (.inl h1)))
        · exact ha (.inr (.inr (.inr ⟨h1, h2, fun c hc => h3 c (List.mem_cons_of_mem _ hc)⟩)))
    have hlen : (stepAt X.mle X.pt k (2 ^ (X.n - k - 1))).length = 2 ^ (X.n - k) := by
      rw [stepAt_length, curAt_length hS' (le_of_lt hk)]
    have hlt : 2 ^ (X.n - k) ≤ X.t := by
      rw [hS'.2]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hel := elist_keep hP.2.2.2.2.2.2.2.2.2 fun a h1 h2 => by
      by_contra hne
      rw [List.length_map, hlen] at h2
      have hm := ob_mem hOb ht64 h1 (by omega)
      have o6 := hOb.2.2.2.2.2
      simp only [GenF.Layouts.E.byteSize] at o6
      rw [pw_toNat hOb ht64] at h1 h2
      rcases hw' a hne with h1' | h1' | ⟨-, -, h3⟩
      · rw [hae] at o6; simp only [AllocEnv.image] at o6; omega
      · rw [hae] at o6 h1'; simp only [AllocEnv.image] at o6 h1'; omega
      · exact h3 bO (List.mem_cons_self ..) hm
    have hcl : (curAt X.mle X.pt k).length / 2 = 2 ^ (X.n - k - 1) := by
      have := curAt_length hS' (le_of_lt hk)
      have := pow_half hk
      omega
    have hcur : curAt X.mle X.pt (k + 1) = (stepAt X.mle X.pt k (2 ^ (X.n - k - 1))).take (2 ^ (X.n - k - 1)) := by
      rw [curAt_succ _ _ hk, hcl]
    have hel' := elist_take hel (2 ^ (X.n - k - 1))
    rw [← List.map_take, ← hcur] at hel'
    have hwf' := hwf
    rw [hae] at hwf'
    simp only [AllocEnv.image] at hwf'
    have hst := EnvH.static_setMem (a := 0xa0002008#64) (v := m1.getMem 0xa0002008#64 - r1 .x11) hret1_15
      (by rw [show (0xa0002008#64 : Word).toNat = 2684362760 from rfl]; omega)
    refine kL _ _ (pass_lt (Pass.keep hE hwin hsl hP hFW (by rw [MachineState.code_setMem]; exact hret1_17.trans hcode)
      hst rfl hel') hel' ⟨h', hA', ?_⟩)
    obtain ⟨g, hg, -, hgi⟩ := hE.heap
    obtain ⟨-, -, o3, -, o5, -⟩ := hOb
    by_cases htt : X.τ + X.D ≤ h'.list.top
    · refine Canon.hi_le hA'.1.2.2.1 (by rw [hA'.1.1]; simp only [Hole.stop] at o3; omega) htt fun b hb => ?_
      rcases List.mem_cons.1 hb with rfl | hb
      · exact o3
      · have := Canon.stop_le_hi hg.1.2.2.1 hb; omega
    · exact le_trans hA'.1.2.2.1.hi_le_top (by omega)

/-- A word access's window and alignment. -/
def WA (a : Word) : Prop := inWindow a 8 = true ∧ a.toNat % 8 = 0

/-- **A step's accesses** lie in the heap's window, aligned. -/
theorem tl_wins (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {bT : Hole} {k j : Nat} {r : Reg → Word}
    {M : MachineState} (hT : TlAt X bO bT k j r M) :
    WA (r .x24 + 18446744073709551608#64) ∧ WA (r .x24) ∧ WA (r .x26 + 18446744073709551600#64) ∧
      WA (r .x26 + 18446744073709551608#64) ∧ WA (r .x26) ∧ WA (r .x26 + 8#64) := by
  obtain ⟨a0, a1, b0, b1, c2, c3, -, hbot, h8, ho6, htop', hj2, hlet⟩ := tl_addrs he F hT
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [inWindow_iff, a0, a1, b0, b1, c2, c3] <;> omega

set_option rv_sym.heap true in
/-- **The table loop** (labels 138 to 160): a step back to the head, or after the last step the free and the latch. -/
theorem tab : TabGoal env p i L nN nM need := by
  intro X Q ret rest bO bT k j r M he F hE _ hT kT kL
  have hT' := hT
  obtain ⟨hP, h256, hj, hSc, h50, h18, h25, h19, h20, h1d8, -, -, hbT, hA⟩ := hT'
  obtain ⟨cap, -, hcap1, hcap2, hptr, hsz, hlen, hel⟩ := tab_vec hSc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, hcode⟩ := hP.1
  have h2 := hP.1.1
  have hp := F.hp
  have hL := F.hL
  have hM := F.hM (scaledNewList (X.pt.getD k 0))
  have hnM := F.roomM
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom hnM
  unfold AtO at kT kL ⊢
  have hR := And.intro h2 (And.intro h19 h20)
  rv_introT hR
  rv_symTH hp stop [276, 1892, 1990] with [hL, hnM] using [hM]
  iterate 2 fr_side htop hwin hcode
  · -- the bound's check is not taken: `2 j < 2^(n - k)`
    exfalso
    have hP2 : 2 ^ (X.n - k) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hP.2.2.1.1; omega)
    have := pow_half (n := X.n) hP.2.2.2.2.2.1
    rw [show M.getMem (X.sp + 472#64) = M.getMem (X.at_ 0x1d8) from rfl, h1d8] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · exact (tl_wins he F hT).2.2.1.1
  · exact (tl_wins he F hT).2.2.1.2
  · exact (tl_wins he F hT).2.2.2.1.1
  · exact (tl_wins he F hT).2.2.2.1.2
  · exact (tl_wins he F hT).2.2.2.2.1.1
  · exact (tl_wins he F hT).2.2.2.2.1.2
  · exact (tl_wins he F hT).2.2.2.2.2.1
  · exact (tl_wins he F hT).2.2.2.2.2.2
  · rw [← he, sp_toNat htop]; omega
  · rw [← he]; exact hS
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; rw [h25, hlen, scaledNewList_length]
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [h18, List.length_map, scaledNewList_length]
    simp only [GenF.Layouts.E.byteSize]; omega
  · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [h18, scaledNewList_limbs]; exact hel.2
  · obtain ⟨_, hA⟩ := hA
    have hbk := allocAt_block hA (List.mem_cons_self ..)
    have hsz' := le_alignSize (16 * cap)
    refine .inr ⟨?_, ?_, .inl ?_⟩ <;> (try rw [inWindow_iff]) <;> rw [h18, hptr] <;>
      (try simp only [scaledNewList_length, GenF.Layouts.E.byteSize]) <;> (try rw [← he]) <;> omega
  · rw [scaledNewList_length]
  · simp only [Tactic.rf_get_x2]; rw [sp_toNat htop]; omega
  · rw [← he]; exact (hwin.callee (by rw [sp_toNat htop]; omega)).after hcode
  · exact (tl_wins he F hT).1.1
  · exact (tl_wins he F hT).1.2
  · exact (WindowsH.after hwin (hret1_18.trans hcode)).noCodeAt (tl_wins he F hT).1.1 (by decide)
  · exact (tl_wins he F hT).2.1.1
  · exact (tl_wins he F hT).2.1.2
  · exact (WindowsH.after hwin (hret1_18.trans hcode)).noCodeAt (tl_wins he F hT).2.1.1 (by decide)
  iterate 4 fr_side htop hwin hcode
  · exact (WindowsH.after hwin (hret1_18.trans hcode)).noCodeAt
      (by rw [inWindow_iff, fr_toNat htop (by norm_num)]; omega) (by decide)
  · rw [idx_val he F hT hret1_14] at hc
    exact kT _ _ (step_tl hT (step_post he F hE hT hret1_14 hret1_18 rfl rfl rfl) h19.symm h20.symm rfl rfl
      (by rw [h19]; exact hc))
  · rw [idx_val he F hT hret1_14] at hc
    exact free he F hE (step_fat hT (step_post he F hE hT hret1_14 hret1_18 rfl rfl rfl)
      (by rw [h19]; exact hc)) kL

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/-- info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.tab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.tab
