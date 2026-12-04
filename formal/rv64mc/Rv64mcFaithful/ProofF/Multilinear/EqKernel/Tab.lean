/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Tab

  **The table loop** (labels 150 to 179, `TabGoal`): a step (150 to 166) multiplies the low element by the table
  (`Scaled::mul`), stores the product at the high element and xors it into the low one, and loops back to 150 until
  the high cursor meets the end (`step_tl`); then (167 to 179, `free`) the table's block is freed (`deallocate`, then
  `used -= size`) and the pass ends at the latch (110), the allocator's top back within `τ + D`.

  ## Main definitions

  * `TabK.stepMem`, `TabK.prodOf`, `TabK.Post`, `TabK.FAt`

  ## Main results

  * `TabK.step_post`, `TabK.step_tl`, `TabK.step_fat`, `TabK.free`
  * `tab`: `TabGoal`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.TabKeep
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerAtH scaledNewList scaledNewList_limbs scaledNewList_length)
open Rv64mc.ProofF.Alloc.Hyps (DeallocW DeallocPost)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Heap (toNat_neg)

namespace TabK

/-- The memory after a step from `m1`: the high element's limbs `h1`, `h2` at `b - 8`, `b`, then the low element's
limbs `l1`, `l2` xored with them at `a - 8`, `a`. -/
def stepMem (m1 : MachineState) (a b h1 h2 l1 l2 : Word) : MachineState :=
  (((m1.setMem (b + 18446744073709551608#64) h1).setMem b h2).setMem (a + 18446744073709551608#64) (l1 ^^^ h1)).setMem
    a (l2 ^^^ h2)

/-- The table's product of the low element at `s0 - 8`, `s0`. -/
def prodOf (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Word × Word :=
  Model.scaledMul ((scaledNewList (X.pt.getD k 0)).map Model.limbs) (M.getMem (r .x8 + 18446744073709551608#64),
    M.getMem (r .x8))

/-- **What a step keeps of `TlAt`**, its loop counters aside. -/
def Post (X : Ctx) (bO bT : Hole) (k j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (stepAt X.pt k j) r M ∧ ScalerAtH M (X.at_ 0x1a0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] ∧
    M.getMem (X.at_ 0x168) = M.getMem (X.at_ 0x1a0) ∧ r .x19 = M.getMem (X.at_ 0x1a8) ∧
    r .x20 = M.getMem (X.at_ 0x1b0) ∧ ∃ h, AllocAt X.env.alloc M h (bT :: bO :: X.live)

/-- **After the last step** (label 167): the pass's buffer, the table still in use. -/
def FAt (X : Ctx) (bO bT : Hole) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (outAt X.pt (k + 1)) r M ∧
    ScalerAtH M (X.at_ 0x1a0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] ∧
    M.getMem (X.at_ 0x168) = M.getMem (X.at_ 0x1a0) ∧ bT ∉ bO :: X.live ∧
    ∃ h, AllocAt X.env.alloc M h (bT :: bO :: X.live)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat} {X : Ctx} {ret : Word}

/-- **A step's addresses**: the low element's limbs at `s0 - 8`, `s0`, the high one's at `s5 - 8`, `s5`, all in the
buffer, inside the heap. -/
theorem tl_addrs (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {bO bT : Hole}
    {k j : Nat} {r : Reg → Word} {M : MachineState} (hT : TlAt X bO bT k j r M) :
    (r .x8 + 18446744073709551608#64).toNat = bO.addr + 16 * j ∧ (r .x8).toNat = bO.addr + 16 * j + 8 ∧
      (r .x21 + 18446744073709551608#64).toNat = bO.addr + 16 * (j + 2 ^ k) ∧
      (r .x21).toNat = bO.addr + 16 * (j + 2 ^ k) + 8 ∧
      (r .x22).toNat = bO.addr + 8 + 32 * 2 ^ k ∧ (pw bO).toNat = bO.addr ∧
      0x10000000 ≤ bO.addr ∧ bO.addr % 8 = 0 ∧ bO.addr + 16 * X.N ≤ X.env.alloc.top ∧
      X.env.alloc.top ≤ 0x78000000 ∧ j < 2 ^ k ∧ 2 ^ k + j < X.N ∧ 2 * 2 ^ k ≤ X.N := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨hP, -, hj, -, -, -, -, h8, h21, h22, -⟩ := hT
  obtain ⟨-, -, -, -, -, hbot, hat, -⟩ := TabK.tgeo he F
  obtain ⟨-, -, -, o4, o5, o6, -⟩ := hP.2.2.2.1
  have hk := hP.2.2.2.2.2.1
  simp only [GenF.Layouts.E.byteSize] at o6
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  have h2N : 2 * 2 ^ k ≤ X.N := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k + 1 ≤ X.n by omega)
    rw [Nat.pow_succ] at this
    unfold Ctx.N; omega
  have hx8 : (r .x8).toNat = bO.addr + 16 * j + 8 := by
    rw [h8]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega
  have hx21 : (r .x21).toNat = bO.addr + 16 * (j + 2 ^ k) + 8 := by
    rw [h21]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega
  refine ⟨by rw [toNat_neg (k := 8) (by decide) (by omega), hx8]; omega, hx8,
    by rw [toNat_neg (k := 8) (by decide) (by omega), hx21]; omega, hx21, ?_, hpw, by omega, o4, o6, by omega, hj,
    by omega, h2N⟩
  rw [h22]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]; omega

/-- The high cursor meets the end exactly after the last step. -/
theorem tl_branch (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {bO bT : Hole}
    {k j : Nat} {r : Reg → Word} {M : MachineState} (hT : TlAt X bO bT k j r M) :
    r .x21 + 16#64 = r .x22 ↔ j + 1 = 2 ^ k := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨-, -, -, a3, a4, -, -, -, a9, a10, a11, a12, a13⟩ := tl_addrs he F hT
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, a3, a4, BitVec.toNat_ofNat, h64] at h'
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, a3, a4, BitVec.toNat_ofNat, h64]
    omega

/-- The low element's limbs, kept by the call. -/
theorem tl_m1 (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {bO bT : Hole} {k j : Nat} {r : Reg → Word}
    {M m1 : MachineState} (hT : TlAt X bO bT k j r M)
    (hm1 : ∀ a, ¬ StackW env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) :
    m1.getMem (r .x8 + 18446744073709551608#64) = M.getMem (r .x8 + 18446744073709551608#64) ∧
      m1.getMem (r .x8) = M.getMem (r .x8) := by
  obtain ⟨a0, a1, -, -, -, -, -, -, ho6, -, hj, hKN, -⟩ := tl_addrs he F hT
  obtain ⟨-, -, -, hst, hh, -, hat, -⟩ := tgeo he F
  refine ⟨hm1 _ fun hw => ?_, hm1 _ fun hw => ?_⟩ <;> rcases hw with hw | hw <;> (try rw [← he] at hw) <;>
    omega

/-- **A step**: from `TlAt` at `j`, the call's frame `m1` and the registers it returns, `Post` at `j + 1` in the
memory after the three stores. -/
theorem step_post (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {bO bT : Hole}
    {k j : Nat} {r R : Reg → Word} {M m1 : MachineState} (hT : TlAt X bO bT k j r M)
    (hm1 : ∀ a, ¬ StackW env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    {l1 l2 : Word} (hl1 : l1 = M.getMem (r .x8 + 18446744073709551608#64)) (hl2 : l2 = M.getMem (r .x8))
    (R2 : R .x2 = X.sp) (R19 : R .x19 = r .x19) (R20 : R .x20 = r .x20) (Rm : Masks R) :
    Post X bO bT k (j + 1) R (stepMem m1 (r .x8) (r .x21) (prodOf X k r M).1 (prodOf X k r M).2 l1 l2) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨ha0, ha1, hb0, hb1, -, hpw, -, -, ho6, -, hj, hKN, -⟩ := tl_addrs he F hT
  obtain ⟨hP, h8k, -, hSc, h168, h19, h20, -, -, -, hbT, h, hA⟩ := hT
  obtain ⟨hs, hl, ht, hst', hh, hbot, hat, hslo⟩ := tgeo he F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, -⟩ := hP.1
  have hel := hP.2.2.2.2.2.2.2.2
  have hn := hE.n_lt
  have hlen0 : (stepAt X.pt k j).length = X.N := by
    rw [stepAt_len, Nat.mod_eq_of_lt (show X.pt.length < 64 from hn)]; rfl
  have hlen : ((stepAt X.pt k j).map Model.limbs).length = X.N := by rw [List.length_map, hlen0]
  -- the buffer is off the call's stack
  have hm1' : ∀ a : Word, a.toNat < X.env.alloc.top → m1.getMem a = M.getMem a := fun a ha =>
    hm1 a fun hw => by
      rcases hw with hw | hw
      · rw [← he] at hw; omega
      · exact hw
  have e1 := elistAtH_keep hel fun a h1 h2 => hm1' a (by rw [hlen, hpw] at h2; omega)
  have e2 := elist_set (idx := j + 2 ^ k) (prodOf X k r M) e1 (by rw [hlen]; omega) (by rw [hb0, hpw])
    (by rw [hb1, hpw])
  -- the low element, read before the call and after the high element's store
  have q0 : pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c0 =
      r .x8 + 18446744073709551608#64 := BitVec.eq_of_toNat_eq (by
    rw [ha0]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, hpw, h64]
    omega)
  have q1 : pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) + BitVec.ofNat 64 GenF.Layouts.E.c1 = r .x8 :=
    BitVec.eq_of_toNat_eq (by
      rw [ha1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, hpw, h64]
      omega)
  obtain ⟨s0, s1⟩ := hel.2 j (by rw [hlen]; omega)
  rw [q0] at s0
  rw [q1] at s1
  have hK0 := Nat.two_pow_pos k
  have e3 := elist_set (l1 ^^^ (prodOf X k r M).1, l2 ^^^ (prodOf X k r M).2) (idx := j) e2
    (by rw [List.length_set, hlen]; omega) (by rw [ha0, hpw]) (by rw [ha1, hpw])
  have e3' : EListAtH (stepMem m1 (r .x8) (r .x21) (prodOf X k r M).1 (prodOf X k r M).2 l1 l2) (pw bO) _ := e3
  have hH : prodOf X k r M =
      Model.scaledMul ((scaledNewList (X.pt.getD k 0)).map Model.limbs) (Model.limbs (stepAt X.pt k j)[j]) := by
    unfold prodOf
    rw [s0, s1, List.getElem_map]
  have e4 : EListAtH (stepMem m1 (r .x8) (r .x21) (prodOf X k r M).1 (prodOf X k r M).2 l1 l2) (pw bO)
      ((stepAt X.pt k (j + 1)).map Model.limbs) := by
    rw [stepAt_succ, step_limbs _ h8k _ (by rw [hlen0]; omega), ← hH]
    convert e3' using 3
    all_goals first | (rw [hl1, s0, List.getElem_map]; rfl) | (rw [hl2, s1, List.getElem_map]; rfl)
  -- what the stores change
  have hF : FrameW (Rg X bO) M (stepMem m1 (r .x8) (r .x21) (prodOf X k r M).1 (prodOf X k r M).2 l1 l2) := by
    intro a ha
    have hne : ∀ w : Word, bO.addr ≤ w.toNat → w.toNat < bO.addr + 16 * X.N → a ≠ w :=
      fun w h1 h2 e => ha (.inr (by subst e; exact ⟨h1, h2⟩))
    simp only [stepMem]
    rw [MachineState.getMem_setMem_ne (hne (r .x8) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne (r .x8 + 18446744073709551608#64) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne (r .x21) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne (r .x21 + 18446744073709551608#64) (by omega) (by omega))]
    exact hm1 a fun hw => by
      rcases hw with hw | hw
      · exact ha (.inl (by rw [he]; exact hw))
      · exact hw
  have hst : X.env.Static (stepMem m1 (r .x8) (r .x21) (prodOf X k r M).1 (prodOf X k r M).2 l1 l2) :=
    EnvH.static_frameW hS hF fun a ha => by
      rcases ha with ha | ha
      · right; omega
      · left; omega
  have hc : (stepMem m1 (r .x8) (r .x21) (prodOf X k r M).1 (prodOf X k r M).2 l1 l2).code = M.code := by
    simp only [stepMem, MachineState.code_setMem]; exact hc1
  obtain ⟨hSc', hslot, hA'⟩ := Tl.keep he F hP.2.2.2.1 hbT hA hSc hF
  refine ⟨Pass.keep' he F hE hP (hF.mono (rg_pw hP.2.2.2.1 hA)) hc hst R2 Rm e4, hSc', ?_, ?_, ?_, h, hA'⟩
  · rw [hslot _ (by norm_num), hslot _ (by norm_num)]; exact h168
  · rw [hslot _ (by norm_num), R19]; exact h19
  · rw [hslot _ (by norm_num), R20]; exact h20

/-- **A step back to the head** (label 150), the high cursor short of the end. -/
theorem step_tl (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {bO bT : Hole}
    {k j : Nat} {r R : Reg → Word} {M m1 : MachineState} (hT : TlAt X bO bT k j r M)
    (hm1 : ∀ a, ¬ StackW env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    {l1 l2 : Word} (hl1 : l1 = M.getMem (r .x8 + 18446744073709551608#64)) (hl2 : l2 = M.getMem (r .x8))
    (R2 : R .x2 = X.sp) (R8 : R .x8 = r .x8 + 16#64) (R19 : R .x19 = r .x19) (R20 : R .x20 = r .x20)
    (R21 : R .x21 = r .x21 + 16#64) (R22 : R .x22 = r .x22) (Rm : Masks R) (hne : ¬ r .x21 + 16#64 = r .x22) :
    TlAt X bO bT k (j + 1) R (stepMem m1 (r .x8) (r .x21) (prodOf X k r M).1 (prodOf X k r M).2 l1 l2) := by
  have hb := (tl_branch he F hT).not.1 hne
  have hj := hT.2.2.1
  obtain ⟨hP, hSc, h168, h19, h20, hA⟩ := step_post he F hE hT hm1 hc1 hl1 hl2 R2 R19 R20 Rm
  refine ⟨hP, hT.2.1, by omega, hSc, h168, h19, h20, ?_, ?_, ?_, hT.2.2.2.2.2.2.2.2.2.2.1, hA⟩
  · rw [R8, hT.2.2.2.2.2.2.2.1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · rw [R21, hT.2.2.2.2.2.2.2.2.1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · rw [R22, hT.2.2.2.2.2.2.2.2.2.1]

/-- **The last step**, to label 167: the pass's buffer `outAt pt (k + 1)`. -/
theorem step_fat (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {bO bT : Hole}
    {k j : Nat} {r R : Reg → Word} {M m1 : MachineState} (hT : TlAt X bO bT k j r M)
    (hm1 : ∀ a, ¬ StackW env X.sp (fun _ => False) a → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    {l1 l2 : Word} (hl1 : l1 = M.getMem (r .x8 + 18446744073709551608#64)) (hl2 : l2 = M.getMem (r .x8))
    (R2 : R .x2 = X.sp) (R19 : R .x19 = r .x19) (R20 : R .x20 = r .x20) (Rm : Masks R)
    (heq : r .x21 + 16#64 = r .x22) :
    FAt X bO bT k R (stepMem m1 (r .x8) (r .x21) (prodOf X k r M).1 (prodOf X k r M).2 l1 l2) := by
  have hb := (tl_branch he F hT).1 heq
  have hk := hT.1.2.2.2.2.2.1
  obtain ⟨hP, hSc, h168, -, -, hA⟩ := step_post he F hE hT hm1 hc1 hl1 hl2 R2 R19 R20 Rm
  rw [hb, stepAt_last _ hk] at hP
  exact ⟨hP, hSc, h168, hT.2.2.2.2.2.2.2.2.2.2.1, hA⟩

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

/-- **The table's `Vec`**: its capacity at `0x1a0` (copied at `0x168`) at least its `1408` elements, the block `bT` at
its pointer (`0x1a8`) of `alignSize (16 cap)` bytes, its length at `0x1b0`, its elements. -/
theorem tab_vec {k : Nat} {bT : Hole} {M : MachineState}
    (hSc : ScalerAtH M (X.at_ 0x1a0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT]) :
    ∃ cap, M.getMem (X.at_ 0x1a0) = BitVec.ofNat 64 cap ∧ 1408 ≤ cap ∧
      (M.getMem (X.at_ 0x1a8)).toNat + 16 * cap < 2 ^ 64 ∧ (M.getMem (X.at_ 0x1a8)).toNat = bT.addr ∧
      bT.size = alignSize (16 * cap) ∧ M.getMem (X.at_ 0x1b0) = BitVec.ofNat 64 1408 ∧
      EListAtH M (M.getMem (X.at_ 0x1a8)) (Model.scaledNewE (X.pt.getD k 0)) := by
  have hdr : ∀ c, X.at_ 0x1a0 + BitVec.ofNat 64 GenF.Layouts.Scaler.Table.f0 + BitVec.ofNat 64 c =
      X.at_ (0x1a0 + c) := fun c => by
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

set_option rv_sym.heap true in
/-- **The free** (labels 167 to 179): the table's capacity is positive, so `deallocate(ALLOCATOR + 8, ptr, 8,
cap << 4)` frees `bT` and `used -= size`; the latch, the allocator's top back within `τ + D`. -/
theorem free (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    {Q : State rvIsa → Prop} {rest : List Frame} {bO bT : Hole} {k : Nat} {r : Reg → Word} {M : MachineState}
    (hT : FAt X bO bT k r M) (kL : ∀ r' M', LtAt X bO k r' M' → AtO p i Q ret X.top rest 220 r' M') :
    AtO p i Q ret X.top rest 334 r M := by
  obtain ⟨hP, hSc, h168, hbT, h, hA⟩ := hT
  obtain ⟨cap, hcap, hcap1, hcap2, hptr, hsz, -, -⟩ := tab_vec hSc
  have hFix := hP.2.2.1
  have hMk := hP.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, hcode⟩ := hP.1
  have h2 := hP.1.1
  have hp := F.hp
  have hL := F.hL
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  have hD : DeallocSpecTC X.env p L.deallocate.idx 80 := he ▸ F.hD
  have hsl := X.env.stat_le_stack
  rw [hae] at hsl
  simp only [AllocEnv.image] at hsl
  have h13 : alignSize (M.getMem (X.sp + 360#64) <<< 4).toNat = bT.size := by
    rw [show M.getMem (X.sp + 360#64) = M.getMem (X.at_ 0x168) from rfl, h168, hcap, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat, hsz]
    congr 1; omega
  have h28 : M.getMem (X.sp + 40#64) = 0xa0002010#64 := hFix.2.2.2.2.2.1
  have hne : X.sp + 32#64 ≠ M.getMem (X.sp + 40#64) + 8 := Tactic.ne_of_toNat (by
    rw [h28, fr_toNat htop (by norm_num), show (0xa0002010#64 + 8 : Word).toNat = 0xa0002018 from rfl]
    omega)
  unfold AtO at kL ⊢
  rv_introT h2
  rv_symTH hp stop [220] with [hL, hroom] using [free_contract hae hD h (bT :: bO :: X.live) bT]
  iterate 2 fr_side htop hwin hcode
  · -- `blez` is not taken: the capacity is positive
    exfalso
    rw [show M.getMem (X.sp + 360#64) = M.getMem (X.at_ 0x168) from rfl, h168, hcap] at hc
    simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc
    split_ifs at hc <;> omega
  iterate 4 fr_side htop hwin hcode
  · rw [sp_toNat htop]; omega
  · exact freePre_intro hA (List.mem_cons_self ..) hFix.2.2.2.2.2.1 hptr rfl h13
  · show X.sp.toNat % 16 = 0
    rw [sp_toNat htop]; omega
  · exact (hwin.callee (by show X.sp.toNat ≤ _; rw [sp_toNat htop]; omega)).after hcode
  iterate 2 fr_side htop hwin hcode
  all_goals
    have hm32 : m1.getMem (X.sp + 32#64) = 0xa0002008#64 := by
      rw [hret1_14 _ ?_]
      · exact hFix.2.2.2.2.1
      refine dw_above hA (List.mem_cons_self ..) ?_ ?_ ?_ ?_ ?_
      · simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hptr
      · simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13
      · show X.sp.toNat ≤ _
        rw [sp_toNat htop, fr_toNat htop (by norm_num)]; omega
      · rw [fr_toNat htop (by norm_num)]; omega
      · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact hne
    rw [hm32]
  iterate 4 decide
  · exact (WindowsH.after hwin (by simp only [hret1_17, hcode])).noCodeAt (by decide) (by decide)
  · -- the latch: `bT` freed, the buffer and the frame kept
    have hfs := free_step hae hA (List.mem_cons_self ..) (by exact h28) (by exact hptr) (by exact h13) hret1_14
      hret1_16
    simp only [List.erase_cons_head, Tactic.rf_set_x1, Tactic.rf_get_x2] at hfs
    obtain ⟨⟨h', hA'⟩, hw'⟩ := hfs
    have hn := hE.n_lt
    have hsz := ob_size hP.2.2.2.1
    obtain ⟨-, -, o3, -, o5, o6, -⟩ := hP.2.2.2.1
    simp only [GenF.Layouts.E.byteSize] at o6
    have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
    have hFW : FrameW (TabK.PW X) M (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 - r1 .x11)) :=
      fun a ha => by
        by_contra hne
        rcases hw' a hne with h1 | h1 | ⟨h1, h2, h3⟩
        · exact ha (.inl h1)
        · exact ha (.inr (.inl h1))
        · exact ha (.inr (.inr ⟨h1, h2, fun c hc => h3 c (List.mem_cons_of_mem _ hc)⟩))
    have hel := elistAtH_keep hP.2.2.2.2.2.2.2.2 fun a h1 h2 => by
      by_contra hne
      rw [List.length_map, outAt_length, Nat.mod_eq_of_lt (show X.pt.length < 64 from hn), hpw] at h2
      rw [hpw] at h1
      have h2' : a.toNat < bO.addr + 16 * X.N := h2
      rcases hw' a hne with h1' | h1' | ⟨-, -, h3⟩
      · omega
      · omega
      · exact h3 bO (List.mem_cons_self ..) ⟨h1, by simp only [Hole.stop]; omega⟩
    have hwf' := hwf
    rw [hae] at hwf'
    simp only [AllocEnv.image] at hwf'
    have hst := EnvH.static_setMem (a := 0xa0002008#64) (v := m1.getMem 0xa0002008#64 - r1 .x11) hret1_15
      (by rw [show (0xa0002008#64 : Word).toNat = 2684362760 from rfl]; omega)
    refine kL _ _ ⟨Pass.keep' he F hE hP hFW (by rw [MachineState.code_setMem]; exact hret1_17) hst rfl hMk hel, h',
      hA', ?_⟩
    obtain ⟨g, hg, -, hgi⟩ := hE.1.2.2.2.1.2
    by_cases htt : X.τ + X.D ≤ h'.list.top
    · refine Canon.hi_le hA'.1.2.2.1 (by rw [hA'.1.1]; simp only [Hole.stop] at o3; omega) htt fun b hb => ?_
      rcases List.mem_cons.1 hb with rfl | hb
      · exact o3
      · have := Canon.stop_le_hi hg.1.2.2.1 hb; omega
    · exact le_trans hA'.1.2.2.1.hi_le_top (by omega)

end TabK

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

open TabK in
-- The executor's run through the call and the stores, with the side goals it leaves, exceeds the default.
set_option maxHeartbeats 320000 in
set_option rv_sym.heap true in
/-- **The table loop** (labels 150 to 179): a step back to the head, or after the last step the free and the
latch. -/
theorem tab : TabGoal env p i L nN nM need := by
  intro X Q ret rest bO bT k j r M he F hE _ hT kT kL
  obtain ⟨a0, a1, b0, b1, -, -, hbot, h8, ho6, htop', hj, hKN, -⟩ := tl_addrs he F hT
  have hT' := hT
  obtain ⟨hP, -, -, hSc, -, h19, h20, -, -, -, -, hb, hA⟩ := hT'
  obtain ⟨cap, -, hcap1, hcap2, hptr, hsz, hlen, hel⟩ := tab_vec hSc
  have hbk := allocAt_block hA (List.mem_cons_self ..)
  have hsz' := le_alignSize (16 * cap)
  have hMk := hP.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, hcode⟩ := hP.1
  have h2 := hP.1.1
  have hp := F.hp
  have hL := F.hL
  have hM := F.hM (scaledNewList (X.pt.getD k 0))
  have hnM := F.roomM
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom hnM
  unfold AtO at kT kL ⊢
  rv_introT h2
  rv_symTH hp stop [300, 334] with [hL, hnM] using [hM]
  all_goals try first
    | (rw [inWindow_iff, a0]; omega) | (rw [a0]; omega) | (rw [inWindow_iff, a1]; omega) | (rw [a1]; omega)
    | (rw [inWindow_iff, b0]; omega) | (rw [b0]; omega) | (rw [inWindow_iff, b1]; omega) | (rw [b1]; omega)
  -- the side goals, before the branch (`hc` not yet in context)
  all_goals try (fail_if_success have _h := hc); first
    | (rw [← he, sp_toNat htop]; omega)
    | (rw [← he]; exact hS)
    | (simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; rw [h20, scaledNewList_length, hlen])
    | (show ∀ _ _, _; simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [h19, scaledNewList_limbs]; exact hel.2)
    | (show _ < _; simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [h19, List.length_map, scaledNewList_length]
       simp only [GenF.Layouts.E.byteSize]; omega)
    | (refine .inr ⟨?_, ?_, .inl ?_⟩ <;> (try rw [inWindow_iff]) <;> rw [h19, hptr] <;>
        (try simp only [scaledNewList_length, GenF.Layouts.E.byteSize]) <;> (try rw [← he]) <;> omega)
    | (rw [scaledNewList_length])
    | (simp only [Tactic.rf_get_x2]; rw [sp_toNat htop]; omega)
    | (rw [← he]; exact (hwin.callee (by rw [sp_toNat htop]; omega)).after hcode)
  all_goals try first
    | exact (WindowsH.after hwin (by simp only [MachineState.code_setMem, hret1_18, hcode])).noCodeAt
        (by rw [inWindow_iff, a0]; omega) (by decide)
    | exact (WindowsH.after hwin (by simp only [MachineState.code_setMem, hret1_18, hcode])).noCodeAt
        (by rw [inWindow_iff, a1]; omega) (by decide)
    | exact (WindowsH.after hwin (by simp only [MachineState.code_setMem, hret1_18, hcode])).noCodeAt
        (by rw [inWindow_iff, b0]; omega) (by decide)
    | exact (WindowsH.after hwin (by simp only [MachineState.code_setMem, hret1_18, hcode])).noCodeAt
        (by rw [inWindow_iff, b1]; omega) (by decide)
  all_goals first
    | (have hc' : ¬ r .x21 + 16#64 = r .x22 := hc
       refine kT _ _ ?_
       exact step_tl he F hE hT hret1_14 hret1_18 (tl_m1 he F hT hret1_14).1 (tl_m1 he F hT hret1_14).2 rfl rfl
         rfl rfl rfl rfl hMk hc')
    | (have hc' : r .x21 + 16#64 = r .x22 := hc
       exact free he F hE (step_fat he F hE hT hret1_14 hret1_18 (tl_m1 he F hT hret1_14).1
         (tl_m1 he F hT hret1_14).2 rfl rfl rfl hMk hc') kL)

end Rv64mc.ProofF.Multilinear.EqKernel

/-- info: 'Rv64mc.ProofF.Multilinear.EqKernel.tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.tab
