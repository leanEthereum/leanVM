/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.PA13

  **Part A13 of `verify_stacked_opening`** (labels 1072 to 1193): from C10 to C10a. `next_root`'s four words (frame
  slots `0x48`, `0x50`, `0x58`, `0x30`) are copied byte by byte to the 32 bytes at `a1` (`a13_c0` to `a13_c3`, one
  word each, `RC` after each word by `rc_step`); then `high`, the halves, the subspace's roots and inverses and
  `rounds` are freed in turn (`a13_s1` to `a13_s5`), each skipped where its capacity is zero, `J13` between them:
  the level's `Lv` with the blocks still to free, the frame's slots and the registers `RK` as at C10.
  `j13_root` builds `J13` after the copy (`lvParts_keepD`: the copy writes only the root's bytes), `j13_free` after
  a free.

  ## Main results

  * `rc_step`: one word's eight byte stores into the root.
  * `j13_root`, `j13_free`: `J13` after the root's copy and after a free.
  * `a13_proof`: `A13Goal`.
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA6
import Rv64mcFaithful.ProofF.Shared.Lemmas.BufAt

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)
open Rv64mc.Spec.Field

/-- **The root's copy after `j` of its four words**: words off the 32 bytes at `a` are `M0`'s, the first `8 j`
bytes are the root's. -/
def RC (M0 : MachineState) (a : Word) (root : List (BitVec 8)) (j : Nat) (M : MachineState) : Prop :=
  (∀ x : Word, x.toNat < a.toNat ∨ a.toNat + 32 ≤ x.toNat → M.getMem x = M0.getMem x) ∧
    ∀ k (h : k < root.length), k < 8 * j → M.getByte (a + BitVec.ofNat 64 k) = root[k]

theorem getByte_setByte_if {m : MachineState} {a b : Word} {c : BitVec 8} :
    (m.setByte a c).getByte b = if b = a then c else m.getByte b := by
  split
  · subst_vars; exact getByte_setByte_eq
  · exact getByte_setByte_ne ‹_›

/-- **One word's eight byte stores** (bytes 4 to 7, then 0 to 3) at `a + 8 j`: the root's next 8 bytes, the
allocator kept. -/
theorem rc_step {env : EnvH} {g : LHeap} {lv : List Hole} {M0 M : MachineState} {a w : Word}
    {root : List (BitVec 8)} {j : Nat} (hj : j < 4) (ha : a.toNat % 8 = 0) (ha32 : a.toNat + 32 < 2 ^ 64)
    (hl : root.length = 32) (hRC : RC M0 a root j M) (hAt : AllocAt env.alloc M g lv)
    (hK : Auto.KeepA env g (a + BitVec.ofNat 64 (8 * j)))
    (hw : ∀ k (h : k < 8), extractByte w k = root[8 * j + k]'(by omega))
    (a4 a5 a6 a7 a0 a1 a2 a3 : Word) (e4 : a4 = a + BitVec.ofNat 64 (8 * j + 4))
    (e5 : a5 = a + BitVec.ofNat 64 (8 * j + 5)) (e6 : a6 = a + BitVec.ofNat 64 (8 * j + 6))
    (e7 : a7 = a + BitVec.ofNat 64 (8 * j + 7)) (e0 : a0 = a + BitVec.ofNat 64 (8 * j + 0))
    (e1 : a1 = a + BitVec.ofNat 64 (8 * j + 1)) (e2 : a2 = a + BitVec.ofNat 64 (8 * j + 2))
    (e3 : a3 = a + BitVec.ofNat 64 (8 * j + 3)) :
    let M' := (((((((M.setByte a4 (BitVec.truncate 8 (w >>> 32))).setByte a5 (BitVec.truncate 8 (w >>> 40))).setByte
      a6 (BitVec.truncate 8 (w >>> 48))).setByte a7 (BitVec.truncate 8 (w >>> 56))).setByte a0
      (BitVec.truncate 8 w)).setByte a1 (BitVec.truncate 8 (w >>> 8))).setByte a2
      (BitVec.truncate 8 (w >>> 16))).setByte a3 (BitVec.truncate 8 (w >>> 24))
    RC M0 a root (j + 1) M' ∧ AllocAt env.alloc M' g lv := by
  intro M'
  have hA : ∀ i, i < 8 → alignToDword (a + BitVec.ofNat 64 (8 * j + i)) = a + BitVec.ofNat 64 (8 * j) := by
    intro i hi
    apply BitVec.eq_of_toNat_eq
    rw [toNat_alignToDword, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
    omega
  have hAn : (a + BitVec.ofNat 64 (8 * j)).toNat = a.toNat + 8 * j := toNat_add_ofNat (by omega)
  have hinj : ∀ i i', i < 8 → i' < 8 →
      (a + BitVec.ofNat 64 (8 * j + i) = a + BitVec.ofNat 64 (8 * j + i') ↔ i = i') := by
    intro i i' hi hi'
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    · rintro rfl; rfl
  subst e4 e5 e6 e7 e0 e1 e2 e3
  refine ⟨⟨fun x hx => ?_, fun k hk hk8 => ?_⟩, ?_⟩
  · have hne : ∀ i, i < 8 → x ≠ alignToDword (a + BitVec.ofNat 64 (8 * j + i)) := fun i hi e => by
      rw [hA i hi] at e
      have := congrArg BitVec.toNat e
      omega
    simp only [M']
    rw [getMem_setByte_ne (hne 3 (by decide)), getMem_setByte_ne (hne 2 (by decide)),
      getMem_setByte_ne (hne 1 (by decide)), getMem_setByte_ne (hne 0 (by decide)),
      getMem_setByte_ne (hne 7 (by decide)), getMem_setByte_ne (hne 6 (by decide)),
      getMem_setByte_ne (hne 5 (by decide)), getMem_setByte_ne (hne 4 (by decide))]
    exact hRC.1 x hx
  · by_cases hlo : k < 8 * j
    · have hal : alignToDword (a + BitVec.ofNat 64 k) ≠ a + BitVec.ofNat 64 (8 * j) := fun e => by
        have := congrArg BitVec.toNat e
        rw [toNat_alignToDword, toNat_add_ofNat (by omega), hAn] at this
        omega
      have hne : ∀ i, i < 8 → alignToDword (a + BitVec.ofNat 64 k) ≠
          alignToDword (a + BitVec.ofNat 64 (8 * j + i)) := fun i hi => by rw [hA i hi]; exact hal
      rw [getByte_congr (m := M) ?_]
      · exact hRC.2 k hk hlo
      simp only [M']
      rw [getMem_setByte_ne (hne 3 (by decide)), getMem_setByte_ne (hne 2 (by decide)),
        getMem_setByte_ne (hne 1 (by decide)), getMem_setByte_ne (hne 0 (by decide)),
        getMem_setByte_ne (hne 7 (by decide)), getMem_setByte_ne (hne 6 (by decide)),
        getMem_setByte_ne (hne 5 (by decide)), getMem_setByte_ne (hne 4 (by decide))]
    · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 8 ∧ k = 8 * j + i := ⟨k - 8 * j, by omega, by omega⟩
      have hwi := hw i hi
      simp only [extractByte] at hwi
      rw [← hwi]
      interval_cases i <;> simp (disch := decide) only [M', getByte_setByte_if, hinj] <;> simp
  · simp only [M']
    have hK' : ∀ i, i < 8 → Auto.KeepA env g (alignToDword (a + BitVec.ofNat 64 (8 * j + i))) := fun i hi => by
      rw [hA i hi]; exact hK
    exact Auto.allocAt_setByte (Auto.allocAt_setByte (Auto.allocAt_setByte (Auto.allocAt_setByte
      (Auto.allocAt_setByte (Auto.allocAt_setByte (Auto.allocAt_setByte (Auto.allocAt_setByte hAt
        (hK' 4 (by decide))) (hK' 5 (by decide))) (hK' 6 (by decide))) (hK' 7 (by decide))) (hK' 0 (by decide)))
        (hK' 1 (by decide))) (hK' 2 (by decide))) (hK' 3 (by decide))

/-- The registers the root's copy and the frees keep. -/
def RK (r r' : Reg → Word) : Prop :=
  r' .x8 = r .x8 ∧ r' .x9 = r .x9 ∧ r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x20 = r .x20 ∧ r' .x24 = r .x24 ∧
    r' .x25 = r .x25 ∧ r' .x27 = r .x27

theorem RK.trans {r r' r'' : Reg → Word} (h : RK r r') (h' : RK r' r'') : RK r r'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8⟩

/-- **Between the root's copy and C10a**: the level's `Lv` with the blocks `rem` still to free, the frame's slots
`M0`'s, the registers of `RK` `r0`'s. -/
def J13 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (al : List E)
    (gl : List Model.GluedClaimRust) (root : List (BitVec 8)) (δ : Nat) (M0 : MachineState) (r0 : Reg → Word)
    (rem : List Hole) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Lv X cfg sc ℓ al gl root rem δ t' r M ∧ (∀ o, o + 8 ≤ 0x380 → M.getMem (X.at_ o) = M0.getMem (X.at_ o)) ∧ RK r0 r

/-- **`J13` after a free** of the block `b` (`deallocate`'s post: the frame of the blocks still in use, the
allocator without `b` after `used -= size`). -/
theorem j13_free {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat} {M0 : MachineState} {r0 : Reg → Word}
    {rem : List Hole} {t' : Model.TState} {r r2 : Reg → Word} {M m1 : MachineState} {b : Hole} {g g' : LHeap}
    {lv : List Hole} {w : Word} {bV bS bR bF bA bG : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hOk : LvOk X cfg ℓ) (hGF : ∀ c ∈ gl, GluedFits X cfg ℓ al c)
    (hVF : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG)
    (hA : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (b :: rem) ++ X.live))
    (hfr : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (b :: rem), c ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (δ + grownP (al.length + 0) gl.length))
    (hTr : Tr X M t') (hsl : ∀ o, o + 8 ≤ 0x380 → M.getMem (X.at_ o) = M0.getMem (X.at_ o)) (hrk : RK r0 r)
    (hk : ∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M.getMem a)
    (hA2 : AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) g' (lv.erase b))
    (hc : m1.code = M.code) (h2 : r2 .x2 = X.sp) (hrk2 : RK r r2) :
    J13 X cfg sc ℓ al gl root δ M0 r0 rem t' r2 (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) := by
  set M2 := m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w with hM2
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsl0 := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hbl : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (b :: rem), c ∈ lv := fun c hc =>
    hperm.mem_iff.2 (List.mem_append_left _ hc)
  have hlv : ∀ c ∈ X.live, c ∈ lv := fun c hc => hperm.mem_iff.2 (List.mem_append_right _ hc)
  have hdis : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, c ∉ [b] := fun c hc hco => by
    rw [List.mem_singleton] at hco
    subst hco
    have hc' := List.nodup_iff_count_le_one.1 hnd c
    have h3 := List.count_pos_iff.2 hc
    simp only [List.count_append, List.count_cons_self] at hc' h3
    omega
  have hown : ∀ c ∈ [b], c ∈ lv := fun c hc => hbl c (by simp_all)
  have hheapW : StepW X.env lv (X.regs .x2) (BitVec.ofNat 64 X.env.alloc.heap) :=
    StepW.static (by rw [hAd]) (by rw [hAd]; omega)
  have hkM : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ c ∈ [b], ¬ c.Mem x.toNat) → M2.getMem x = M.getMem x :=
    fun x hx hb => by
      rw [hM2, MachineState.getMem_setMem_ne (fun e => hx (by rw [e]; exact hheapW))]
      exact hk x fun h => (stepW_erase h (by omega)).elim hx (hb b (by simp))
  have hcs : ∀ o, o < 0x380 → (X.at_ o).toNat = (X.regs .x2).toNat - 0x380 + o := fun o ho => by
    have e := Ctx.at_toNat hlo hhi ho
    unfold Ctx.at_ at e ⊢; omega
  have hsl2 : ∀ o, o < 0x380 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    rw [hM2, MachineState.getMem_setMem_ne (ne_tn' (by rw [hcs o ho, hAd]; omega))]
    exact hk _ (slot_nW hlo hhi ho)
  have hdis' : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bG ++ X.live, c ∉ [b] := fun c hc => hdis c (by
    simp only [List.mem_append] at hc ⊢
    rcases hc with ((((h | h) | h) | h) | h) | h <;> simp only [h, true_or, or_true])
  have hkey : ∀ o ∈ lvSlots, o < 0x380 := by decide
  have hc2 : M2.code = M.code := by simp only [hM2, MachineState.code_setMem, hc]
  obtain ⟨hV', h0e8, hlG', hlGc', hlD', hT'⟩ := lvParts_keepG3 (own := [b]) (r' := r2) hlo hae hP hA
    (fun c hc => by
      rcases List.mem_append.1 hc with hc | hc
      · exact hbl c (by simp only [List.mem_append] at hc ⊢; rcases hc with ((((h | h) | h) | h) | h) | h <;>
          simp only [h, true_or, or_true])
      · exact hlv c hc) hown hdis' hVF hLc hTr hkM
    (fun o ho _ _ _ => hsl2 o (hkey o ho)) h2 hc2
  have ag : ∀ c ∈ bA, Agree M M2 (c.addr / 8 * 8) (c.addr + c.size) := fun c hc x t1 t3 => by
    have hcl : c ∈ lv := hbl c (by simp [hc])
    have h8 := (hA.1.2.2.1.block c hcl).2.1
    have hm : c.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
    exact hkM x (nW_of hA hlo' (.inr (.inl ⟨c, hcl, hm⟩)))
      (not_own hA hown hcl (hdis c (by simp [hc])) hm)
  obtain ⟨-, hEV, hlAc, -⟩ := hLc
  have hd : ∀ k, 0x260 + k ∈ [0x260, 0x268, 0x270] →
      M2.getMem (X.at_ 0x260 + BitVec.ofNat 64 k) = M.getMem (X.at_ 0x260 + BitVec.ofNat 64 k) := fun k hk => by
    rw [X.at_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h <;> rw [h] <;> exact hsl2 _ (by decide)
  have hEV' := EVecAtH.agree hEV (hd _ (by decide)) (hd _ (by decide)) (hd _ (by decide)) ag
  have hpe : (lv.erase b).Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ rem ++ X.live) := by
    have h3 : (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ (b :: rem) ++ X.live).Perm
        (b :: (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ rem ++ X.live)) := by
      simpa only [List.append_assoc, List.cons_append] using
        (List.perm_middle (l₁ := bV ++ bS ++ bR ++ bF ++ bA ++ bG) (a := b) (l₂ := rem ++ X.live))
    have h4 := h3.erase b
    rw [List.erase_cons_head] at h4
    exact (hperm.erase b).trans h4
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by rw [hae]; decide
  have hhi2 : g'.list.hi ≤ g.list.hi := by
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    have e3 := hA2.1.1
    have e4 := hA2.1.2.1
    have := GhostOk.bottom_le_hi hA.1 hbt
    have := hA.1.2.2.1.hi_le_top
    exact hA2.1.2.2.1.hi_le (by omega) (by omega) fun c hc => hA.1.2.2.1.stop_le_hi (List.mem_of_mem_erase hc)
  refine ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hV', ⟨h0e8, hEV', ?_, hlG', hlGc', hlD'⟩,
    ⟨g', lv.erase b, hA2, hpe, fun c hc => hfr c ?_, by omega⟩, hT'⟩,
    fun o ho => (hsl2 o (by omega)).trans (hsl o ho), hrk.trans hrk2⟩
  · rw [X.at_add, hsl2 _ (by decide), ← X.at_add, hlAc]
  · simp only [List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true]

theorem j13_regs {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat} {M0 : MachineState} {r0 : Reg → Word}
    {rem : List Hole} {t' : Model.TState} {r r' : Reg → Word} {M : MachineState}
    (h : J13 X cfg sc ℓ al gl root δ M0 r0 rem t' r M) (h2 : r' .x2 = X.sp) (hk : RK r r') :
    J13 X cfg sc ℓ al gl root δ M0 r0 rem t' r' M :=
  ⟨lv_regs h.1 h2, h.2.1, h.2.2.trans hk⟩

theorem ofNat_ne0 {c : Nat} (hc : c < 2 ^ 64) (h : BitVec.ofNat 64 c = 0#64) : c = 0 := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this

/-- **A word's bytes**: the 8 bytes at an aligned `a` are its word's. -/
theorem word_bytes {M : MachineState} {a : Word} {bs : List (BitVec 8)} (h : BytesAt M a bs)
    (ha : a.toNat % 8 = 0) (hl : 8 ≤ bs.length) (k : Nat) (hk : k < 8) :
    extractByte (M.getMem a) k = bs[k]'(by omega) := by
  rw [← getByte_aligned ha hk]; exact h.2 k (by omega)

/-- **A frame slot misses the root's 32 bytes** (on the caller's stack or in the heap). -/
theorem slot_off {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi : (X.regs .x2).toNat ≤ 0xc0000000) (ha : (X.regs .x11).toNat % 8 = 0)
    (hD : DstOk X.env (X.regs .x2) (X.regs .x11) GenF.Layouts.Digest.byteSize) {o : Nat} (ho : o + 8 ≤ 0x380) :
    (X.at_ o).toNat + 8 ≤ (X.regs .x11).toNat ∨ (X.regs .x11).toNat + 32 ≤ (X.at_ o).toNat := by
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  unfold DstOk at hD
  simp only [GenF.Layouts.Digest.byteSize] at hD
  unfold Ctx.at_ at e ⊢
  rcases hD with h | h | h <;> omega

/-- **The root's word `j` keeps the allocator**: off the heap, or in a block of the caller's. -/
theorem keepA_root {X : Ctx} {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv)
    (hlv : ∀ b ∈ X.live, b ∈ lv) (hO : OffFree X.env X.live (X.regs .x11) GenF.Layouts.Digest.byteSize)
    (ha32 : (X.regs .x11).toNat + 32 < 2 ^ 64) {j : Nat} (hj : j < 4) :
    Auto.KeepA X.env g (X.regs .x11 + BitVec.ofNat 64 (8 * j)) := by
  have e : (X.regs .x11 + BitVec.ofNat 64 (8 * j)).toNat = (X.regs .x11).toNat + 8 * j := toNat_add_ofNat (by omega)
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  unfold OffFree at hO
  simp only [GenF.Layouts.Digest.byteSize] at hO
  rcases hO with h | ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
  · omega
  · exact Auto.keepA_out hA.1 ⟨by omega, by omega⟩
  · have hm := hA.1.2.2.1.mem (List.mem_append_right _ (hlv b hb))
    have e1 := hA.1.1
    have e2 := hA.1.2.1
    simp only [Hole.stop] at hm
    exact Auto.keepA_live hA.1 (by omega) (hlv b hb) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **The level's frame, locals but the root, and transcript kept** by a change inside a step's write set and the
root's 32 bytes at `a1` (on the caller's stack or in a block in use, apart from the transcript, its `Proof` and its
blocks), that leaves `lvSlots` alone. -/
theorem lvParts_keepD {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {t' : Model.TState} {r r' : Reg → Word}
    {M M' : MachineState} {bV bS bR bF bA bG : List Hole} {g : LHeap} {lv : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hAt : AllocAt X.env.alloc M g lv) (hsub : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, b ∈ lv)
    (hfr : ∀ b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG, b ∉ X.live)
    (hV : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl root bA bG) (hT : Tr X M t')
    (hk : ∀ x, ¬ StepW X.env lv (X.regs .x2) x →
      ¬ ((X.regs .x11).toNat ≤ x.toNat ∧ x.toNat < (X.regs .x11).toNat + 32) → M'.getMem x = M.getMem x)
    (hsl : ∀ o ∈ lvSlots, M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (h2 : r' .x2 = X.sp) (hc : M'.code = M.code) :
    VFr X cfg sc r' M' bV bS bR bF ∧ M'.getMem (X.at_ 0xe8) = BitVec.ofNat 64 ℓ ∧
      EVecAtH M' (X.at_ 0x260) (al.map Model.limbs) bA ∧
      M'.getMem (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap al.length) ∧
      VecAtH GenF.Layouts.GluedClaim.byteSize GluedClaimAtH M' (X.at_ 0x278) gl bG ∧
      M'.getMem (X.at_ 0x278 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap gl.length) ∧
      Tr X M' t' := by
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hlv : ∀ b ∈ X.live, b ∈ lv := fun b hb => hsub b (by simp [hb])
  obtain ⟨hTP, hbsl, hOT, hOP, -, h11a, -, hD11, hO11, hAp, hApP, hApB, -⟩ := hP
  have hO32 : OffFree X.env X.live (X.regs .x11) 32 := hO11
  let W : Word → Prop := fun x => StepW X.env lv (X.regs .x2) x ∨
    ((X.regs .x11).toNat ≤ x.toNat ∧ x.toNat < (X.regs .x11).toNat + 32)
  have hkW : FrameW W M M' := fun x hx => hk x (fun h => hx (.inl h)) fun h => hx (.inr h)
  have ag : ∀ b, b ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG → Agree M M' (b.addr / 8 * 8) (b.addr + b.size) := by
    intro b hb x h1 h2
    have hbl := hsub b (List.mem_append_left _ hb)
    have h8 := (hAt.1.2.2.1.block b hbl).2.1
    refine hk x (nW_of hAt hlo' (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩)))
      fun ⟨t1, t2⟩ => off_not_own hAt.1 hlv hO32 hbl (hfr b hb) t1 t2 (by omega) h2
  have sl : ∀ o, o ∈ lvSlots → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl
  have hd : ∀ o k, o + k ∈ lvSlots →
      M'.getMem (X.at_ o + BitVec.ofNat 64 k) = M.getMem (X.at_ o + BitVec.ofNat 64 k) :=
    fun o k h => by rw [X.at_add]; exact hsl _ h
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hS, hC⟩,
    ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩,
    ⟨hvb, hvlt, hvel⟩, ⟨hsv, s1, s2, s3⟩, ⟨hcR, hcF, hcq, c1, c2, c3, c4⟩⟩ := hV
  obtain ⟨l1, hlA, hlAc, hlG, hlGc, -⟩ := hLc
  obtain ⟨hT1, hq⟩ := hT
  refine ⟨⟨⟨h2, (sl _ (by decide)).trans f1, (sl _ (by decide)).trans f2, (sl _ (by decide)).trans f3,
    (sl _ (by decide)).trans f4, (sl _ (by decide)).trans f5, (sl _ (by decide)).trans f6,
    (sl _ (by decide)).trans f7, (sl _ (by decide)).trans f8, (sl _ (by decide)).trans f9,
    (sl _ (by decide)).trans f10, (sl _ (by decide)).trans f11, (sl _ (by decide)).trans f12,
    (sl _ (by decide)).trans f13, ?_, ?_, hc.trans hC⟩,
    ⟨⟨(sl _ (by decide)).trans a1, (sl _ (by decide)).trans a2, (sl _ (by decide)).trans a3,
      (sl _ (by decide)).trans a4⟩, (sl _ (by decide)).trans a5, (sl _ (by decide)).trans a6⟩, ?_,
    ⟨EVecAtH.agree hsv (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])), (sl _ (by decide)).trans s1, (sl _ (by decide)).trans s2,
      (sl _ (by decide)).trans s3⟩, ⟨?_, ?_, by rw [sl 0x98 (by decide)]; exact hcq, (sl _ (by decide)).trans c1,
      (sl _ (by decide)).trans c2,
      (sl _ (by decide)).trans c3, (sl _ (by decide)).trans c4⟩⟩,
    (sl _ (by decide)).trans l1, EVecAtH.agree hlA (hd _ _ (by decide)) (hd _ _ (by decide))
      (hd _ _ (by decide)) (fun b hb => ag b (by simp [hb])), (hd _ _ (by decide)).trans hlAc, ?_,
      (hd _ _ (by decide)).trans hlGc, ?_⟩
  · refine hFW.trans hkW fun a ha => ?_
    unfold Ctx.Wr HeapW MayWriteH
    rcases ha with ha | ⟨t1, t2⟩
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, hlv b hb, List.not_mem_nil, hm⟩⟩))
    · exact .inr (.inl (.inr ⟨t1, by simpa only [GenF.Layouts.Digest.byteSize] using t2⟩))
  · refine X.env.static_frameW hS hkW fun a ha => ?_
    rcases ha with ha | ⟨t1, t2⟩
    · unfold StepW MayWriteH at ha
      rcases ha with h | h | h | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · unfold DstOk at hD11
      simp only [GenF.Layouts.Digest.byteSize] at hD11
      rcases hD11 with h | h | h <;> omega
  · unfold ValsAt
    rw [sl 0x108 (by decide)]
    refine ⟨hvb, hvlt, elist_agree (by simpa [Ctx.n] using hvb) (fun b hb => ag b (by simp [hb])) hvel⟩
  · refine SlotsVecH.agree hcR (by decide) (sl _ (by decide)) (sl _ (by decide)) (fun o h => by cases h)
      (fun b hb => ag b (by simp [hb])) fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · refine SlotsVecH.agree hcF (by decide) (sl _ (by decide)) (sl _ (by decide))
      (fun o h => by cases h; exact sl _ (by decide)) (fun b hb => ag b (by simp [hb]))
      fun p x h1 h2 he => ⟨he.1, ?_⟩
    exact (h2 p (by omega) (by omega)).trans he.2
  · exact VecAtH.agree hlG (by decide) (hd _ _ (by decide)) (hd _ _ (by decide)) (hd _ _ (by decide))
      (fun b hb => ag b (by simp [hb])) fun p x eb h1 h2 h3 he => GluedClaimAtH.agree h1 h2 h3 he
  · -- the transcript, its `Proof` and the proof's blocks, each apart from the root
    have hTa := hT1.aligned
    have hTn := hT1.nowrap
    unfold Apart at hAp hApP
    simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Digest.byteSize, GenF.Layouts.Proof.byteSize]
      at hTn hAp hApP
    have hTnW : ∀ x : Word, (X.regs .x10).toNat ≤ x.toNat →
        x.toNat < (X.regs .x10).toNat + GenF.Layouts.Transcript.byteSize → ¬ W x := fun x h1 h2 => by
      rintro (hw | ⟨t1, t2⟩)
      · exact region_nW hAt hlo' hlv (by decide) hTa hTP.2.1 hOT h1 h2 hw
      · simp only [GenF.Layouts.Transcript.byteSize] at h2; omega
    have hpq : proofAddr M' (X.regs .x10) = proofAddr M (X.regs .x10) := by
      unfold proofAddr
      refine hkW _ (hTnW _ ?_ ?_) <;> rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)] <;>
        simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] <;> omega
    refine ⟨TranscriptAtH.keep hT1 hkW hTnW (fun x h1 h2 => ?_) (fun b hb x h1 h2 => ?_), hpq.trans hq⟩
    · rw [hq] at h1 h2
      have hR := hTP.2.2.1
      unfold ReadOk at hR
      simp only [GenF.Layouts.Proof.byteSize] at h1 h2 hR
      rintro (hw | ⟨t1, t2⟩)
      · exact proof_nW hAt hlo' hlv hae (by decide) hTP.2.2.1 hOP h1 (by simpa using h2) hw
      · rcases hR with h | ⟨-, h | h⟩ <;> omega
    · have hbl := hlv b (hbsl b hb)
      have h8 := (hAt.1.2.2.1.block b hbl).2.1
      have hbt := (hAt.1.2.2.1.mem (List.mem_append_right _ hbl))
      have e2 := hAt.1.2.1
      simp only [Hole.stop] at hbt
      have hA := hApB b hb
      unfold Apart at hA
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hA
      simp only [GenF.Layouts.Digest.byteSize] at hA
      rintro (hw | ⟨t1, t2⟩)
      · exact nW_of hAt hlo' (.inr (.inl ⟨b, hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩)) hw
      · omega

/-- **`J13` after the root's copy**: the level's `Lv` at the new root, its blocks still to free `more'` (a
permutation of `Gl`'s), from the 32 byte stores (`RC` after the four words). -/
theorem j13_root {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {al : List E}
    {gl0 gl : List Model.GluedClaimRust} {root0 root : List (BitVec 8)} {δ : Nat} {more more' : List Hole}
    {t' : Model.TState} {r r4 : Reg → Word} {M M4 : MachineState} {bV bS bR bF bA bG : List Hole} {g : LHeap}
    {lv : List Hole}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hae : X.env.alloc = AllocEnv.image) (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m)
    (hOk : LvOk X cfg ℓ) (hGF : ∀ c ∈ gl0, GluedFits X cfg ℓ al c) (hgl : gl0 = gl)
    (hVF : VFr X cfg sc r M bV bS bR bF) (hLc : LcAt X M ℓ al gl0 root0 bA bG)
    (hA : AllocAt X.env.alloc M g lv) (hperm : lv.Perm (bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more ++ X.live))
    (hfr : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ more, c ∉ X.live)
    (hhi' : g.list.hi ≤ X.τ + (δ + grownP (al.length + 0) gl0.length)) (hTr : Tr X M t')
    (hmore : more.Perm more') (hrl : root.length = 32)
    (hRC : RC M (X.regs .x11) root 4 M4) (hA4 : AllocAt X.env.alloc M4 g lv) (hc4 : M4.code = X.m.code)
    (h2 : r4 .x2 = X.sp) (hrk : RK r r4) :
    J13 X cfg sc ℓ al gl root δ M r more' t' r4 M4 := by
  subst hgl
  have ha := hP.2.2.2.2.2.1
  have hD := hP.2.2.2.2.2.2.2.1
  have ha32 : (X.regs .x11).toNat + 32 < 2 ^ 64 := by
    have h := hLc.2.2.2.2.2
    have h1 := h.2.1
    rw [h.1] at h1
    exact h1
  have hoff : ∀ o, o + 8 ≤ 0x380 → M4.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hRC.1 _ (by have := slot_off hlo hhi ha hD ho; omega)
  have hsub : ∀ c ∈ bV ++ bS ++ bR ++ bF ++ bA ++ bG ++ X.live, c ∈ lv := fun c hc => hperm.mem_iff.2 (by
    simp only [List.mem_append] at hc ⊢
    rcases hc with ((((((h | h) | h) | h) | h) | h) | h) <;> simp only [h, true_or, or_true])
  have hlsl : ∀ o ∈ lvSlots, o + 8 ≤ 0x380 := by decide
  have hcode : M.code = X.m.code := hVF.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hV', h0e8, hEV, hEVc, hVG, hVGc, hT'⟩ := lvParts_keepD (r' := r4) hlo hae hP hA hsub
    (fun c hc => hfr c (List.mem_append_left _ hc)) hVF hLc hTr
    (fun x _ hx => hRC.1 x (by omega)) (fun o ho => hoff o (hlsl o ho)) h2 (hc4.trans hcode.symm)
  refine ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hV', ⟨h0e8, hEV, hEVc, hVG, hVGc, ?_⟩,
    ⟨g, lv, hA4, hperm.trans ?_, fun c hc => hfr c ?_, hhi'⟩, hT'⟩, hoff, hrk⟩
  · exact ⟨hrl, by rw [hrl]; exact ha32, fun k hk => hRC.2 k hk (by omega)⟩
  · exact ((hmore.append_left _).append_right _)
  · exact (((List.Perm.refl _).append hmore.symm).subset) hc

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option maxHeartbeats 580000 in -- one executor run through a word's load and its eight byte stores
set_option rv_sym.heap true in
/-- **Labels 1072 to 1088**: `next_root`'s first word (`0x48`) into the root's bytes 0 to 7. -/
theorem a13_c0 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {M0 : MachineState}
    {root : List (BitVec 8)} {g : LHeap} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', r' .x2 = X.sp → r' .x14 = X.regs .x11 → RK r r' → RC M0 (X.regs .x11) root 1 M' →
      AllocAt X.env.alloc M' g lv → M'.code = X.m.code → AtV p i Q ret top rest 2178 r' M')
    (h2 : r .x2 = X.sp) (hRC : RC M0 (X.regs .x11) root 0 M) (hAt : AllocAt X.env.alloc M g lv)
    (hcode : M.code = X.m.code) (hK : Auto.KeepA X.env g (X.regs .x11 + BitVec.ofNat 64 (8 * 0)))
    (ha : (X.regs .x11).toNat % 8 = 0) (ha32 : (X.regs .x11).toNat + 32 < 2 ^ 64) (hl : root.length = 32)
    (hw : ∀ k (h : k < 8), extractByte (M.getMem (X.sp + 72#64)) k = root[8 * 0 + k]'(by omega))
    (he0 : M.getMem (X.sp + 224#64) = X.regs .x11) :
    AtV p i Q ret top rest 2144 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hp := F.hp
  have hL := F.hL
  have hR := h2
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2178] with [hL]
  refine k _ _ rfl (by simp only [Tactic.rf_get_x14]; exact he0) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (rc_step (j := 0) (by decide) ha ha32 hl hRC hAt hK hw _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
    (rc_step (j := 0) (by decide) ha ha32 hl hRC hAt hK hw _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    (by simp only [MachineState.code_setByte]; exact hcode)
  all_goals simp [he0]

set_option maxHeartbeats 580000 in -- one executor run through a word's load and its eight byte stores
set_option rv_sym.heap true in
/-- **Labels 1089 to 1104**: `next_root`'s word at `0x50` into the root's bytes 8 to 15. -/
theorem a13_c1 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {M0 : MachineState}
    {root : List (BitVec 8)} {g : LHeap} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', r' .x2 = X.sp → r' .x14 = X.regs .x11 → RK r r' → RC M0 (X.regs .x11) root 2 M' →
      AllocAt X.env.alloc M' g lv → M'.code = X.m.code → AtV p i Q ret top rest 2210 r' M')
    (h2 : r .x2 = X.sp) (h14 : r .x14 = X.regs .x11) (hRC : RC M0 (X.regs .x11) root 1 M)
    (hAt : AllocAt X.env.alloc M g lv)
    (hcode : M.code = X.m.code) (hK : Auto.KeepA X.env g (X.regs .x11 + BitVec.ofNat 64 (8 * 1)))
    (ha : (X.regs .x11).toNat % 8 = 0) (ha32 : (X.regs .x11).toNat + 32 < 2 ^ 64) (hl : root.length = 32)
    (hw : ∀ k (h : k < 8), extractByte (M.getMem (X.sp + 80#64)) k = root[8 * 1 + k]'(by omega)) :
    AtV p i Q ret top rest 2178 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hp := F.hp
  have hL := F.hL
  have hR := And.intro h2 h14
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2210] with [hL]
  refine k _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (rc_step (j := 1) (by decide) ha ha32 hl hRC hAt hK hw _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
    (rc_step (j := 1) (by decide) ha ha32 hl hRC hAt hK hw _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    (by simp only [MachineState.code_setByte]; exact hcode)
  all_goals simp

set_option maxHeartbeats 580000 in -- one executor run through a word's load and its eight byte stores
set_option rv_sym.heap true in
/-- **Labels 1105 to 1120**: `next_root`'s word at `0x58` into the root's bytes 16 to 23. -/
theorem a13_c2 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {M0 : MachineState}
    {root : List (BitVec 8)} {g : LHeap} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', r' .x2 = X.sp → r' .x14 = X.regs .x11 → RK r r' → RC M0 (X.regs .x11) root 3 M' →
      AllocAt X.env.alloc M' g lv → M'.code = X.m.code → AtV p i Q ret top rest 2242 r' M')
    (h2 : r .x2 = X.sp) (h14 : r .x14 = X.regs .x11) (hRC : RC M0 (X.regs .x11) root 2 M)
    (hAt : AllocAt X.env.alloc M g lv)
    (hcode : M.code = X.m.code) (hK : Auto.KeepA X.env g (X.regs .x11 + BitVec.ofNat 64 (8 * 2)))
    (ha : (X.regs .x11).toNat % 8 = 0) (ha32 : (X.regs .x11).toNat + 32 < 2 ^ 64) (hl : root.length = 32)
    (hw : ∀ k (h : k < 8), extractByte (M.getMem (X.sp + 88#64)) k = root[8 * 2 + k]'(by omega)) :
    AtV p i Q ret top rest 2210 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hp := F.hp
  have hL := F.hL
  have hR := And.intro h2 h14
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2242] with [hL]
  refine k _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (rc_step (j := 2) (by decide) ha ha32 hl hRC hAt hK hw _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
    (rc_step (j := 2) (by decide) ha ha32 hl hRC hAt hK hw _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    (by simp only [MachineState.code_setByte]; exact hcode)
  all_goals simp

set_option maxHeartbeats 580000 in -- one executor run through a word's load and its eight byte stores
set_option rv_sym.heap true in
/-- **Labels 1121 to 1136**: `next_root`'s word at `0x30` into the root's bytes 24 to 31. -/
theorem a13_c3 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {M0 : MachineState}
    {root : List (BitVec 8)} {g : LHeap} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', r' .x2 = X.sp → r' .x14 = X.regs .x11 → RK r r' → RC M0 (X.regs .x11) root 4 M' →
      AllocAt X.env.alloc M' g lv → M'.code = X.m.code → AtV p i Q ret top rest 2274 r' M')
    (h2 : r .x2 = X.sp) (h14 : r .x14 = X.regs .x11) (hRC : RC M0 (X.regs .x11) root 3 M)
    (hAt : AllocAt X.env.alloc M g lv)
    (hcode : M.code = X.m.code) (hK : Auto.KeepA X.env g (X.regs .x11 + BitVec.ofNat 64 (8 * 3)))
    (ha : (X.regs .x11).toNat % 8 = 0) (ha32 : (X.regs .x11).toNat + 32 < 2 ^ 64) (hl : root.length = 32)
    (hw : ∀ k (h : k < 8), extractByte (M.getMem (X.sp + 48#64)) k = root[8 * 3 + k]'(by omega)) :
    AtV p i Q ret top rest 2242 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hp := F.hp
  have hL := F.hL
  have hR := And.intro h2 h14
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [2274] with [hL]
  refine k _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (rc_step (j := 3) (by decide) ha ha32 hl hRC hAt hK hw _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
    (rc_step (j := 3) (by decide) ha ha32 hl hRC hAt hK hw _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    (by simp only [MachineState.code_setByte]; exact hcode)
  all_goals simp
set_option rv_sym.heap true in
/-- **Labels 1137 to 1148**: `ALLOC` into `x23`; `high` (capacity `0xa8`, pointer `0x158`) freed. -/
theorem a13_s1 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust}
    {sc : List E} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat}
    {M0 : MachineState} {r0 : Reg → Word} {rem : List Hole} {t' : Model.TState} {cap : Nat} {bs : List Hole}
    {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', J13 X cfg sc ℓ al gl root δ M0 r0 rem t' r' M' → r' .x23 = BitVec.ofNat 64 X.env.alloc.heap →
      AtV p i Q ret top rest 2298 r' M')
    (hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M)
    (hc : M0.getMem (X.at_ 0xa8) = BitVec.ofNat 64 cap) (hcl : 16 * cap < 2 ^ 64)
    (hbuf : BufH (M0.getMem (X.at_ 0x158)) (16 * cap) bs) :
    AtV p i Q ret top rest 2274 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩ := hJ
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have h120 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap :=
    (hsl 0x120 (by decide)).trans ((hsl 0x120 (by decide)).symm.trans hVF.2.1.2.2)
  have ha8 : M.getMem (X.sp + 168#64) = BitVec.ofNat 64 cap := (hsl 0xa8 (by decide)).trans hc
  have h158 : M.getMem (X.sp + 344#64) = M0.getMem (X.at_ 0x158) := hsl 0x158 (by decide)
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M :=
    ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩
  have hcl' : cap < 2 ^ 64 := by omega
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · have hR := h2
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2298, 2290] with [hL]
    · exact k _ _ (j13_regs hJ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h120
    · exact absurd (by rw [ha8, show cap = 0 by omega]) hc
  · have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
    have hR := h2
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2298] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl' (ha8.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [ha8, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · rw [h120]
      rw [h120] at hret1_9
      refine k _ _ (j13_free hlo hhi2 hae hP hOk hGF hVF hLc hA (by simpa using hperm) (by simpa using hfr) hhi hTr
        hsl hrk hret1_14 hret1_18.get hret1_19 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl

set_option rv_sym.heap true in
/-- **Labels 1149 to 1161**: the inverses' copy's capacity and pointer into `x21`, `x22`; the halves (capacity
`0x128`, pointer `0x0`) freed. -/
theorem a13_s2 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust}
    {sc : List E} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat}
    {M0 : MachineState} {r0 : Reg → Word} {rem : List Hole} {t' : Model.TState} {cap : Nat} {bs : List Hole}
    {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', J13 X cfg sc ℓ al gl root δ M0 r0 rem t' r' M' → r' .x23 = BitVec.ofNat 64 X.env.alloc.heap →
      r' .x21 = M0.getMem (X.at_ 0x138) → r' .x22 = M0.getMem (X.at_ 0x130) →
      AtV p i Q ret top rest 2324 r' M')
    (hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M)
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) (hc : M0.getMem (X.at_ 0x128) = BitVec.ofNat 64 cap)
    (hcl : 16 * cap < 2 ^ 64)
    (hbuf : BufH (M0.getMem (X.at_ 0x0)) (16 * cap) bs) :
    AtV p i Q ret top rest 2298 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩ := hJ
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have h120 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap :=
    (hsl 0x120 (by decide)).trans ((hsl 0x120 (by decide)).symm.trans hVF.2.1.2.2)
  have ha8 : M.getMem (X.sp + 296#64) = BitVec.ofNat 64 cap := (hsl 0x128 (by decide)).trans hc
  have h158 : M.getMem X.sp = M0.getMem (X.at_ 0x0) := by
    rw [show X.sp = X.at_ 0 from (BitVec.add_zero _).symm]; exact hsl 0 (by decide)
  have h138 : M.getMem (X.sp + 312#64) = M0.getMem (X.at_ 0x138) := hsl 0x138 (by decide)
  have h130 : M.getMem (X.sp + 304#64) = M0.getMem (X.at_ 0x130) := hsl 0x130 (by decide)
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M :=
    ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩
  have hcl' : cap < 2 ^ 64 := by omega
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · have hR := And.intro h2 h23
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2324, 2316] with [hL]
    · exact k _ _ (j13_regs hJ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl h138 h130
    · exact absurd (by rw [ha8, show cap = 0 by omega]) hc
  · have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 h23
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2324] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl' (ha8.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [ha8, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · refine k _ _ (j13_free hlo hhi2 hae hP hOk hGF hVF hLc hA (by simpa using hperm) (by simpa using hfr) hhi hTr
        hsl hrk hret1_14 hret1_18.get hret1_19 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl h138 h130

set_option rv_sym.heap true in
/-- **Labels 1162 to 1172**: the subspace's roots (capacity `0x220`, pointer `0x228`) freed. -/
theorem a13_s3 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust}
    {sc : List E} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat}
    {M0 : MachineState} {r0 : Reg → Word} {rem : List Hole} {t' : Model.TState} {cap : Nat} {bs : List Hole}
    {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', J13 X cfg sc ℓ al gl root δ M0 r0 rem t' r' M' → r' .x23 = BitVec.ofNat 64 X.env.alloc.heap →
      r' .x21 = M0.getMem (X.at_ 0x138) → r' .x22 = M0.getMem (X.at_ 0x130) →
      AtV p i Q ret top rest 2346 r' M')
    (hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M)
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) (h21 : r .x21 = M0.getMem (X.at_ 0x138))
    (h22 : r .x22 = M0.getMem (X.at_ 0x130)) (hc : M0.getMem (X.at_ 0x220) = BitVec.ofNat 64 cap)
    (hcl : 8 * cap < 2 ^ 64)
    (hbuf : BufH (M0.getMem (X.at_ 0x228)) (8 * cap) bs) :
    AtV p i Q ret top rest 2324 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩ := hJ
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have h120 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap :=
    (hsl 0x120 (by decide)).trans ((hsl 0x120 (by decide)).symm.trans hVF.2.1.2.2)
  have ha8 : M.getMem (X.sp + 544#64) = BitVec.ofNat 64 cap := (hsl 0x220 (by decide)).trans hc
  have h158 : M.getMem (X.sp + 552#64) = M0.getMem (X.at_ 0x228) := hsl 0x228 (by decide)
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M :=
    ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩
  have hcl' : cap < 2 ^ 64 := by omega
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · have hR := And.intro h2 (And.intro h23 (And.intro h21 h22))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2346, 2338] with [hL]
    · exact k _ _ (j13_regs hJ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl rfl
    · exact absurd (by rw [ha8, show cap = 0 by omega]) hc
  · have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 (And.intro h23 (And.intro h21 h22))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2346] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl' (ha8.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [ha8, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · refine k _ _ (j13_free hlo hhi2 hae hP hOk hGF hVF hLc hA (by simpa using hperm) (by simpa using hfr) hhi hTr
        hsl hrk hret1_14 hret1_18.get hret1_19 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl rfl

set_option rv_sym.heap true in
/-- **Labels 1173 to 1182**: the subspace's inverses (capacity `x21`, pointer `x22`, size `0x40`) freed. -/
theorem a13_s4 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust}
    {sc : List E} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat}
    {M0 : MachineState} {r0 : Reg → Word} {rem : List Hole} {t' : Model.TState} {cap : Nat} {bs : List Hole}
    {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', J13 X cfg sc ℓ al gl root δ M0 r0 rem t' r' M' → r' .x23 = BitVec.ofNat 64 X.env.alloc.heap →
      r' .x21 = M0.getMem (X.at_ 0x138) → r' .x22 = M0.getMem (X.at_ 0x130) →
      AtV p i Q ret top rest 2366 r' M')
    (hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M)
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) (h21 : r .x21 = M0.getMem (X.at_ 0x138))
    (h22 : r .x22 = M0.getMem (X.at_ 0x130)) (hcap : M0.getMem (X.at_ 0x138) = BitVec.ofNat 64 cap)
    (h40 : M0.getMem (X.at_ 0x40) = BitVec.ofNat 64 (8 * cap)) (hcl : 8 * cap < 2 ^ 64)
    (hbuf : BufH (M0.getMem (X.at_ 0x130)) (8 * cap) bs) :
    AtV p i Q ret top rest 2346 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩ := hJ
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have h120 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap :=
    (hsl 0x120 (by decide)).trans ((hsl 0x120 (by decide)).symm.trans hVF.2.1.2.2)
  have ha8 : M.getMem (X.sp + 64#64) = BitVec.ofNat 64 (8 * cap) := (hsl 0x40 (by decide)).trans h40
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M :=
    ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩
  have hcl' : cap < 2 ^ 64 := by omega
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · have hR := And.intro h2 (And.intro h23 (And.intro h21 h22))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2366, 2358] with [hL]
    · exact k _ _ (j13_regs hJ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl rfl
    · exact absurd (by rw [hcap, show cap = 0 by omega]) hc
  · have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 (And.intro h23 (And.intro h21 h22))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2366] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl' (hcap.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [ha8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
    · refine k _ _ (j13_free hlo hhi2 hae hP hOk hGF hVF hLc hA (by simpa using hperm) (by simpa using hfr) hhi hTr
        hsl hrk hret1_14 hret1_18.get hret1_19 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl rfl

set_option rv_sym.heap true in
/-- **Labels 1183 to 1193**: `rounds` (capacity `0x290`, pointer `0x298`) freed, its size `32 f` left in `x11`. -/
theorem a13_s5 (X : Ctx) Q ret top rest (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust}
    {sc : List E} {ℓ : Nat} {al : List E} {gl : List Model.GluedClaimRust} {root : List (BitVec 8)} {δ : Nat}
    {M0 : MachineState} {r0 : Reg → Word} {rem : List Hole} {t' : Model.TState} {cap : Nat} {bs : List Hole}
    {r : Reg → Word} {M : MachineState}
    (k : ∀ r' M', J13 X cfg sc ℓ al gl root δ M0 r0 rem t' r' M' → r' .x23 = BitVec.ofNat 64 X.env.alloc.heap →
      r' .x21 = M0.getMem (X.at_ 0x138) → r' .x11 = BitVec.ofNat 64 (32 * cap) →
      AtV p i Q ret top rest 2388 r' M')
    (hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M)
    (h23 : r .x23 = BitVec.ofNat 64 X.env.alloc.heap) (h21 : r .x21 = M0.getMem (X.at_ 0x138))
    (h22 : r .x22 = M0.getMem (X.at_ 0x130)) (hc : M0.getMem (X.at_ 0x290) = BitVec.ofNat 64 cap)
    (hcl : 32 * cap < 2 ^ 64)
    (hpos : 0 < cap) (hbuf : BufH (M0.getMem (X.at_ 0x298)) (32 * cap) bs) :
    AtV p i Q ret top rest 2366 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := F.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩ := hJ
  have hFr := hVF.1
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have h120 : M.getMem (X.sp + 288#64) = BitVec.ofNat 64 X.env.alloc.heap :=
    (hsl 0x120 (by decide)).trans ((hsl 0x120 (by decide)).symm.trans hVF.2.1.2.2)
  have ha8 : M.getMem (X.sp + 656#64) = BitVec.ofNat 64 cap := (hsl 0x290 (by decide)).trans hc
  have h158 : M.getMem (X.sp + 664#64) = M0.getMem (X.at_ 0x298) := hsl 0x298 (by decide)
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    have := X.env.stat_le_stack
    have := X.env.stackLimit.isLt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hJ : J13 X cfg sc ℓ al gl root δ M0 r0 (bs ++ rem) t' r M :=
    ⟨⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩, hsl, hrk⟩
  have hcl' : cap < 2 ^ 64 := by omega
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos', b, rfl, hba, hbs⟩
  · omega
  · have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := b) (lv := lv) hb rfl hd' hAd
    have hR := And.intro h2 (And.intro h23 (And.intro h21 h22))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [2388] with [hL] using [hgD]
    · exact absurd (ofNat_ne0 hcl' (ha8.symm.trans hc)) (by omega)
    · exact ⟨hA⟩
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [ha8, shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs]
      norm_num
    · refine k _ _ (j13_free hlo hhi2 hae hP hOk hGF hVF hLc hA (by simpa using hperm) (by simpa using hfr) hhi hTr
        hsl hrk hret1_14 hret1_18.get hret1_19 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl (by
          show r1 .x11 = _
          apply BitVec.eq_of_toNat_eq
          rw [hret1_16, hbs, alignSize_eq ⟨4 * cap, by omega⟩ (by unfold minSize; omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hcl])

/-- `x21` at C10a: the inverses' capacity, `μ + 1`, read from `8 (μ + 1)` in `0x40`. -/
theorem cap_mu {c m : Nat} (hc : 8 * c < 2 ^ 64) (hm : m ≤ 31)
    (h : 8#64 * BitVec.ofNat 64 c = BitVec.ofNat 64 (8 * (m + 1))) : c = m + 1 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (a := 8) (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem a13_proof : A13Goal env p i L n need := by
  intro X Q ret top rest cfg sc ℓ s c al rs sub R b hH k t' r M hC
  have hH' := hH
  obtain ⟨hXe, F, hE, -⟩ := hH'
  subst hXe
  have hae := F.hae
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hroom := F.room
  have hal16 := F.al
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by have := F.win.winFacts; unfold WinFacts at this; rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hE.1.2.2.2.1.1.2
  obtain ⟨⟨bRd, bSub, bH, bHi, bQ, bW, hLv, hRd, hSub, ⟨hv, hvl, hHv⟩, ⟨hi, hHi⟩, -, hCf1, hESc, hRW, -, hJ,
    hLvl, h1a0, hal, hgl, -, hESo, hESl⟩, hℓ, -, -, -, h25, -, h9, h19, hL2B, hLO, hRs, hPRs⟩ := hC
  obtain ⟨hOk, hGF, bV, bS, bR, bF, bA, bG, hVF, hLc, ⟨g, lv, hA, hperm, hfr, hhi⟩, hTr⟩ := hLv
  obtain ⟨b1, b2, hS1, hS2, rfl⟩ := hSub
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hperm hfr
  have ha : (X.regs .x11).toNat % 8 = 0 := hP.2.2.2.2.2.1
  have hD := hP.2.2.2.2.2.2.2.1
  have hO := hP.2.2.2.2.2.2.2.2.1
  have hrl : R.nextRoot.length = 32 := hRW.1
  have ha32 : (X.regs .x11).toNat + 32 < 2 ^ 64 := by
    have h := hLc.2.2.2.2.2
    have h1 := h.2.1
    rw [h.1] at h1
    exact h1
  have hlv : ∀ c ∈ X.live, c ∈ lv := fun c hc => hperm.mem_iff.2 (List.mem_append_right _ hc)
  have h2 : r .x2 = X.sp := hVF.1.1
  have hcode : M.code = X.m.code := hVF.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have he0 : M.getMem (X.sp + 224#64) = X.regs .x11 := hVF.2.1.1.1
  have hsal : ∀ o, o + 8 ≤ 0x380 → o % 8 = 0 → (X.at_ o).toNat % 8 = 0 := fun o ho h8 => by
    have e := Ctx.at_toNat hlo hhi2 (o := o) (by omega)
    unfold Ctx.at_ at e ⊢
    rw [hx2] at e
    omega
  have hw : ∀ {Mn : MachineState} {j : Nat} {o : Nat} {bs : List (BitVec 8)} {f : Nat → Nat},
      RC M (X.regs .x11) R.nextRoot j Mn → o + 8 ≤ 0x380 → o % 8 = 0 → BytesAt M (X.at_ o) bs →
      (hl : 8 ≤ bs.length) → (hf : ∀ k (hk : k < 8), ∃ h, bs[k]'(by omega) = R.nextRoot[f k]'h) →
      ∀ k (hk : k < 8), ∃ h, extractByte (Mn.getMem (X.at_ o)) k = R.nextRoot[f k]'h := by
    intro Mn j o bs f hRC ho h8 hB hl hf k hk
    obtain ⟨h, e⟩ := hf k hk
    refine ⟨h, ?_⟩
    rw [hRC.1 _ (by have := slot_off hlo hhi2 ha hD ho; omega), word_bytes hB (hsal o ho h8) hl k hk, e]
  obtain ⟨-, hB0, hB1, hB2, hB3⟩ := hRW
  have hRC0 : RC M (X.regs .x11) R.nextRoot 0 M := ⟨fun _ _ => rfl, fun _ _ h => by omega⟩
  -- the root's four words
  refine a13_c0 X Q ret top rest hH (M0 := M) (g := g) (lv := lv) ?_ h2 hRC0 hA hcode
    (keepA_root hA hlv hO ha32 (by decide)) ha ha32 hrl
    (fun k hk => (hw (f := fun k => 8 * 0 + k) hRC0 (o := 0x48) (by decide) (by decide) hB0 (by simp [hrl])
      (fun k hk => ⟨by omega, by simp⟩) k hk).2) he0
  intro r1 M1 e1 f1 rk1 hRC1 hA1 hc1
  refine a13_c1 X Q ret top rest hH ?_ e1 f1 hRC1 hA1 hc1 (keepA_root hA hlv hO ha32 (by decide)) ha ha32 hrl
    (fun k hk => (hw (f := fun k => 8 * 1 + k) hRC1 (o := 0x50) (by decide) (by decide) hB1 (by simp [hrl])
      (fun k hk => ⟨by omega, by simp⟩) k hk).2)
  intro r2 M2 e2 f2 rk2 hRC2 hA2 hc2
  refine a13_c2 X Q ret top rest hH ?_ e2 f2 hRC2 hA2 hc2 (keepA_root hA hlv hO ha32 (by decide)) ha ha32 hrl
    (fun k hk => (hw (f := fun k => 8 * 2 + k) hRC2 (o := 0x58) (by decide) (by decide) hB2 (by simp [hrl])
      (fun k hk => ⟨by omega, by simp⟩) k hk).2)
  intro r3 M3 e3 f3 rk3 hRC3 hA3 hc3
  refine a13_c3 X Q ret top rest hH ?_ e3 f3 hRC3 hA3 hc3 (keepA_root hA hlv hO ha32 (by decide)) ha ha32 hrl
    (fun k hk => (hw (f := fun k => 8 * 3 + k) hRC3 (o := 0x30) (by decide) (by decide) hB3 (by simp [hrl])
      (fun k hk => ⟨by omega, by simp⟩) k hk).2)
  intro r4 M4 e4 _ rk4 hRC4 hA4 hc4
  have hJ4 := j13_root (gl := glued' s al (X.logN - al.length) R) (root := R.nextRoot)
    (more' := bHi ++ (bH ++ (b1 ++ (b2 ++ (bRd ++ []))))) hlo hhi2 hae hP hOk hGF (by simp [glued'])
    hVF hLc hA hperm hfr hhi hTr
    (List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_nil]; omega)
    hrl hRC4 hA4 hc4 e4 (((rk1.trans rk2).trans rk3).trans rk4)
  -- the frees' buffers, from C10's slots
  obtain ⟨cH, hcH, -, hHb⟩ := hHi
  obtain ⟨-, hcHl, hpH, hbH, -⟩ := hHb
  obtain ⟨cV, hcV, -, hVb⟩ := hHv
  obtain ⟨-, hcVl, hpV, hbV, -⟩ := hVb
  simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, BitVec.add_zero, Ctx.at_add] at hS1 hS2
  obtain ⟨cR, pR, hcR, epR, hcRl, hpR, hbR⟩ := Shared.pvec_buf hS1
  obtain ⟨cI, pI, hcI, epI, hcIl, hpI, hbI⟩ := Shared.pvec_buf hS2
  obtain ⟨cD, pD, hcD, epD, hcDl, hpD, hbD⟩ := Shared.pvec_buf hRd.1
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero] at hcR epR hcI epI hcD epD
  subst epR epI epD
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, Ctx.at_add] at hpR hbR hpI hbI hpD hbD
  simp only [GenF.Layouts.E.byteSize] at hpH hbH hpV hbV
  simp only [GenF.Layouts.K.byteSize, GenF.Layouts.FoldRound.byteSize] at hpR hbR hpI hbI hpD hbD
  obtain ⟨j130, j138, j40⟩ := hJ
  obtain ⟨-, -, l40, -⟩ := hLvl
  have hfs := foldsSum_le hOk
  have hfo := foldOf_mem hOk
  have hcIμ : cI = X.logN - al.length + 1 :=
    cap_mu (by omega) (by omega) (by rw [← hcI, ← j138, ← j40, l40])
  have hcDf : cD = foldOf cfg ℓ := by
    have := congrArg BitVec.toNat (hcD.symm.trans hRd.2)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcDl, Nat.mod_eq_of_lt (by omega)] at this
  refine a13_s1 X Q ret top rest hH (cap := cH) ?_ hJ4 hcH (by omega) hbH
  intro r5 M5 hJ5 g5
  refine a13_s2 X Q ret top rest hH (cap := cV) ?_ hJ5 g5 hcV (by omega) hbV
  intro r6 M6 hJ6 g6 u6 v6
  refine a13_s3 X Q ret top rest hH (cap := cR) ?_ hJ6 g6 u6 v6 hcR (by omega) hbR
  intro r7 M7 hJ7 g7 u7 v7
  refine a13_s4 X Q ret top rest hH (cap := cI) ?_ hJ7 g7 u7 v7 (j138.trans hcI)
    (by rw [l40, hcIμ]) (by omega) (by rw [j130]; exact hbI)
  intro r8 M8 hJ8 g8 u8 v8
  refine a13_s5 X Q ret top rest hH (cap := cD) ?_ hJ8 g8 u8 v8 hcD (by omega) (by omega) hbD
  intro r9 M9 hJ9 g9 u9 w9
  obtain ⟨hLv9, hsl9, hrk9⟩ := hJ9
  have sl : ∀ o, o + 8 ≤ 0x380 → M9.getMem (X.at_ o) = M.getMem (X.at_ o) := hsl9
  obtain ⟨q8, q9, q18, q19, q20, q24, q25, q27⟩ := hrk9
  obtain ⟨⟨k0l, k0h⟩, ⟨k1l, k1h⟩, ⟨k2l, k2h⟩⟩ := hL2B
  obtain ⟨⟨o0l, o0h⟩, ⟨o1l, o1h⟩, ⟨o2l, o2h⟩⟩ := hLO
  obtain ⟨c1, c2, c3⟩ := hCf1
  refine k t' r9 M9 ⟨hLv9, hℓ, ⟨(sl _ (by decide)).trans c1, (sl _ (by decide)).trans c2,
      (sl _ (by decide)).trans c3⟩,
    ⟨(sl _ (by decide)).trans hESc.1, (sl _ (by decide)).trans hESc.2⟩,
    ⟨(sl _ (by decide)).trans hESo.1, (sl _ (by decide)).trans hESo.2⟩,
    ⟨(sl _ (by decide)).trans hESl.1, (sl _ (by decide)).trans hESl.2⟩, ?_, ?_, q25.trans h25,
    by rw [q9, h9, sl _ (by decide)], q19.trans h19, g9, (sl _ (by decide)).trans h1a0,
    ⟨⟨(sl _ (by decide)).trans k0l, (sl _ (by decide)).trans k0h⟩, ⟨q20.trans k1l, q24.trans k1h⟩,
      ⟨q8.trans k2l, q27.trans k2h⟩⟩,
    ⟨⟨(sl _ (by decide)).trans o0l, (sl _ (by decide)).trans o0h⟩, ⟨q18.trans o1l, (sl _ (by decide)).trans o1h⟩,
      ⟨(sl _ (by decide)).trans o2l, (sl _ (by decide)).trans o2h⟩⟩, hal, hgl, hRs, hPRs⟩
  · rw [w9, hcDf]
  · rw [u9, j138, hcI, hcIμ]

end Rv64mc.ProofF.Whir.StackedOpening

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a13_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.StackedOpening.a13_proof
