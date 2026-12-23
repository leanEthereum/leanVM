module

public import ProverX64V3Clmul.Ntt.Fill.Facts
public import ProverX64V3Clmul.Ntt.Fill.Exec
public import NativeRustcX64.KeccakF.Inv
public import ProverX64V3Clmul.Calib.Run

/-!
# `Stage::fill`'s loop heads: their environments

At a loop head, row `i`, the environment is the machine state's with ten regions (`Run.regions`):
the frame, the stage's row `i`, and each lane's 64 bytes of the row in the message, empty for a
padding lane. Its memory invariant (`Run.MemInv`): the rows below `i` written as `fillWord`, memory
the same outside the stage and the frame, mapped bytes kept, the pushed registers in the frame.

- `wf_env`: the regions are mapped, do not wrap around and are apart;
- `eval_keyS`, `eval_keyU`: the addresses the loops compute are the lanes' regions;
- `match_headS`, `match_head0S`: the machine state at a loop head is `headS p`'s, `head0S`'s.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

@[expose] public section

/-- The frame's words of the pushed registers. -/
def pushedSlots : List (Nat × Reg64) :=
  [(136, .rbx), (144, .r12), (152, .r13), (160, .r14), (168, .r15), (176, .rbp)]

namespace Run

variable (R : Run)

/-- Region `r` at row `i`: the frame, the row, lane `r - 2`'s words (empty for a padding lane). -/
def region (i : Nat) : Nat → BitVec 64 × Nat
  | 0 => (R.F, 192)
  | 1 => (R.rowAddr i, 512)
  | k + 2 => if k < R.p then (0, 0) else (R.laneAddr i k, 64)

/-- The regions at row `i`. -/
def regions (i : Nat) : List (BitVec 64 × Nat) := (List.range 10).map (R.region i)

/-- **Memory after `i` rows**: the rows below `i` written, the same outside the stage and the frame,
mapped bytes kept, the pushed registers in the frame. -/
structure MemInv (i : Nat) (d : DataMem) : Prop where
  rows : ∀ i' < i, ∀ j < 64, KeccakF.WordAt d (R.s + BitVec.ofNat 64 (8 * (64 * i' + j))) (R.word i' j)
  same : SameOutside R.m0.dmem d (fun a ↦ InRange R.s (8 * R.len) a ∨ InRange R.F fillStack a)
  kept : Kept R.m0.dmem d
  pushed : ∀ q ∈ pushedSlots, KeccakF.WordAt d (R.F + BitVec.ofNat 64 q.1) (reg R.m0 q.2)

/-- Where the loop with padding keeps lane `k`'s base: a frame word for lanes 0 to 3, a register
for the others (`laneBaseS`). -/
def LaneHold (d : MachineData) : Nat → BitVec 64 → Prop
  | 0, v => KeccakF.WordAt d.dmem (R.F + 48#64) v
  | 1, v => KeccakF.WordAt d.dmem (R.F + 40#64) v
  | 2, v => KeccakF.WordAt d.dmem (R.F + 32#64) v
  | 3, v => KeccakF.WordAt d.dmem (R.F + 24#64) v
  | 4, v => reg d .rbx = v
  | 5, v => reg d .r14 = v
  | 6, v => reg d .r12 = v
  | _, v => reg d .rdi = v

/-- The register of lane `k`'s base in the loop without padding (`baseU`). -/
def regU : Nat → Reg64
  | 0 => .r9 | 1 => .r10 | 2 => .r11 | 3 => .rbx | 4 => .rax | 5 => .r13 | 6 => .r12 | _ => .rdi

end Run

end

namespace Run

variable {R : Run}

public section

/-- A region within the `n` bytes from `a`, or empty at 0. -/
def Within (e : BitVec 64 × Nat) (a : BitVec 64) (n : Nat) : Prop :=
  e = (0, 0) ∨ (a.toNat ≤ e.1.toNat ∧ e.1.toNat + e.2 ≤ a.toNat + n)

theorem regions_getElem? {i r : Nat} {e : BitVec 64 × Nat} (h : (R.regions i)[r]? = some e) :
    r < 10 ∧ R.region i r = e := by
  unfold regions at h
  rw [List.getElem?_map] at h
  by_cases hr : r < 10
  · rw [List.getElem?_range hr] at h
    exact ⟨hr, Option.some.inj h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h
    cases h

theorem apart_of_within {e e' : BitVec 64 × Nat} {a a' : BitVec 64} {n n' : Nat} (he : Within e a n)
    (he' : Within e' a' n') (hap : Apart a n a' n') :
    e.1.toNat + e.2 ≤ e'.1.toNat ∨ e'.1.toNat + e'.2 ≤ e.1.toNat := by
  rcases he with rfl | ⟨h1, h2⟩
  · exact .inl (by simp)
  rcases he' with rfl | ⟨h1', h2'⟩
  · exact .inr (by simp)
  unfold Apart at hap
  omega

variable (h : R.Pre)
include h

theorem pairwise_pre :
    Apart R.F (fillStack + 8) R.s (8 * R.len) ∧
      Apart R.F (fillStack + 8) R.st.msg (8 * (R.st.nLanes * R.st.msgRows)) ∧
      Apart R.st.msg (8 * (R.st.nLanes * R.st.msgRows)) R.s (8 * R.len) := by
  have hp := h.2.2.2.2.2.2.2.2.2
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    List.Pairwise.nil] at hp
  exact ⟨hp.1.2.2.1, hp.1.2.1, hp.2.2.1.1⟩

/-- Lane `k`'s region at row `i` is in the message. -/
theorem within_lane {i k : Nat} (hi : i < R.rows) (hk : k < 8) :
    Within (R.region i (k + 2)) R.st.msg (8 * (R.st.nLanes * R.st.msgRows)) := by
  simp only [region]
  split
  · exact .inl rfl
  · have := toNat_laneAddr h hk (by omega) hi
    refine .inr ⟨?_, ?_⟩ <;> simp only <;> omega

omit h in
theorem within_frame (i : Nat) : Within (R.region i 0) R.F (fillStack + 8) :=
  .inr ⟨le_refl _, by simp [region, fillStack]⟩

theorem within_row {i : Nat} (hi : i < R.rows) : Within (R.region i 1) R.s (8 * R.len) := by
  have := toNat_rowAddr h hi
  exact .inr ⟨by simp only [region]; omega, by simp only [region]; omega⟩

theorem within_region {i r : Nat} (hi : i < R.rows) (hr : r < 10) :
    (r = 0 ∧ Within (R.region i r) R.F (fillStack + 8)) ∨ (r = 1 ∧ Within (R.region i r) R.s (8 * R.len)) ∨
      (2 ≤ r ∧ Within (R.region i r) R.st.msg (8 * (R.st.nLanes * R.st.msgRows))) := by
  match r, hr with
  | 0, _ => exact .inl ⟨rfl, within_frame (R := R) i⟩
  | 1, _ => exact .inr (.inl ⟨rfl, within_row h hi⟩)
  | k + 2, _ => exact .inr (.inr ⟨by omega, within_lane h hi (by omega)⟩)

/-- Two data lanes' regions of a row are apart: their words are `msg_rows` apart, at least 8. -/
theorem lanes_apart {i k k' : Nat} (hi : i < R.rows) (hk : k < 8) (hk' : k' < 8) (hne : k ≠ k') :
    (R.region i (k + 2)).1.toNat + (R.region i (k + 2)).2 ≤ (R.region i (k' + 2)).1.toNat ∨
      (R.region i (k' + 2)).1.toNat + (R.region i (k' + 2)).2 ≤ (R.region i (k + 2)).1.toNat := by
  simp only [region]
  split
  · exact .inl (by simp)
  split
  · exact .inr (by simp)
  rename_i hpk hpk'
  rw [(toNat_laneAddr h hk (by omega) hi).1, (toNat_laneAddr h hk' (by omega) hi).1]
  obtain ⟨_, ho, _, _, ht, _⟩ := args h
  have ht : 8 ≤ R.st.msgRows := by have := ht (show 0 < R.rows by omega); omega
  have hw : ∀ a b, a < b → b < 8 → R.w0 b + R.st.msgRows ≤ R.w0 a := by
    intro a b hab hb
    unfold w0
    have : R.st.rowWords - 1 - (8 * R.oct + b) + 1 ≤ R.st.rowWords - 1 - (8 * R.oct + a) := by omega
    have := Nat.mul_le_mul_right R.st.msgRows this
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hw _ _ hlt hk'
    exact .inr (by omega)
  · have := hw _ _ hlt hk
    exact .inl (by omega)

theorem frame_noWrap' : R.F.toNat + (fillStack + 8) ≤ 2 ^ 64 := frame_noWrap h.1

/-- A byte of the message's words is mapped. -/
theorem mapped_msg {w t : Nat} (hw : w < R.st.nLanes * R.st.msgRows) (ht : t < 8) :
    (R.m0.dmem.get? (R.st.msg + BitVec.ofNat 64 (8 * w + t))).isSome := by
  have := (h.2.2.1 w hw) t (by simp; omega)
  rw [addr_add] at this
  rw [this]
  rfl

/-- Two regions of a row are apart. -/
theorem regions_apart {i r r' : Nat} (hi : i < R.rows) (hne : r ≠ r') (hr : r < 10) (hr' : r' < 10) :
    (R.region i r).1.toNat + (R.region i r).2 ≤ (R.region i r').1.toNat ∨
      (R.region i r').1.toNat + (R.region i r').2 ≤ (R.region i r).1.toNat := by
  obtain ⟨hFs, hFm, hms⟩ := pairwise_pre h
  have hsym : ∀ {a n a' n'}, Apart a n a' n' → Apart a' n' a n := fun h ↦ h.symm
  match r, r', hr, hr' with
  | 0, 0, _, _ => exact absurd rfl hne
  | 1, 1, _, _ => exact absurd rfl hne
  | k + 2, k' + 2, _, _ => exact lanes_apart h hi (by omega) (by omega) (by omega)
  | 0, 1, _, _ =>
    exact apart_of_within (within_frame (R := R) i)
      (within_row h hi) hFs
  | 1, 0, _, _ =>
    exact apart_of_within (within_row h hi)
      (within_frame (R := R) i) (hsym hFs)
  | 0, k + 2, _, _ =>
    exact apart_of_within (within_frame (R := R) i)
      (within_lane h hi (by omega)) hFm
  | k + 2, 0, _, _ =>
    exact apart_of_within (within_lane h hi (by omega))
      (within_frame (R := R) i) (hsym hFm)
  | 1, k + 2, _, _ =>
    exact apart_of_within (within_row h hi)
      (within_lane h hi (by omega)) (hsym hms)
  | k + 2, 1, _, _ =>
    exact apart_of_within (within_lane h hi (by omega))
      (within_row h hi) hms

/-- **The regions at a loop head are well formed**: mapped (as at the entry, kept), not wrapping
around, apart. -/
theorem wf_env {i : Nat} (hi : i < R.rows) {d : MachineData} (hk : Kept R.m0.dmem d.dmem) :
    (Env.ofMachine d (R.regions i)).WF where
  noWrap r b n hb := by
    obtain ⟨hr, he⟩ := regions_getElem? hb
    have hF := frame_noWrap' h
    have hs := s_noWrap h
    have hm := msg_noWrap h
    rcases within_region h hi hr with ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨_, hw⟩ <;> rw [he] at hw <;>
      rcases hw with he0 | ⟨_, h2⟩
    all_goals first | (cases he0; simp) | (simp only at h2; omega)
  mapped r b n hb t ht := by
    obtain ⟨hr, he⟩ := regions_getElem? hb
    refine hk _ ?_
    match r, hr with
    | 0, _ =>
      cases he
      have := h.1.2.2 t (by simp only [fillStack] at ht ⊢; omega)
      exact this
    | 1, _ =>
      cases he
      have := (toNat_rowAddr h hi).2
      have hmap := h.2.2.2.2.1 (512 * i + t) (by simp only [len] at this; omega)
      rw [← addr_add] at hmap
      exact hmap
    | k + 2, _ =>
      simp only [region] at he
      split at he
      · cases he; omega
      · cases he
        have hw := idx_lt h (k := k) (s := t / 8) (by omega) (by omega) hi (by omega)
        have := mapped_msg h hw (t := t % 8) (by omega)
        rwa [show R.st.msg + BitVec.ofNat 64 (8 * (R.w0 k + (t / 8 + i * R.step)) + t % 8) =
            R.laneAddr i k + BitVec.ofNat 64 t by
          unfold laneAddr base
          rw [addr_add, addr_add]
          congr 2
          omega] at this
  disjoint r r' b b' n n' hne hb hb' := by
    obtain ⟨hr, he⟩ := regions_getElem? hb
    obtain ⟨hr', he'⟩ := regions_getElem? hb'
    have := regions_apart h hi hne hr hr'
    rwa [he, he'] at this

end

end Run

end ProverX64V3Clmul.Ntt.Fill
