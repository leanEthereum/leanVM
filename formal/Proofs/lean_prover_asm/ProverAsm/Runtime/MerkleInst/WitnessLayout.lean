module

public import ProverAsm.Runtime.MerkleInst.Step
public import ProverAsm.Runtime.MerkleInst.Witness

/-!
# `simulates`'s hypotheses are satisfiable

`simulates_witness`: the shape of `flagsOk_witness` (`Witness.lean`), for a tree of at most `2^50`
leaves, meets the steps' `Layout` (`layout_witness`: nodes, per-level counters, header and `Arena`
apart), its flags' address lies in `Arena`, and its memory with every claim's state `l0` is `Rep` of
a dispatch's start, so `simulates`'s hypotheses hold together.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-- The witness's flags' address: the start of its `Arena`. -/
def wFa (_ : DataMem) : BitVec 64 := BitVec.ofNat 64 (2 ^ 59)

/-- `(2N) >>> j` falls as `j` grows. -/
theorem shr_anti (N : Nat) {a b : Nat} (hab : a ≤ b) : (2 * N) >>> b ≤ (2 * N) >>> a := by
  rw [show b = a + (b - a) by omega, Nat.shiftRight_add]; exact Nat.shiftRight_le _ _

/-- A node of a lower level sits in an earlier slot of the nodes' buffer: level `j`'s slots end where
level `j + 1`'s begin. -/
theorem slot_lt {N cut j i j' i' : Nat} (hin : InTree N cut j i) (hin' : InTree N cut j' i')
    (hlt : j < j') :
    (2 * N) >>> cut - (2 * N) >>> j + i < (2 * N) >>> cut - (2 * N) >>> j' + i' := by
  have e : (2 * N) >>> (j + 1) = N >>> j := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left N (by decide)]
  have h1 : (2 * N) >>> j' ≤ N >>> j := e ▸ shr_anti N hlt
  have h2 : 2 * (N >>> j) ≤ (2 * N) >>> j := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.le_div_iff_mul_le (Nat.two_pow_pos j), Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N _)
  have h3 := shr_anti N hin.1
  have h4 := shr_anti N hin'.1
  have h5 : i < N >>> j := hin.2.2
  omega

/-- Distinct nodes of the tree sit in distinct slots. -/
theorem slot_ne {N cut j i j' i' : Nat} (hin : InTree N cut j i) (hin' : InTree N cut j' i')
    (hne : (j, i) ≠ (j', i')) :
    (2 * N) >>> cut - (2 * N) >>> j + i ≠ (2 * N) >>> cut - (2 * N) >>> j' + i' := by
  rcases Nat.lt_trichotomy j j' with h | h | h
  · exact Nat.ne_of_lt (slot_lt hin hin' h)
  · subst h
    have : i ≠ i' := fun e ↦ hne (by rw [e])
    omega
  · exact (Nat.ne_of_lt (slot_lt hin' hin h)).symm

/-- **The witness's shape meets the steps' `Layout`**, for a tree of at most `2^50` leaves. -/
theorem layout_witness {N cut : Nat} (hN : N ≤ 2 ^ 50) :
    Layout 0 wBase wUptr N cut wArena (fun _ ↦ False) where
  node_apart j i j' i' hin hin' hne k hk hr := by
    obtain ⟨e, hb⟩ := wNode_toNat hN hin
    obtain ⟨e', hb'⟩ := wNode_toNat hN hin'
    have hs := slot_ne hin hin' hne
    have hlt : (nodeAddr wBase N cut j i).toNat + k < 2 ^ 64 := by rw [e]; omega
    have hlt' : (nodeAddr wBase N cut j' i').toNat + 32 ≤ 2 ^ 64 := by rw [e']; omega
    have h := toNat_of_inRange hr hlt'
    rw [toNat_add_ofNat hlt, e, e'] at h
    clear hr
    omega
  unit_apart j u j' u' hin hin' hne k hk hr := by
    obtain ⟨e, hj, hu⟩ := wUnit_toNat hN hin
    obtain ⟨e', hj', hu'⟩ := wUnit_toNat hN hin'
    have := wOff_le hj
    have := wOff_le hj'
    have hlt : (unitAddr wUptr j u).toNat + k < 2 ^ 64 := by rw [e]; omega
    have hlt' : (unitAddr wUptr j' u').toNat + 8 ≤ 2 ^ 64 := by rw [e']; omega
    have h := toNat_of_inRange hr hlt'
    rw [toNat_add_ofNat hlt, e, e'] at h
    clear hr
    rcases Nat.lt_trichotomy j j' with hjj | hjj | hjj
    · have := wOff_gap hjj
      omega
    · subst hjj
      have : u ≠ u' := fun h ↦ hne (by rw [h])
      omega
    · have := wOff_gap hjj
      omega
  node_unit j i j' u hin hin' k hk hr := by
    obtain ⟨e, hb⟩ := wNode_toNat hN hin
    obtain ⟨e', hj, hu⟩ := wUnit_toNat hN hin'
    have := wOff_le hj
    have hlt : (nodeAddr wBase N cut j i).toNat + k < 2 ^ 64 := by rw [e]; omega
    have hlt' : (unitAddr wUptr j' u).toNat + 8 ≤ 2 ^ 64 := by rw [e']; omega
    have h := toNat_of_inRange hr hlt'
    rw [toNat_add_ofNat hlt, e, e'] at h
    clear hr
    omega
  unit_node j i j' u hin hin' k hk hr := by
    obtain ⟨e, hb⟩ := wNode_toNat hN hin
    obtain ⟨e', hj, hu⟩ := wUnit_toNat hN hin'
    have := wOff_le hj
    have hlt : (unitAddr wUptr j' u).toNat + k < 2 ^ 64 := by rw [e']; omega
    have hlt' : (nodeAddr wBase N cut j i).toNat + 32 ≤ 2 ^ 64 := by rw [e]; omega
    have h := toNat_of_inRange hr hlt'
    rw [toNat_add_ofNat hlt, e, e'] at h
    clear hr
    omega
  hdr _ hi := wHdr hN hi
  arena q hq hb := by
    have := wBuilder_ge hN hb
    have := hq.2
    omega

/-- The witness's flags lie in its `Arena`, for a tree of at most `2^50` leaves. -/
theorem fa_witness (cx : Ctx) (hh : cx.sh.h ≤ 50) (d : DataMem) :
    NoWrap (wFa d) cx.G0 ∧ ∀ i < cx.G0, wArena (wFa d + BitVec.ofNat 64 i) := by
  have hG : cx.G0 ≤ 2 ^ 50 := by
    show 2 ^ (cx.sh.h - cx.sh.b) ≤ 2 ^ 50
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, fun i hi ↦ ?_⟩
  · show (BitVec.ofNat 64 (2 ^ 59)).toNat + cx.G0 ≤ 2 ^ 64
    rw [BitVec.toNat_ofNat]; omega
  · have e : (wFa d + BitVec.ofNat 64 i).toNat = 2 ^ 59 + i := by
      simp only [wFa, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold wArena; rw [e]; omega

/-- **`simulates`'s hypotheses hold together, and `Rep` holds at a dispatch's start**: for any shape
of at most `2^50` leaves, the witness's shape meets `Layout`, its flags' address lies in `Arena`, and
`witnessMem` with every claim's state `l0` represents the start with no block begun. So `simulates`
is not vacuous. -/
theorem simulates_witness (cx : Ctx) (hh : cx.sh.h ≤ 50) (first : Nat) :
    Layout 0 wBase wUptr (2 ^ cx.sh.h) cx.sh.c wArena (fun _ ↦ False) ∧
      (∀ d, NoWrap (wFa d) cx.G0 ∧ ∀ i < cx.G0, wArena (wFa d + BitVec.ofNat 64 i)) ∧
      Rep cx 0 wBase wUptr (2 ^ cx.sh.h) cx.sh.c witnessMem wArena (fun _ ↦ False)
        first (witnessMem, l0) (cx.emptyBuilder, cx.pcsOf fun _ ↦ false) := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := (flagsOk_witness cx hh).1
  have hloc : Loc first l0 (cx.pcsOf fun _ ↦ false) :=
    ⟨fun _ _ _ h ↦ by simp [l0] at h, fun t _ ↦ by
      by_cases h : cx.G0 ≤ t <;> simp [Ctx.pcsOf, h, AtStart]⟩
  exact ⟨layout_witness (Nat.pow_le_pow_right (by decide) hh), fa_witness cx hh,
    h1, h2, h3, h4, hloc, h6⟩

end MerkleInst

end

#guard_axioms MerkleInst.layout_witness
#guard_axioms MerkleInst.simulates_witness

end ProverAsm.Runtime
