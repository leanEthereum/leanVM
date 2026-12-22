module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Alloc
public import ProverX64V3Clmul.Mle.FillDbl.Block

/-!
# `slot_weights`' zeroing

The output's `64 · 2^slot_log` entries are zeroed eight a turn at `zC` (the cursor ghost `26`, the
count `27`), the last sixteen by the loop's last turn and its tail; then the segments' loop starts
(`oC`), or, with `count = 0`, the end (`xC`).

- `LoopF`: the facts from `malloc`'s return on: `eq`'s table and entries, `slot_log`, the output's
  block, both held by the run, apart.
- `LoopF.step`: across a walk that writes the frame and the output's block.
- `zero_entries`: entries a walk zeroes.
- `fresh_out`: a region inside the output's block, new at an edge.
- `edgeM`: from `malloc`'s return, `handle_error` (a stop) or the zeroing's head.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Field.Powers (gOf_keep gOf_given apart_of_ne)

set_option Elab.async false

@[expose] public section

/-- The output's bytes, the heap the loops write. -/
def Hb (sh : Shape) (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  InRange (g 25) (24 * lenOf sh) a

/-- **From `malloc`'s return on**: `eq`'s `Vec` and entries, `slot_log`, the output's block. -/
structure LoopF [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  labs : Labs g
  df : d.df = false
  cap : g 21 = BitVec.ofNat 64 (nOf sh c)
  len : g 23 = BitVec.ofNat 64 (nOf sh c)
  ne : g 22 ≠ 0
  eqv : ∀ x < nOf sh c, EAt d.dmem (g 22 + BitVec.ofNat 64 (24 * x))
    (ProverAsm.Mle.eqWeight (rOf sh c) x)
  slot : g 24 = BitVec.ofNat 64 sh.slotLog
  slotLe : sh.slotLog ≤ 10
  bne : g 25 ≠ 0
  run : Run rt S σ D m0 [(g 22, 24 * nOf sh c), (g 25, 24 * lenOf sh)] d
  apart : Apart (g 22) (24 * nOf sh c) (g 25) (24 * lenOf sh)

/-- **The zeroing's head**: `27 - 8` entries zeroed, the cursor (ghost `26`) at the next, `16`
entries left at least. -/
def PZ [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  LoopF rt S σ D m0 sh c g d ∧ 8 ≤ (g 27).toNat ∧ (g 27).toNat % 8 = 0 ∧
    (g 27).toNat + 8 ≤ lenOf sh ∧ g 26 = g 25 + BitVec.ofNat 64 (24 * ((g 27).toNat - 8)) ∧
    ∀ e < (g 27).toNat - 8, EAt d.dmem (g 25 + BitVec.ofNat 64 (24 * e)) 0

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 d d' : MachineData}

omit [Kraken.Labels] in
theorem lenOf_le (h : sh.slotLog ≤ 10) : lenOf sh ≤ 65536 := by
  have : 2 ^ sh.slotLog ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h
  unfold lenOf
  omega

omit [Kraken.Labels] in
theorem lenOf_ge : 64 ≤ lenOf sh := by
  have := Nat.one_le_two_pow (n := sh.slotLog)
  unfold lenOf
  omega

omit [Kraken.Labels] in
theorem lenOf_mod : lenOf sh % 8 = 0 := by
  unfold lenOf
  omega

/-- A block of the run, as numbers. -/
theorem Run.block {bl : List (BitVec 64 × Nat)} (h : Run rt S σ D m0 bl d) {b : BitVec 64 × Nat}
    (hb : b ∈ bl) : Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
      ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p := by
  obtain ⟨σc, hf, hbl⟩ := h
  exact ⟨(hf.2.2.1.2.2 b (hbl b hb).1).1, (hf.2.2.1.2.2 b (hbl b hb).1).2.1, (hbl b hb).2⟩

/-- **Entries of a block keep their values** where the writes miss the frame and a block apart. -/
theorem entries_keep (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {bl : List (BitVec 64 × Nat)} (h : Run rt S σ D m0 bl d) {b : BitVec 64} {N : Nat}
    (hb : (b, 24 * N) ∈ bl) {b1 : BitVec 64} {n1 : Nat} (hap : Apart b (24 * N) b1 n1)
    (hnw1 : NoWrap b1 n1) {f : Nat → E}
    (hv : ∀ x < N, EAt d.dmem (b + BitVec.ofNat 64 (24 * x)) (f x)) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk) (hW : ∀ p, Wk p → Fr m0 p ∨ InRange b1 n1 p) :
    ∀ x < N, EAt d'.dmem (b + BitVec.ofNat 64 (24 * x)) (f x) := fun x hx ↦
  EAt.of_agree (hv x hx) fun t ht ↦ by
    obtain ⟨-, hnw, hborn⟩ := Run.block h hb
    have hn0 : b.toNat + 24 * N ≤ 18446744073709551616 := hnw
    have hn1 : b1.toNat + n1 ≤ 18446744073709551616 := hnw1
    unfold Apart at hap
    have hlt : 24 * x + t < 24 * N := by omega
    have hta : (b + BitVec.ofNat 64 (24 * x + t)).toNat = b.toNat + (24 * x + t) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 * x + t < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b.toNat + (24 * x + t) < 2 ^ 64)]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hs _ fun hw ↦ ?_
    rcases hW _ hw with h' | h'
    · exact born_not_fr hpre (hborn _ (inRange_add hlt (by omega))) h'
    · rw [Sym.inRange_iff (by omega), hta] at h'
      omega

/-- **`LoopF` across a walk** that writes the frame and the output's block, the ghosts `18` to `25`
kept. -/
theorem LoopF.step (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    {g g' : Nat → BitVec 64}
    (h : LoopF rt S σ D m0 sh c g d) (hg : ∀ j, 18 ≤ j → j ≤ 25 → g' j = g j)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk) (hW : ∀ p, Wk p → Fr m0 p ∨ Hb sh g p) :
    LoopF rt S σ D m0 sh c g' d' := by
  obtain ⟨⟨h18, h19, h20⟩, hdf0, h21, h23, h22, hv, h24, hL, h25, hrun, hap⟩ := h
  have hnw1 := (Run.block hrun (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  rw [← hg 22 (by decide) (by decide), ← hg 25 (by decide) (by decide)] at hrun hap
  rw [← hg 22 (by decide) (by decide)] at hv h22
  rw [← hg 25 (by decide) (by decide)] at h25 hnw1
  have hW' : ∀ p, Wk p → Fr m0 p ∨ InRange (g' 25) (24 * lenOf sh) p := fun p hp ↦ by
    rw [hg 25 (by decide) (by decide)]; exact hW p hp
  refine ⟨⟨?_, ?_, ?_⟩, hdf.trans hdf0, by rw [hg 21 (by decide) (by decide)]; exact h21,
    by rw [hg 23 (by decide) (by decide)]; exact h23, h22,
    entries_keep hpre hrun List.mem_cons_self hap hnw1 hv hs hW',
    by rw [hg 24 (by decide) (by decide)]; exact h24, hL, h25,
    Run.step hpre hrun hk hs fun p hp ↦ (hW' p hp).imp id fun h ↦
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩, hap⟩
  · rw [hg 18 (by decide) (by decide)]; exact h18
  · rw [hg 19 (by decide) (by decide)]; exact h19
  · rw [hg 20 (by decide) (by decide)]; exact h20

omit [Kraken.Labels] in
theorem limb_zero (q : Nat) : ProverX64V3Clmul.Pool.FillEq.limb (ProverAsm.Mle.F192.ofE 0) q = 0 := by
  match q with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- **Entries a walk zeroes**: `n` entries from region `r`'s base, every byte a write of `0`. -/
theorem zero_entries {env : Env} {Sx : SState} {m : MachineData} (hm : Match env Sx m) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {n : Nat} (hn : 24 * n ≤ sz)
    (hw : ∀ o < 24 * n, findWrite r o Sx.mem = some (.lit 0, o % 8)) :
    ∀ j < n, EAt m.dmem (b + BitVec.ofNat 64 (24 * j)) 0 := fun j hj ↦
  ProverX64V3Clmul.Mle.FillDbl.eAt_of_bytes fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b sz hb _ (by omega)]
    unfold memByte
    rw [hw _ (by omega), limb_zero, show (24 * j + i) % 8 = i % 8 by omega]
    rfl

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
