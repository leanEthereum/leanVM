module

public import X86.Pilot.FvPHdPost3

/-!
# `leanvm_fv_prove`: the program's drop, the kit

`d4_move`: `Drop4`'s precondition at another RSP, given its stack there. `safe_lift`, `safe_out`: a pending drop's
byte (`Safe`) outside a range of the stack window. `own_dist`: the blocks of pending drops (`Own`), in order, distinct
and apart.
-/

namespace X86.Pilot.FvPPg

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel] [Labels]

/-- **`Drop4`'s precondition at another RSP**, the memory, DF and arguments the same, given the stack there and its
apartness from the elements, the blocks and the jump table. -/
theorem d4_move {d d' : MachineData} (hq : Drop4.Pre d) (hdm : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hdi : reg d' .rdi = reg d .rdi) (hsi : reg d' .rsi = reg d .rsi)
    (sp : DropSeq.K ≤ (rspOf d').toNat) (wMap : Mapped d'.dmem (DropSeq.W d') (DropSeq.K + 8))
    (wNw : NoWrap (DropSeq.W d') (DropSeq.K + 8)) (wG : Apart (DropSeq.W d') (DropSeq.K + 8) base size)
    (tW : Apart (DropSeq.pM d) (Drop4.N d) (DropSeq.W d') (DropSeq.K + 8))
    (bW : ∀ b ∈ Drop4.blkM d, Apart b.1 b.2 (DropSeq.W d') (DropSeq.K + 8))
    (jW : Apart Drop4.jtT 128 (DropSeq.W d') (DropSeq.K + 8)) :
    Drop4.Pre d' ∧ Drop4.blkM d' = Drop4.blkM d := by
  have hp : DropSeq.pM d' = DropSeq.pM d := hdi
  have hn : DropSeq.nM d' = DropSeq.nM d := by unfold DropSeq.nM; rw [hsi]
  have hN : Drop4.N d' = Drop4.N d := by unfold Drop4.N; rw [hn]
  have hB : Drop4.blkM d' = Drop4.blkM d := by unfold Drop4.blkM; rw [hdm, hp, hn]
  obtain ⟨c, good, jMap, jNw, jt, -, jG, jB⟩ := hq
  refine ⟨⟨⟨sp, wMap, wNw, wG, ?_, ?_, ?_, ?_, hdf.trans c.df, ?_, ?_⟩, ?_, ?_, jNw, ?_, jW, jG, ?_⟩, hB⟩
  · rw [hdm, hp, hN]; exact c.tMap
  · rw [hp, hN]; exact c.tNw
  · rw [hp, hN]; exact tW
  · rw [hp, hN]; exact c.tG
  · rw [hB]
    intro b hb
    obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := c.own b hb
    exact ⟨h1, by rw [hdm]; exact h2, by rw [hdm]; exact h3, h4, h5, bW b hb, by rw [hp, hN]; exact h7⟩
  · rw [hB]; exact c.dist
  · rw [hdm, hp, hn]; exact good
  · rw [hdm]; exact jMap
  · rw [hdm]; exact jt
  · rw [hB]; exact jB

end

section
variable [AllocModel]

omit [AllocModel] in
theorem notIn_zero {a q : BitVec 64} : ¬InRange a 0 q := fun h => by unfold InRange at h; omega

/-- A byte safe for a drop with no frame part is safe for any. -/
theorem safe_lift {K : Nat} {m : MachineData} {lo lo' n : Nat} {q : BitVec 64} (h : Safe K m lo 0 q) :
    Safe K m lo' n q :=
  ⟨h.1.elim (fun h => absurd h notIn_zero) .inr, h.2⟩

/-- The blocks of pending drops. -/
def blksOf (m d : MachineData) (ps : List Pd) : List (BitVec 64 × Nat) := ps.flatMap fun p => p.C.blk (vm m d p)

/-- Distinct and apart. -/
def DistR (b b' : BitVec 64 × Nat) : Prop := b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2

omit [AllocModel] in
theorem distR_of {b b' : BitVec 64 × Nat} (hnw : NoWrap b.1 b.2) (h0 : b.2 ≠ 0) (h0' : b'.2 ≠ 0)
    (h : ∀ i < b'.2, ¬InRange b.1 b.2 (b'.1 + BitVec.ofNat 64 i)) : DistR b b' := by
  refine ⟨fun e => h 0 (by omega) ?_, apart_of_out hnw (by omega) (by omega) h⟩
  rw [BitVec.add_zero, ← e]
  unfold InRange
  simp only [BitVec.sub_self, BitVec.toNat_zero]
  omega

/-- **The blocks of pending drops**, in order, distinct and apart: each drop's own, and any two drops' by `PSep`. -/
theorem own_dist {m d : MachineData} {ps : List Pd} (hs : ps.Pairwise (PSep m d))
    (hsub : ∀ p ∈ ps, ∀ b ∈ p.C.blk (vm m d p), b ∈ p.C.foot (vm m d p))
    (hin : ∀ p ∈ ps, (p.C.blk (vm m d p)).Pairwise DistR)
    (hnw : ∀ p ∈ ps, ∀ b ∈ p.C.blk (vm m d p), NoWrap b.1 b.2 ∧ b.2 ≠ 0) :
    (blksOf m d ps).Pairwise DistR := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.pairwise_cons.mp hs
    unfold blksOf
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hin p List.mem_cons_self, ih hps (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
      (fun q hq => hin q (List.mem_cons_of_mem _ hq)) (fun q hq => hnw q (List.mem_cons_of_mem _ hq)),
      fun b hb b' hb' => ?_⟩
    obtain ⟨q, hq, hb'⟩ := List.mem_flatMap.mp hb'
    have hpq := hp q hq
    obtain ⟨n1, z1⟩ := hnw p List.mem_cons_self b hb
    obtain ⟨-, z2⟩ := hnw q (List.mem_cons_of_mem _ hq) b' hb'
    exact ⟨hpq.2 b hb b' hb', (distR_of n1 z1 z2 fun i hi =>
      hpq.1 b hb b' (hsub q (List.mem_cons_of_mem _ hq) b' hb') i hi).2⟩

end

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- **A safe byte outside a frame part** is outside every range of the stack window. -/
theorem safe_out (hpre : Pre K Kn M m) {lo n : Nat} {q : BitVec 64} (hs : Safe K m lo n q)
    (hlo : ¬InRange (fa m lo) n q) {w : BitVec 64} {k : Nat} (h1 : (W K m).toNat ≤ w.toNat)
    (h2 : w.toNat + k ≤ (rspOf m).toNat + 8) : ¬InRange w k q := by
  obtain ⟨n1, n2, n3, n4, -⟩ := nums hpre
  intro hin
  rw [inRange_iff (by omega)] at hin
  rcases hs.1 with h | h | ⟨h, -⟩
  · exact hlo h
  · have := win_data hpre (q := q) (by omega)
    rw [h] at this
    exact absurd this (by decide)
  · exact h (by rw [inRange_iff (by rw [n4]; omega), n4]; omega)

/-- A safe range outside a frame part is apart from every range of the stack window. -/
theorem safe_apart (hpre : Pre K Kn M m) {lo n : Nat} {a : BitVec 64} {c : Nat} (hnw : NoWrap a c)
    (hs : ∀ i < c, Safe K m lo n (a + BitVec.ofNat 64 i)) (hlo : ∀ i < c, ¬InRange (fa m lo) n (a + BitVec.ofNat 64 i))
    {w : BitVec 64} {k : Nat} (h1 : (W K m).toNat ≤ w.toNat) (h2 : w.toNat + k ≤ (rspOf m).toNat + 8) (hk : 0 < k)
    (ha : c = 0 → ¬InRange w k a) : Apart a c w k := by
  obtain ⟨n1, n2, n3, n4, -⟩ := nums hpre
  by_cases hc : c = 0
  · subst hc
    have := ha rfl
    rw [inRange_iff (by omega)] at this
    unfold Apart
    omega
  · exact (apart_of_out (show NoWrap w k by unfold NoWrap; omega) hk (by omega) fun i hi =>
      safe_out hpre (hs i hi) (hlo i hi) h1 h2).symm

end

end

end X86.Pilot.FvPPg
