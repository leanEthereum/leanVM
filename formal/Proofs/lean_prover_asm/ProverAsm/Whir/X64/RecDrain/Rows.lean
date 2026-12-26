module

public import ProverAsm.Whir.X64.RecDrain.Post
public import ProverAsm.Whir.X64.FoldRows.Chunk

/-!
# The trampoline: a row as a region

Row `i` of `p` and of `eq` (`row_mine`): bytes the function reads, apart from the frame and the
worker's slot; the regions 10 and 11 of an inner loop's head, fresh at its edges (`fresh_rows`);
their limbs as a walk loads them (`row_limb`).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverAsm.Commit.X64 (unm_of_kept)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

/-- **Row `i` of a vector of the job**: it does not wrap, its bytes are the function's, it is
apart from the worker's slot. -/
theorem row_mine (hpre : Pre rt S P c σ0 m0) {a : BitVec 64} {xs : List E}
    (hes : EsAt m0.dmem a xs) (hJ : ∀ j < 24 * xs.length, P.J (a + BitVec.ofNat 64 j))
    (hap : Apart a (24 * xs.length) P.base (slotBytes * P.T)) {i : Nat} (hi : i < xs.length) :
    NoWrap (a + BitVec.ofNat 64 (24 * i)) 24 ∧
      (∀ j < 24, Mine σ0 S m0 (a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j)) ∧
      Apart (a + BitVec.ofNat 64 (24 * i)) 24 (P.slot c.worker) 32 := by
  have hnw := hes.1
  unfold NoWrap at hnw
  have he : (a + BitVec.ofNat 64 (24 * i)).toNat = a.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; omega, fun j hj => ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine mine_of hpre (hJ _ (by omega)) ?_
    rw [hes.2 (24 * i + j) (by rw [ProverAsm.Whir.X64.FoldRows.flatMap_toBytes_length]; omega)]; rfl
  · refine slot_apart (inv_slots hpre.2.2.2.2.2.2.1).1 hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    unfold Apart at hap ⊢
    omega

/-- Row `i` of `p`. -/
theorem prow (hpre : Pre rt S P c σ0 m0) {i : Nat} (hi : i < P.p.length) :
    NoWrap (P.pp + BitVec.ofNat 64 (24 * i)) 24 ∧
      (∀ j < 24, Mine σ0 S m0 (P.pp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j)) ∧
      Apart (P.pp + BitVec.ofNat 64 (24 * i)) 24 (P.slot c.worker) 32 := by
  obtain ⟨-, hes, -, hap, -⟩ := inv_rows hpre.2.2.2.2.2.2.1
  exact row_mine hpre hes (fun j hj => .inr (.inr (.inr (.inr (.inl
    (inRange_self (by have := hes.1; unfold NoWrap at this; omega) hj)))))) hap hi

/-- Row `i` of `eq`. -/
theorem erow (hpre : Pre rt S P c σ0 m0) {i : Nat} (hi : i < P.eq.length) :
    NoWrap (P.ep + BitVec.ofNat 64 (24 * i)) 24 ∧
      (∀ j < 24, Mine σ0 S m0 (P.ep + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j)) ∧
      Apart (P.ep + BitVec.ofNat 64 (24 * i)) 24 (P.slot c.worker) 32 := by
  obtain ⟨-, -, hes, -, hap⟩ := inv_rows hpre.2.2.2.2.2.2.1
  exact row_mine hpre hes (fun j hj => .inr (.inr (.inr (.inr (.inr
    (inRange_self (by have := hes.1; unfold NoWrap at this; omega) hj)))))) hap hi

/-- **The rows' regions of an inner loop's head**, fresh at its edges. -/
theorem fresh_rows (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hB : Std0 B = true) (hlen : B.rs.length = 12)
    (hro : B.ro = ro0 ++ [10, 11]) (hborn : B.born = [])
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 112) (h5 : g' 5 = P.data) (h18 : g' 18 = tabA)
    (hb : Bases P c g') {i : Nat} (hi : i < P.p.length)
    (h10 : (B.regions g')[10]? = some (P.pp + BitVec.ofNat 64 (24 * i), 24))
    (h11 : (B.regions g')[11]? = some (P.ep + BitVec.ofNat 64 (24 * i), 24)) :
    Fresh2 m0 d (Out σ0 S m0) B g' 10 := by
  have hie : i < P.eq.length := Nat.lt_of_lt_of_le hi (inv_rows hpre.2.2.2.2.2.2.1).1
  obtain ⟨pnw, pm, ps⟩ := prow hpre hi
  obtain ⟨enw, em, es⟩ := erow hpre hie
  intro rr hr b n hbr
  have hr12 : rr < 12 := by have := regions_lt (B := B.toCut) hbr; omega
  have hrow : (rr = 10 ∧ b = P.pp + BitVec.ofNat 64 (24 * i) ∧ n = 24) ∨
      (rr = 11 ∧ b = P.ep + BitVec.ofNat 64 (24 * i) ∧ n = 24) := by
    rcases Nat.lt_or_ge rr 11 with h | h
    · have : rr = 10 := by omega
      subst this; rw [h10] at hbr; simp only [Option.some.injEq, Prod.mk.injEq] at hbr
      exact .inl ⟨rfl, hbr.1.symm, hbr.2.symm⟩
    · have : rr = 11 := by omega
      subst this; rw [h11] at hbr; simp only [Option.some.injEq, Prod.mk.injEq] at hbr
      exact .inr ⟨rfl, hbr.1.symm, hbr.2.symm⟩
  have hfacts : NoWrap b n ∧ (∀ j < n, Mine σ0 S m0 (b + BitVec.ofNat 64 j)) ∧
      Apart b n (P.slot c.worker) 32 := by
    rcases hrow with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact ⟨pnw, pm, ps⟩
    · exact ⟨enw, em, es⟩
  obtain ⟨hnw, hm, hsl⟩ := hfacts
  have hrr : rr = 10 ∨ rr = 11 := by rcases hrow with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine ⟨fun j hj => hk.getRt (hm j hj).2.1 (hm j hj).1, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_,
    fun _ j hj => (hm j hj).not_out hpre, fun h => by simp [hborn] at h⟩
  have hr2 : r2 < 12 := by have := regions_lt (B := B.toCut) hb2; omega
  rw [hro] at hro2
  have hr2' : r2 = 0 ∨ r2 = 9 := by
    simp only [ro0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hro2
    omega
  rcases hr2' with rfl | rfl
  · rw [regions_eq hB h17 h5 h18 hb (by decide)] at hb2
    simp only [regs0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact apart_frame hpre hS (by omega) hm
  · rw [regions_eq hB h17 h5 h18 hb (by decide)] at hb2
    simp only [regs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hsl

omit [Host] in
/-- **A row's limb** as a walk loads it from the region at the row, memory there as at the entry. -/
theorem row_limb [Kraken.Labels] {env : Env} {q : Nat} {a : BitVec 64} {xs : List E}
    (hes : EsAt env.mem0 a xs) {i : Nat} (hi : i < xs.length)
    (hb : env.regions[q]? = some (a + BitVec.ofNat 64 (24 * i), 24)) (j : Fin 3) :
    env.load q (8 * j.val) 8 = (xs[i].limb j).lane.toBitVec := by
  have hu : UsizeAt env.mem0
      (a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * j.val)) (xs[i].limb j).lane.toNat := by
    refine ⟨(xs[i].limb j).lane.toNat_lt, fun b hb' => ?_⟩
    have hb8 : b < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hb'
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      hes.2 (24 * i + (8 * j.val + b)) (by rw [ProverAsm.Whir.X64.FoldRows.flatMap_toBytes_length]; omega),
      ProverAsm.Whir.X64.FoldRows.flatMap_toBytes_getElem xs hi (by omega),
      ProverAsm.Whir.X64.FoldRows.E_limb_bytes xs[i] j b hb8]
    simp
  rw [ProverAsm.Whir.X64.FoldRows.load_usize hb hu]
  simp

end

end

end ProverAsm.Whir.X64.RecDrain
