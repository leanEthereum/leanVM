module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Entry

/-!
# `stack_offsets`: what its cut proofs share

Every cut has the entry's ten regions first (`rs0`: the frame, the result, the GOT slots, the pools;
`std_mem`), which are data memory at the entry and not the runtime's (`std_ok`); a cut's own region
10 (and 11) is a part of a buffer the function allocated (`fresh_slot`). `Filled` is kept by a leaf
that writes neither the frame nor the filled words (`Filled.frame`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)

set_option Elab.async false

@[expose] public section

/-- The entry's regions, which every cut has first. -/
def stdRs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  (rspOf m0 - BitVec.ofNat 64 80, 88) :: (reg m0 .rdi, 32) :: (gotRs ++ poolRs)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- A label region's base is its label. -/
theorem lab_base (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hcl : c.labels = labels0)
    {j : Nat} (hj : j < labs.length) (hrs : c.rs[2 + j]? = some (18 + j, labs[j].2)) :
    g (18 + j) = (Kraken.Labels.label! labs[j].1).toBitVec := by
  have hb : (c.envAt k g st.data).regions[2 + j]? = some (g (18 + j), labs[j].2) := by
    show (c.regions g)[2 + j]? = _; rw [Cut.regions_get, hrs]; rfl
  rw [← Env.base_eq hb]
  refine hA.m.labels _ _ ?_
  show c.labels.lookup labs[j].1 = some (2 + j)
  rw [hcl]
  have hj' : j < 8 := hj
  match j, hj' with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- **A cut's first ten regions are the entry's.** -/
theorem std_mem (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hrs : ∀ r < 10, c.rs[r]? = rs0[r]?) (hcl : c.labels = labels0) {r : Nat} (hr : r < 10)
    {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) : (b, n) ∈ stdRs m0 := by
  rw [Cut.regions_get, hrs r hr] at h
  have hl : ∀ j (hj : j < labs.length), r = 2 + j → c.rs[2 + j]? = some (18 + j, labs[j].2) :=
    fun j hj hrj => by
      rw [hrs _ (by omega)]
      subst hrj
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  have hlab := fun j hj hrj => lab_base hA hcl (j := j) hj (hl j hj hrj)
  match r, hr, h, hlab with
  | 0, _, h, _ =>
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [base17 hA]; simp [stdRs]
  | 1, _, h, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]; simp [stdRs]
  | r + 2, hr, h, hlab =>
    have hj : r < labs.length := by simp [labs, syms, pools, gotLabs]; omega
    have := hlab r hj (by omega)
    rw [show r + 2 = 2 + r by omega] at h
    match r, hj, h, this with
    | 0, _, h, e | 1, _, h, e | 2, _, h, e | 3, _, h, e | 4, _, h, e | 5, _, h, e | 6, _, h, e
    | 7, _, h, e =>
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [e]
      simp [stdRs, gotRs, poolRs, labs, syms, pools, gotLabs, poolWords, gotAddr,
        labelAddr]

/-- **The entry's regions** are data memory at the entry and not the runtime's. -/
theorem std_ok (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {b : BitVec 64} {n : Nat}
    (h : (b, n) ∈ stdRs m0) :
    0 < n ∧ ∀ i < n, (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  rcases List.mem_cons.mp h with he | hmem
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨by decide, fun i hi => ?_⟩
    have hfr : (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 80 + i := by
      rw [toNat_add_ofNat _ _ (by omega), h80]
    obtain ⟨hm, ho, -⟩ := frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)
    exact ⟨hm, ho⟩
  · obtain ⟨-, -, hm⟩ := (rest_facts hpre).1 _ hmem
    refine ⟨?_, fun i hi => ⟨(hm i hi).1, (hm i hi).2.1⟩⟩
    simp only [List.mem_cons, List.mem_append, gotRs, poolRs, List.mem_map] at hmem
    rcases hmem with he | ⟨l, -, he⟩ | ⟨p, hp, he⟩
    · rw [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he; decide
    · rw [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he; decide
    · rw [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
      simp only [poolWords, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A part of a buffer the function allocated, as a cut's region 10** (`B`'s only new one, born):
apart from the entry's regions. -/
theorem fresh_slot (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hrs : ∀ r < 10, c.rs[r]? = rs0[r]?)
    (hcl : c.labels = labels0) {B : Cut2} {g' : Nat → BitVec 64}
    (hB : ∀ r < 10, (B.regions g')[r]? = (c.regions g)[r]?) (hlen : B.rs.length = 11)
    (hborn : 10 ∈ B.born) {σ : RtState} {d : MachineData} {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hb : (B.regions g')[10]? = some (b, n)) (hnb : NewBlk σ0 m0 σ d b n) :
    Fresh2 m0 d (Out σ0 S m0) B g' 10 := by
  refine fresh2_new hlen hborn hb hnb.1 hnb.2.1 (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
  · have hr2 : r2 < 10 := by
      have := regions_lt (B := B.toCut) hb2
      omega
    rw [hB r2 hr2] at hb2
    obtain ⟨hn2, he⟩ := std_ok hpre hS (std_mem hA hrs hcl hr2 hb2)
    exact Coarsen.apart_newBlk hn (fun i hi => (hnb.2.2 i hi).1) hn2 he
  · rcases (hnb.2.2 i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

end

/-! ## The filled words -/

/-- `Filled` in memory that agrees on its words. -/
theorem Filled.of_eq {d d' : DataMem} {b : BitVec 64} {j : Nat} (h : Filled d b j)
    (he : ∀ i < j, ∀ t < 8, d'.get? (b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t) =
      d.get? (b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t)) : Filled d' b j :=
  fun i hi => ProverAsm.Bus.X64.UsizeAt.of_eq (h i hi) (he i hi)

/-- `Filled` one word further. -/
theorem Filled.push {d : DataMem} {b : BitVec 64} {j : Nat} (h : Filled d b j)
    (hw : UsizeAt d (b + BitVec.ofNat 64 (8 * j)) j) : Filled d b (j + 1) := fun i hi => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact h i hi
  · exact hw

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
