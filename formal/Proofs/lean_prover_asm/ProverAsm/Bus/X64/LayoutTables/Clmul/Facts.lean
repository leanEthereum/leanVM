module

public import ProverAsm.Bus.X64.LayoutTables.Clmul.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `clmul`'s entry facts

From `ClmulPre`: the entry cut's regions (the frame, then the constants of `clmulRodata` at their
labels, `entry_region`) are well formed (`entry_wf`: the frame apart from each constant, the
constants read-only), hold the constants' words (`entry_words`), and the three constants `vmovdqa`
loads are 16-byte aligned (`entry_bounds`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clmul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement.Commit.X64 ProverAsm.Runtime
open ProverAsm.Statement.Bus

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The constants' labels and sizes are `clmulRodata`'s. -/
theorem labs_eq : labs = clmulRodata.map fun t => (t.1, t.2.length) := by decide

/-- A literal's value. -/
def litOf : Sym → Nat
  | .lit v => v
  | _ => 0

/-- **The constants' words are `clmulRodata`'s bytes**: each word of `labW` a literal, in region
`j + 1`, its bytes those of constant `j`. -/
theorem labW_bytes : ∀ w ∈ labW, w.v = .lit (litOf w.v) ∧ 1 ≤ w.r ∧ w.r ≤ 13 ∧ ∀ i < w.n,
    (clmulRodata[w.r - 1]?.bind fun t => t.2[w.off + i]?) =
      some (byteOf (BitVec.ofNat 64 (litOf w.v)) i) := by
  decide

section
variable [Host] {k S : Nat} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 labs

/-- **The entry's regions**: the frame, 48 bytes below the return address and it, and the
constants at their labels. -/
theorem entry_region {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k (g0 m0) d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 48 ∧ n = 56) ∨
      ∃ j, r = j + 1 ∧ ∃ t, clmulRodata[j]? = some t ∧ b = (Kraken.label! t.1).toBitVec ∧
        n = t.2.length := by
  have hr : (entry.envAt k (g0 m0) d).regions[r]? = (entry.rs[r]?).map fun p => (g0 m0 p.1, p.2) :=
    Cut.regions_get _ _ r
  rw [hr] at h
  rcases r with _ | j
  · left
    have h0 : entry.rs[0]? = some (17, 56) := rfl
    rw [h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_, rfl⟩
    rw [g0, entryG_low (by decide)]
    rfl
  · right
    have hrs : entry.rs[j + 1]? = (labs.mapIdx fun j q => (18 + j, q.2))[j]? := rfl
    rw [hrs, List.getElem?_mapIdx] at h
    cases hq : labs[j]? with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq, Option.map_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hq' := hq
      rw [labs_eq, List.getElem?_map] at hq'
      cases ht : clmulRodata[j]? with
      | none => rw [ht] at hq'; cases hq'
      | some t =>
        rw [ht, Option.map_some, Option.some.injEq] at hq'
        subst hq'
        obtain ⟨hj, hq2⟩ := List.getElem?_eq_some_iff.mp hq
        refine ⟨j, rfl, t, ht, ?_, rfl⟩
        unfold g0 entryG
        rw [dite_eq_left ⟨by omega, by omega⟩]
        simp only [show 18 + j - 18 = j by omega, hq2]

/-- **The entry is well formed**: the frame is the stack's and apart from each constant, which are
read-only. -/
theorem entry_wf (hpre : ClmulPre S m0) (hS : 48 ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨⟨hS0, hS1, hmap⟩, htab⟩ := hpre
  have hlo := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have htab' : ∀ j t, clmulRodata[j]? = some t → Statement.TableAt m0 S t :=
    fun j t ht => htab t (List.mem_of_getElem? ht)
  refine ⟨fun r b n h => ?_, fun r b n h i hi => ?_, fun r r' b b' n n' hro hne h h' => ?_⟩
  · rcases entry_region h with ⟨-, rfl, rfl⟩ | ⟨j, -, t, ht, rfl, rfl⟩
    · rw [hlo]; omega
    · exact (htab' j t ht).2.1.2.1
  · rcases entry_region h with ⟨-, rfl, rfl⟩ | ⟨j, -, t, ht, rfl, rfl⟩
    · have := hmap (S - 48 + i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 + i) =
        rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
            toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
          omega] at this
    · exact (htab' j t ht).2.1.1 i hi
  · have hro' : r ∉ (List.range 13).map (1 + ·) := hro
    rcases entry_region h with ⟨rfl, rfl, rfl⟩ | ⟨j, rfl, t, ht, -, -⟩
    · rcases entry_region h' with ⟨rfl, -, -⟩ | ⟨j, -, t, ht, rfl, rfl⟩
      · exact absurd rfl hne
      · have hap := (htab' j t ht).2.1.2.2
        unfold Apart Statement.stackOf at hap
        rw [rsp_sub hS0] at hap
        rw [hlo]
        omega
    · have hj : j < 13 := by
        have := (List.getElem?_eq_some_iff.mp ht).1
        have : clmulRodata.length = 13 := rfl
        omega
      exact absurd (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by omega⟩) hro'

/-- **The frame's bytes below the return address are scratch stack.** -/
theorem frame_scratch (hpre : ClmulPre S m0) (hS : 48 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) {a : BitVec 64}
    (h : InLim env [(0, 0, 48)] a) : scratch m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨hS0, -, -⟩ := hpre.1
  have hlo := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold scratch InRange
  rw [BitVec.toNat_sub, rsp_sub hS0]
  simp only [hlo] at h1 h2
  omega

/-- **The constants' words at the entry.** -/
theorem entry_words (hpre : ClmulPre S m0) :
    ∀ w ∈ labW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  intro w hw i hi
  obtain ⟨hv, h1, h13, hb⟩ := labW_bytes w hw
  have hbi := hb i hi
  cases ht : clmulRodata[w.r - 1]? with
  | none => rw [ht] at hbi; cases hbi
  | some t =>
    rw [ht, Option.bind_some] at hbi
    have hj : w.r - 1 < labs.length := by rw [labs_eq, List.length_map]; exact (List.getElem?_eq_some_iff.mp ht).1
    have hbase := entry_label_base (fsz := 48) (rest := []) (labs := labs) (lw := labW) (ret := 0)
      (ro := (List.range 13).map (1 + ·)) (bd := alignW) (m0 := m0) (k := k) hj
    have hl : labs[w.r - 1].1 = t.1 := by
      have := List.getElem?_eq_some_iff.mp ht
      simp only [labs_eq, List.getElem_map, this.2]
    rw [show 1 + ([] : List (Nat × Nat)).length + (w.r - 1) = w.r by simp; omega, hl] at hbase
    obtain ⟨hlt, hbyte⟩ := List.getElem?_eq_some_iff.mp hbi
    rw [show entry = Cut2.entry 48 [] labs labW 0 ((List.range 13).map (1 + ·)) alignW from rfl, hbase,
      (hpre.2 t (List.mem_of_getElem? ht)).1 (w.off + i) hlt, hbyte, hv]
    rfl

/-- **The three aligned constants are aligned.** -/
theorem entry_bounds (hpre : ClmulPre S m0) :
    ∀ q ∈ alignW, (q.1.eval (entry.envAt k (g0 m0) m0)).toNat < q.2 := by
  intro q hq
  have hal : ∀ l b, (l, b) ∈ clmulRodata → Statement.tableAlign l = 16 →
      (Kraken.label! l).toBitVec.toNat % 16 = 0 := fun l b ht h => h ▸ (hpre.2 _ ht).2.2
  have hbase : ∀ j (hj : j < labs.length), (entry.envAt k (g0 m0) m0).base (1 + j) =
      (Kraken.label! labs[j].1).toBitVec := fun j hj => by
    have := entry_label_base (fsz := 48) (rest := []) (labs := labs) (lw := labW) (ret := 0)
      (ro := (List.range 13).map (1 + ·)) (bd := alignW) (m0 := m0) (k := k) hj
    rw [show 1 + ([] : List (Nat × Nat)).length + j = 1 + j by simp] at this
    exact this
  simp only [alignW, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  have h1 := hbase 1 (by decide)
  have h2 := hbase 2 (by decide)
  have h3 := hbase 3 (by decide)
  simp only [Nat.reduceAdd] at h1 h2 h3
  have a1 := hal labs[1].1 clmulRodata[1].2 (List.getElem_mem (n := 1) (by decide)) (by decide)
  have a2 := hal labs[2].1 clmulRodata[2].2 (List.getElem_mem (n := 2) (by decide)) (by decide)
  have a3 := hal labs[3].1 clmulRodata[3].2 (List.getElem_mem (n := 3) (by decide)) (by decide)
  rcases hq with rfl | rfl | rfl <;>
  · show (BinOp.apply .and .W64 ((entry.envAt k (g0 m0) m0).base _ + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    rw [and15_toNat, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    first | (rw [h1]; omega) | (rw [h2]; omega) | (rw [h3]; omega)

end

end

end ProverAsm.Bus.X64.LayoutTables.Clmul
