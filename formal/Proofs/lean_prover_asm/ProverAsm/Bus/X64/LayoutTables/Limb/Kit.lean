module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Entry
public import ProverAsm.Bus.X64.LayoutTables.Limb.W
public import ProverAsm.Bus.X64.LayoutTables.Recs.Malloc
public import ProverAsm.Bus.X64.LayoutTables.Recs.New
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Form
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.FormAdd

/-!
# `limb`: what every step shares

The records (`rL`: forms on the frame only), the ghosts every cut keeps (`GK`: the captures' addresses, `val`,
`in_odd` and `fill`), the facts at the entry (`held0`), the cuts' blocks (`blkIn21`, `mk_blkIn21`), two forms
swapped among the records (`Held.swap2`), and the key's order (`minS_toNat`, `maxS_toNat`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape)

set_option Elab.async false

@[expose] public section

/-- The records: the forms `fs` on the frame, those at `hz` of height `0`. -/
abbrev rL (fs : List (Nat × FormRs)) (hz : List Nat := []) : GRecs := { ts := [], fs := fs, hz := hz, buf := false }

/-- The ghosts every cut keeps: the captures' addresses (`GC`), `val`, `in_odd` and `fill`. -/
def GK [Kraken.Labels] (m0 : MachineData) (cp : Caps) (val inOdd fill : Nat) (g : Nat → BitVec 64) : Prop :=
  GC m0 cp g ∧ g 42 = BitVec.ofNat 64 val ∧ g 43 = BitVec.ofNat 64 inOdd ∧ g 44 = BitVec.ofNat 64 fill

/-- The ghosts `GK` names. -/
abbrev gkJ : List Nat := [32, 33, 34, 35, 36, 37, 42, 43, 44]

theorem GK.keep [Kraken.Labels] {m0 : MachineData} {cp : Caps} {val inOdd fill : Nat} {g g' : Nat → BitVec 64}
    (h : GK m0 cp val inOdd fill g) (hk : ∀ j ∈ gkJ, g' j = g j) : GK m0 cp val inOdd fill g' := by
  obtain ⟨⟨h37, h32, h33, h34, h35, h36⟩, h42, h43, h44⟩ := h
  exact ⟨⟨(hk 37 (by simp)).trans h37, (hk 32 (by simp)).trans h32, (hk 33 (by simp)).trans h33,
    (hk 34 (by simp)).trans h34, (hk 35 (by simp)).trans h35, (hk 36 (by simp)).trans h36⟩,
    (hk 42 (by simp)).trans h42, (hk 43 (by simp)).trans h43, (hk 44 (by simp)).trans h44⟩

/-- A cut of at most 21 regions, none born: its regions from 21 on are in any blocks. -/
theorem blkIn21 [Kraken.Labels] {c : Cut2} (h : c.rs.length ≤ 21) (hb0 : c.born = []) {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} : BlkIn 21 c g L := fun j hj b sz hb => by
  have := regions_lt (B := c.toCut) hb
  rw [hb0] at hj
  simp only [List.not_mem_nil, or_false] at hj
  omega

/-- **A cut's regions from 21 on are its blocks `bl`, born.** -/
theorem mk_blkIn21 [Kraken.Labels] {c : Cut2} {bl : List (Nat × Nat)} (hrs : c.rs = rs0 ++ bl)
    (hborn : ∀ q < bl.length, 21 + q ∈ c.born) (hb21 : ∀ j ∈ c.born, 21 ≤ j) {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (hL : ∀ x ∈ bl.map (fun p => (g p.1, p.2)), x ∈ L) : BlkIn 21 c g L := by
  intro j hj' b sz hb
  have hj : 21 ≤ j := hj'.elim id (hb21 j)
  have hb' : ((rs0 ++ bl)[j]?).map (fun p => (g p.1, p.2)) = some (b, sz) := by
    rw [← hrs]; exact (Cut.regions_get c.toCut g j).symm.trans hb
  have hl21 : rs0.length = 21 := rfl
  rw [List.getElem?_append_right (by omega), hl21] at hb'
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨?_, fun i hi => ⟨(b, sz), hL _ ?_, inRange_add hi⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q, j = 21 + q := ⟨j - 21, by omega⟩
    refine hborn q ?_
    rcases Nat.lt_or_ge q bl.length with h | h
    · exact h
    · rw [show 21 + q - 21 = q by omega, List.getElem?_eq_none h] at hp; cases hp
  · rw [← hpe]
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩

/-- **Two last forms swapped** among the records. -/
theorem GAt.swap2 {rk : GRecs} {a b : Nat × FormRs} {d : DataMem} {fr : BitVec 64} {s : GShape}
    (h : GAt { rk with fs := rk.fs ++ [a, b] } d fr s) :
    ∃ s', GAt { rk with fs := rk.fs ++ [b, a] } d fr s' ∧
      (GShape.blocks { rk with fs := rk.fs ++ [b, a] } s').Perm (GShape.blocks { rk with fs := rk.fs ++ [a, b] } s) :=
          by
  obtain ⟨t, cols, names, fl, forms, vecs⟩ := s
  obtain ⟨ht, hc, hfl, hl, hfs⟩ := h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl hfs
  obtain ⟨l0, t0, t1, rfl, hl0⟩ := Tables.List.split_two hl
  have hA := hfs rk.fs.length (by simp) (by simp; omega)
  have hB := hfs (rk.fs.length + 1) (by simp) (by simp; omega)
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
    List.getElem_append_right (show l0.length ≤ rk.fs.length by omega), hl0] at hA
  simp only [List.getElem_append_right (show rk.fs.length ≤ rk.fs.length + 1 by omega),
    List.getElem_append_right (show l0.length ≤ rk.fs.length + 1 by omega), hl0, Nat.add_sub_cancel_left,
    List.getElem_cons_succ, List.getElem_cons_zero] at hB
  refine ⟨⟨t, cols, names, fl, l0 ++ [t1, t0], vecs⟩, ⟨ht, hc, hfl, by simp [hl0], fun i hi hi' => ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi hi'
    rcases Nat.lt_or_ge i rk.fs.length with hlt | hge
    · have := hfs i (by simp; omega) (by simp; omega)
      simp only [List.getElem_append_left hlt, List.getElem_append_left (show i < l0.length by omega)] at this ⊢
      exact this
    · obtain rfl | rfl : i = rk.fs.length ∨ i = rk.fs.length + 1 := by omega
      · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
          List.getElem_append_right (show l0.length ≤ rk.fs.length by omega), hl0]
        exact hB
      · simp only [List.getElem_append_right (show rk.fs.length ≤ rk.fs.length + 1 by omega),
          List.getElem_append_right (show l0.length ≤ rk.fs.length + 1 by omega), hl0, Nat.add_sub_cancel_left,
          List.getElem_cons_succ, List.getElem_cons_zero]
        exact hA
  · simp only [GShape.blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
    exact List.perm_append_comm

section
variable [Host] {k : Nat} {rt : Runtime} {S F : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`Held` with the two last forms swapped.** -/
theorem Held.swap2 {P : (Nat → BitVec 64) → Prop} {rk : GRecs} {a b : Nat × FormRs} {pad : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d : MachineData} (h : Held rt σ0 m0 F P { rk with fs := rk.fs ++ [a, b] } pad g d) :
    Held rt σ0 m0 F P { rk with fs := rk.fs ++ [b, a] } pad g d := by
  obtain ⟨hdf, hP, hpad, σ, s, hrt, hperm, hnb, hat⟩ := h
  obtain ⟨s', hat', hp⟩ := GAt.swap2 hat
  have hp' : (pad ++ s'.blocks { rk with fs := rk.fs ++ [b, a] }).Perm
      (pad ++ s.blocks { rk with fs := rk.fs ++ [a, b] }) := hp.append_left _
  exact ⟨hdf, hP, hpad, σ, s', hrt, hperm.trans (hp'.append_right _).symm,
    fun x hx => hnb x (hp'.mem_iff.mp hx), hat'⟩

end

theorem ult_apply (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem eq_apply (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = (a == b) := by
  simp [CmpOp.apply, low]

theorem minS_toNat [Kraken.Labels] (env : Env) (x y : Sym) :
    ((minS x y).eval env).toNat = min (x.eval env).toNat (y.eval env).toNat := by
  show (if (CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) = true then x.eval env else y.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [ult_apply]
  by_cases h1 : a.toNat < b.toNat <;> simp [h1] <;> omega

theorem maxS_toNat [Kraken.Labels] (env : Env) (x y : Sym) :
    ((maxS x y).eval env).toNat = max (x.eval env).toNat (y.eval env).toNat := by
  show (if (!(CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) && !(CmpOp.apply .eq .W64 (x.eval env) (y.eval env)))
    = true then x.eval env else y.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [ult_apply, eq_apply]
  by_cases h2 : a = b
  · subst h2; simp
  · have h3 : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
    by_cases h1 : a.toNat < b.toNat <;> simp [h1, h2] <;> omega

theorem term_prod (a b : Nat) : FormRs.term [min a b, max a b] (eNew 1 0 0) = prod a b 0 := by
  show _ = FormRs.term [min a b, max a b] (gpowRs 0)
  rw [← Term.one_eq_gpow0]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 : MachineData} {cp : Caps}

/-- The entry's ghosts keep `GK`. -/
theorem gk0 : GK m0 cp val inOdd fill (g0 m0 cp high.toNat val inOdd fill) :=
  ⟨gE_gc, by simp [g0, gE], by simp [g0, gE], by simp [g0, gE]⟩

/-- **The facts at the entry**: no record, no block. -/
theorem held0 (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) :
    Held rt σ0 m0 640 (GK m0 cp val inOdd fill) (rL []) [] (g0 m0 cp high.toNat val inOdd fill) m0 := by
  refine ⟨h.1.2.1, gk0, (fun _ hx => nomatch hx), σ0, ⟨[], ⟨0, 8⟩, [], ⟨⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩⟩, [], []⟩,
    ⟨⟨(pre_rt h).2.1, (pre_rt h).2.2.1, (pre_rt h).2.2.2.2.1⟩, fun _ ha => .inl ha, HoleKept.refl m0, ⟨rfl, rfl⟩⟩, ?_,
        ?_, ?_⟩
  · simp [GShape.blocks, Tables.tabsBlocks]
  · intro x hx
    simp [GShape.blocks, Tables.tabsBlocks] at hx
  · exact ⟨⟨⟨rfl, fun i hi => by simp at hi⟩, rfl, fun i hi => by simp at hi⟩, fun h => by simp at h,
      fun f hf => by simp at hf, rfl, fun i hi hi' => by simp at hi⟩

/-- **A cut's regions below 21**, its ghosts keeping `GK`. -/
theorem stdK (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hC : Ctx 640 S [] σ0 m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 c P g st) (hc : Std c = true) (hg : GK m0 cp val inOdd fill g) : RegsOk 640 21 σ0 S m0 c g :=
  std_cut h hcp hC hA hc hg.1

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
