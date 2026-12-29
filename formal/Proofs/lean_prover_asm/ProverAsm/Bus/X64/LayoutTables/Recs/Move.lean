module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Basic
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# A frame's records: a leaf that moves forms

`Tables.GFacts.leafMv` for `Held`: a leaf that leaves a form's 24 bytes alone or copies them to another frame offset
(`Tables.movedOk`) makes the form a record at its new offset (`Held.leafMv`), its tree unchanged.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt movedOk knownCp)

set_option Elab.async false

@[expose] public section

/-- A leaf leaves the frame's 24 bytes at `os` alone (`os = od`), copies them to `od`, or writes at `od` the three
words the cut `c` knows at `os` (`os` itself may be written: a form kept in registers, stored again). -/
def movedRe (c : Cut2) (S : SState) (os od : Nat) : Bool := movedOk S os od || knownCp c S os od

/-- **A leaf's store of words the cut knows**: the 24 bytes at the frame's `od` after it are those at `os` at the
cut. -/
theorem knownCp_re [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState}
    {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {fr : BitVec 64} {nf : Nat}
    (hb0 : (c.envAt k g st.data).regions[0]? = some (fr, nf)) {os od : Nat} (hos : os + 24 ≤ nf) (hod : od + 24 ≤ nf)
    (hc : knownCp c Sy os od = true) :
    Same st.data.dmem d1.dmem (fr + BitVec.ofNat 64 os) (fr + BitVec.ofNat 64 od) 24 := by
  intro i hi
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ i = 8 * j + t := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))) with hcp | hk
  · -- the word copied from the frame's `os + 8 j`
    have hmap : Mapped (c.envAt k g st.data).mem0 ((c.envAt k g st.data).base 0 + BitVec.ofNat 64 (os + 8 * j))
        (8 * 1) := fun i' hi' => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs := copy_same hm hb0 (od := od + 8 * j) (by omega) hcp hmap t (by omega)
    rw [Env.base_eq hb0, addr_add, addr_add] at hs
    rw [addr_add, addr_add, show os + (8 * j + t) = os + 8 * j + t by omega,
      show od + (8 * j + t) = od + 8 * j + t by omega]
    exact hs
  obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true, beq_iff_eq] at hwc
  obtain ⟨⟨⟨hr, ho⟩, hn⟩, hwr⟩ := hwc
  have h1 := bytes_at hm hb0 (off := od + 8 * j) (w := 8) (by omega) (wrote_spec hwr) t ht
  have h2 := hA.m.known w hw t (by rw [hn]; exact ht)
  rw [hr, Env.base_eq hb0, ho] at h2
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
    show od + (8 * j + t) = od + 8 * j + t by omega, h1, show os + (8 * j + t) = os + 8 * j + t by omega]
  exact h2.symm

section
variable [Host] {k : Nat} {rt : Runtime} {S F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The facts with other offsets of height `0`** (`GAt.setHz`). -/
theorem Held.setHz {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : Held rt σ0 m0 F P r pad g d) {hz : List Nat} (hok : r.HzOk hz) :
    Held rt σ0 m0 F P { r with hz := hz } pad g d := by
  obtain ⟨hdf, hP, hpad, σ, s, hrt, hperm, hnb, hat⟩ := h
  exact ⟨hdf, hP, hpad, σ, s, hrt, hperm, hnb, hat.setHz hok⟩

/-- **`Held.leafMv` with stores of known words** (`movedRe`): a form the cut knows the words of may also be stored
again, at its own offset or another. -/
theorem Held.leafRe (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P r pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hwo : WriteOk N [] c lim = true)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : RecsIn F { r with fs := [] }) (ρ : Nat → Nat)
    (hmv : ((r.fs.map Prod.fst).all fun o => movedRe c Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ F + 8 ∧ ρ q.1 + 24 ≤ F + 8)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz) :
    Held rt σ0 m0 F P (r.reloc ρ) pad g d1 := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  refine Held.leafWith hC hA hF hstd hbl hm hw hwo hF.2.2.1 fun s hat hag => ⟨s, hat.reloc ρ hag (fun q hq =>
    untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)) (fun q hq => ?_) hz, .refl _⟩
  obtain ⟨h1, h2⟩ := hfr q hq
  have hok := List.all_eq_true.mp hmv q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
  simp only [movedRe, movedOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with (⟨he, hu⟩ | hcp) | hkn
  · rw [← he]
    exact untouched_same hm hb0 (by omega) hu
  · have hmap : Mapped (c.envAt k g st.data).mem0
        ((c.envAt k g st.data).base 0 + BitVec.ofNat 64 q.1) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs := copy_same hm hb0 (od := ρ q.1) (by omega) hcp hmap
    rw [Env.base_eq hb0] at hs
    exact hs
  · exact knownCp_re hA hm hb0 (by omega) (by omega) hkn

/-- **The facts across a leaf that moves forms**: `Held.leaf`, each form's bytes left alone or copied to the offset
`ρ` gives it (`hmv`), the other records' frame bytes left alone. -/
theorem Held.leafMv (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P r pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hwo : WriteOk N [] c lim = true)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : RecsIn F { r with fs := [] }) (ρ : Nat → Nat)
    (hmv : ((r.fs.map Prod.fst).all fun o => movedOk Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ F + 8 ∧ ρ q.1 + 24 ≤ F + 8)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz := by intro _ _ h; first | cases h | simp at h) :
    Held rt σ0 m0 F P (r.reloc ρ) pad g d1 :=
  Held.leafRe hC hA hF hstd hbl hm hw hwo hun hrec2 ρ
    (List.all_eq_true.mpr fun o ho => by simp [movedRe, List.all_eq_true.mp hmv o ho]) hfr hz

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
