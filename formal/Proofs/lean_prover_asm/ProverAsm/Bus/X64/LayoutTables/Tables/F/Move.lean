module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec

/-!
# `tables`' phase F: a leaf that moves forms

A leaf may copy a form's 24 bytes to another frame offset and then overwrite the source, or write at another offset
the three words the cut knows at the form's: the form is then a record at its new offset (`GAt.reloc`,
`GFacts.leafMv`), its tree unchanged. The forms' order among the records is free (`GFacts.perm`). Likewise the
`Flushes`' 48 bytes (`GAt.relocFl`, `GFacts.leafFl`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- A leaf leaves the frame's 24 bytes at `os` alone (`os = od`) or copies them to `od`. -/
def movedOk (S : SState) (os od : Nat) : Bool := (os == od && untouched S 0 os 24) || copied S 0 od 0 os 3

/-- The leaf wrote at the frame's `od` the three words at the frame's `os`: each copied from there, or a word the
cut `c` knows there. -/
def knownCp (c : Cut2) (S : SState) (os od : Nat) : Bool :=
  (List.range 3).all fun j => copied S 0 (od + 8 * j) 0 (os + 8 * j) 1 || c.words.any fun w =>
    w.r == 0 && w.off == os + 8 * j && w.n == 8 && wrote S 0 (od + 8 * j) w.v

/-- `movedOk`, or the leaf left the frame's 24 bytes at `os` alone and wrote the words the cut knows there at
`od`. -/
def movedOk2 (c : Cut2) (S : SState) (os od : Nat) : Bool :=
  movedOk S os od || (untouched S 0 os 24 && knownCp c S os od)

theorem movedOk2_of {c : Cut2} {S : SState} {l : List Nat} {ρ : Nat → Nat}
    (h : (l.all fun o => movedOk S o (ρ o)) = true) : (l.all fun o => movedOk2 c S o (ρ o)) = true :=
  List.all_eq_true.mpr fun o ho => by simp [movedOk2, List.all_eq_true.mp h o ho]

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A leaf's copy of words the cut knows**: the 24 bytes at the frame's `od` are those at `os` at the cut. -/
theorem knownCp_same {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState}
    {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {fr : BitVec 64}
    (hb0 : (c.envAt k g st.data).regions[0]? = some (fr, 2072)) {os od : Nat} (hos : os + 24 ≤ 2072)
    (hod : od + 24 ≤ 2072) (hu : untouched Sy 0 os 24 = true) (hc : knownCp c Sy os od = true) :
    Same st.data.dmem d1.dmem (fr + BitVec.ofNat 64 os) (fr + BitVec.ofNat 64 od) 24 := by
  intro i hi
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ i = 8 * j + t := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
  have h3 := untouched_same hm hb0 hos hu (8 * j + t) hi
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
  have h2 := known_byte hA hm hw (b := fr) (n := 2072) (by rw [hr]; exact hb0) (by omega)
    (fun i hi => by
      rw [hr, ho, show os + 8 * j + i = os + (8 * j + i) by omega]
      exact untouched_spec hu (8 * j + i) (by omega)) t (by rw [hn]; exact ht)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  refine Eq.trans ?_ h3
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
    show od + (8 * j + t) = od + 8 * j + t by omega, h1, show os + (8 * j + t) = w.off + t by omega, h2]

end

/-- `r`'s forms at the frame offsets `ρ` gives them. -/
abbrev GRecs.reloc (r : GRecs) (ρ : Nat → Nat) : GRecs := { r with fs := r.fs.map fun q => (ρ q.1, q.2) }

/-- **G's records with their forms moved**: the other records' frame bytes kept, each form's bytes copied to its
new offset, the blocks kept. -/
theorem GAt.reloc {r : GRecs} {d d' : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s) (ρ : Nat → Nat)
    (hb : Agree d d' (s.blocks r))
    (hr : ∀ q ∈ ({ r with fs := [] } : GRecs).recs, Same d d' (off fr q.1) (off fr q.1) q.2)
    (hmv : ∀ q ∈ r.fs, Same d d' (off fr q.1) (off fr (ρ q.1)) 24)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz) :
    GAt (r.reloc ρ) d' fr s := by
  have h0 : GAt { r with fs := [] } d fr { s with forms := [] } := by
    obtain ⟨h1, h2, h3, -, -⟩ := h
    exact ⟨h1, h2, h3, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hsub : ∀ x ∈ GShape.blocks { r with fs := [] } { s with forms := [] }, x ∈ s.blocks r := fun x hx => by
    simp only [GShape.blocks, List.flatMap_nil, List.append_nil, List.mem_append] at hx ⊢
    tauto
  obtain ⟨h1, h2, h3, -, -⟩ := h0.move (hb.mono hsub) hr
  obtain ⟨-, -, -, hl, h5⟩ := h
  refine ⟨h1, h2, h3, by simpa [GRecs.reloc] using hl, fun i hi hi' => ?_⟩
  have hi0 : i < r.fs.length := by simpa [GRecs.reloc] using hi
  have hq := hmv r.fs[i] (List.getElem_mem hi0)
  simp only [List.getElem_map]
  refine ⟨(h5 i hi0 hi').1.move hq (hb.mono fun x hx => ?_),
    fun hm => HeightsAt.move_one ((h5 i hi0 hi').2 (hz _ (List.getElem_mem hi0) hm)) hq⟩
  simp only [GShape.blocks, List.mem_append, List.mem_flatMap]
  exact .inr ⟨s.forms[i], List.getElem_mem hi', hx⟩

/-- **G's records with their forms in another order**. -/
theorem GAt.perm {r : GRecs} {d : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s)
    {fs' : List (Nat × FormRs)} (hp : r.fs.Perm fs') :
    ∃ s', GAt { r with fs := fs' } d fr s' ∧ (s'.blocks { r with fs := fs' }).Perm (s.blocks r) := by
  obtain ⟨h1, h2, h3, hl, h5⟩ := h
  have hF : List.Forall₂ (fun (q : Nat × FormRs) t => FormAt d (off fr q.1) q.2 t ∧
      (q.1 ∈ r.hz → HeightsAt d (off fr q.1) 1 0)) r.fs s.forms :=
    List.forall₂_iff_get.mpr ⟨hl.symm, fun i h h' => h5 i h h'⟩
  obtain ⟨w, hw, hwp⟩ := List.perm_comp_forall₂ hp.symm hF
  obtain ⟨hwl, hwi⟩ := List.forall₂_iff_get.mp hw
  exact ⟨{ s with forms := w }, ⟨h1, h2, h3, hwl.symm, fun i hi hi' => hwi i hi hi'⟩,
    List.Perm.append_left _ (hwp.flatMap_right _)⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **G's facts across a leaf that moves forms**: `GFacts.leaf`, the forms' bytes copied to the offsets `ρ` gives
them (`hmv`), the other records' frame bytes left alone. -/
theorem GFacts.leafMv (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c (GFacts rt σ0 m0 n r pad) g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072) (ρ : Nat → Nat)
    (hmvB : ((r.fs.map Prod.fst).all fun o => movedOk2 c Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz := by intro _ _ h; first | cases h | simp at h) :
    GFacts rt σ0 m0 n (r.reloc ρ) pad g d1 := by
  have hb0 := frame_region (d := st.data) hA hc
  refine GFacts.leafWith hpre hS hA hc hm hw hlim hA.p.2 rfl rfl fun s hat hag => ⟨s, hat.reloc ρ hag (fun q hq =>
    untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)) (fun q hq => ?_) hz, .refl _⟩
  obtain ⟨h1, h2⟩ := hfr q hq
  have hok := List.all_eq_true.mp hmvB q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
  simp only [movedOk2, movedOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with (⟨he, hu⟩ | hcp) | ⟨hu, hkc⟩
  · rw [← he]
    exact untouched_same hm hb0 (by omega) hu
  · have hmap : Mapped (c.envAt k g st.data).mem0
        ((c.envAt k g st.data).base 0 + BitVec.ofNat 64 q.1) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs := copy_same hm hb0 (od := ρ q.1) (by omega) hcp hmap
    rw [Env.base_eq hb0] at hs
    exact hs
  · exact knownCp_same hA hm hb0 (by omega) (by omega) hu hkc

/-- **G's facts with the forms in another order**. -/
theorem GFacts.perm {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : GFacts rt σ0 m0 n r pad g d) {fs' : List (Nat × FormRs)} (hp : r.fs.Perm fs') :
    GFacts rt σ0 m0 n { r with fs := fs' } pad g d :=
  GFacts.regroup h h.2 fun _ hat =>
    let ⟨s', h1, h2⟩ := hat.perm hp
    ⟨s', h1, (h2.append_left _).symm⟩

end


/-- **G's records with their `Flushes` moved** to the frame's `fo'`: the other records' frame bytes kept, the
`Flushes`' 48 bytes copied there. -/
theorem GAt.relocFl {r : GRecs} {d d' : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s) (fo' : Nat)
    (hb : Agree d d' (s.blocks r))
    (hr : ∀ q ∈ ({ r with fl := none } : GRecs).recs, Same d d' (off fr q.1) (off fr q.1) q.2)
    (hfl : r.fl.isSome → Same d d' (off fr r.fo) (off fr fo') 48) :
    GAt { r with fo := fo' } d' fr s := by
  have h0 : GAt { r with fl := none } d fr s :=
    ⟨h.1, h.2.1, fun _ (hf : (none : Option FlushesRs) = some _) => absurd hf (by simp), h.2.2.2⟩
  have hsub : ∀ x ∈ GShape.blocks { r with fl := none } s, x ∈ s.blocks r := fun x hx => by
    simp only [GShape.blocks, Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil,
      List.mem_append] at hx ⊢
    tauto
  obtain ⟨h1, h2, -, h4⟩ := h0.move (hb.mono hsub) hr
  refine ⟨h1, h2, fun f hf => ?_, h4⟩
  have hs : r.fl.isSome = true := by rw [hf]; rfl
  exact ⟨(h.2.2.1 f hf).1.move (hfl hs) (hb.mono fun x hx => by
    simp only [GShape.blocks, hs, ite_true, List.mem_append]; tauto), (h.2.2.1 f hf).2⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **G's facts across a leaf that moves the `Flushes`** to the frame's `fo'` (`movedW`, six words), the other
records' frame bytes left alone. -/
theorem GFacts.leafFl (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c (GFacts rt σ0 m0 n r pad) g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (({ r with fl := none } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r with fl := none } : GRecs).recs, q.1 + q.2 ≤ 2072) (fo' : Nat)
    (hmv : movedW Sy r.fo fo' 6 = true) (hfo : r.fo + 48 ≤ 2064 ∧ fo' + 48 ≤ 2064) :
    GFacts rt σ0 m0 n { r with fo := fo' } pad g d1 := by
  have hb0 := frame_region (d := st.data) hA hc
  refine GFacts.leafWith hpre hS hA hc hm hw hlim hA.p.2 rfl rfl fun s hat hag => ⟨s, hat.relocFl fo' hag (fun q hq =>
    untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)) (fun _ => ?_), .refl _⟩
  simp only [movedW, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmv
  rcases hmv with ⟨he, hu⟩ | hcp
  · rw [← he]
    exact untouched_same hm hb0 (by omega) hu
  · have hmap : Mapped (c.envAt k g st.data).mem0
        ((c.envAt k g st.data).base 0 + BitVec.ofNat 64 r.fo) (8 * 6) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs := copy_same hm hb0 (od := fo') (by omega) hcp hmap
    rw [Env.base_eq hb0] at hs
    exact hs

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
