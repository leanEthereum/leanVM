module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Call

/-!
# `tables`' phase F: a leaf that moves forms

A leaf may copy a form's 24 bytes to another frame offset and then overwrite the source: the form is then a record
at its new offset (`GAt.reloc`, `GFacts.leafMv`), its tree unchanged.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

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

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **G's facts across a leaf that moves forms**: `GFacts.leaf`, the forms' bytes copied to the offsets `ρ` gives
them (`hmv`), the other records' frame bytes left alone. -/
theorem GFacts.leafMv (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c (GFacts rt σ0 m0 n r pad) g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072) (ρ : Nat → Nat)
    (hmv : ∀ q ∈ r.fs, Same st.data.dmem d1.dmem (off (fr0 m0) q.1) (off (fr0 m0) (ρ q.1)) 24)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz) :
    GFacts rt σ0 m0 n (r.reloc ρ) pad g d1 := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := hA.p
  have hb0 := frame_region (d := st.data) hA hc
  have hk1 : Kept st.data.dmem d1.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ ((g 22, 624) :: s.blocks r), NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  have hW : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      (Mine σ0 S m0 a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∨ InRegions pad a :=
    fun h => (hlim h).imp (fun h => ⟨(frame_write hpre hS hA hc h).1, (frame_write hpre hS hA hc h).2.2⟩) id
  have hmiss : ∀ {a}, InLim (c.envAt k g st.data) lim a → ¬InRegions ((g 22, 624) :: s.blocks r) a := by
    intro a h hin
    rcases hW h with ⟨hm', -⟩ | ⟨x, hx, hxa⟩
    · exact (blk_safe (S := S) hpre (L := pad ++ ((g 22, 624) :: s.blocks r)) hnb
        (by obtain ⟨y, hy, hya⟩ := hin; exact ⟨y, List.mem_append_right _ hy, hya⟩)).1 hm'
    · obtain ⟨y, hy, hya⟩ := hin
      have hp := List.pairwise_append.mp hpw
      exact apart_ne (hp.2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
        (hnw y (List.mem_append_right _ hy)) hxa hya
  refine ⟨⟨hm.df.trans hdf, hP, σ, s, RtOk.write hrt hs1 hk1 fun a ha => ?_, hperm,
    fun x hx => (hnb x hx).kept hk1, hat.reloc ρ (fun p hp => hs1 p fun h => hmiss h (by
      obtain ⟨y, hy, hya⟩ := hp; exact ⟨y, List.mem_cons_of_mem _ hy, hya⟩)) (fun q hq => ?_) hmv hz⟩, hpad⟩
  · rcases hW ha with ⟨hm', hg⟩ | ⟨x, hx, hxa⟩
    · exact ⟨hm'.not_own hrt, hg⟩
    · exact safe_live hrt (hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hx))) hxa
  · exact untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
