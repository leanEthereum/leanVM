module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Commit.X64.Mem

/-!
# Read-only tables that may share bytes: `RegionsRo`'s contract

The statement's `RegionsRo σ m S rs ts` (`Bridge/ProverAsm/Statement/Commit/X64.lean`) asks `Regions` of the
writable regions `rs`, each read-only table region of `ts` off the stack, none of the runtime's and apart from its
GOT slots, and each table apart from each region of `rs`. Two tables may overlap: the linker merges equal
constants. This module is the contract the proofs use:

- a region of `rs ++ ts` is off the stack, none of the runtime's, apart from the GOT slots (`RegionsRo.entry`);
- the writable regions are `Regions` (`RegionsRo.regions`), so pairwise apart (`RegionsRo.pw`);
- a table and a writable region are apart (`RegionsRo.cross`, `RegionsRo.cross'`);
- one table with the writable regions is `Regions` (`RegionsRo.regions_cons`);
- fewer regions or tables (`RegionsRo.mono`);
- `Regions` of the writable regions and the tables together, all apart, gives `RegionsRo` (`RegionsRo.of_regions`).

No lemma gives two tables apart: they may share bytes.
-/

namespace ProverAsm.Statement.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit

@[expose] public section

variable [Kraken.Labels] {σ : RtState} {m : MachineData} {S : Nat} {rs ts : List (BitVec 64 × Nat)}

/-- The writable regions are `Regions`. -/
theorem RegionsRo.regions (h : RegionsRo σ m S rs ts) : Regions σ m S rs := h.1

/-- The writable regions are pairwise apart. -/
theorem RegionsRo.pw (h : RegionsRo σ m S rs ts) : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := h.1.2

/-- **A region, writable or a table**: off the stack, none of the runtime's, apart from the GOT slots. -/
theorem RegionsRo.entry (h : RegionsRo σ m S rs ts) {r : BitVec 64 × Nat} (hr : r ∈ rs ++ ts) :
    OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 :=
  (List.mem_append.mp hr).elim (h.1.1 r) (h.2.1 r)

/-- **A table and a writable region are apart.** -/
theorem RegionsRo.cross (h : RegionsRo σ m S rs ts) {t r : BitVec 64 × Nat} (ht : t ∈ ts) (hr : r ∈ rs) :
    Apart t.1 t.2 r.1 r.2 :=
  h.2.2 t ht r hr

/-- **A writable region and a table are apart.** -/
theorem RegionsRo.cross' (h : RegionsRo σ m S rs ts) {r t : BitVec 64 × Nat} (hr : r ∈ rs) (ht : t ∈ ts) :
    Apart r.1 r.2 t.1 t.2 :=
  ProverAsm.Commit.X64.Apart.symm (h.cross ht hr)

/-- **One table with the writable regions** is `Regions`. -/
theorem RegionsRo.regions_cons (h : RegionsRo σ m S rs ts) {t : BitVec 64 × Nat} (ht : t ∈ ts) :
    Regions σ m S (t :: rs) := by
  refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun _ hr ↦ h.cross ht hr) h.pw⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h.2.1 _ ht
  · exact h.1.1 r hr

/-- **Fewer regions**: a sublist of the writable regions, some of the tables. -/
theorem RegionsRo.mono (h : RegionsRo σ m S rs ts) {rs' ts' : List (BitVec 64 × Nat)} (hrs : rs'.Sublist rs)
    (hts : ∀ t ∈ ts', t ∈ ts) : RegionsRo σ m S rs' ts' :=
  ⟨⟨fun r hr ↦ h.1.1 r (hrs.subset hr), h.pw.sublist hrs⟩, fun t ht ↦ h.2.1 t (hts t ht),
    fun t ht _ hr ↦ h.cross (hts t ht) (hrs.subset hr)⟩

/-- **All apart is enough**: `Regions` of the writable regions and the tables together gives `RegionsRo`. -/
theorem RegionsRo.of_regions (h : Regions σ m S (rs ++ ts)) : RegionsRo σ m S rs ts := by
  obtain ⟨hall, hpw⟩ := h
  obtain ⟨hrs, -, hx⟩ := List.pairwise_append.mp hpw
  exact ⟨⟨fun r hr ↦ hall r (List.mem_append_left _ hr), hrs⟩, fun t ht ↦ hall t (List.mem_append_right _ ht),
    fun t ht r hr ↦ ProverAsm.Commit.X64.Apart.symm (hx r hr t ht)⟩

end

end ProverAsm.Statement.Commit.X64
