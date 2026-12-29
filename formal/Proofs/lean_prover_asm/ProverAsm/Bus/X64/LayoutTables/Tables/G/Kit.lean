module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Inline

/-!
# `tables`' phase G: the blocks of a cut, and dropping them

A cut `cutG … bl` has the blocks `bl` the code is filling as its born regions from 10 on: they lie in those blocks
and the result's buffer (`cutG_born`), and a leaf that writes the frame and them writes nothing else (`cutG_lim`).
Once a one-term form built inline in them is a record, an edge to a cut without them drops them (`g_drop`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- The blocks `bl` (base ghost, bytes) at the ghosts `g`. -/
def blksAt (bl : List (Nat × Nat)) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := bl.map fun q => (g q.1, q.2)

/-- The label regions' entries of `cutG`'s regions (base ghost, bytes). -/
def labRs (labs : List (Label × Nat × Nat)) : List (Nat × Nat) := labs.map fun q => (q.2.1, q.2.2)

/-- `cutG`'s regions: G's ten, the label regions, the blocks. -/
theorem cutG_rs {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat}
    {buf : Bool} {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} :
    (cutG i regs words bl ret buf labs bnds).rs = rsGb buf ++ (labRs labs ++ bl) := by
  cases labs <;> simp [cutG, labRs, List.append_assoc]

/-- `cutG`'s born regions: the result's buffer and the blocks, after the label regions. -/
theorem cutG_born_eq {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat}
    {buf : Bool} {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} :
    (cutG i regs words bl ret buf labs bnds).born = 6 :: bl.zipIdx.map fun (_, j) => 10 + labs.length + j := by
  cases labs <;> rfl

/-- `cutG`'s first ten regions are G's. -/
theorem cutG_take10 {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat}
    {buf : Bool} {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} :
    (cutG i regs words bl ret buf labs bnds).rs.take 10 = rsGb buf := by
  rw [cutG_rs]
  exact List.take_left' rfl

/-- A cut of G's regions from `10 + labs.length` on are its blocks. -/
theorem cutG_region {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat}
    {buf : Bool} {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} {g : Nat → BitVec 64} {j : Nat}
    (hj : 10 + labs.length ≤ j) {b : BitVec 64} {sz : Nat}
    (hb : ((cutG i regs words bl ret buf labs bnds).regions g)[j]? = some (b, sz)) : (b, sz) ∈ blksAt bl g := by
  have hb' : (((cutG i regs words bl ret buf labs bnds).rs)[j]?).map (fun p => (g p.1, p.2)) = some (b, sz) :=
    (Cut.regions_get (cutG i regs words bl ret buf labs bnds).toCut g j).symm.trans hb
  have hl10 : (rsGb buf).length = 10 := rfl
  have hll : (labRs labs).length = labs.length := List.length_map _
  rw [cutG_rs, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at hb'
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hb'
  rw [← hpe]
  exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩

/-- **A cut of G's born regions**: the result's buffer, once it is there, and its blocks. -/
theorem cutG_born {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat}
    {buf : Bool} {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} {g : Nat → BitVec 64}
    {L : List (BitVec 64 × Nat)} (h22 : buf = true → (g 22, 624) ∈ L) (hbl : ∀ x ∈ blksAt bl g, x ∈ L) :
    ∀ j ∈ (cutG i regs words bl ret buf labs bnds).born, ∀ b sz,
      ((cutG i regs words bl ret buf labs bnds).regions g)[j]? = some (b, sz) →
      ∀ i' < sz, InRegions L (b + BitVec.ofNat 64 i') := by
  intro j hj b sz hb i' hi
  rw [cutG_born_eq] at hj
  simp only [List.mem_cons, List.mem_map] at hj
  rcases hj with rfl | ⟨⟨q, j'⟩, -, rfl⟩
  · have hb' : (((cutG i regs words bl ret buf labs bnds).rs)[6]?).map (fun p => (g p.1, p.2)) = some (b, sz) :=
      (Cut.regions_get (cutG i regs words bl ret buf labs bnds).toCut g 6).symm.trans hb
    rw [cutG_rs, List.getElem?_append_left (by rw [show (rsGb buf).length = 10 from rfl]; decide),
      show (rsGb buf)[6]? = some (22, rbSize buf) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    cases buf
    · exact absurd hi (Nat.not_lt_zero _)
    · exact ⟨_, h22 rfl, inRange_add hi⟩
  · exact ⟨(b, sz), hbl _ (cutG_region (by omega) hb), inRange_add hi⟩

/-- The ranges a leaf from a cut of G with the blocks `bl` after `L` label regions may write: the frame's, or within
a block. -/
def limG (bl : List (Nat × Nat)) (lim : List (Nat × Nat × Nat)) (L : Nat := 0) : Bool :=
  lim.all fun q => q == (0, 0, 2064) ||
    (decide (10 + L ≤ q.1) && decide (q.1 < 10 + L + bl.length) &&
      decide (q.2.2 ≤ (bl.getD (q.1 - (10 + L)) (0, 0)).2))

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A leaf from a cut of G writes the frame and its blocks**: `GFacts.leaf`'s `hlim`. -/
theorem cutG_lim {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat}
    {buf : Bool} {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)}
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG i regs words bl ret buf labs bnds) P0 g st) {lim : List (Nat × Nat × Nat)}
    (hl : limG bl lim labs.length = true) {a : BitVec 64}
    (h : InLim ((cutG i regs words bl ret buf labs bnds).envAt k g st.data) lim a) :
    InLim ((cutG i regs words bl ret buf labs bnds).envAt k g st.data) [(0, 0, 2064)] a ∨
      InRegions (blksAt bl g) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hc := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with rfl | ⟨⟨h10, hlt⟩, hle⟩
  · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
  · have hb' : (((cutG i regs words bl ret buf labs bnds).rs)[q.1]?).map (fun p => (g p.1, p.2)) = some (b, sz) :=
      (Cut.regions_get (cutG i regs words bl ret buf labs bnds).toCut g q.1).symm.trans hb
    have hl10 : (rsGb buf).length = 10 := rfl
    have hll : (labRs labs).length = labs.length := List.length_map _
    rw [cutG_rs, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl10, hll,
      Nat.sub_sub] at hb'
    obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hb'
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    have hgd : bl.getD (q.1 - (10 + labs.length)) (0, 0) = p := by simp [List.getD_eq_getElem?_getD, hp]
    rw [hgd] at hle
    exact .inr ⟨(g p.1, p.2), List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩,
      inLim_blk (hA.wf.noWrap q.1 _ _ hb) h1 h2 hle⟩

/-- **An edge from a cut `A` of G to a cut `B` that keeps `A`'s first `p` regions**, the ranges written in those from
10 on the blocks the code was filling (`pad`, born): `B`'s facts `P` at the next state, given `B`'s bounds there. The
edge may name a dropped region's base by its ghost (`σ`), the ghosts kept (`hg`). -/
theorem g_edge {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    (hF : GFacts rt σ0 m0 n r pad g st.data)
    (hbl : ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (pad ++ r.rb g) (b + BitVec.ofNat 64 i))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hcv : (A.dirty ++ lim).all (coveredP σ [] A B 10) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st'.data)).toNat < q.2)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P g st'.data)
    (hg : gOf σ (A.envAt k g st.data) = g := by exact funext fun _ => rfl) : AtT k S σ0 m0 B P g st' := by
  have hnew : ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) → ∀ i < sz,
      σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) := by
    obtain ⟨⟨-, -, σ, s, -, -, hnb, -⟩, -⟩ := hF
    intro j hj b sz hb i hi
    obtain ⟨x, hx, hxa⟩ := hbl j hj b sz hb i hi
    refine (newBlk_byte (S := S) hnb ⟨x, ?_, hxa⟩).1
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_append_left _ hx)
  have h := hA.next hm hpc hok (fresh2_none hBl)
    (by rw [hBal]; exact fun q hq => by cases hq) (by rw [hg]; exact hbd) (fun a h => ?_) (H' := Hp σ0 m0) (P' := P)
    (by rw [hg]; exact hP)
  · rw [hg] at h
    exact h
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · have hcq := List.all_eq_true.mp hcv q hq
    simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hcq
    rcases hcq with ⟨⟨hpq, hborn⟩, hsz⟩ | hcq
    · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
      have hlt := regions_lt (B := A.toCut) hb'
      have hsz' : sz = (A.rs.getD q.1 (0, 0)).2 := by
        rw [Cut.regions_get] at hb'
        obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
        cases hxe
        simp [List.getD_eq_getElem?_getD, hx]
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      exact .inr (hnew q.1 hborn b sz hb' i hi)
    · exact .inl (covered_spec (fun _ _ => rfl) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · exact .inr h


/-- **An edge from a cut `A` of G to a cut `B` of G that drops `A`'s regions from `p` on**: `g_edge`, `B`'s bounds
G's. -/
theorem g_drop (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {A B : Cut2} (hA0 : Std0 A = true)
    (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = A.rs.take p)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    (hF : GFacts rt σ0 m0 n r pad g st.data)
    (hbl : ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (pad ++ r.rb g) (b + BitVec.ofNat 64 i))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hcv : (A.dirty ++ lim).all (coveredP σ [] A B p) = true)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P g st'.data)
    (hg : gOf σ (A.envAt k g st.data) = g := by exact funext fun _ => rfl) : AtT k S σ0 m0 B P g st' := by
  have hcv10 : (A.dirty ++ lim).all (coveredP σ [] A B 10) = true := List.all_eq_true.mpr fun q hq => by
    have h := List.all_eq_true.mp hcv q hq
    simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact h.imp_left fun h => ⟨⟨by omega, h.1.2⟩, h.2⟩
  have hAr' : B.rs.take 10 = rsGb buf := by rw [hBr, List.take_take, Nat.min_eq_left hp10]; exact hAr
  have hbd := alignedG_ok (k := k) (d := st'.data) hpre hS hB0 hAr' (base0 hA hA0).1 (g46_label hA hAl hAr)
  rw [← hBb] at hbd
  exact g_edge (by rw [hBr]; exact List.length_take_le _ _) hBal hA hF hbl hm hpc hok hcv10 hbd hP hg

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
