module

public import ProverAsm.Bus.X64.LayoutTables.Tables.H343

/-!
# `tables`' drops before `h343`: the facts

After `Flushes::pair` four temporary `Vec<Form>`s are on the frame (`Temp`: the header's offset, the forms, their
memory). Each is dropped (`drop_glue::<[Form]>`, `DropFormsSpec`), then its buffer freed (`FreeSpec`). Between the
two the dropped `Vec`'s header and buffer remain (`DStage`); before a drop the temporaries are whole (`FStage`).
Both are phase H's facts (`HFacts`, JUMP's flushes at 280) with the temporaries' blocks the new blocks besides
(its `pad`); with none left, `FStage []` is `HFacts … 280 []`, `h343`'s.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## Blocks are not empty -/

/-- Every block a tree owns has bytes. -/
theorem Node.blocks_pos : ∀ (n : Node), ∀ b ∈ n.blocks, 0 < b.2
  | .mk a keys edges, b, hb => by
    rw [Node.blocks, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_flatten] at hb
    rcases hb with (rfl | ⟨k, -, hk⟩) | ⟨l, hl, hb⟩
    · exact Nat.lt_of_lt_of_le (by decide) (Node.size_ge edges)
    · unfold Buf.block at hk
      split at hk
      · cases hk
      · rw [List.mem_singleton] at hk
        subst hk
        show 0 < 8 * k.1.cap
        omega
    · rw [List.mem_map] at hl
      obtain ⟨⟨c, hc⟩, -, rfl⟩ := hl
      exact Node.blocks_pos c b hb
termination_by n => n
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  simp only [Node.mk.sizeOf_spec]
  omega

theorem formBlocks_pos {t : Option Node} {b : BitVec 64 × Nat} (hb : b ∈ formBlocks t) : 0 < b.2 := by
  cases t with
  | none => cases hb
  | some n => exact Node.blocks_pos n b hb

theorem Buf.block_pos {u : Buf} {size : Nat} (hs : 0 < size) {b : BitVec 64 × Nat} (hb : b ∈ u.block size) :
    0 < b.2 := by
  unfold Buf.block at hb
  split at hb
  · cases hb
  · rw [List.mem_singleton] at hb
    subst hb
    exact Nat.mul_pos hs (by omega)

theorem FormsShape.blocks_pos {s : FormsShape} {b : BitVec 64 × Nat} (hb : b ∈ s.blocks) : 0 < b.2 := by
  rcases List.mem_append.mp hb with hb | hb
  · exact Buf.block_pos (by decide) hb
  · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hb
    exact formBlocks_pos ht

/-! ## The temporaries -/

/-- A temporary `Vec<Form>` on the frame: its header's offset, its forms, their memory. -/
structure Temp where
  o : Nat
  fs : List FormRs
  s : FormsShape

/-- The temporaries' blocks. -/
def tempBlocks (ts : List Temp) : List (BitVec 64 × Nat) := ts.flatMap (·.s.blocks)

/-- The frame's base, RSP 2064 below the entry's. -/
abbrev fr0 (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 2064

/-- The temporaries on the frame at `fr`, each at one of the four headers, with at least one form. -/
def Temps (d : DataMem) (fr : BitVec 64) (ts : List Temp) : Prop :=
  ∀ t ∈ ts, FormsAt d (off fr t.o) t.fs t.s ∧ 0 < t.fs.length ∧ (t.o, 24) ∈ recsD

/-- **Before a drop**: phase H's facts with the temporaries' blocks new besides; the temporaries on the frame. -/
def FStage [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ts : List Temp)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HFacts rt σ0 m0 280 (tempBlocks ts) g d ∧ Temps d.dmem (fr0 m0) ts

/-- **After a drop, before its `free`**: phase H's facts with the dropped `Vec`'s buffer `b` and the temporaries'
blocks new besides; its header at `o`; the temporaries on the frame. -/
def DStage [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (o : Nat) (b : Buf) (ts : List Temp)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HFacts rt σ0 m0 280 (b.block 24 ++ tempBlocks ts) g d ∧ (∃ len, VecHdrAt d.dmem (off (fr0 m0) o) b len) ∧
    (o, 24) ∈ recsD ∧ Temps d.dmem (fr0 m0) ts

/-- With no temporary left, `h343`'s facts. -/
theorem fStage_nil [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {g : Nat → BitVec 64}
    {d : MachineData} (h : FStage rt σ0 m0 [] g d) : HFacts rt σ0 m0 280 [] g d := h.1

/-! ## Memory facts -/

theorem apart_sub {a : BitVec 64} {n n' : Nat} {b : BitVec 64} {l : Nat} (h : Apart a n b l) (hn : n' ≤ n) :
    Apart a n' b l := by
  unfold Apart at h ⊢
  omega

theorem apart_symm {a : BitVec 64} {n : Nat} {b : BitVec 64} {l : Nat} (h : Apart a n b l) : Apart b l a n := by
  unfold Apart at h ⊢
  omega

/-- The frame's record at `o`, a header of `recsD`, is the caller's. -/
theorem recsD_frame {o n : Nat} (h : (o, n) ∈ recsD) : o + n ≤ 2072 := by
  simp only [recsD, recsH, List.mem_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 d d' : MachineData}

/-- The frame's bytes at `o` across a change of memory outside the caller's bytes. -/
theorem frame_same (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ a, R a → ¬Mine σ0 S m0 a) {o n : Nat} (hon : o + n ≤ 2072) :
    Same d.dmem d'.dmem (off (fr0 m0) o) (off (fr0 m0) o) n :=
  same_of_outside hs fun i hi hR' => hR _ hR' (by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame_mine hpre hS (by omega))

/-- **The temporaries kept** across a change of memory outside the caller's bytes and their blocks. -/
theorem Temps.keep (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {ts : List Temp}
    (h : Temps d.dmem (fr0 m0) ts) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → ¬Mine σ0 S m0 a ∧ ¬InRegions (tempBlocks ts) a) : Temps d'.dmem (fr0 m0) ts :=
  fun t ht => let ⟨hf, hl, ho⟩ := h t ht
    ⟨hf.move (frame_same hpre hS hs (fun a h => (hR a h).1) (recsD_frame ho))
      (fun p hp => hs p fun hr => (hR p hr).2 (by
        obtain ⟨x, hx, hxp⟩ := hp
        exact ⟨x, List.mem_flatMap.mpr ⟨t, ht, hx⟩, hxp⟩)), hl, ho⟩

omit [Host] in
/-- A cut of phase H's regions has seven. -/
theorem regions_lt7 {A : Cut2} (hAr : A.rs = rsH) {g : Nat → BitVec 64} {r : Nat} {x : BitVec 64 × Nat}
    (h : (A.regions g)[r]? = some x) : r < 7 := by
  have := regions_lt (B := A.toCut) (g' := g) h
  rw [show A.toCut.rs = rsH from hAr] at this
  exact this

omit [Host] in
/-- A cut of phase H's region 6, the result's buffer. -/
theorem region6 {A : Cut2} (hAr : A.rs = rsH) {g : Nat → BitVec 64} : (A.regions g)[6]? = some (g 22, 624) := by
  rw [Cut.regions_get, hAr]
  rfl

omit [Host] in
/-- A cut of phase H's regions from 6 on lie in live blocks when the result's buffer is one. -/
theorem region6_live {A : Cut2} (hAr : A.rs = rsH) {σ : RtState} {g : Nat → BitVec 64}
    (hl : (g 22, 624) ∈ σ.live) : ∀ r, 6 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) →
      ∃ x ∈ σ.live, ∀ i < n, InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
  intro r hr b n hb
  obtain rfl : r = 6 := by have := regions_lt7 hAr hb; omega
  rw [region6 hAr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨(g 22, 624), hl, fun i hi => inRange_add hi⟩

/-- **A footprint that misses the caller's bytes and the result's buffer misses the cut's regions.** -/
theorem regions_miss (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {k : Nat} {A : Cut2} (hA0 : Std0 A = true)
    (hAr : A.rs = rsH) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P g st) {R : BitVec 64 → Prop}
    (hR : ∀ a, R a → ¬Mine σ0 S m0 a ∧ ¬InRange (g 22) 624 a) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬R (b + BitVec.ofNat 64 i) := by
  intro r b n hr i hi h
  rcases Nat.lt_or_ge r 6 with h6 | h6
  · exact (hR _ h).1 (reg_mine hpre hS hA hA0 h6 hr i hi)
  · obtain rfl : r = 6 := by have := regions_lt7 (g := g) hAr hr; omega
    rw [show (A.envAt k g st.data).regions[6]? = some (g 22, 624) from region6 hAr, Option.some.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact (hR _ h).2 (inRange_add hi)

/-- **The temporaries across a leaf** that leaves the frame's headers alone, their blocks unchanged. -/
theorem Temps.leaf {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy d') {ts : List Temp} (h : Temps st.data.dmem (fr0 m0) ts)
    (hu : (recsD.all fun q => untouched Sy 0 q.1 q.2) = true) (hag : Agree st.data.dmem d'.dmem (tempBlocks ts)) :
    Temps d'.dmem (fr0 m0) ts := by
  have hb0 := frame_region (d := st.data) hA hc
  intro t ht
  obtain ⟨hf, hl, ho⟩ := h t ht
  have hs := untouched_same hm hb0 (recsD_frame ho) (List.all_eq_true.mp hu _ ho)
  refine ⟨hf.move hs (hag.mono fun x hx => List.mem_flatMap.mpr ⟨t, ht, hx⟩), hl, ho⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
