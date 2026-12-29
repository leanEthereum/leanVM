module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols
import Elf.X64.Sym.Cfg.RtPost

/-!
# `tables`' phase G: a call into the runtime from a cut

The facts every runtime call of G shares, the callee entered at the frame's base:

- `GFacts.leaf`: a leaf that writes the frame and the blocks it is filling (`pad`), no record, keeps `GFacts`;
- `labG_mine`, `rc_miss`: a cut's regions are the caller's bytes or lie in the live blocks, so a runtime call's
  footprint (the runtime's memory, its scratch stack, what was not data memory) misses them;
- `ro_of_buf`: a read-only table of the entry is read-only for a callee;
- `g_call`: a call whose contract hands out new blocks (`NewBlocks`) and writes a record of 24 bytes on the frame,
  which the runtime does not take (`NotOwned`), from a cut to the next: `GFacts` at the next cut with the new
  record.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (NotOwned)

set_option Elab.async false

@[expose] public section

/-- **The result's buffer's bytes are in the blocks**, once it is there (`rbSize`). -/
theorem GRecs.rb_born {r : GRecs} {g : Nat → BitVec 64} {X : List (BitVec 64 × Nat)} {i : Nat}
    (hi : i < rbSize r.buf) : InRegions (r.rb g ++ X) (g 22 + BitVec.ofNat 64 i) := by
  cases hb : r.buf
  · rw [hb] at hi
    exact absurd hi (Nat.not_lt_zero _)
  · have hm : (g 22, 624) ∈ r.rb g := by simp only [GRecs.rb, hb, ite_true, List.mem_singleton]
    have hi' : i < 624 := by rw [hb] at hi; exact hi
    exact ⟨(g 22, 624), List.mem_append_left _ hm, inRange_add hi'⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
/-- A cut's facts restated: only their instance at the cut's ghosts counts. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.reP [Host] {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H c P g st (rtRel σ0.own)) (h : P' g st.data) :
    At2 k m0 fsz Out H c P' g st (rtRel σ0.own) :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h⟩

/-! ## The regions of a cut of G -/

/-- **A label region of a cut is the caller's**: `E::ONE` (a constant of `TablesPreI`), `.LCPI1172_22`,
`.Lanon….106` and `labs`' (tables of `tablesRodataI`, or `KECCAK_HEAD`'s table). -/
theorem labG_mine (hpre : TablesPreI rt S σ0 m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hl : LabsOk c = true)
    {buf : Bool} (hr : c.rs.take 10 = rsGb buf) {r : Nat} (hlr : LabReg c r = true) {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) : ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hT : Statement.TablesAt m0 S tablesRodataI := hpre.2.2.2.2.2.2.2.2.2.1
  have hTo : ∀ t ∈ tablesRodataI, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
    hpre.2.2.2.2.2.2.2.2.2.2.1
  have hl7 := LabsOk.take hl
  simp only [LabsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hl
  obtain ⟨-, hlx⟩ := hl
  have hlabL : ∀ l, c.labels.lookup l = some r → b = (Kraken.label! l).toBitVec := fun l hlk => by
    have := hA.m.labels l r (by show c.S.labels.lookup l = _; simp only [Cut2.S, init]; exact hlk)
    rwa [Env.base_eq (show (c.envAt k g st.data).regions[r]? = some (b, n) from hb)] at this
  have hlab : ∀ l, labsG.lookup l = some r → b = (Kraken.label! l).toBitVec := fun l hlk =>
    hlabL l (lookup_of_labsG hl7 hlk)
  have htab : ∀ t ∈ tablesRodataI, b = (Kraken.label! t.1).toBitVec → n ≤ t.2.length →
      ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := fun t ht hb' hn i hi => by
    subst hb'
    obtain ⟨-, hmap, hnw, hap⟩ := hT t ht
    exact mine_of_region hpre hmap ⟨hnw, hap⟩ (hTo t ht) (by omega)
  have hsz : (c.rs.getD r (0, 0)).2 = n := by
    rw [Cut.regions_get] at hb
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb
    cases hqe
    simp [List.getD_eq_getElem?_getD, hq]
  simp only [LabReg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hlr
  rcases hlr with ⟨h7, h10⟩ | ⟨q, hq, rfl⟩
  · have hreg : (c.regions g)[r]? = ((rsGb buf)[r]?).map fun p => (g p.1, p.2) := by
      rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr, List.getElem?_append_left (by simp [rsGb]; omega)]
    obtain rfl | rfl | rfl : r = 7 ∨ r = 8 ∨ r = 9 := by omega
    · obtain ⟨rfl, rfl⟩ : b = g 45 ∧ n = 24 := by
        rw [hreg] at hb
        exact Prod.mk.inj (Option.some.inj (hb : some (g 45, 24) = some (b, n))).symm
      have hb' := hlab oneLabel rfl
      obtain ⟨hes, hoff, -, hown⟩ := hpre.2.2.2.2.2.2.1 (oneLabel, eNew 1 0 0) (by simp)
      intro i hi
      rw [hb']
      exact mine_of_region hpre (esAt_mapped hes) hoff hown hi
    · obtain ⟨rfl, rfl⟩ : b = g 46 ∧ n = 32 := by
        rw [hreg] at hb
        exact Prod.mk.inj (Option.some.inj (hb : some (g 46, 32) = some (b, n))).symm
      exact htab (constLabel, wordsLE [0, 0, 8, 0]) (by decide) (hlab constLabel rfl) (by decide)
    · obtain ⟨rfl, rfl⟩ : b = g 47 ∧ n = 24 := by
        rw [hreg] at hb
        exact Prod.mk.inj (Option.some.inj (hb : some (g 47, 24) = some (b, n))).symm
      exact htab (eightLabel, wordsLE [8, 0, 0]) (by decide) (hlab eightLabel rfl) (by decide)
  · -- one of `labs`: its label's table
    obtain ⟨⟨hlk, -⟩, hk⟩ := hlx q hq
    have hb' := hlabL q.1 hlk
    rw [hsz] at hk
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    rcases hk with ⟨t, ht, htl, hn⟩ | ⟨hkl, hn⟩
    · rw [← htl] at hb'
      exact htab t (List.mem_append_left _ ht) hb' hn
    · obtain ⟨⟨hmap, hnw, hap⟩, -, hown, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.1
      have hlen : (strRefs keccakHeadNames).length = keccakHeadNames.length := by simp [strRefs]
      rw [hlen, ← hkl] at hmap hnw hap hown
      intro i hi
      rw [hb']
      exact mine_of_region hpre hmap ⟨hnw, hap⟩ hown (by omega)

/-- The regions of a cut of G that are not born: phase H's first six and the label regions. -/
def BornG (c : Cut2) : Bool :=
  (List.range c.rs.length).all fun r => c.born.contains r || decide (r < 6) || LabReg c r

/-- **A runtime call's footprint misses a cut's regions**, the callee entered at the frame's base: the born
regions lie in the live blocks `L`, which the function allocated; the others are the caller's. -/
theorem rc_miss (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hl : LabsOk c = true) {buf : Bool}
    (hr : c.rs.take 10 = rsGb buf) (hbn : BornG c = true) {σ : RtState} {d1 : MachineData} (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk : Kept st.data.dmem d1.dmem) {L : List (BitVec 64 × Nat)}
    (hL : ∀ x ∈ L, x ∈ σ.live) (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbl : ∀ j ∈ c.born, ∀ b n, (c.regions g)[j]? = some (b, n) → ∀ i < n, InRegions L (b + BitVec.ofNat 64 i))
    (r : Nat) (b : BitVec 64) (n : Nat) (hb : (c.envAt k g st.data).regions[r]? = some (b, n)) (i : Nat)
    (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := by
  have hS : 2064 ≤ S := by omega
  have hb' : (c.regions g)[r]? = some (b, n) := hb
  have hmap : (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome := hk _ (hA.wf.mapped r b n hb i hi)
  have hnone : ¬(d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone := fun h => by
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap
  have hmine : Mine σ0 S m0 (b + BitVec.ofNat 64 i) →
      ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨
        (d1.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := fun hm h => by
    rcases h with h | h | h
    · exact hm.not_own hrt h
    · exact (callee_out hpre hSr hrsp h).2 hm rfl
    · exact hnone h
  by_cases hrb : r ∈ c.born
  · obtain ⟨x, hx, hxp⟩ := hbl r hrb b n hb' i hi
    obtain ⟨-, hst⟩ := blk_safe (S := S) hpre hnb ⟨x, hx, hxp⟩
    rintro (h | h | h)
    · exact (safe_live hrt (hL x hx) hxp).1 h
    · exact hst (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
    · exact hnone h
  · have hlt := regions_lt (B := c.toCut) hb'
    have := List.all_eq_true.mp hbn r (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
    rcases this with (h | h) | h
    · exact absurd h hrb
    · exact hmine (reg_mine hpre hS hA hc h hb i hi)
    · exact hmine (labG_mine hpre hA hl hr h hb' i hi)

/-! ## A leaf -/

/-- **G's facts across a leaf, the records rebuilt** (`hT`): a leaf that writes the frame and the blocks it is
filling (`pad`) leaves the records' blocks alone; from the records `r` at the cut and that agreement, `hT` gives the
records `r'` after the leaf, the blocks being filled `pad'`, the same blocks in all. -/
theorem GFacts.leafWith (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {n : Nat} {r r' : GRecs} {pad pad' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c (GFacts rt σ0 m0 n r pad) g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hpad : PadOk pad') (hcG : r'.cl = r.cl) (hbG : r'.buf = r.buf)
    (hT : ∀ s, GAt r st.data.dmem (fr0 m0) s → Agree st.data.dmem d1.dmem (s.blocks r) →
      ∃ s', GAt r' d1.dmem (fr0 m0) s' ∧ (pad ++ s.blocks r).Perm (pad' ++ s'.blocks r')) :
    GFacts rt σ0 m0 n r' pad' g d1 := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, -⟩ := hA.p
  have hk1 : Kept st.data.dmem d1.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ (r.rb g ++ s.blocks r), NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  -- a byte the leaf writes: a frame byte, or a byte of `pad`
  have hW : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      (Mine σ0 S m0 a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∨ InRegions pad a :=
    fun h => (hlim h).imp (fun h => ⟨(frame_write hpre hS hA hc h).1, (frame_write hpre hS hA hc h).2.2⟩) id
  -- which misses the records' blocks
  have hmiss : ∀ {a}, InLim (c.envAt k g st.data) lim a → ¬InRegions (r.rb g ++ s.blocks r) a := by
    intro a h hin
    rcases hW h with ⟨hm', -⟩ | ⟨x, hx, hxa⟩
    · exact (blk_safe (S := S) hpre (L := pad ++ (r.rb g ++ s.blocks r)) hnb
        (by obtain ⟨y, hy, hya⟩ := hin; exact ⟨y, List.mem_append_right _ hy, hya⟩)).1 hm'
    · obtain ⟨y, hy, hya⟩ := hin
      have hp := List.pairwise_append.mp hpw
      exact apart_ne (hp.2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
        (hnw y (List.mem_append_right _ hy)) hxa hya
  obtain ⟨s', hat', hp⟩ := hT s hat fun p hp => hs1 p fun h => hmiss h (by
    obtain ⟨y, hy, hya⟩ := hp; exact ⟨y, List.mem_append_right _ hy, hya⟩)
  have hall : (pad' ++ (r'.rb g ++ s'.blocks r')).Perm (pad ++ (r.rb g ++ s.blocks r)) :=
    List.perm_iff_count.mpr fun a => by
      have := hp.count_eq a
      simp only [List.count_append, GRecs.rb_of hbG] at this ⊢
      omega
  refine ⟨⟨hm.df.trans hdf, by rw [hbG, hcG]; exact hP, σ, s',
    RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha => ?_,
    hperm.trans (hall.append_right σ0.live).symm, fun x hx => (hnb x (hall.mem_iff.mp hx)).kept hk1, hat'⟩, hpad⟩
  rcases hW ha with ⟨hm', hg⟩ | ⟨x, hx, hxa⟩
  · exact ⟨hm'.not_own hrt, hg⟩
  · exact safe_live hrt (hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hx))) hxa

/-- **G's facts across a leaf** that writes the frame and the blocks it is filling (`pad`), and leaves the
records' frame bytes alone. -/
theorem GFacts.leaf (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c (GFacts rt σ0 m0 n r pad) g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072) :
    GFacts rt σ0 m0 n r pad g d1 :=
  GFacts.leafWith hpre hS hA hc hm hw hlim hA.p.2 rfl rfl fun s hat hag => ⟨s, hat.move hag fun q hq =>
    untouched_same hm (frame_region hA hc) (hrec2 q hq) (List.all_eq_true.mp hun q hq), .refl _⟩

/-! ## Read-only tables -/

/-- **A table of the entry is read-only for a callee** entered at the frame's base: data memory, off its stack,
none of it the runtime's, apart from the frame's bytes from 8 on. -/
theorem ro_of_buf (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) {b : BitVec 64}
        {n : Nat}
    (hbuf : Statement.BufAt m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i)) :
    Mapped d1.dmem b n ∧ OffStack d1 Sr b n ∧ (∀ i < n, ¬σ.own (off b i)) ∧
      ∀ o l, 8 ≤ o → o < 2072 → o + l ≤ 2072 → Apart b n (fr0 m0 + BitVec.ofNat 64 o) l := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hmap, hnw, hap⟩ := hbuf
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  unfold Apart Statement.stackOf at hap
  rw [rsp_sub hS0] at hap
  unfold NoWrap at hnw
  refine ⟨fun i hi => hk0.getRt (p := b + BitVec.ofNat 64 i) (hown i hi) (hmap i hi), ⟨hnw, ?_⟩, fun i hi ho => ?_,
      fun o l ho ho' hol => ?_⟩
  · unfold Apart
    rw [hrsp, rsp_sub (by omega), hfr]
    omega
  · rcases hrt.2 _ ho with h | h
    · exact hown i hi h
    · have := hmap i hi
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · unfold Apart
    rw [frame_off hpre hS (by omega)]
    omega

/-- **The frame's `l` bytes at `o` as a callee's result**: off its stack, not the runtime's, apart from the GOT
slots. -/
theorem frame_regions (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) {o l : Nat} (ho : 8 ≤ o) (ho' : o + l ≤ 2064) :
    Regions σ d1 Sr [(fr0 m0 + BitVec.ofNat 64 o, l)] := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  refine ⟨fun q hq => ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at hq
  subst hq
  refine ⟨⟨by unfold NoWrap; rw [frame_off hpre hS (by omega)]; omega, ?_⟩, fun i hi => ?_, ?_⟩
  · unfold Apart
    rw [hrsp, rsp_sub (by omega), hfr, frame_off hpre hS (by omega)]
    omega
  · rw [off, addr_add]
    exact (frame_mine hpre hS (by omega)).not_own hrt
  · intro lb hl t ht hin
    rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at hin
    exact (frame_byte hpre hS (a := gotAddr lb + BitVec.ofNat 64 t) (by omega) (by omega)).2.2 lb hl t ht rfl

/-! ## A call that hands out blocks and writes a record on the frame -/

/-- A byte of the frame's 24 bytes at `o` (as the callee's result). -/
theorem frame_res (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {o : Nat} (ho' : o + 24 ≤ 2064) {a : BitVec 64}
    (h : InRange (fr0 m0 + BitVec.ofNat 64 o) 24 a) :
    (rspOf m0).toNat - 2064 + o ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 2064 + o + 24 := by
  rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; obtain ⟨h0, h1⟩ := stack_facts hpre; omega),
    frame_off hpre hS (by omega)] at h
  exact h

/-- The label region `.LCPI1172_22`'s base at a cut of G. -/
theorem g46_label {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hl : LabsOk c = true) {buf : Bool}
    (hr : c.rs.take 10 = rsGb buf) : g 46 = (Kraken.label! constLabel).toBitVec := by
  have := hA.m.labels constLabel 8 (LabsOk.lookup hl rfl)
  rwa [Env.base_eq (show (c.envAt k g st.data).regions[8]? = some (g 46, 32) by
    show (c.regions g)[8]? = _
    rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr]
    rfl)] at this

/-- **The stage across a runtime call** entered at the frame's base, which may write the caller's bytes `G` and
does not take them: the runtime's state; the blocks `L` the function allocated, kept and still new; the frame's
bytes outside `G`. -/
theorem stage_post (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ σ' : RtState} {d1 d2 : MachineData}
    {G : BitVec 64 → Prop} (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hh : HoleKept d1 d2) (hGm : ∀ a, G a → Mine σ0 S m0 a)
    (hno : ∀ a, G a → ¬σ'.own a)
    {L : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2) :
    RtOk rt σ0 m0 σ' d2 ∧ (∀ x ∈ L, NewBlk σ0 m0 σ' d2 x.1 x.2) ∧ Agree d1.dmem d2.dmem L ∧
      ∀ o l, o + l ≤ 2072 → (∀ i < l, ¬G (off (fr0 m0) o + BitVec.ofNat 64 i)) →
        Same d1.dmem d2.dmem (off (fr0 m0) o) (off (fr0 m0) o) l := by
  have hS : 2064 ≤ S := by omega
  have hown' : ∀ a, σ'.own a → σ.own a ∨ (d1.dmem.get? a).isNone := fun a h => by
    rcases hpost.owns a h with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd h (hno a h')
  refine ⟨⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hh,
        hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩,
    fun x hx => (hnb x hx).step_rt hpost.keep hown' fun i hi => ((hnb x hx).2.2 i hi).2,
    fun p hp => hpost.frame p fun h => ?_, fun o l hol hG i hi => hpost.frame _ fun h => ?_⟩
  · rcases hown' a h with h | h
    · exact hrt.2 a h
    · exact hk0.isNoneRt h
  · obtain ⟨-, hno', hnm, hsome⟩ := newBlk_byte (S := S) hnb hp
    obtain ⟨-, hst⟩ := blk_safe (S := S) hpre hnb hp
    rcases h with h | h | h | h
    · exact hno' h
    · exact hst (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
    · exact hnm (hGm p h)
    · rw [Option.isNone_iff_eq_none.mp h] at hsome
      cases hsome
  · have hmine : Mine σ0 S m0 (off (fr0 m0) o + BitVec.ofNat 64 i) := by
      rw [off, addr_add]
      exact frame_mine hpre hS (by omega)
    rcases h with h | h | h | h
    · exact hmine.not_own hrt h
    · exact (callee_out hpre hSr hrsp h).2 hmine rfl
    · exact hG i hi h
    · have := hmine.getRt hk0
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

omit [Host] in
/-- A cut of G has the ten regions `rsG` first. -/
theorem len10 {A : Cut2} {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) : 10 ≤ A.rs.length := by
  have h := congrArg List.length hAr
  rw [List.length_take] at h
  have : (rsGb buf).length = 10 := rfl
  omega

/-- **A block of the live ones is new** where each byte was the runtime's at the entry or not data memory then. -/
theorem newBlk_live {σ : RtState} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {x : BitVec 64 × Nat}
    (hx : x ∈ σ.live)
    (h0 : ∀ i < x.2, σ0.own (x.1 + BitVec.ofNat 64 i) ∨ Unm m0 (x.1 + BitVec.ofNat 64 i)) :
    NewBlk σ0 m0 σ d x.1 x.2 :=
  ⟨(hrt.1.2.1.2.2 x hx).1, (hrt.1.2.1.2.2 x hx).2.1, fun i hi => ⟨h0 i hi, hrt.1.2.1.1 x hx i hi⟩⟩

/-- **After a runtime call from a cut `A` of G to `B`**, the callee entered at the frame's base and writing the
caller's bytes `G` within `clim`; `B` has `A`'s first `p` regions, the others (born, in the blocks `L`) dropped:
the call's effect on `A`'s regions and `B`'s facts but its own. -/
theorem g_after (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {A B : Cut2} (hA0 : Std0 A = true)
    (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = A.rs.take p)
    (hAl : LabsOk A = true)
    (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P0 g st) {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem)
    (hrsp1 : rspOf d1 = fr0 m0) {σ σ' : RtState} {G : BitVec 64 → Prop} (hrt : RtOk rt σ0 m0 σ d1)
    {X : BitVec 64 → Prop} (hpost : RtPostGive rt Sr σ σ' G X d1 d2) {L : List (BitVec 64 × Nat)}
    (hL : ∀ x ∈ L, x ∈ σ.live)
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbl : ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) → ∀ i < sz, InRegions L (b + BitVec.ofNat 64 i))
    (hX0 : ∀ a, X a → σ0.own a ∨ Unm m0 a)
    (hXr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬X (b + BitVec.ofNat 64 i))
    {clim : List (Nat × Nat × Nat)} (hGc : ∀ a, G a → InLim (A.envAt k g st.data) clim a ∨ X a)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim : List (Nat × Nat × Nat)}
    (hcv : (A.dirty ++ lim ++ clim).all (coveredP σs (exOf res resM) A B p) = true)
    (h17 : gC σs res resM (A.envAt k g st.data) d2 17 = g 17)
    (h46 : gC σs res resM (A.envAt k g st.data) d2 46 = g 46) :
    CallEff (A.envAt k g st.data) (Out σ0 S m0) m0 B (gC σs res resM (A.envAt k g st.data) d2) p clim
        (fun a => σ.own a ∨ scratch d1 Sr a ∨ (d1.dmem.get? a).isNone ∨ X a) d1 d2 (rtRel σ0.own) ∧
      Fresh2 m0 d2 (Out σ0 S m0) B (gC σs res resM (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ Hp σ0 m0 g a →
        InLim (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2) B.dirty a ∨
          Hp σ0 m0 (gC σs res resM (A.envAt k g st.data) d2) a ∨ Out σ0 S m0 a ∨ Unm m0 a) := by
  have hS : 2064 ≤ S := by omega
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem := hA.kept.trans hk1
  have hbd := alignedG_ok (k := k) (d := d2) hpre hS hB0
    (by rw [hBr, List.take_take, Nat.min_eq_left hp10]; exact hAr) (h17.trans (base0 hA hA0).1)
    (h46.trans (g46_label hA hAl hAr))
  refine ⟨⟨hpost.frame.mono fun a h => ?_, fun a h => ?_,
      fun r b n hb i hi h => by
        have hmiss := rc_miss hpre hSr hA hA0 hAl hAr hbn hrt hrsp1 hk1 hL hnb hbl r b n hb i hi
        rcases h with h | h | h | h
        exacts [hmiss (.inl h), hmiss (.inr (.inl h)), hmiss (.inr (.inr h)), hXr r b n hb i hi h],
      hpost.keepGive.map_rt (f := fun R a => (σ.own a ∨ scratch d1 Sr a ∨ (d1.dmem.get? a).isNone ∨ X a) ∧
        (R a ∨ Unm m0 a)) (fun a h => h.elim (fun h => ⟨.inl h, hrt.2 a h⟩)
          fun h => ⟨.inr (.inr (.inr h)), hX0 a h⟩), hpost.regs⟩,
    fresh2_none (by rw [hBr]; exact List.length_take_le _ _), (by rw [hBal]; exact fun q hq => by cases hq),
    (by rw [hBb]; exact hbd), fun a h => h.elim (fun h => ?_) (fun h => .inr (.inl h))⟩
  rotate_left 2
  · -- a range `B` keeps, or one of a dropped region: a byte of a block the function allocated
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hcq := List.all_eq_true.mp hcv q hq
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
      exact .inr (.inl (newBlk_byte (S := S) hnb (hbl q.1 hborn b sz hb' i hi)).1)
    · exact .inl (covered_spec (gC_gok _ _ _ _ _) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact (hGc a h).elim .inl fun h => .inr (.inl (.inr (.inr (.inr h))))
    · exact .inr (.inl (.inr (.inr (.inl h))))
  · rcases h with h | h | h | h
    · exact (hrt.2 a h).imp_left .inl
    · exact .inl (callee_out hpre hSr hrsp1 h).1
    · exact (hk0.isNoneRt h).imp_left .inl
    · exact (hX0 a h).imp_left .inl

omit [Host] in
/-- The ghosts `GP` reads, kept by a call. -/
theorem GP.keep {b : Bool} {cl : List Nat} {n : Nat} {g g' : Nat → BitVec 64} (h : GP b cl n g)
    (hg : ∀ j, (j = 22 ∨ (31 ≤ j ∧ j < 31 + n)) → g' j = g j) : GP b cl n g' :=
  ⟨by unfold ResultBuf; rw [hg 22 (.inl rfl)]; exact h.1, fun i hi => by
    rw [hg (31 + i) (.inr ⟨by omega, by omega⟩)]; exact h.2 i hi⟩

/-- **A call into the runtime from a cut `A` of G to `B`**, the callee entered at the frame's base. For the records
`s` before (`r`), the instance names those the call keeps (`rk`, their memory `sk`) and the blocks of the others,
which the call takes (`gone`). The contract (`Pc`, `Qc`, for each runtime state) writes the caller's bytes `G`: the
frame's ranges `ws` and bytes of `gone`; it owns none of them but `gone`'s, swaps `gone` for the blocks `bs` it
hands out (`SwapLive`, up to blocks `X` it keeps in both), and leaves the records `r'` (the instance's `hQ` builds
them from `rk` and the blocks `Y` of the other records, which the call neither takes nor writes). `B` keeps `A`'s
first `p` regions, the others born in the blocks the code is filling. `GFacts` at `B`, with the ghosts the call
keeps. The call may name memory words it leaves as ghosts (`resM`), and the ghost facts `Q` may use its
postcondition. -/
theorem g_callGM {l : Label} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r rk r' : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, w.1 + w.2 ≤ 2064) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B p Sy lim (ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP σs (exOf res resM) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) (hrec2 : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC σs res resM (A.envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, padF (gC σs res resM (A.envAt k g st.data) d2) = padF g)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ((padF g ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ padF g ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s → rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQ : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∃ sk gone Y, GAt rk st1.data.dmem (fr0 m0) sk ∧
      (s.blocks r).Perm (gone ++ (Y ++ sk.blocks rk)) ∧
      (∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
        ∀ i < sz, InRegions (padF g ++ (r.rb g ++ (Y ++ sk.blocks rk))) (b + BitVec.ofNat 64 i)) ∧
      ∀ σ d2, Qc σ s st1.data d2 → ∃ σ' bs G,
        RtPostGive rt Sr σ σ' G (InRegions gone) st1.data d2 ∧
        (∀ a, G a → (∃ w ∈ ws, InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a) ∨ InRegions gone a) ∧
        (∀ a, G a → ¬InRegions gone a → ¬σ'.own a) ∧
        (∃ old new X, SwapLive σ σ' old new ∧ gone.Perm (old ++ X) ∧ bs.Perm (new ++ X)) ∧
        (∀ b ∈ bs, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions gone (b.1 + BitVec.ofNat 64 i)) ∧
        d2.df = false ∧ HoleKept st1.data d2 ∧
        (Agree st1.data.dmem d2.dmem Y → GAt rk d2.dmem (fr0 m0) sk →
          ∃ s', GAt r' d2.dmem (fr0 m0) s' ∧ (s'.blocks r').Perm (bs ++ (Y ++ sk.blocks rk))))
    {Q : (Nat → BitVec 64) → Prop}
    (hQg : ∀ σ s d2, Qc σ s st1.data d2 → Q (gC σs res resM (A.envAt k g st.data) d2))
    (hcG : r'.cl = r.cl := by rfl) (hbG : r'.buf = r.buf := by rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨
        ∃ g', AtT k S σ0 m0 B (fun g' d => GFacts rt σ0 m0 n r' (padF g') g' d ∧ Q g') g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpk⟩ := hF
  beta_reduce at hperm hnb
  obtain ⟨sk, gone, Y, hsk, hsplit, hbK, hQ'⟩ := hQ s hat
  have hb0 : (A.envAt k g st.data).regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  -- the blocks: `gone`, and the others `K`
  let K := padF g ++ (r.rb g ++ (Y ++ sk.blocks rk))
  have hLK : (padF g ++ (r.rb g ++ s.blocks r)).Perm (gone ++ K) := List.perm_iff_count.mpr fun a => by
    have := hsplit.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  have hpermK : σ.live.Perm ((gone ++ K) ++ σ0.live) := hperm.trans (hLK.append_right _)
  have hnbK : ∀ x ∈ gone ++ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnb x (hLK.mem_iff.mpr hx)
  have hliveK : ∀ x ∈ gone ++ K, x ∈ σ.live := fun x hx => hpermK.mem_iff.mpr (List.mem_append_left _ hx)
  have hpw : (gone ++ K).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := live_pairwise hrt hpermK
  have hnw : ∀ x ∈ gone ++ K, NoWrap x.1 x.2 := fun x hx => (hnbK x hx).2.1
  -- a byte of `gone`: in no block of `K`, the runtime's at the entry or not data memory then, not the caller's
  have hgoneK : ∀ {a}, InRegions gone a → ¬InRegions K a := fun ⟨x, hx, hxa⟩ ⟨y, hy, hya⟩ =>
    apart_ne ((List.pairwise_append.mp hpw).2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
      (hnw y (List.mem_append_right _ hy)) hxa hya
  have hgoneB : ∀ {a}, InRegions gone a → (σ0.own a ∨ Unm m0 a) ∧ ¬Mine σ0 S m0 a := fun ⟨x, hx, hxa⟩ =>
    have h := newBlk_byte (S := S) hnbK ⟨x, List.mem_append_left _ hx, hxa⟩
    ⟨h.1, h.2.2.1⟩
  -- the frame's ranges `ws`
  have hWr : ∀ {a} {w : Nat × Nat}, w ∈ ws → InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a →
      (rspOf m0).toNat - 2064 + w.1 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 2064 + w.1 + w.2 := fun hw h => by
    have := hws _ hw
    rwa [inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at h
  have hWm : ∀ {a} {w : Nat × Nat}, w ∈ ws → InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a → Mine σ0 S m0 a :=
    fun hw h => by
      obtain ⟨h1, h2⟩ := hWr hw h
      have := hws _ hw
      exact (frame_byte hpre hS (by omega) (by omega)).1
  have hcl : ∀ a, (∃ w ∈ ws, InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a) →
      InLim (A.envAt k g st.data) (ws.map fun w => (0, w.1, w.1 + w.2)) a := fun a ⟨w, hw, h⟩ => by
    obtain ⟨h1, h2⟩ := hWr hw h
    exact ⟨(0, w.1, w.1 + w.2), List.mem_map.mpr ⟨w, hw, rfl⟩, fr0 m0, 2072, hb0, by simp only; omega,
      by simp only; omega⟩
  refine Eventually.mono (At2.callS hA hm hpc (hspec σ s) (hPc σ s hrt hperm hnb hat hrsp1 hk0 hdf) rfl
    (σ := σs) (res := res) (resM := resM)
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone ∨ InRegions gone a)
    (H' := Hp σ0 m0) (P' := fun g' d => GFacts rt σ0 m0 n r' (padF g') g' d ∧ Q g') hok ?_)
    fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hq
  obtain ⟨σ', bs, G, hpost, hGw, hGo, hsw, hH, hdf2, hhk, hext⟩ := hQ' σ st2.data hq
  -- what the runtime owns after: what it owned, what was not data memory, or `gone`
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := by
    refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk,
        hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
    rcases hpost.owns a h with h' | h' | h'
    · exact hrt.2 a h'
    · exact hk0.isNoneRt h'
    · by_cases hg : InRegions gone a
      · exact (hgoneB hg).1
      · exact absurd h (hGo a h' hg)
  -- the kept records' blocks and frame bytes are not written
  have hKG : ∀ {a}, InRegions K a → ¬G a := fun hK hG => by
    rcases hGw _ hG with ⟨w, hw, h⟩ | h
    · obtain ⟨y, hy, hya⟩ := hK
      exact (newBlk_byte (S := S) hnbK ⟨y, List.mem_append_right _ hy, hya⟩).2.2.1 (hWm hw h)
    · exact hgoneK h hK
  have hagK : Agree st1.data.dmem st2.data.dmem (Y ++ sk.blocks rk) := fun a ha => hpost.frame a fun h => by
      obtain ⟨y, hy, hya⟩ := ha
      have hyK : y ∈ K := List.mem_append_right _ (List.mem_append_right _ hy)
      have hyl := hliveK y (List.mem_append_right _ hyK)
      rcases h with h | h | h | h
      · exact (safe_live hrt hyl hya).1 h
      · exact (blk_safe (S := S) hpre hnbK ⟨y, List.mem_append_right _ hyK, hya⟩).2
          (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1
      · exact hKG ⟨y, hyK, hya⟩ h
      · have := (newBlk_byte (S := S) hnbK ⟨y, List.mem_append_right _ hyK, hya⟩).2.2.2
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have hat2 : GAt rk st2.data.dmem (fr0 m0) sk := by
    refine hsk.move (hagK.mono fun _ h => List.mem_append_right _ h) fun q hq i hi => hpost.frame _ fun h => ?_
    have hq2 := hrec2 q hq
    have hmine : Mine σ0 S m0 (off (fr0 m0) q.1 + BitVec.ofNat 64 i) := by
      rw [off, addr_add]
      exact frame_mine hpre hS (by omega)
    rcases h with h | h | h | h
    · exact hmine.not_own hrt h
    · exact (callee_out hpre hSr hrsp1 h).2 hmine rfl
    · rcases hGw _ h with ⟨w, hw, h⟩ | h
      · obtain ⟨h1, h2⟩ := hWr hw h
        rw [off, addr_add, frame_off hpre hS (by omega)] at h1 h2
        rcases hrec q hq w hw with h' | h' <;> omega
      · exact (hgoneB h).2 hmine
    · have := hmine.getRt hk0
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨s', hat', hs'⟩ := hext (hagK.mono fun _ h => List.mem_append_left _ h) hat2
  have hg22 : gC σs res resM (A.envAt k g st.data) st2.data 22 = g 22 := hg st2.data 22 (by omega)
  -- the live blocks after: `bs` in `gone`'s place
  obtain ⟨old, new, X, hs0, hgo, hbs⟩ := hsw
  have hsw : SwapLive σ σ' gone bs := SwapLive.of_count (fun b => by
      have := (hs0.count b).1
      rw [hgo.count_eq, hbs.count_eq, List.count_append, List.count_append]
      omega) fun b => by
    rw [hpermK.count_eq, List.count_append, List.count_append]
    omega
  obtain ⟨rest, hr1, hr2⟩ := hsw
  have hrest : rest.Perm (K ++ σ0.live) :=
    (List.perm_append_left_iff gone).mp (hr1.symm.trans (hpermK.trans (List.Perm.of_eq (List.append_assoc _ _ _))))
  have hperm2 : σ'.live.Perm (padF g ++ (r'.rb g ++ s'.blocks r') ++ σ0.live) := by
    refine (hr2.trans ((List.Perm.refl bs).append hrest)).trans (List.perm_iff_count.mpr fun a => ?_)
    have := hs'.count_eq a
    simp only [K, List.count_append, GRecs.rb_of hbG] at this ⊢
    omega
  -- a region's byte is not `gone`'s: a born one by `hQ`, another as the caller's
  have hXr : ∀ (r0 : Nat) (b : BitVec 64) (sz : Nat), (A.envAt k g st.data).regions[r0]? = some (b, sz) →
      ∀ i < sz, ¬InRegions gone (b + BitVec.ofNat 64 i) := fun r0 b sz hb i hi hX => by
    have hb' : (A.regions g)[r0]? = some (b, sz) := hb
    by_cases hrb : r0 ∈ A.born
    · exact hgoneK hX (hbK r0 hrb b sz hb' i hi)
    · have hlt := regions_lt (B := A.toCut) hb'
      have := List.all_eq_true.mp hbn r0 (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
      rcases this with (h | h) | h
      · exact hrb h
      · exact (hgoneB hX).2 (reg_mine hpre hS hA hA0 h hb i hi)
      · exact (hgoneB hX).2 (labG_mine hpre hA hAl hAr h hb' i hi)
  obtain ⟨hce, hfr2, hal, hbd, hcov⟩ := g_after hpre hSr hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hk1 hrsp1 hrt
    hpost hliveK hnbK (fun j hj b sz hb i hi => by
      obtain ⟨x, hx, hxa⟩ := hbK j hj b sz hb i hi
      exact ⟨x, List.mem_append_right _ hx, hxa⟩)
    (X := InRegions gone) (fun a h => (hgoneB h).1) hXr
    (fun a h => (hGw a h).imp (hcl a) id) hcv (hg st2.data 17 (by omega)) (hg st2.data 46 (by omega))
  refine ⟨hce, (fun c hc => by cases hc), hfr2, hal, hbd, hcov, ?_, hQg σ s st2.data hq⟩
  show GFacts rt σ0 m0 n r' (padF _) _ st2.data
  rw [hpad st2.data]
  refine ⟨⟨hdf2, by rw [hbG, hcG]; exact hP.keep fun j hj => hg st2.data j (by omega), σ', s', hrt2, ?_,
    fun x hx => ?_, hat'⟩, hpk⟩
  · show σ'.live.Perm (padF g ++ (r'.rb _ ++ s'.blocks r') ++ σ0.live)
    rw [GRecs.rb_eq hg22]
    exact hperm2
  · have hx : x ∈ padF g ++ (r'.rb g ++ s'.blocks r') := by
      simpa only [GRecs.rb_eq (r := r') hg22] using hx
    refine newBlk_live hrt2 (hperm2.mem_iff.mpr (List.mem_append_left _ hx)) fun i hi => ?_
    -- each block: one of `K`, or handed out of the runtime's memory, unmapped memory or `gone`
    have hx' : x ∈ K ∨ x ∈ bs := by
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl (List.mem_append_left _ hx)
      rw [GRecs.rb_of hbG] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl (List.mem_append_right _ (List.mem_append_left _ hx))
      have := hs'.mem_iff.mp hx
      simp only [List.mem_append] at this
      rcases this with h | h | h
      · exact .inr h
      · exact .inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
      · exact .inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
    rcases hx' with hx' | hx'
    · exact ((hnbK x (List.mem_append_right _ hx')).2.2 i hi).1
    · rcases hH x hx' i hi with h | h | h
      · exact hrt.2 _ h
      · exact hk0.isNoneRt h
      · exact (hgoneB h).1

/-- **`g_callGM` with no memory results**, the ghost facts `Q` holding after any call. -/
theorem g_callG {l : Label} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r rk r' : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, w.1 + w.2 ≤ 2064) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res [] A B p Sy lim (ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP σs (exOf res []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) (hrec2 : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC σs res [] (A.envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, padF (gC σs res [] (A.envAt k g st.data) d2) = padF g)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ((padF g ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ padF g ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s → rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQ : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∃ sk gone Y, GAt rk st1.data.dmem (fr0 m0) sk ∧
      (s.blocks r).Perm (gone ++ (Y ++ sk.blocks rk)) ∧
      (∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
        ∀ i < sz, InRegions (padF g ++ (r.rb g ++ (Y ++ sk.blocks rk))) (b + BitVec.ofNat 64 i)) ∧
      ∀ σ d2, Qc σ s st1.data d2 → ∃ σ' bs G,
        RtPostGive rt Sr σ σ' G (InRegions gone) st1.data d2 ∧
        (∀ a, G a → (∃ w ∈ ws, InRange (fr0 m0 + BitVec.ofNat 64 w.1) w.2 a) ∨ InRegions gone a) ∧
        (∀ a, G a → ¬InRegions gone a → ¬σ'.own a) ∧
        (∃ old new X, SwapLive σ σ' old new ∧ gone.Perm (old ++ X) ∧ bs.Perm (new ++ X)) ∧
        (∀ b ∈ bs, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions gone (b.1 + BitVec.ofNat 64 i)) ∧
        d2.df = false ∧ HoleKept st1.data d2 ∧
        (Agree st1.data.dmem d2.dmem Y → GAt rk d2.dmem (fr0 m0) sk →
          ∃ s', GAt r' d2.dmem (fr0 m0) s' ∧ (s'.blocks r').Perm (bs ++ (Y ++ sk.blocks rk))))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res [] (A.envAt k g st.data) d2))
    (hcG : r'.cl = r.cl := by rfl) (hbG : r'.buf = r.buf := by rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨
        ∃ g', AtT k S σ0 m0 B (fun g' d => GFacts rt σ0 m0 n r' (padF g') g' d ∧ Q g') g' st2) st1 :=
  g_callGM hspec hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hm hpc hF hws hok hcv hrsp hrec hrec2 hg hpad hPc
    hQ (fun _ _ d2 _ => hQg d2) hcG hbG

/-- **A call that hands out blocks and writes a record of 24 bytes on the frame**, RDI pointing to it, which the
runtime does not take: `g_callGM` taking no record, the call's memory words `resM` ghosts. -/
theorem g_callM {l : Label} {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, SpecOrStop (Kraken.label! l) (Pc σ) (Qc σ)) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r r' : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {o : Nat}
    (ho' : o + 24 ≤ 2064)
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B p Sy lim [(0, o, o + 24)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP σs (exOf res resM) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC σs res resM (A.envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, padF (gC σs res resM (A.envAt k g st.data) d2) = padF g)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ((padF g ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ padF g ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s →
      rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem → st1.data.df = false →
      reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o → Pc σ st1.data)
    (hQ : ∀ σ s d2, Qc σ st1.data d2 → ∃ σ' bs,
      RtPost rt Sr σ σ' (InRange (reg st1.data .rdi) 24) st1.data d2 ∧ NotOwned σ' [(reg st1.data .rdi, 24)] ∧
      NewBlocks Sr σ σ' st1.data d2 bs ∧ d2.df = false ∧ HoleKept st1.data d2 ∧
      (GAt r d2.dmem (fr0 m0) s → ∃ s', GAt r' d2.dmem (fr0 m0) s' ∧ (s'.blocks r').Perm (bs ++ s.blocks r)))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ σ d2, Qc σ st1.data d2 → Q (gC σs res resM (A.envAt k g st.data) d2))
    (hcG : r'.cl = r.cl := by rfl) (hbG : r'.buf = r.buf := by rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨
        ∃ g', AtT k S σ0 m0 B (fun g' d => GFacts rt σ0 m0 n r' (padF g') g' d ∧ Q g') g' st2) st1 := by
  have hb0 : (A.envAt k g st.data).regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  refine g_callGM (rk := r) (r' := r') (ws := [(o, 24)]) (Pc := fun σ _ => Pc σ) (Qc := fun σ _ => Qc σ)
    (fun σ _ => hspec σ) hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hm hpc hF (by simpa using ho') hok hcv
    hrsp
    (fun q hq w hw => by rw [List.mem_singleton.mp hw]; exact hrec q hq) hrec2 hg hpad
    (fun σ s h1 h2 h3 h4 h5 h6 h7 => hPc σ s h1 h2 h3 h4 h5 h6 h7 hrdi1) (fun s hat => ⟨s, [], [], hat, .refl _,
      hbl s hat, fun σ d2 hq => ?_⟩) (fun σ _ d2 hq => hQg σ d2 hq) hcG hbG
  obtain ⟨σ', bs, hpost, hno, hNB, hdf2, hhk, hext⟩ := hQ σ s d2 hq
  exact ⟨σ', bs, _, hpost.give _, fun a h => .inl ⟨(o, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩,
    fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
    ⟨[], bs, [], ⟨σ.live, .refl _, hNB.2.2⟩, .refl _, by rw [List.append_nil]⟩,
    fun b hb i hi => ((hNB.1 b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim), hdf2, hhk, fun _ => hext⟩

/-- **A call that hands out blocks and writes a record of 24 bytes on the frame**, RDI pointing to it, which the
runtime does not take: `g_callM` with no memory results, the ghost facts `Q` holding after any call. -/
theorem g_call {l : Label} {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, SpecOrStop (Kraken.label! l) (Pc σ) (Qc σ)) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) {p : Nat}
    (hp10 : 10 ≤ p) (hBr : B.rs = A.rs.take p) (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r r' : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {o : Nat} (ho' : o + 24 ≤ 2064)
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs res [] A B p Sy lim [(0, o, o + 24)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP σs (exOf res []) A B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC σs res [] (A.envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, padF (gC σs res [] (A.envAt k g st.data) d2) = padF g)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm ((padF g ++ (r.rb g ++ s.blocks r)) ++ σ0.live) →
      (∀ x ∈ padF g ++ (r.rb g ++ s.blocks r), NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem (fr0 m0) s →
      rspOf st1.data = fr0 m0 → KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem → st1.data.df = false →
      reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o → Pc σ st1.data)
    (hQ : ∀ σ s d2, Qc σ st1.data d2 → ∃ σ' bs,
      RtPost rt Sr σ σ' (InRange (reg st1.data .rdi) 24) st1.data d2 ∧ NotOwned σ' [(reg st1.data .rdi, 24)] ∧
      NewBlocks Sr σ σ' st1.data d2 bs ∧ d2.df = false ∧ HoleKept st1.data d2 ∧
      (GAt r d2.dmem (fr0 m0) s → ∃ s', GAt r' d2.dmem (fr0 m0) s' ∧ (s'.blocks r').Perm (bs ++ s.blocks r)))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res [] (A.envAt k g st.data) d2))
    (hcG : r'.cl = r.cl := by rfl) (hbG : r'.buf = r.buf := by rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨
        ∃ g', AtT k S σ0 m0 B (fun g' d => GFacts rt σ0 m0 n r' (padF g') g' d ∧ Q g') g' st2) st1 :=
  g_callM hspec hSr hpre hA0 hB0 hAr hp10 hBr hAl hBal hBb hbn hA hm hpc hF hbl ho' hok hcv hrsp hrdi hrec hrec2 hg
    hpad hPc hQ (fun _ d2 _ => hQg d2) hcG hbG

/-! ## `malloc` -/

/-- **`malloc(sz)` from a cut `A` of G to `B`**, its result the ghost `j` at `B`: `GMal`, the block null or a new
one besides `padF g`, the blocks the code is filling (named by ghosts the call keeps, `hpad`). The size is RDI's
value at the call, which a register may hold. -/
theorem g_mallocR (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    (hBr : B.rs = A.rs)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r : GRecs}
        {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B A.rs.length Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B A.rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi1 : (reg st1.data .rdi).toNat = sz) (h8 : 8 ≤ sz)
    (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + n)) →
      gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (fun g' d => GMal rt σ0 m0 n r (padF g') j sz g' d ∧ Q g') g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpk⟩ := hF
  beta_reduce at hperm hnb
  have hb0 : (A.envAt k g st.data).regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hL : ∀ x ∈ padF g ++ (r.rb g ++ s.blocks r), x ∈ σ.live := fun x hx =>
    hperm.mem_iff.mpr (List.mem_append_left _ hx)
  refine Eventually.mono (At2.call hA hm hpc (hmal σ)
    ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp1 hk0 hrt, by rw [hrdi1]; omega, hdf⟩ rfl
    (σ := σs) (res := [(.rax, j)]) (resM := []) (p := A.rs.length) (lim := lim) (clim := [])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone ∨ False)
    (H' := Hp σ0 m0) (P' := fun g' d => GMal rt σ0 m0 n r (padF g') j sz g' d ∧ Q g') hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  rw [hrdi1] at hal
  have hpost := hal.1
  obtain ⟨hrt2, hnb2, hag, hsame⟩ := stage_post hpre hSr hrt hrsp1 hk0 hpost hal.2.2 (fun a h => h.elim)
    (fun a h => h.elim) hnb
  have hat2 : GAt r st2.data.dmem (fr0 m0) s :=
    hat.move (hag.mono fun x hx => List.mem_append_right _ (List.mem_append_right _ hx)) fun q hq =>
      hsame q.1 q.2 (hrec2 q hq) fun i hi h => h
  obtain ⟨hce, hfr, hal', hbd, hcov⟩ := g_after hpre hSr hA0 hB0 hAr (len10 hAr) (by rw [hBr, List.take_length])
    hAl hBal hBb hbn hA hk1 hrsp1 hrt (hpost.give (fun _ => False)) hL hnb (hbl s hat) (X := fun _ => False)
        (fun _ h => h.elim)
    (fun _ _ _ _ _ _ h => h) (clim := []) (fun a h => h.elim) hcv (hg st2.data 17 (by omega))
    (hg st2.data 46 (by omega))
  have hg22 : gC σs [(.rax, j)] [] (A.envAt k g st.data) st2.data 22 = g 22 := hg st2.data 22 (by omega)
  refine ⟨hce, (fun c hc => by cases hc), hfr, hal', hbd, hcov, ?_, hQ st2.data⟩
  have hP' := hP.keep fun j' hj' => hg st2.data j' (by omega)
  unfold GMal GFacts Stage
  simp only [GRecs.rb_eq (r := r) hg22, hj st2.data, hpad st2.data]
  rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
  · refine .inl ⟨h0, ⟨hdf2, hP', σ', s, hrt2, by rw [hl2]; exact hperm, hnb2, hat2⟩, hpk⟩
  · refine .inr ⟨h0, hal8 3 (by decide) h8, ⟨hdf2, hP', σ', s, hrt2, ?_, fun x hx => ?_, hat2⟩, fun x hx => ?_⟩
    · rw [hl2]
      simp only [List.append_assoc, List.cons_append] at hperm ⊢
      exact (hperm.cons _).trans List.perm_middle.symm
    · simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hnb2 x (List.mem_append_left _ hx)
      · exact newBlk_of_handed_rt hk0 hrt.2 hH
      · exact hnb2 x (List.mem_append_right _ (List.mem_append.mpr hx))
    · rcases List.mem_append.mp hx with hx | hx
      · exact hpk x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨h0, hal8 3 (by decide) h8⟩


/-- **`malloc(sz)` from a cut `A` of G to `B`**, `sz` a literal: `g_mallocR`. -/
theorem g_malloc (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf)
    (hBr : B.rs = A.rs)
    (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r : GRecs}
        {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hF : GFacts rt σ0 m0 n r (padF g) g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (padF g ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B A.rs.length Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B A.rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (h8 : 8 ≤ sz)
    (hsz : sz < 2 ^ 64) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + n)) →
      gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j' = g j')
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (fun g' d => GMal rt σ0 m0 n r (padF g') j sz g' d ∧ Q g') g' st2) st1 :=
  g_mallocR hmal hSr hpre hA0 hB0 hAr hBr hAl hBal hBb hbn hA hm hpc hF hbl hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8 hrec2 hg hj hpad hQ

/-! ## A block `malloc` handed out, as a region -/

/-- **G's facts across a step that writes nothing.** -/
theorem GFacts.same {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : GFacts rt σ0 m0 n r pad g d) (hs : SameOutside d.dmem d'.dmem fun _ => False)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : GFacts rt σ0 m0 n r pad g d' := by
  obtain ⟨⟨hdf0, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := h
  exact ⟨⟨hdf.trans hdf0, hP, σ, s, RtOk.write hrt hs hk (HoleKept.of_sameOutside hs fun _ h => h.elim)
      fun a h => h.elim, hperm, fun x hx => (hnb x hx).kept hk,
    hat.move (fun p _ => hs p id) fun q _ i _ => hs _ id⟩, hpad⟩

/-- **The block `malloc` handed out, region `p` of `B`**: from a cut `A` of G whose `malloc` result (ghost `j`) is
nonzero, a step that writes nothing to `B`, `A`'s regions and the block: `GFacts` with the block among the blocks
the code is filling. -/
theorem g_blk (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {A B : Cut2} (hA0 : Std0 A = true)
    (hB0 : Std0 B = true) {buf : Bool} (hAr : A.rs.take 10 = rsGb buf) (hAl : LabsOk A = true) (hbn : BornG A = true)
    {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {j sz : Nat}
    (hBr : B.rs = A.rs ++ [(j, sz)]) (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hpos : ∀ q ∈ A.rs, 0 < q.2 ∨ q = (22, 0)) (hsz : 0 < sz)
    (hBd : ∀ q ∈ A.dirty, q ∈ B.dirty) {g : Nat → BitVec 64} {st : MachineState}
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 A (fun g d => GMal rt σ0 m0 n r pad j sz g d ∧ Q g) g st) (hnz : g j ≠ 0)
    (hbl : ∀ s, GAt r st.data.dmem (fr0 m0) s → ∀ j' ∈ A.born, ∀ b sz', (A.regions g)[j']? = some (b, sz') →
      ∀ i < sz', InRegions (pad ++ (r.rb g ++ s.blocks r)) (b + BitVec.ofNat 64 i))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 [] A B A.rs.length Sy [] = true)
    (hw : writesWithin Sy [] = true) :
    AtT k S σ0 m0 B (fun g' d => GFacts rt σ0 m0 n r (pad ++ [(g j, sz)]) g' d ∧ Q g')
      (gOf [] (A.envAt k g st.data)) st' := by
  have hF := (hA.p.1.resolve_left fun h => hnz h.1).2.2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hs' : SameOutside st.data.dmem st'.data.dmem fun _ => False := fun a _ => hs a fun ⟨q, hq, _⟩ => by cases hq
  have hF' := hF.same hs' hk hm.df
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, -⟩ := hF
  beta_reduce at hperm hnb
  have hpw := live_pairwise hrt hperm
  -- the result's buffer's base: its block's, apart from the new one, or `0` before it is there
  have h22 : Apart (g j) sz (g 22) 0 := by
    cases hbf : r.buf
    · have h0 : g 22 = 0 := by simpa [GP, hbf] using hP.1
      rw [h0]
      exact .inr (by simp)
    · have hp := List.pairwise_append.mp hpw
      have := hp.2.2 (g j, sz) (by simp) (g 22, 624) (by simp [hbf])
      unfold Apart at this ⊢
      dsimp only at this
      omega
  have hnew := hnb (g j, sz) (by simp)
  have hlen10 : 10 ≤ A.rs.length := by
    have := congrArg List.length hAr
    rw [List.length_take] at this
    have h10 : (rsGb buf).length = 10 := rfl
    omega
  have hreg : ∀ r', r' < A.rs.length → (B.regions g)[r']? = (A.regions g)[r']? := fun r' hr' => by
    rw [Cut.regions_get, Cut.regions_get, hBr, List.getElem?_append_left hr']
  have hbp : (B.regions g)[A.rs.length]? = some (g j, sz) := by
    rw [Cut.regions_get, hBr, List.getElem?_append_right (le_refl _)]
    simp
  -- the block's bytes are in none of `A`'s regions
  have hout : ∀ r2 b2 n2, (A.regions g)[r2]? = some (b2, n2) → ∀ i < sz, ∀ i2 < n2,
      g j + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 i2 := fun r2 b2 n2 hb2 i hi i2 hi2 he => by
    by_cases hrb : r2 ∈ A.born
    · obtain ⟨x, hx, hxa⟩ := hbl s hat r2 hrb b2 n2 hb2 i2 hi2
      have hp := List.pairwise_append.mp hpw
      have hap : Apart (g j) sz x.1 x.2 := by
        rcases List.mem_append.mp hx with hx | hx
        · have := (List.pairwise_append.mp hp.1).2.2 x hx (g j, sz) (List.mem_singleton_self _)
          dsimp only at this ⊢
          unfold Apart at this ⊢
          omega
        · exact hp.2.2 (g j, sz) (by simp) x hx
      exact apart_ne (x := (g j, sz)) hap hnew.2.1
        (hnb x ((List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h))
          (List.mem_append_right _))).2.1
        ((inRange_iff hnew.2.1).mpr (range_of_addr hnew.2.1 hi)) (he ▸ hxa)
    · have hlt := regions_lt (B := A.toCut) hb2
      have := List.all_eq_true.mp hbn r2 (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
      have hmine : Mine σ0 S m0 (b2 + BitVec.ofNat 64 i2) := by
        rcases this with (h | h) | h
        · exact absurd h hrb
        · exact reg_mine (d := st.data) hpre hS hA hA0 h hb2 i2 hi2
        · exact labG_mine hpre hA hAl hAr h hb2 i2 hi2
      exact NewBlk.not_mine hnew hi (he ▸ hmine)
  have hbd := alignedG_ok (k := k) (d := st'.data) (g := gOf [] (A.envAt k g st.data)) hpre hS hB0
    (by rw [hBr, List.take_append_of_le_length hlen10]; exact hAr) (base0 hA hA0).1 (g46_label hA hAl hAr)
  refine hA.next hm hpc hok (fresh2_new (by rw [hBr]; simp) hBborn hbp (fun i hi => hk _ (hnew.1 i hi)) hnew.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_) (by rw [hBal]; exact fun q hq => by cases hq)
    (by rw [hBb]; exact hbd) (fun a h => ?_) ⟨hF', hA.p.2⟩
  · rw [show gOf [] (A.envAt k g st.data) = g from funext fun _ => rfl] at hb2
    have hr2 : r2 < A.rs.length := by
      have := regions_lt (B := B.toCut) hb2
      rw [hBr, List.length_append] at this
      simp at this
      omega
    rw [hreg r2 hr2] at hb2
    have hb2' := hb2
    rw [Cut.regions_get] at hb2'
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb2'
    cases hqe
    rcases hpos q (List.mem_of_getElem? hq) with hn2 | rfl
    · exact apart_of_pt hsz hn2 (hout r2 _ _ hb2)
    · exact h22
  · rcases (hnew.2.2 i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
  · rcases h with ⟨q, hq, b, sz', hb, h1, h2⟩ | h
    · refine .inl ⟨q, hBd q (by simpa using hq), b, sz', ?_, h1, h2⟩
      have hb' : (A.regions g)[q.1]? = some (b, sz') := hb
      exact (hreg q.1 (regions_lt (B := A.toCut) hb')).trans hb'
    · exact .inr h

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
