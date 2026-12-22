module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols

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

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The regions of a cut of G -/

/-- **A label region of G is the caller's**: `E::ONE` (a constant of `TablesPre`), `.LCPI1172_22` and
`.Lanon….106` (tables of `tablesRodata`). -/
theorem labG_mine (hpre : TablesPre rt S σ0 m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hl : c.labels = labsG)
    (hr : c.rs.take 10 = rsG) {r : Nat} (h7 : 7 ≤ r) (h10 : r < 10) {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) : ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hT : Statement.TablesAt m0 S tablesRodata := hpre.2.2.2.2.2.2.2.2.2.1
  have hTo : ∀ t ∈ tablesRodata, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
    hpre.2.2.2.2.2.2.2.2.2.2.1
  have hreg : (c.regions g)[r]? = (rsG[r]?).map fun p => (g p.1, p.2) := by
    rw [Cut.regions_get, ← List.take_append_drop 10 c.rs, hr, List.getElem?_append_left (by simp [rsG, rsH]; omega)]
  have hlab : ∀ l, labsG.lookup l = some r → b = (Kraken.label! l).toBitVec := fun l hlk => by
    have := hA.m.labels l r (by show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact hlk)
    rwa [Env.base_eq (show (c.envAt k g st.data).regions[r]? = some (b, n) from hb)] at this
  have htab : ∀ t ∈ tablesRodata, b = (Kraken.label! t.1).toBitVec → n = t.2.length →
      ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := fun t ht hb' hn i hi => by
    subst hb' hn
    obtain ⟨-, ⟨hmap, hnw, hap⟩, -⟩ := hT t ht
    exact mine_of_region hpre hmap ⟨hnw, hap⟩ (hTo t ht) hi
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
    exact htab (constLabel, wordsLE [0, 0, 8, 0]) (by decide) (hlab constLabel rfl) rfl
  · obtain ⟨rfl, rfl⟩ : b = g 47 ∧ n = 24 := by
      rw [hreg] at hb
      exact Prod.mk.inj (Option.some.inj (hb : some (g 47, 24) = some (b, n))).symm
    exact htab (eightLabel, wordsLE [8, 0, 0]) (by decide) (hlab eightLabel rfl) rfl

/-- The regions of a cut of G that are not born: phase H's first six and the three label regions. -/
def BornG (c : Cut2) : Bool :=
  (List.range c.rs.length).all fun r => c.born.contains r || decide (r < 6) || (decide (7 ≤ r) && decide (r < 10))

/-- **A runtime call's footprint misses a cut's regions**, the callee entered at the frame's base: the born
regions lie in the live blocks `L`, which the function allocated; the others are the caller's. -/
theorem rc_miss (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hl : c.labels = labsG) (hr : c.rs.take 10 = rsG)
    (hbn : BornG c = true) {σ : RtState} {d1 : MachineData} (hrt : RtOk rt σ0 m0 σ d1)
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
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at this
    rcases this with (h | h) | ⟨h7, h10⟩
    · exact absurd h hrb
    · exact hmine (reg_mine hpre hS hA hc h hb i hi)
    · exact hmine (labG_mine hpre hA hl hr h7 h10 hb' i hi)

/-! ## A leaf -/

/-- **G's facts across a leaf** that writes the frame and the blocks it is filling (`pad`), and leaves the
records' frame bytes alone. -/
theorem GFacts.leaf (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2}
    {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c (GFacts rt σ0 m0 n r pad) g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hlim : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      InLim (c.envAt k g st.data) [(0, 0, 2064)] a ∨ InRegions pad a)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072) :
    GFacts rt σ0 m0 n r pad g d1 := by
  obtain ⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩ := hA.p
  have hb0 := frame_region (d := st.data) hA hc
  have hk1 : Kept st.data.dmem d1.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ ((g 22, 624) :: s.blocks r), NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  -- a byte the leaf writes: a frame byte, or a byte of `pad`
  have hW : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      (Mine σ0 S m0 a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∨ InRegions pad a :=
    fun h => (hlim h).imp (fun h => ⟨(frame_write hpre hS hA hc h).1, (frame_write hpre hS hA hc h).2.2⟩) id
  -- which misses the records' blocks
  have hmiss : ∀ {a}, InLim (c.envAt k g st.data) lim a → ¬InRegions ((g 22, 624) :: s.blocks r) a := by
    intro a h hin
    rcases hW h with ⟨hm', -⟩ | ⟨x, hx, hxa⟩
    · exact (blk_safe (S := S) hpre (L := pad ++ ((g 22, 624) :: s.blocks r)) hnb
        (by obtain ⟨y, hy, hya⟩ := hin; exact ⟨y, List.mem_append_right _ hy, hya⟩)).1 hm'
    · obtain ⟨y, hy, hya⟩ := hin
      have hp := List.pairwise_append.mp hpw
      exact apart_ne (hp.2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
        (hnw y (List.mem_append_right _ hy)) hxa hya
  refine ⟨hm.df.trans hdf, hP, σ, s, RtOk.write hrt hs1 hk1 fun a ha => ?_, hperm,
    fun x hx => (hnb x hx).kept hk1, hat.move (fun p hp => hs1 p fun h => hmiss h (by
      obtain ⟨y, hy, hya⟩ := hp; exact ⟨y, List.mem_cons_of_mem _ hy, hya⟩)) fun q hq => ?_⟩
  · rcases hW ha with ⟨hm', hg⟩ | ⟨x, hx, hxa⟩
    · exact ⟨hm'.not_own hrt, hg⟩
    · exact safe_live hrt (hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hx))) hxa
  · exact untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)

/-! ## Read-only tables -/

/-- **A table of the entry is read-only for a callee** entered at the frame's base: data memory, off its stack,
none of it the runtime's, apart from the frame's bytes from 8 on. -/
theorem ro_of_buf (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) (hk0 : Kept m0.dmem d1.dmem) {b : BitVec 64} {n : Nat}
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
  refine ⟨fun i hi => hk0 _ (hmap i hi), ⟨hnw, ?_⟩, fun i hi ho => ?_, fun o l ho ho' hol => ?_⟩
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

/-- **The frame's 24 bytes at `o` as a callee's result**: off its stack, not the runtime's, apart from the GOT
slots. -/
theorem frame_regions (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064) :
    Regions σ d1 Sr [(fr0 m0 + BitVec.ofNat 64 o, 24)] := by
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
  · intro l hl t ht hin
    rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at hin
    exact (frame_byte hpre hS (a := gotAddr l + BitVec.ofNat 64 t) (by omega) (by omega)).2.2 l hl t ht rfl

/-! ## A call that hands out blocks and writes a record on the frame -/

/-- A byte of the frame's 24 bytes at `o` (as the callee's result). -/
theorem frame_res (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {o : Nat} (ho' : o + 24 ≤ 2064) {a : BitVec 64}
    (h : InRange (fr0 m0 + BitVec.ofNat 64 o) 24 a) :
    (rspOf m0).toNat - 2064 + o ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 2064 + o + 24 := by
  rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; obtain ⟨h0, h1⟩ := stack_facts hpre; omega),
    frame_off hpre hS (by omega)] at h
  exact h

/-- **A call into the runtime from a cut `A` of G to `B`** whose contract (`Pc`, `Qc`, for each runtime state)
hands out blocks `bs` and writes the 24 bytes at the frame's `o`, which RDI points to and the runtime does not take:
`GFacts` at `B`, the records `r'` (the instance's `hQ` builds the new record) and the ghosts the call keeps. -/
theorem g_call {l : Label} {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, SpecOrStop (Kraken.label! l) (Pc σ) (Qc σ)) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAr : A.rs.take 10 = rsG) (hBr : B.rs = A.rs)
    (hAl : A.labels = labsG) (hBal : B.aliases = []) (hBb : B.bounds = alignedG) (hbn : BornG A = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {r r' : GRecs} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : GFacts rt σ0 m0 n r [] g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions ((g 22, 624) :: s.blocks r) (b + BitVec.ofNat 64 i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {o : Nat} (ho' : o + 24 ≤ 2064)
    (hok : callOk2 σs res [] A B A.rs.length Sy [(0, 0, 2064)] [(0, o, o + 24)] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2064)] ++ [(0, o, o + 24)]).all (covered σs (exOf res []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC σs res [] (A.envAt k g st.data) d2 j = g j)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm (((g 22, 624) :: s.blocks r) ++ σ0.live) →
      (∀ x ∈ (g 22, 624) :: s.blocks r, NewBlk σ0 m0 σ st1.data x.1 x.2) → GAt r st1.data.dmem (fr0 m0) s →
      rspOf st1.data = fr0 m0 → Kept m0.dmem st1.data.dmem → st1.data.df = false →
      reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o → Pc σ st1.data)
    (hQ : ∀ σ s d2, Qc σ st1.data d2 → ∃ σ' bs,
      RtPost rt Sr σ σ' (InRange (reg st1.data .rdi) 24) st1.data d2 ∧ NotOwned σ' [(reg st1.data .rdi, 24)] ∧
      NewBlocks Sr σ σ' st1.data d2 bs ∧ d2.df = false ∧
      (GAt r d2.dmem (fr0 m0) s → ∃ s', GAt r' d2.dmem (fr0 m0) s' ∧ (s'.blocks r').Perm (bs ++ s.blocks r))) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B (GFacts rt σ0 m0 n r' []) g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩ := hF
  simp only [List.nil_append] at hperm hnb
  set E0 := A.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hbase : E0.base 0 = fr0 m0 := Env.base_eq hb0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [hbase]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show E0.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast, hbase]
  have hL : ∀ x ∈ (g 22, 624) :: s.blocks r, x ∈ σ.live := fun x hx =>
    hperm.mem_iff.mpr (List.mem_append_left _ hx)
  -- the result's bytes: the frame's, from `o`
  have hG : ∀ {a}, InRange (reg st1.data .rdi) 24 a →
      (rspOf m0).toNat - 2064 + o ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 2064 + o + 24 := fun h =>
    frame_res hpre hS ho' (hrdi1 ▸ h)
  have hGm : ∀ {a}, InRange (reg st1.data .rdi) 24 a → Mine σ0 S m0 a := fun h => by
    obtain ⟨h1, h2⟩ := hG h
    exact (frame_byte hpre hS (by omega) (by omega)).1
  have hcl : ∀ a, InRange (reg st1.data .rdi) 24 a → InLim E0 [(0, o, o + 24)] a := fun a h => by
    obtain ⟨h1, h2⟩ := hG h
    have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
    exact ⟨_, List.mem_singleton_self _, fr0 m0, 2072, hb0, by simp only; omega, by simp only; omega⟩
  refine Eventually.mono (At2.callS hA hm hpc (hspec σ)
    (hPc σ s hrt hperm hnb hat hrsp1 hk0 hdf hrdi1) rfl
    (σ := σs) (res := res) (resM := []) (p := A.rs.length) (lim := [(0, 0, 2064)]) (clim := [(0, o, o + 24)])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hq
  obtain ⟨σ', bs, hpost, hno, hNB, hdf2, hext⟩ := hQ σ s st2.data hq
  set g' := gC σs res [] E0 st2.data with hg'
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hown' : ∀ a, σ'.own a → σ.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
    rcases hpost.2.2.2.2.1 a h with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd h (hno a ⟨_, List.mem_singleton_self _, h'⟩)
  -- the records' blocks and frame bytes, kept
  have hat2 : GAt r st2.data.dmem (fr0 m0) s := by
    refine hat.move (fun p hp => hpost.2.2.2.1 p fun h => ?_) fun q hq => fun i hi => hpost.2.2.2.1 _ fun h => ?_
    · obtain ⟨x, hx, hxp⟩ := hp
      obtain ⟨-, hno', hnm, hsome⟩ := newBlk_byte (S := S) hnb ⟨x, List.mem_cons_of_mem _ hx, hxp⟩
      obtain ⟨-, hst⟩ := blk_safe (S := S) hpre hnb ⟨x, List.mem_cons_of_mem _ hx, hxp⟩
      rcases h with h | h | h | h
      · exact hno' h
      · exact hst (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1
      · exact hnm (hGm h)
      · rw [Option.isNone_iff_eq_none.mp h] at hsome
        cases hsome
    · have hq2 := hrec2 q hq
      have hmine : Mine σ0 S m0 (off (fr0 m0) q.1 + BitVec.ofNat 64 i) := by
        rw [off, addr_add]
        exact frame_mine hpre hS (by omega)
      rcases h with h | h | h | h
      · exact hmine.not_own hrt h
      · exact (callee_out hpre hSr hrsp1 h).2 hmine rfl
      · obtain ⟨h1, h2⟩ := hG h
        rw [off, addr_add, frame_off hpre hS (by omega)] at h1 h2
        rcases hrec q hq with h' | h' <;> omega
      · have := hk0 _ hmine.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  obtain ⟨s', hat', hs'⟩ := hext hat2
  have hg22 : g' 22 = g 22 := hg st2.data 22 (by omega)
  have h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 2064 := (hg st2.data 17 (by omega)).trans (base0 hA hA0).1
  have h46 : g' 46 = (Kraken.label! constLabel).toBitVec := by
    rw [show g' 46 = g 46 from hg st2.data 46 (by omega)]
    have := hA.m.labels constLabel 8 (by
      show A.S.labels.lookup constLabel = some 8
      simp only [Cut2.S, init]
      rw [hAl]
      rfl)
    rwa [Env.base_eq (show E0.regions[8]? = some (g 46, 32) by
      show (A.regions g)[8]? = _
      rw [Cut.regions_get, ← List.take_append_drop 10 A.rs, hAr]
      rfl)] at this
  -- the blocks after the call
  have hperm2 : σ'.live.Perm ((g 22, 624) :: s'.blocks r' ++ σ0.live) := by
    refine (hNB.2.2.trans ((List.Perm.refl bs).append hperm)).trans ?_
    refine List.Perm.trans ?_ (((hs'.symm.cons (g 22, 624))).append_right σ0.live)
    simp only [List.cons_append, List.append_assoc]
    exact List.perm_middle
  refine ⟨⟨hpost.2.2.2.1.mono fun a h => ?_, fun a h => ?_, rc_miss hpre hSr hA hA0 hAl hAr hbn hrt hrsp1 hk1 hL
      (fun x hx => hnb x hx) (hbl s hat), hk2, hpost.1.1⟩,
    (fun c hc => by cases hc), fresh2_none (by simp [hBr]), (by rw [hBal]; exact fun q hq => by cases hq),
    (by rw [hBb]; exact alignedG_ok hpre hS hB0 (by rw [hBr]; exact hAr) h17 h46),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
    hdf2, ?_, σ', s', ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_, fun x hx => ?_, hat'⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hcl a h)
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact (hrt.2 a h).imp_left .inl
    · exact .inl (callee_out hpre hSr hrsp1 h).1
    · exact .inr (unm_of_kept hk0 h)
  · obtain ⟨hrb, hcol⟩ := hP
    refine ⟨by unfold ResultBuf; rw [hg22]; exact hrb, fun i hi => ?_⟩
    rw [show g' (31 + i) = g (31 + i) from hg st2.data (31 + i) (by omega)]
    exact hcol i hi
  · rcases hown' a h with h | h
    · exact hrt.2 a h
    · exact .inr (unm_of_kept hk0 h)
  · simp only [List.nil_append, hg22]
    exact hperm2
  · simp only [List.nil_append, hg22] at hx
    have hx' := (((hs'.cons (g 22, 624))).mem_iff).mp hx
    simp only [List.mem_cons, List.mem_append] at hx'
    rcases hx' with rfl | hx' | hx'
    · exact (hnb _ List.mem_cons_self).step hk2 hown'
    · exact newBlk_of_handed hk0 hrt.2 (hNB.1 x hx')
    · exact (hnb x (List.mem_cons_of_mem _ hx')).step hk2 hown'

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
