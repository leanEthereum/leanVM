module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Entry
public import ProverAsm.Bus.X64.LayoutTables.Arith.W1
public import ProverAsm.Bus.X64.LayoutTables.Recs.Pure
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Rod

/-!
# `flushes_arith`: the three `cols`

The facts at each cut (`Held`, the frame records `rA` and the first `n` columns in the ghosts from 31, `GA`), at
the entry (`held_entry`), and across a `cols` (`cols_step`): a call that writes only the frame (`held_pure`), its
precondition from the names' `&str`s the leaf wrote and `ARITH_COLUMNS` (`colsA_pre`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape colsResAt gC_cols_other ptrsOf strsAt_ref coveredP)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

@[expose] public section

/-- The columns `cols` returns, in the ghosts from 31: `pc`, `fp`, `o_a`, `o_b`, `o_c`, `cnt_a`, `cnt_b`, `cnt_c`,
`cnt_bc`, then `va`, then `vb`. -/
def colsAll : List Nat :=
  cols arithColumnsRs ["pc", "fp", "o_a", "o_b", "o_c", "cnt_a", "cnt_b", "cnt_c", "cnt_bc", "va_0", "va_1", "va_2",
    "vb_0", "vb_1", "vb_2"]

/-- The ghosts: the first `n` columns from 31. -/
def GA (n : Nat) (g : Nat → BitVec 64) : Prop := ∀ i < n, g (31 + i) = BitVec.ofNat 64 (colsAll.getD i 0)

/-- `flushes_arith`'s records on the frame: no `Table`, its `Flushes` at the frame's 424. -/
abbrev rA : GRecs := { ts := [], fo := 424 }

/-- The cut `c` at the frame of `flushes_arith`. -/
abbrev AtA [Host] (k S : Nat) (σ0 : RtState) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 688 (Out 688 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)

/-- No region from `N` on: nothing for `BlkIn`. -/
theorem blkIn_short [Kraken.Labels] {N : Nat} {c : Cut2} (h : c.rs.length ≤ N) (hb0 : c.born = [])
    {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} : BlkIn N c g L := fun j hj b sz hb => by
  have := regions_lt (B := c.toCut) hb
  rw [hb0] at hj
  simp only [List.not_mem_nil, or_false] at hj
  omega

theorem strsAt_spec {Sy : SState} {on : Nat} {ns : List (Label × Nat)} (h : strsAt Sy on ns = true) {i : Nat}
    (hi : i < ns.length) : wrote Sy 0 (on + 16 * i) (.label ns[i].1) = true ∧
      wrote Sy 0 (on + 8 + 16 * i) (.lit ns[i].2) = true := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  exact this

/-- `ARITH_COLUMNS`' names: each one's bytes as many as its string's, none empty. -/
theorem arith_lens : ∀ i (_h : i < arithColumnNames.length) (_h' : i < arithColumnsRs.length),
    arithColumnNames[i].2.length = arithColumnsRs[i].utf8ByteSize := by decide +kernel

theorem arith_pos : ∀ t ∈ arithColumnNames, 0 < t.2.length := by decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-- **The facts at the entry.** -/
theorem held_entry (h : FlushesArithPre rt S σ0 mul m0) (g : Nat → BitVec 64) :
    Held rt σ0 m0 688 (GA 0) rA [] g m0 := by
  have hpre := pre_rt h
  unfold Held
  refine ⟨h.1.2.1, fun i hi => absurd hi (Nat.not_lt_zero _), fun x hx => by simp at hx, σ0,
    ⟨[], ⟨0, 8⟩, [], ⟨⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩⟩, [], []⟩, ⟨⟨hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.1⟩,
      fun _ h => .inl h, HoleKept.refl m0, ⟨rfl, rfl⟩⟩, ?_, fun x hx => ?_, ?_⟩
  · simp [GShape.blocks, Tables.tabsBlocks]
  · simp [GShape.blocks, Tables.tabsBlocks] at hx
  · exact ⟨⟨⟨rfl, fun i hi => by simp at hi⟩, rfl, fun i hi => by simp at hi⟩, fun h => by simp at h,
      fun f hf => by simp at hf, rfl, fun i hi => by simp at hi⟩

/-- A range of bytes of a table at the entry, the function's to read, as at the entry in `d`. -/
theorem kept_tab (hC : Ctx 688 S [] σ0 m0) {d : MachineData} (hkm : KeptMine σ0 S m0 d) {a : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem a n) (hoff : OffStack m0 S a n) (hown : ∀ i < n, ¬σ0.own (off a i)) {bs : List UInt8}
    (hb : BytesAt m0.dmem a bs) (hl : bs.length ≤ n) : BytesAt d.dmem a bs := fun i hi =>
  (hkm _ (mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) (by omega))).trans (hb i hi)

/-- **`cols`' precondition** after the leaf: RDI the frame's `o`, the `n` names' `&str`s at the frame's 216 (the
leaf's words, the names `ARITH_COLUMNS`' own), RDX and RCX `ARITH_COLUMNS`. -/
theorem colsA_pre (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    {d1 : MachineData} (hrsp : rspOf d1 = frB 688 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
        (hkm : KeptMine σ0 S m0 d1)
    {o n : Nat} (ho : 8 ≤ o) (hn0 : 0 < n) (hoe : o + 8 * n ≤ 216 ∨ 232 + 16 * n ≤ o + 16) (hoe2 : o + 8 * n ≤ 696)
    (h216 : 216 + 16 * n ≤ 696) {ns : List String} (hn : ns.length = n) {nl : List (Label × Nat)}
    (hnl : nl.length = n)
    (hrdi : reg d1 .rdi = frB 688 m0 + BitVec.ofNat 64 o) (hrsi : reg d1 .rsi = frB 688 m0 + BitVec.ofNat 64 216)
    (hrdx : reg d1 .rdx = (Kraken.label! arithColumnsLabel).toBitVec) (hrcx : reg d1 .rcx = BitVec.ofNat 64 15)
    (hw : ∀ i (hi : i < n), UsizeAt d1.dmem (off (frB 688 m0 + BitVec.ofNat 64 216) (16 * i))
      (Kraken.label! (nl[i]'(by omega)).1).toBitVec.toNat ∧
      UsizeAt d1.dmem (off (frB 688 m0 + BitVec.ofNat 64 216) (16 * i + 8)) (ns[i]'(by omega)).utf8ByteSize)
    (hsub : ∀ x ∈ ns, x ∈ arithColumnsRs)
    (htn : ∀ i (hi : i < n), ((nl[i]'(by omega)).1, (ns[i]'(by omega)).toUTF8.toList) ∈ arithColumnNames ∧
      (ns[i]'(by omega)).toUTF8.toList.length = (ns[i]'(by omega)).utf8ByteSize) :
    ColsPre Sr arithColumnsRs ns (ptrsOf arithColumnNames) (nl.map fun q => (Kraken.label! q.1).toBitVec) d1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hT := h.2.2.2.2.2.1
  have hTo := h.2.2.2.2.2.2.2.1
  have hfr : ∀ j < 696, (frB 688 m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 688 + j :=
    fun j hj => frame_toNat hC hj
  have hl8 : ∀ w, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun _ => rfl
  -- what the callee reads, off the stack: apart from the result, off its stack
  have hoffs : ∀ {b : BitVec 64} {l l' : Nat}, OffStack m0 S b l → l = l' → 0 < l →
      Apart b l' (reg d1 .rdi) (8 * ns.length) ∧ OffStack d1 Sr b l' := fun hoff he hl => by
    subst he
    rw [hrdi, hn]
    exact ⟨apart_frame_off hC hoff (by omega) (by omega), offStack_callee hC hSr hrsp hoff⟩
  -- the tables, for the callee
  have hTa : Statement.TablesAt d1 Sr flushesArithRodata := tablesAt_below hT hS0 hSr hrsp fun t ht i hi =>
    hkm _ (mine_of_region hC (hT t ht).2.1 ⟨(hT t ht).2.2.1, (hT t ht).2.2.2⟩ (hTo t ht)
      (fun _ _ => not_inRegions_nil) hi)
  -- `ARITH_COLUMNS`, for the callee
  obtain ⟨⟨hmap, hnw, hap⟩, hal, hown, hws⟩ := h.2.2.2.2.2.2.2.2.1
  have hmine : ∀ i < 16 * (strRefs arithColumnNames).length,
      Mine [] σ0 S m0 ((Kraken.label! arithColumnsLabel).toBitVec + BitVec.ofNat 64 i) :=
    fun i hi => mine_of_region hC hmap ⟨hnw, hap⟩ hown (fun _ _ => not_inRegions_nil) hi
  have hRef : RefTableAt σ0 Sr arithColumnsLabel (strRefs arithColumnNames) d1 := by
    refine ⟨⟨fun i hi => hk0.getRt (hown i hi) (hmap i hi), hnw, (offStack_callee hC hSr hrsp ⟨hnw, hap⟩).2⟩, hal, hown,
      fun i hi => ?_⟩
    have hk : ∀ o v, o + 8 ≤ 16 * (strRefs arithColumnNames).length →
        UsizeAt m0.dmem (off (Kraken.label! arithColumnsLabel).toBitVec o) v →
        UsizeAt d1.dmem (off (Kraken.label! arithColumnsLabel).toBitVec o) v := fun o v ho hu => by
      refine ⟨hu.1, fun j hj => ?_⟩
      have e : off (Kraken.label! arithColumnsLabel).toBitVec o + BitVec.ofNat 64 j =
          (Kraken.label! arithColumnsLabel).toBitVec + BitVec.ofNat 64 (o + j) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hb := hu.2 j hj
      rw [hl8] at hj
      rw [e] at hb ⊢
      exact (hkm _ (hmine (o + j) (by omega))).trans hb
    exact ⟨hk _ _ (by omega) (hws i hi).1, hk _ _ (by omega) (hws i hi).2⟩
  have hcols : StrsAt d1.dmem (Kraken.label! arithColumnsLabel).toBitVec arithColumnsRs
      (ptrsOf arithColumnNames) :=
    strsAt_ref hRef hTa (fun t ht => List.mem_append_left _ ht) Tables.arithColumnNames_utf8.1
      Tables.arithColumnNames_utf8.2
  -- the names on the frame
  have hnames : StrsAt d1.dmem (reg d1 .rsi) ns (nl.map fun q => (Kraken.label! q.1).toBitVec) := by
    refine ⟨by simp [hnl, hn], fun i hi hi' => ?_⟩
    have hin : i < n := by omega
    rw [hrsi]
    simp only [List.getElem_map]
    exact ⟨(hw i hin).1, (hw i hin).2, (hTa _ (List.mem_append_left _ (htn i hin).1)).1.1⟩
  refine ⟨callee_stackOk_rt hC hSr hrsp hk0, hnames, by rw [hrdx]; exact hcols, by rw [hrcx]; rfl, hsub,
    fun i hi => ?_, ⟨?_, ?_⟩, fun q hq => ?_⟩
  · rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk0.getRt (frame_byte hC (j := o + i) (by omega)).2.1 (frame_byte hC (j := o + i) (by omega)).1
  · show (reg d1 .rdi).toNat + 8 * ns.length ≤ 2 ^ 64
    rw [hrdi, hfr o (by omega)]
    omega
  · have := (frame_offStack hC hSr hrsp (o := o) (n := 8 * ns.length) ho (by omega) (by omega)).2
    rw [hrdi]
    exact this
  · rcases List.mem_append.mp hq with hq | hq <;> simp only [strsRegions, List.mem_cons, List.mem_map] at hq
    · rcases hq with rfl | ⟨⟨p, x⟩, hpx, rfl⟩
      · refine ⟨?_, by rw [hrsi, hn]; exact frame_offStack hC hSr hrsp (by omega) (by omega) (by omega)⟩
        unfold Apart
        rw [hrsi, hrdi, hn, hfr 216 (by omega), hfr o (by omega)]
        omega
      · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpx
        simp only [List.getElem_zip, Prod.mk.injEq, List.getElem_map] at he
        obtain ⟨rfl, rfl⟩ := he
        have hin : i < n := by simp at hi; omega
        obtain ⟨hmem, hlen⟩ := htn i hin
        have hbuf := (hT _ (List.mem_append_left _ hmem)).2
        have hpos := arith_pos _ hmem
        simp only at hbuf hpos
        exact hoffs ⟨hbuf.2.1, hbuf.2.2⟩ hlen hpos
    · rcases hq with rfl | ⟨⟨p, x⟩, hpx, rfl⟩
      · rw [hrdx]
        exact hoffs ⟨hnw, hap⟩ rfl (by show 0 < 16 * (strRefs arithColumnNames).length; decide)
      · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpx
        simp only [List.getElem_zip, Prod.mk.injEq, ptrsOf, List.getElem_map] at he
        obtain ⟨rfl, rfl⟩ := he
        have hit : i < arithColumnNames.length := by simp at hi; omega
        have hir : i < arithColumnsRs.length := by simp at hi; omega
        have hbuf := (hT _ (List.mem_append_left _ (List.getElem_mem hit))).2
        have hlen := arith_lens i hit hir
        have hpos := arith_pos _ (List.getElem_mem hit)
        exact hoffs ⟨hbuf.2.1, hbuf.2.2⟩ hlen hpos

/-- **`cols`**, from a cut `A` to `B` of the main line: the leaf has written the `n` names' `&str`s (`nl`: label,
length) at the frame's 216 and points RDI at the frame's `o`; the call writes `cols arithColumnsRs ns` there, the
ghosts from `31 + n0` at `B`. -/
theorem cols_step {n n0 : Nat} (hcols : ColsSpec n Sr) (hSr : Sr + 688 ≤ S) (h : FlushesArithPre rt S σ0 mul m0)
    (hC : Ctx 688 S [] σ0 m0) {A B : Cut2} (hAs : Std A = true) (hAn : A.rs.length ≤ 9) (hAb : A.born = [])
    (hAd : DirtyOk 688 A = true)
    (hBl : B.rs.length ≤ 9) (hBal : B.aliases = []) (hBb : B.bounds = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 (GA n0) rA []) g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call (colsLabel n) B.i))
    {o : Nat} (ho : 8 ≤ o) (hn0 : 0 < n) (hoe : o + 8 * n ≤ 216 ∨ 232 + 16 * n ≤ o + 16) (hoe2 : o + 8 * n ≤ 688)
    (h216 : 216 + 16 * n ≤ 688) {ns : List String} (hn : ns.length = n) {nl : List (Label × Nat)}
    (hnl : nl.length = n) (hregs : colsRegs Sy o nl = true)
    (hok : callOk2 [] [] (colsResAt o n (31 + n0)) A B 9 Sy [(0, 0, 688)] [(0, o, o + 8 * n)] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 688)] ++ [(0, o, o + 8 * n)]).all
      (coveredP [] (exOf [] (colsResAt o n (31 + n0))) A B 9) = true)
    (hwo : WriteOk 9 [] A [(0, 0, 688)] = true) (hlo : LimOk A [(0, 0, 688)] = true)
    (hsub : ∀ x ∈ ns, x ∈ arithColumnsRs)
    (hzip : ∀ q ∈ nl.zip ns, (q.1.1, q.2.toUTF8.toList) ∈ arithColumnNames ∧
      q.2.toUTF8.toList.length = q.2.utf8ByteSize ∧ q.1.2 = q.2.utf8ByteSize)
    (hcg : ∀ i < n, (cols arithColumnsRs ns).getD i 0 = colsAll.getD (n0 + i) 0)
    (hres : ∀ d2, ∀ i < n, gC [] [] (colsResAt o n (31 + n0)) (A.envAt k g st.data) d2 (31 + n0 + i) =
      word d2.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8 * i))) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtA k S σ0 m0 B (Held rt σ0 m0 688 (GA (n0 + n)) rA []) g' st2) st1 := by
  have htn : ∀ i (hi : i < n), ((nl[i]'(by omega)).1, (ns[i]'(by omega)).toUTF8.toList) ∈ arithColumnNames ∧
      (ns[i]'(by omega)).toUTF8.toList.length = (ns[i]'(by omega)).utf8ByteSize ∧
      (nl[i]'(by omega)).2 = (ns[i]'(by omega)).utf8ByteSize := fun i hi =>
    hzip (nl[i]'(by omega), ns[i]'(by omega)) (by
      have := List.getElem_mem (l := nl.zip ns) (n := i) (by simp; omega)
      simpa using this)
  have hstd := (std_cut h hC hA hAs).regsOk
  have hw := callOk2_within hok
  have hF := Held.leaf hC hA hA.p hstd (blkIn_short hAn hAb) hm hw hwo (by simp [GRecs.recs])
    (by simp [RecsIn, GRecs.recs])
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  simp only [colsRegs, Bool.and_eq_true, beq_iff_eq] at hregs
  obtain ⟨⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hstrs⟩ := hregs
  have hrsp : rspOf st1.data = frB 688 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hr1]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = frB 688 m0 + BitVec.ofNat 64 o := (hm.regs .rdi _ hr2).trans (hstd.ptr o)
  have hrsi : reg st1.data .rsi = frB 688 m0 + BitVec.ofNat 64 216 := (hm.regs .rsi _ hr3).trans (hstd.ptr 216)
  have hb0 := hstd.frame' (k := k) (d := st.data)
  let pn : List (BitVec 64) := nl.map fun q => (Kraken.label! q.1).toBitVec
  have hPc : ColsPre Sr arithColumnsRs ns (ptrsOf arithColumnNames) pn st1.data := by
    refine colsA_pre h hC hSr hrsp hk0 (keptMine_leaf hC hA hAd hm hw hlo) ho hn0 hoe (by omega) (by omega) hn hnl
      hrdi hrsi (hm.regs .rdx _ hr4) (hm.regs .rcx _ hr5) (fun i hi => ?_) hsub
      fun i hi => ⟨(htn i hi).1, (htn i hi).2.1⟩
    obtain ⟨hw1, hw2⟩ := strsAt_spec hstrs (i := i) (by omega)
    have hlt : (nl[i]'(by omega)).2 < 18446744073709551616 := by
      rw [(htn i hi).2.2, ← (htn i hi).2.1]
      have := arith_pos _ (htn i hi).1
      have : ∀ t ∈ arithColumnNames, t.2.length < 2 ^ 64 := by decide
      exact this _ (htn i hi).1
    refine ⟨?_, ?_⟩
    · have := usize_leaf hm hb0 (off := 216 + 16 * i) (by omega) (wrote_spec hw1)
      rw [Term.off_add]
      exact this
    · have := usize_leaf hm hb0 (off := 216 + 8 + 16 * i) (by omega) (wrote_spec hw2)
      rw [Term.off_add, show 216 + (16 * i + 8) = 216 + 8 + 16 * i by omega, ← (htn i hi).2.2]
      simp only [Sym.eval, BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hlt] at this
  refine held_pure (hcols arithColumnsRs ns (ptrsOf arithColumnNames) pn hn) hC hSr hBl hBal hA hstd hm hpc hF
    (fun _ _ => blkIn_short hAn hAb) (o := o) (len := 8 * n) (by omega) hok hcv hr1 (by simp [GRecs.recs])
    (by simp [RecsIn, GRecs.recs]) (fun d2 q hq => by rw [hBb] at hq; cases hq) hPc
    (fun d2 ⟨hsv, _, hso, hdf⟩ => ⟨hsv, hso.mono fun a h => h.imp_right fun h => by rwa [hrdi, hn] at h, hdf⟩)
    fun d2 ⟨_, hnats, _, _⟩ i hi => ?_
  have hbase : (A.envAt k g st.data).base 0 = frB 688 m0 := Env.base_eq hb0
  rcases Nat.lt_or_ge i n0 with hi0 | hi0
  · rw [gC_cols_other (by omega)]
    exact hF.2.1 i hi0
  · obtain ⟨j, rfl⟩ : ∃ j, i = n0 + j := ⟨i - n0, by omega⟩
    have hj : j < n := by omega
    rw [show 31 + (n0 + j) = 31 + n0 + j by omega, hres d2 j hj, hbase]
    have hu := hnats j (by simp [cols, hn, hj])
    rw [hrdi, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hu
    rw [word_of_usizeAt hu, ← hcg j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cols, hn, hj])]
    rfl

/-- **The first `cols`**, from the entry to `c1`. -/
theorem entry_step (hp : Placed code k) (hcols : ColsSpec 9 Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 c1 (Held rt σ0 m0 688 (GA 9) rA []) g' st') ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx h (by omega)
  have hA : AtA k S σ0 m0 entry (Held rt σ0 m0 688 (GA 0) rA []) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
    (entry_at h hC).toRel.reP (held_entry h _)
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wEntry ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_step (n0 := 0) (ns := ["pc", "fp", "o_a", "o_b", "o_c", "cnt_a", "cnt_b", "cnt_c", "cnt_bc"])
    (nl := names9) hcols hSr h hC (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl hA hm
    (by rw [Tables.colsLabel_9]; exact hpc) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    entry_regs entry_call (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)
    (fun d2 i hi => by interval_cases i <;> rfl)

/-- **`cols(.., va)`**, from `c1` to `c2`. -/
theorem c1_step (hp : Placed code k) (hcols : ColsSpec 3 Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c1 (Held rt σ0 m0 688 (GA 9) rA []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 c2 (Held rt σ0 m0 688 (GA 12) rA []) g' st') st := by
  have hC := ctx h (by omega)
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wC1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_step (n0 := 9) (ns := ["va_0", "va_1", "va_2"]) (nl := namesA) hcols hSr h hC (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl hA hm (by rw [Tables.colsLabel_3]; exact hpc) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl c1_regs c1_call (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (fun d2 i hi => by interval_cases i <;> rfl)

/-- **`cols(.., vb)`**, from `c2` to `c3`. -/
theorem c2_step (hp : Placed code k) (hcols : ColsSpec 3 Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c2 (Held rt σ0 m0 688 (GA 12) rA []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 c3 (Held rt σ0 m0 688 (GA 15) rA []) g' st') st := by
  have hC := ctx h (by omega)
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_step (n0 := 12) (ns := ["vb_0", "vb_1", "vb_2"]) (nl := namesB) hcols hSr h hC (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl hA hm (by rw [Tables.colsLabel_3]; exact hpc) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl c2_regs c2_call (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (fun d2 i hi => by interval_cases i <;> rfl)

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
