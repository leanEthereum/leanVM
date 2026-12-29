module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SlotKit

/-!
# `tables`' phase B: the calls of an output cell that make its limbs

The output loop keeps `three`'s block (region 50, ghost 120) among its cuts' regions, a block being filled. Its
steps here take a cut `A` of B with the blocks `bl` being filled as regions (`cutB … bl`) to a cut `B` that keeps
`A`'s first `p` regions.

Per cell the code calls `layout_limb(even, odd, flag, None)` twice, its result at the frame's 848 and then 824,
`None` the word `0` the walk writes at the frame's 8 (`f_layoutLimbB`); `prod(fp, o_out, cell)` into the frame's 24
(`f_prodB`); then the closure `placed(base, k)` twice (`f_placedB`), `base` the limb moved to the frame's 88, its
tree the callee's, its result at 56 and then 1032, a record whose height word is a ghost of the next cut, at most
`1` (`KeccakPlacedPost`'s height clause).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The words `⟨r, o + 8i, 8, xs[i]⟩`: the naturals `xs` in the region `r` from `o`. -/
def natsW (r o : Nat) (xs : List Nat) : List Write := xs.zipIdx.map fun (x, i) => ⟨r, o + 8 * i, 8, .lit x⟩

/-- **The constants apart from areas reordered.** -/
theorem fconsts_perm [Kraken.Labels] {σ : RtState} {S : Nat} {as as' : List (BitVec 64 × Nat)} {d : MachineData}
    (h : FlushesConstsAt σ S as d) (hp : as.Perm as') : FlushesConstsAt σ S as' d := by
  obtain ⟨hc, ht⟩ := h
  refine ⟨fun c hc' => ?_, fun ts hts => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc c hc'
    exact ⟨h1, h2, fun r hr => h3 r (hp.mem_iff.mpr hr), h4⟩
  · obtain ⟨h1, h2, h3⟩ := ht ts hts
    exact ⟨h1, fun b hb => h2 b (hp.mem_iff.mpr hb), h3⟩

/-- **The constants apart from two lists of areas** are apart from both. -/
theorem fconsts_append [Kraken.Labels] {σ : RtState} {S : Nat} {as as' : List (BitVec 64 × Nat)} {d : MachineData}
    (h : FlushesConstsAt σ S as d) (h' : FlushesConstsAt σ S as' d) : FlushesConstsAt σ S (as ++ as') d := by
  obtain ⟨hc, ht⟩ := h
  obtain ⟨hc', ht'⟩ := h'
  refine ⟨fun c hc0 => ?_, fun ts hts => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc c hc0
    exact ⟨h1, h2, fun r hr => (List.mem_append.mp hr).elim (h3 r) ((hc' c hc0).2.2.1 r), h4⟩
  · obtain ⟨h1, h2, h3⟩ := ht ts hts
    exact ⟨h1, fun b hb => (List.mem_append.mp hb).elim (h2 b) ((ht' ts hts).2.1 b), h3⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- **The constants apart from a new block's first bytes too.** -/
theorem fconsts_blk (hpre : TablesPreI rt S σ0 m0) {as : List (BitVec 64 × Nat)}
    (h : FlushesConstsAt σ Sr as d1) {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ d1 b n) (hn : 0 < n) {n' : Nat}
    (hn' : n' ≤ n) : FlushesConstsAt σ Sr (as ++ [(b, n')]) d1 := by
  have hT1 : Statement.TablesAt m0 S (clmulRodata ++ squareRodata) := hpre.2.2.2.2.2.2.2.1
  have hO1 := hpre.2.2.2.2.2.2.2.2.1
  have hT2 : Statement.TablesAt m0 S (stateDerivedRodata ++ flushesRodata) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  have hO2 : ∀ t ∈ stateDerivedRodata ++ flushesRodata, ∀ i < t.2.length,
      ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  have hsub : ∀ ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata], ∀ t ∈ ts,
      t ∈ clmulRodata ++ squareRodata ∨ t ∈ stateDerivedRodata ++ flushesRodata := fun ts hts t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl | rfl | rfl
    · exact .inl (List.mem_append_left _ ht)
    · exact .inl (List.mem_append_right _ ht)
    · exact .inr (List.mem_append_left _ ht)
    · exact .inr (List.mem_append_right _ ht)
  have hapT : ∀ {L : List (Label × List UInt8)}, Statement.TablesAt m0 S L →
      (∀ t ∈ L, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i)) → (∀ t ∈ L, 0 < t.2.length) →
      ∀ t ∈ L, Apart b n' (Kraken.label! t.1).toBitVec t.2.length := fun hT hO hp t ht => by
    obtain ⟨-, hmap, -, -⟩ := hT t ht
    exact apart_sub (apart_symm (newBlk_apart_entry hb hn (hp t ht) hmap (hO t ht))) hn'
  obtain ⟨hc, ht⟩ := h
  refine ⟨fun c hc' => ?_, fun ts hts => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc c hc'
    obtain ⟨hes, -, -, hown⟩ := hpre.2.2.2.2.2.2.1 c hc'
    refine ⟨h1, h2, fun r hr => ?_, h4⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h3 r hr
    · rw [List.mem_singleton.mp hr]
      exact apart_symm (apart_sub (apart_symm (newBlk_apart_entry hb hn (l := 24) (by decide)
        (fun i hi => esAt_mapped hes i (by simpa using hi)) hown)) hn')
  · obtain ⟨h1, h2, h3⟩ := ht ts hts
    refine ⟨h1, fun r hr t' ht' => ?_, h3⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h2 r hr t' ht'
    · rw [List.mem_singleton.mp hr]
      rcases hsub ts hts t' ht' with h | h
      · exact hapT hT1 hO1 rodata_pos t' h
      · exact hapT hT2 hO2 rodataF_pos t' h

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- **The constants apart from new blocks too.** -/
theorem fconsts_blks (hpre : TablesPreI rt S σ0 m0) {as : List (BitVec 64 × Nat)}
    (h : FlushesConstsAt σ Sr as d1) : ∀ {bl : List (BitVec 64 × Nat)}, (∀ x ∈ bl, NewBlk σ0 m0 σ d1 x.1 x.2) →
      (∀ x ∈ bl, 0 < x.2) → FlushesConstsAt σ Sr (as ++ bl) d1
  | [], _, _ => by rw [List.append_nil]; exact h
  | x :: bl, hn, hp => by
    have ih := fconsts_blks hpre h (bl := bl) (fun y hy => hn y (List.mem_cons_of_mem _ hy))
      (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    refine fconsts_perm (fconsts_blk hpre ih (hn x List.mem_cons_self) (hp x List.mem_cons_self) le_rfl) ?_
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_singleton _ _)

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- **The naturals a leaf wrote in a region**, as `NatsAt`. -/
theorem natsAt_has {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 c P g st) {Sy : SState} (hm : Match (c.envAt k g st.data) Sy d1)
    {r : Nat} {b : BitVec 64} {n : Nat} (hb0 : (c.envAt k g st.data).regions[r]? = some (b, n)) {o : Nat}
    {xs : List Nat} (hw : (natsW r o xs).all (hasWord c Sy) = true) (ho : o + 8 * xs.length ≤ n)
    (hx : ∀ x ∈ xs, x < 2 ^ 64) : NatsAt d1.dmem (b + BitVec.ofNat 64 o) xs := fun i hi => by
  have hmem : (⟨r, o + 8 * i, 8, .lit xs[i]⟩ : Write) ∈ natsW r o xs :=
    List.mem_map.mpr ⟨(xs[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), rfl⟩
  have h := usize_has hA hm (List.all_eq_true.mp hw _ hmem) hb0 (by simp only; omega)
  rw [off, addr_add]
  have hv : ((Sym.lit xs[i]).eval (c.envAt k g st.data)).toNat = xs[i] := by
    show (BitVec.ofNat 64 xs[i]).toNat = xs[i]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx _ (List.getElem_mem hi))]
  rw [hv] at h
  exact h

/-- **`layout_limb`'s precondition** at a callee entered at the frame's base: its result the frame's 24 bytes at `o`,
`None` the word `0` at the frame's 8. -/
theorem layoutLimbPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : layoutLimbStack Sr + 2064 ≤ S)
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
        (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {o : Nat} (ho : 24 ≤ o) (ho' : o + 24 ≤ 2064)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 o) {e e' : Option Nat}
    (he : OptIs (reg d1 .rsi) (reg d1 .rdx) e) (he' : OptIs (reg d1 .rcx) (reg d1 .r8) e')
    (htag : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 8) 0) :
    LayoutLimbPre rt (layoutLimbStack Sr) σ e e' none d1 := by
  have hS : 2064 ≤ S := by unfold layoutLimbStack at hSr; omega
  obtain ⟨h16, hret⟩ := ret_callee hpre hS hrt hrsp
  have hmap16 : Mapped d1.dmem (fr0 m0 + BitVec.ofNat 64 16) 8 := fun i hi => by
    rw [addr_add]
    exact hk0.getRt (frame_mine hpre hS (by omega)).not_own0 (frame_mine hpre hS (by omega)).1
  unfold LayoutLimbPre
  rw [hrdi, hrsp]
  refine ⟨⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, h16, hret⟩, he, he',
    ⟨0, word d1.dmem (fr0 m0 + BitVec.ofNat 64 16), by rw [off]; exact htag,
      by rw [off]; exact usizeAt_of_bytes fun i hi => Sym.get?_of_word hmap16 hi, rfl⟩,
    fun i hi => ?_, ?_, fun i hi => ?_, frame_regions hpre hSr hrt hrsp (by omega) ho',
    fconsts_of hpre hSr hrt hrsp hrod (ws := [(o, 24)]) fun w hw => by rw [List.mem_singleton.mp hw]; omega⟩
  · exact (frame_mine hpre hS (by omega)).not_own hrt
  · rw [off]
    exact frameB_apart hpre hS (by omega) (by omega) (by omega)
  · rw [addr_add]
    exact hk0.getRt (frame_mine hpre hS (by omega)).not_own0 (frame_mine hpre hS (by omega)).1

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`layout_limb(even, odd, flag, None)`**, from a cut `A` of B filling the blocks `bl` (regions) to `B`, which
keeps `A`'s first `p` regions: the walk's call, `None` the word `0` at the frame's 8, its result the frame's 24 bytes
at `o`, a record. -/
theorem f_layoutLimbB (hp : Placed code k) (hll : LayoutLimbSpec rt Sr) (hSr : layoutLimbStack Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA bl retA).S = some [⟨cnd, Sy, .call layoutLimbLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA bl retA) = true) (hlg : LimG (cutB iA regsA wA bl retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA bl retA) = true) (hAl : LabsOk (cutB iA regsA wA bl retA) = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (cutB iA regsA wA bl retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) {o : Nat} (ho : 24 ≤ o) (ho' : o + 24 ≤ 2064)
    (hok : callOk2 [] [] [] (cutB iA regsA wA bl retA) B p Sy [(0, 0, 2064)] [(0, o, o + 24)] [] = true)
    (hcv : ((cutB iA regsA wA bl retA).dirty ++ [(0, 0, 2064)] ++ [(0, o, o + 24)]).all
      (coveredP [] (exOf [] []) (cutB iA regsA wA bl retA) B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    {e e' : Option Nat} (he : laneOk Sy .rsi .rdx e = true) (he' : laneOk Sy .rcx .r8 e' = true)
    {fl : Nat} (hr9 : Sy.reg .r9 = some (.lit fl)) (hfl : fl < 2 ^ 64)
    (htag : hasWord (cutB iA regsA wA bl retA) Sy ⟨0, 8, 8, .lit 0⟩ = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hfo : ∀ q ∈ fs, q.1 ≠ o) (hvo : ∀ q ∈ r0.vs, q.1 ≠ o)
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) (FS rt σ0 m0 r0 fs bl Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 { r0 with hz := r0.hz ++ [o] } (fs ++ [(o, layoutLimbRs e e' fl none)]) bl Q c) g' st') st := by
  have hS : 2064 ≤ S := by unfold layoutLimbStack at hSr; omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g)) hA.p.1
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF0 := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun hrec2
  have hF : GFacts rt σ0 m0 c { r0 with fs := fs, hz := r0.hz ++ [o] } (blksAt bl g) g st1.data :=
    GFacts.setHz hF0 fun o' ho' => by
      rcases List.mem_append.mp ho' with h | h
      · exact .inl h
      · rw [List.mem_singleton] at h
        subst h
        exact .inr ⟨fun q hq => hfo q hq, fun q hq => hvo q hq⟩
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show ((cutB iA regsA wA bl retA).envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hr91 : (reg st1.data .r9).toNat = fl := by
    rw [show reg st1.data .r9 = _ from hm.regs .r9 _ hr9]
    show (BitVec.ofNat 64 fl).toNat = fl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfl]
  have htag1 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 8) 0 := usize_has hA hm htag hb0 (by simp)
  refine Eventually.mono (g_call (Sr := layoutLimbStack Sr) (l := layoutLimbLabel) (B := B) (σs := [])
    (res := []) (padF := blksAt bl) (r := { r0 with fs := fs, hz := r0.hz ++ [o] })
    (r' := { r0 with fs := fs ++ [(o, layoutLimbRs e e' fl none)], hz := r0.hz ++ [o] })
    (Pc := fun σ => LayoutLimbPre rt (layoutLimbStack Sr) σ e e' none)
    (Qc := fun σ => LayoutLimbPost rt (layoutLimbStack Sr) σ e e' none)
    (fun σ => hll _ σ _ _ _ le_rfl) hSr hpre hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb
    hbn hA hm hpc hF
    (fun s _ => cutG_born (fun h => absurd h (by decide)) fun x hx => List.mem_append_left _ hx)
    ho' hok hcv hrsp hrdi hrec hrec2 hg (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp1 hk0 hdf hrdi2 => layoutLimbPre_of hpre hSr hrt hrsp1 hk0 hdf hrod ho ho' hrdi2
      (optIs_of_laneOk hm he) (optIs_of_laneOk hm he') htag1)
    (fun σ s d2 ⟨⟨σ', n, hpost, hform, hNB, _, hno, hdf2, hhk⟩, hh0⟩ =>
      ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := Q) (fun _ => hA.p.2) (hcG := rfl) (hbG := rfl))
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p⟩
  rw [hrdi1, hr91] at hform
  rw [hrdi1] at hh0
  obtain ⟨h1, h2⟩ := hat.push (o := o) (f := layoutLimbRs e e' fl none) (by rw [off]; exact hform)
    fun _ => by rw [off]; exact hh0
  exact ⟨_, h1, by rw [h2]; exact List.perm_append_comm⟩

/-- **`prod(a, b, e)` a record**, from a cut `A` of B filling the blocks `bl` (regions) to `B`, which keeps `A`'s first
`p` regions: the call's result at the frame's `o`, of height `0` (`o` added to `GRecs.hz`). -/
theorem f_prodB (hp : Placed code k) (hprod : ProdSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA bl retA).S = some [⟨cnd, Sy, .call prodLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA bl retA) = true) (hlg : LimG (cutB iA regsA wA bl retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA bl retA) = true) (hAl : LabsOk (cutB iA regsA wA bl retA) = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (cutB iA regsA wA bl retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064)
    (hok : callOk2 [] [] [] (cutB iA regsA wA bl retA) B p Sy [(0, 0, 2064)] [(0, o, o + 24)] [] = true)
    (hcv : ((cutB iA regsA wA bl retA).dirty ++ [(0, 0, 2064)] ++ [(0, o, o + 24)]).all
      (coveredP [] (exOf [] []) (cutB iA regsA wA bl retA) B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    {ssi sdx scx : Sym} (hrsi : Sy.reg .rsi = some ssi) (hrdx : Sy.reg .rdx = some sdx)
    (hrcx : Sy.reg .rcx = some scx) {a b e : Nat} {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hab : GP r0.buf r0.cl c g → (ssi.eval ((cutB iA regsA wA bl retA).envAt k g st.data)).toNat = a ∧
      (sdx.eval ((cutB iA regsA wA bl retA).envAt k g st.data)).toNat = b ∧
      (scx.eval ((cutB iA regsA wA bl retA).envAt k g st.data)).toNat = e)
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hfo : ∀ q ∈ fs, q.1 ≠ o) (hvo : ∀ q ∈ r0.vs, q.1 ≠ o)
    {Q : (Nat → BitVec 64) → Prop} (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) (FS rt σ0 m0 r0 fs bl Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 j = g j) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 { r0 with hz := r0.hz ++ [o] } (fs ++ [(o, prod a b e)]) bl Q c) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g)) hA.p.1
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun hrec2
  have hF' : GFacts rt σ0 m0 c { r0 with fs := fs, hz := r0.hz ++ [o] } (blksAt bl g) g st1.data :=
    GFacts.setHz hF fun o' ho' => by
      rcases List.mem_append.mp ho' with h | h
      · exact .inl h
      · rw [List.mem_singleton] at h
        subst h
        exact .inr ⟨fun q hq => hfo q hq, fun q hq => hvo q hq⟩
  have hP : GP r0.buf r0.cl c g := hA.p.1.1.2.1
  obtain ⟨ha, hb, he⟩ := hab hP
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show ((cutB iA regsA wA bl retA).envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hr1 : (reg st1.data .rsi).toNat = a := by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]; exact ha
  have hr2 : (reg st1.data .rdx).toNat = b := by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]; exact hb
  have hr3 : (reg st1.data .rcx).toNat = e := by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hrcx]; exact he
  refine Eventually.mono (g_call (Sr := Sr) (l := prodLabel) (B := B) (σs := []) (res := [])
    (padF := blksAt bl) (r := { r0 with fs := fs, hz := r0.hz ++ [o] })
    (r' := { r0 with fs := fs ++ [(o, prod a b e)], hz := r0.hz ++ [o] })
    (Pc := fun σ => ProdPre rt Sr σ) (Qc := fun σ => ProdPost rt Sr σ) hprod hSr hpre
    hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hbn hA hm hpc hF'
    (fun s _ => cutG_born (fun h => absurd h (by decide)) fun x hx => List.mem_append_left _ hx)
    ho' hok hcv hrsp hrdi hrec hrec2 hg (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp1 hk0 hdf _ => prodPre_of hpre hSr hrt hrsp1 hk0 hdf hrod ho ho' hrdi1)
    (fun σ s d2 ⟨σ', n, hpost, hform, hNB, hno, hh0, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := Q) (fun _ => hA.p.2) (hcG := rfl) (hbG := rfl))
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p⟩
  rw [hr1, hr2, hr3, hrdi1] at hform
  rw [hrdi1] at hh0
  obtain ⟨h1, h2⟩ := hat.push (o := o) (f := prod a b e) (by rw [off]; exact hform) fun _ i hi => by
    obtain rfl : i = 0 := by omega
    exact ⟨0, hh0, le_refl _⟩
  exact ⟨_, h1, by rw [h2]; exact List.perm_append_comm⟩

/-- `place`'s eight columns, as the output loop's `place` (`.LCPI1172_3`, `.LCPI1172_4`). -/
def placeB : List Nat := (List.range 8).map (84 + ·)

/-- **`placed(base, kk)`'s precondition** at a callee entered at the frame's base: its result the frame's 24 bytes at
`o`, `place` at 920, `base` at 88 holding `fb` (its tree `tb`, whose blocks are live and new). -/
theorem placedPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : keccakPlacedStack Sr + 2064 ≤ S) {σ : RtState}
    {d1 : MachineData} (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = fr0 m0)
        (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hdf : d1.df = false) (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {o : Nat} (ho : 8 ≤ o)
    (ho' : o + 24 ≤ 2064) (hap : o + 24 ≤ 88 ∨ 112 ≤ o) (hap' : o + 24 ≤ 920 ∨ 984 ≤ o)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 o) (hrsi : reg d1 .rsi = fr0 m0 + BitVec.ofNat 64 920)
    (hrdx : reg d1 .rdx = fr0 m0 + BitVec.ofNat 64 88) {kk : Nat} (hkk : (reg d1 .rcx).toNat = kk)
    (hkk' : kk < 2 * keccakStateCellsRs) (hpl : NatsAt d1.dmem (fr0 m0 + BitVec.ofNat 64 920) placeB)
    {fb : FormRs} {tb : Option Node} (hfb : FormAt d1.dmem (fr0 m0 + BitVec.ofNat 64 88) fb tb) (hsort : fb.Sorted)
    (hh0 : HeightsAt d1.dmem (fr0 m0 + BitVec.ofNat 64 88) 1 0)
    (hbl : ∀ x ∈ formBlocks tb, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tb).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    KeccakPlacedPre rt (keccakPlacedStack Sr) σ placeB fb tb d1 := by
  have hS : 2064 ≤ S := by unfold keccakPlacedStack at hSr; omega
  obtain ⟨h16, hret⟩ := ret_callee hpre hS hrt hrsp
  obtain ⟨hA1, hA2, hA3, hA4⟩ := frameArgs_of hpre hSr hrt hrsp hk0 (ws := [(o, 24), (920, 64), (88, 24)])
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;>
      simp only <;> omega)
    (List.Pairwise.cons (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> simp only <;> omega)
      (List.Pairwise.cons (fun w hw => by rw [List.mem_singleton.mp hw]; simp only; omega)
        (List.pairwise_singleton _ _)))
    hbl (fun x hx => formBlocks_pos hx) hbp
  have hfa : frameAreas m0 [(o, 24), (920, 64), (88, 24)] =
      [(reg d1 .rdi, 24), (reg d1 .rsi, 64), (reg d1 .rdx, 24)] := by
    simp [frameAreas, hrdi, hrsi, hrdx]
  rw [hfa] at hA1 hA2 hA4
  have hcon := fconsts_of hpre hSr hrt hrsp hrod (ws := [(o, 24), (88, 24)])
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;>
      simp only <;> omega)
  have hfa2 : frameAreas m0 [(o, 24), (88, 24)] = [(reg d1 .rdi, 24), (reg d1 .rdx, 24)] := by
    simp [frameAreas, hrdi, hrdx]
  rw [hfa2] at hcon
  refine ⟨⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, h16, hret⟩, rfl, by rw [hrsi]; exact hpl,
    by rw [hrdx]; exact hfb, hsort, by rw [hrdx]; exact hh0, by rw [hkk]; exact hkk', hA3, hA1, hA2, hA4,
    fconsts_blks hpre hcon (fun x hx => (hbl x hx).2) fun x hx => formBlocks_pos hx⟩

/-- **`placed(base, kk)`**, from a cut `A` of B filling the blocks `bl` (regions) to `B`, which keeps `A`'s first `p`
regions: the leaf moves the forms by `ρ`, `base`'s record (first, at `ob`) to the frame's 88; the call takes `base`'s
tree and leaves its result at `o`, a record whose height word (the ghost `jh`, `B`'s word at `o + 8`) is at most
`1`. -/
theorem f_placedB (hp : Placed code k) (hpl : KeccakPlacedSpec rt Sr) (hSr : keccakPlacedStack Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {c iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA bl retA).S = some [⟨cnd, Sy, .call keccakPlacedLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA bl retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA bl retA) = true) (hlg : LimG (cutB iA regsA wA bl retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA bl retA) = true) (hAl : LabsOk (cutB iA regsA wA bl retA) = true)
    {p : Nat} (hp10 : 10 ≤ p) (hBr : B.rs = (cutB iA regsA wA bl retA).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) {o jh : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064) (hap : o + 24 ≤ 88 ∨ 112 ≤ o)
    (hap' : o + 24 ≤ 920 ∨ 984 ≤ o)
    (hok : callOk2 [] [] [(0, o + 8, jh)] (cutB iA regsA wA bl retA) B p Sy [(0, 0, 2064)]
      ([(o, 24), (88, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : ((cutB iA regsA wA bl retA).dirty ++ [(0, 0, 2064)] ++ [(o, 24), (88, 24)].map fun w : Nat × Nat =>
      (0, w.1, w.1 + w.2)).all (coveredP [] (exOf [] [(0, o + 8, jh)]) (cutB iA regsA wA bl retA) B p) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrsi : Sy.reg .rsi = some (.ptr 0 920)) (hrdx : Sy.reg .rdx = some (.ptr 0 88))
    {kk : Nat} (hrcx : Sy.reg .rcx = some (.lit kk)) (hkk : kk < 2 * keccakStateCellsRs)
    (hplw : (natsW 0 920 placeB).all (hasWord (cutB iA regsA wA bl retA) Sy) = true)
    {r0 : GRecs} {ob : Nat} {fb : FormRs} {fs : List (Nat × FormRs)} (ρ : Nat → Nat) (hρ : ρ ob = 88)
    (hun : (({ r0 with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hmv : ((((ob, fb) :: fs).map Prod.fst).all fun o' => movedOk2 (cutB iA regsA wA bl retA) Sy o' (ρ o')) = true)
    (hfr : ∀ q ∈ (ob, fb) :: fs, q.1 + 24 ≤ 2064 ∧ ρ q.1 + 24 ≤ 2064)
    (hz : ∀ q ∈ (ob, fb) :: fs, ρ q.1 ∈ r0.hz → q.1 ∈ r0.hz) (hzo : o ∉ r0.hz) (hz88 : 88 ∈ r0.hz)
    (hsort : fb.Sorted)
    (h2072 : ∀ q ∈ ({ r0 with fs := [] } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hrec : ∀ q ∈ ({ r0 with fs := fs.map fun q => (ρ q.1, q.2) } : GRecs).recs,
      ∀ w ∈ [(o, 24), (88, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs.map fun q => (ρ q.1, q.2) } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 (cutB iA regsA wA bl retA) (FS rt σ0 m0 r0 ((ob, fb) :: fs) bl Q c) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + c)) →
      gC [] [] [(0, o + 8, jh)] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 j = g j)
    (hpad : ∀ d2, blksAt bl (gC [] [] [(0, o + 8, jh)] ((cutB iA regsA wA bl retA).envAt k g st.data) d2) =
      blksAt bl g)
    (hQ : ∀ d2, Q g → Q (gC [] [] [(0, o + 8, jh)] ((cutB iA regsA wA bl retA).envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 ((fs.map fun q => (ρ q.1, q.2)) ++ [(o, keccakPlacedRs placeB fb kk)]) bl
        (fun g => Q g ∧ (g jh).toNat ≤ 1) c) g' st') st := by
  have hS : 2064 ≤ S := by unfold keccakPlacedStack at hSr; omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let fsR := fs.map fun q => (ρ q.1, q.2)
  -- `base` last, then the leaf moves the forms
  have hA1 : AtT k S σ0 m0 (cutB iA regsA wA bl retA)
      (GFacts rt σ0 m0 c { r0 with fs := fs ++ [(ob, fb)] } (blksAt bl g)) g st :=
    hA.reP (GFacts.perm hA.p.1 (List.perm_append_singleton _ _).symm)
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF0 := GFacts.leafMv hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun h2072 ρ
    (by
      have e : ((fs ++ [(ob, fb)]).map Prod.fst).all (fun o' => movedOk2 (cutB iA regsA wA bl retA) Sy o' (ρ o')) =
          ((((ob, fb) :: fs).map Prod.fst).all fun o' => movedOk2 (cutB iA regsA wA bl retA) Sy o' (ρ o')) := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.all_append, List.all_cons, List.all_nil,
          Bool.true_and, Bool.and_comm]
      rw [e]; exact hmv)
    (fun q hq => hfr q (by simpa [or_comm] using hq)) (fun q hq => hz q (by simpa [or_comm] using hq))
  have hF : GFacts rt σ0 m0 c { r0 with fs := fsR ++ [(88, fb)] } (blksAt bl g) g st1.data := by
    have e : (({ r0 with fs := fs ++ [(ob, fb)] } : GRecs).reloc ρ) = { r0 with fs := fsR ++ [(88, fb)] } := by
      simp only [GRecs.reloc, List.map_append, List.map_cons, List.map_nil, hρ, fsR]
    rw [← e]
    exact hF0
  have hreg : ∀ (r : Reg64) (x : Nat), Sy.reg r = some (.ptr 0 x) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 x := fun r x hr => by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show ((cutB iA regsA wA bl retA).envAt k g st.data).base 0 + BitVec.ofInt 64 ((x : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi1 := hreg .rdi o hrdi
  have hrsi1 := hreg .rsi 920 hrsi
  have hrdx1 := hreg .rdx 88 hrdx
  have hkk1 : (reg st1.data .rcx).toNat = kk := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hrcx]
    show (BitVec.ofNat 64 kk).toNat = kk
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold keccakStateCellsRs keccakReadsRs keccakCapCellsRs at hkk; omega)]
  have hpl1 : NatsAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 920) placeB :=
    natsAt_has hA hm hb0 hplw (by decide) (by decide)
  have hjh : ∀ d2, gC [] [] [(0, o + 8, jh)] ((cutB iA regsA wA bl retA).envAt k g st.data) d2 jh =
      word d2.dmem (fr0 m0 + BitVec.ofNat 64 (o + 8)) := fun d2 => by
    simp only [gC, List.find?_nil, List.find?_cons, beq_self_eq_true]
    rw [Env.base_eq hb0]
  -- the records' shape: `base` last
  have hsplit : ∀ s, GAt { r0 with fs := fsR ++ [(88, fb)] } st1.data.dmem (fr0 m0) s →
      GAt { r0 with fs := fsR } st1.data.dmem (fr0 m0) { s with forms := s.forms.take fsR.length } ∧
        FormAt st1.data.dmem (off (fr0 m0) 88) fb ((s.forms.drop fsR.length).headD none) ∧
        s.blocks { r0 with fs := fsR ++ [(88, fb)] } = GShape.blocks { r0 with fs := fsR }
          { s with forms := s.forms.take fsR.length } ++ formBlocks ((s.forms.drop fsR.length).headD none) :=
    fun s hat => by
      obtain ⟨hat0, hl, hts, hbs⟩ := GAt.split (rk := { r0 with fs := fsR }) hat
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
      have := hts 0 (by simp) (by simp [ht])
      simp only [ht] at this hbs ⊢
      exact ⟨hat0, this, by simpa using hbs⟩
  let tb : GShape → Option Node := fun s => (s.forms.drop fsR.length).headD none
  refine Eventually.mono (g_callGM (Sr := keccakPlacedStack Sr) (l := keccakPlacedLabel) (B := B) (σs := [])
    (res := []) (resM := [(0, o + 8, jh)]) (padF := blksAt bl) (r := { r0 with fs := fsR ++ [(88, fb)] })
    (rk := { r0 with fs := fsR }) (r' := { r0 with fs := fsR ++ [(o, keccakPlacedRs placeB fb kk)] })
    (ws := [(o, 24), (88, 24)])
    (Pc := fun σ s => KeccakPlacedPre rt (keccakPlacedStack Sr) σ placeB fb (tb s))
    (Qc := fun σ s => KeccakPlacedPost rt (keccakPlacedStack Sr) σ placeB fb (tb s))
    (fun σ s => hpl _ σ _ _ _ le_rfl) hSr hpre hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hbn hA hm hpc hF
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;>
      simp only <;> omega) hok hcv hrsp hrec hrec2 hg hpad
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_)
    (Q := fun g' => Q g' ∧ (g' jh).toNat ≤ 1) (fun σ s d2 hq => ⟨hQ d2 hA.p.2, ?_⟩) (hcG := rfl) (hbG := rfl))
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p⟩
  · -- `placed`'s precondition
    obtain ⟨-, hfb, hbs⟩ := hsplit s hat
    have hh0 : HeightsAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 88) 1 0 := by
      obtain ⟨-, -, -, hl, h5⟩ := hat
      have := (h5 fsR.length (by simp) (by rw [hl]; simp)).2 (by simpa using hz88)
      simpa [off] using this
    let rest := blksAt bl g ++
      (r0.rb g ++ GShape.blocks { r0 with fs := fsR } { s with forms := s.forms.take fsR.length })
    have hL : (blksAt bl g ++ (({ r0 with fs := fsR ++ [(88, fb)] } : GRecs).rb g ++
        s.blocks { r0 with fs := fsR ++ [(88, fb)] })).Perm (formBlocks (tb s) ++ rest) := by
      rw [hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp only [rest, tb, GRecs.rb, List.count_append]
      omega
    have hsub : ∀ x ∈ formBlocks (tb s), x ∈ blksAt bl g ++ (({ r0 with fs := fsR ++ [(88, fb)] } : GRecs).rb g ++
        s.blocks { r0 with fs := fsR ++ [(88, fb)] }) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : (formBlocks (tb s)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    rw [off] at hfb
    exact placedPre_of hpre hSr hrt hrsp1 hk0 hdf hrod ho ho' hap hap' hrdi1 hrsi1 hrdx1 hkk1 hkk hpl1 hfb hsort hh0
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩) hbp
  · -- the call takes `base`'s tree and leaves its result a record at `o`
    obtain ⟨hat0, -, hbs⟩ := hsplit s hat
    refine ⟨{ s with forms := s.forms.take fsR.length }, formBlocks (tb s), [], hat0, ?_,
      fun j hj b sz hb i hi => cutG_born (L := blksAt bl g ++ (({ r0 with fs := fsR ++ [(88, fb)] } : GRecs).rb g ++
        ([] ++ GShape.blocks { r0 with fs := fsR } { s with forms := s.forms.take fsR.length })))
        (fun h => absurd h (by decide)) (fun x hx => List.mem_append_left _ hx) j hj b sz hb i hi,
      fun σ d2 hq => ?_⟩
    · rw [hbs, List.nil_append]
      exact List.perm_append_comm
    obtain ⟨σ', n, hpost, hform, hswap, hH, -, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n, _, hpost, fun a h => ?_, fun a h hg => ?_,
      ⟨formBlocks (tb s), formBlocks n, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩,
      fun b hb i hi => ((hH b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h with h | h | h
      · exact .inl ⟨(o, 24), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
      · exact .inl ⟨(88, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hrdx1]; exact h⟩
      · exact .inr h
    · rcases h with h | h | h
      · exact hno a ⟨_, List.mem_cons_self, h⟩
      · exact hno a ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · exact absurd h hg
    · rw [hrdi1, hkk1] at hform
      obtain ⟨h1, h2⟩ := hat2.push (o := o) (f := keccakPlacedRs placeB fb kk) (by rw [off]; exact hform)
        (fun h => absurd h hzo)
      exact ⟨_, h1, by rw [h2, List.nil_append]; exact List.perm_append_comm⟩
  · -- the height word: at most `1`
    obtain ⟨σ', n, -, -, -, -, -, hht, -, -⟩ := hq
    rw [hjh d2]
    obtain ⟨h, hu', hle⟩ := hht 0 (by decide)
    rw [hrdi1, off, addr_add] at hu'
    rw [word_of_usizeAt hu', BitVec.toNat_ofNat]
    exact le_trans (Nat.mod_le _ _) hle

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
