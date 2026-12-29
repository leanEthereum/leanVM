module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Names

/-!
# `tables`' phase A: a `format!` call and the push of its result

The four `format!` loops call `format_inner` (`FormatSpecI`) for each name: `format!("{}_{}", "in", lane)` (the shape
`.pair "in"`, its arguments at the frame's 1416, the result at 88) and `format!("out_{}", w)`, `"inw_{}"`, `"cnt_{}"`
(the shape `.lit p`, the argument at 88, the result at 1416). `a_fmt` is the call over A's records: the result a
pending `String` (`ARecs.pend`) in the call's new block. `fmt_lit_pre` and `fmt_pair_pre` state `FormatPreI` from the
leaf's words; `fmt_push` pushes the pending `String` into the columns' next slot.

`chkLit`, `chkPair` and `chkPush` are the checks a cut of the loops passes (the walk and the cuts' shapes);
`fmt_call_lit`, `fmt_call_pair` and `fmt_push_step` are the steps from them.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `<&str as Display>::fmt`. -/
abbrev strL : Label := "_RNvXs1i_NtCskADBYZwJmSU_4core3fmtReNtB6_7Display3fmtCs2L9M1WNSt1a_8verifier"

/-- The checks of a cut whose walk ends in a `format_inner` call: the shapes `a_fmt` reads, the call's leaf
(`res` the result's frame offset, `rdx` the arguments', `tl` the template's label) and the words `ws` it reads. -/
def chkFmt (A B : Cut2) (res rdx : Nat) (tl : Label) (ws : List Write) : Bool :=
  (Std0 A && Std0 B && DirtyG A && LabsOk A && BornG A && decide (A.rs.take 10 = rsGb false) &&
    decide (B.rs = A.rs) && decide (B.aliases = []) && decide (B.bounds = alignedG) && decide (A.born = [6, 53]) &&
    decide (A.rs[53]? = some (104, 3288)) && decide (A.rs.length ≤ 54) && A.words.contains ⟨0, 1176, 8, .lit 137⟩ &&
    A.words.contains ⟨0, 1184, 8, .ptr 53 0⟩) &&
  match run code jt cutsA A.i A.S with
  | some [⟨[], S0, .call "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner" i⟩] =>
    decide (i = B.i) && decide (A.ret = B.i) && callOk2 [] [] [] A B A.rs.length S0 [(0, 0, 2064)] [(0, res, res + 24)]
        [] &&
      (A.dirty ++ [(0, 0, 2064)] ++ [(0, res, res + 24)]).all (coveredP [] (exOf [] []) A B A.rs.length) &&
      decide (S0.reg .rsp = some (.ptr 0 0)) && decide (S0.reg .rdi = some (.ptr 0 res)) &&
      decide (S0.reg .rsi = some (.label tl)) && decide (S0.reg .rdx = some (.ptr 0 rdx)) &&
      ws.all (hasWord A S0) && ((rA 0 cbP).recs.all fun q => untouched S0 0 q.1 q.2)
  | _ => false

/-- A `format!("out_{}", v)` call's check: the argument at 88, the value at 920, the result at 1416. -/
def chkLit (A B : Cut2) (tl : Label) (v : Nat) : Bool :=
  chkFmt A B 1416 88 tl [⟨0, 88, 8, .ptr 0 920⟩, ⟨0, 96, 8, .label usizeL⟩, ⟨0, 920, 8, .lit v⟩]

/-- A `format!("{}_{}", "in", v)` call's check: the arguments at 1416, the `&str` at 928, the value at 200, the
result at 88. -/
def chkPair (A B : Cut2) (v : Nat) : Bool :=
  chkFmt A B 88 1416 tmplPair [⟨0, 1416, 8, .ptr 0 928⟩, ⟨0, 1424, 8, .label strL⟩, ⟨0, 1432, 8, .ptr 0 200⟩,
    ⟨0, 1440, 8, .label usizeL⟩, ⟨0, 928, 8, .label inL⟩, ⟨0, 936, 8, .lit 2⟩, ⟨0, 200, 8, .lit v⟩]

/-- The checks of a cut whose walk pushes the `String` at the frame's `o` into slot `n` and goes on to `B`. -/
def chkPush (A B : Cut2) (n o : Nat) : Bool :=
  (Std0 A && Std0 B && LabsOk A && decide (A.rs.take 10 = rsGb false) && decide (B.rs.take 10 = rsGb false) &&
    decide (B.aliases = []) && decide (B.bounds = alignedG) && decide (A.born = [6, 53]) &&
    decide (A.rs[53]? = some (104, 3288)) && decide (A.rs.length ≤ 54) && A.words.contains ⟨0, 1176, 8, .lit 137⟩ &&
    A.words.contains ⟨0, 1184, 8, .ptr 53 0⟩) &&
  match run code jt cutsA A.i A.S with
  | some [⟨[], S0, .at i⟩] =>
    decide (i = B.i) && edgeOk2 [] A B B.rs.length S0 [(0, 0, 2064), (53, 24 * n, 24 * n + 24)] &&
      (A.dirty ++ [(0, 0, 2064), (53, 24 * n, 24 * n + 24)]).all (coveredP [] [] A B 10) &&
      copied S0 53 (24 * n) 0 o 3 && ((rA 0 cbP).recs.all fun q => untouched S0 0 q.1 q.2)
  | _ => false

theorem rA_recs_n (n n' : Nat) (ps : List (Nat × String)) : (rA n ps).recs = (rA n' ps).recs := by
  simp [ARecs.recs]

/-- The templates and the prefix `"in"` in `tablesRodataI`. -/
theorem fmt_rod : (tmplPair, (FmtShape.pair "in").template) ∈ tablesRodataI ∧
    (inL, "in".toUTF8.toList) ∈ tablesRodataI ∧ (tmplOut, (FmtShape.lit "out_").template) ∈ tablesRodataI ∧
    (tmplInw, (FmtShape.lit "inw_").template) ∈ tablesRodataI ∧
    (tmplCnt, (FmtShape.lit "cnt_").template) ∈ tablesRodataI := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem lit_ok : (FmtShape.lit "out_").Ok ∧ (FmtShape.lit "inw_").Ok ∧ (FmtShape.lit "cnt_").Ok := by
  refine ⟨?_, ?_, ?_⟩ <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem strL_eq : strL = strDisplayLabel := rfl

theorem usizeL_eq : usizeL = usizeDisplayLabel := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## Ranges a call reads -/

/-- **A frame range from 8 on** at a call entered at the frame's base: off the callee's stack, none of it the
runtime's. -/
theorem frame_rng (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt σ0 m0 σ d) (hrsp : rspOf d = fr0 m0) {o l : Nat} (ho : 8 ≤ o) (hol : o + l ≤ 2064) :
    OffStack d Sr (fr0 m0 + BitVec.ofNat 64 o) l ∧ ∀ i < l, ¬σ.own (off (fr0 m0 + BitVec.ofNat 64 o) i) := by
  have hS : 2064 ≤ S := by omega
  refine ⟨frame_offStack_callee hpre hSr hrsp ho (by omega) (by omega), fun i hi => ?_⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (frame_mine hpre hS (by omega)).not_own hrt

/-- Two frame ranges apart. -/
theorem frameA_apart (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {o l o' l' : Nat} (ho : o < 2072)
    (ho' : o' < 2072) (h : o + l ≤ o' ∨ o' + l' ≤ o) :
    Apart (fr0 m0 + BitVec.ofNat 64 o) l (fr0 m0 + BitVec.ofNat 64 o') l' := by
  unfold Apart
  rw [frame_off hpre hS ho, frame_off hpre hS ho']
  omega

/-- **A table of `tablesRodataI`** at a call entered at the frame's base: its bytes the entry's, off the callee's
stack, none of them the runtime's, apart from the frame. -/
theorem rod_rng (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt σ0 m0 σ d) (hrsp : rspOf d = fr0 m0) {t : Label × List UInt8} (ht : t ∈ tablesRodataI) :
    OffStack d Sr (Kraken.label! t.1).toBitVec t.2.length ∧
      (∀ i < t.2.length, ¬σ.own (off (Kraken.label! t.1).toBitVec i)) ∧
      ∀ o l, o < 2072 → o + l ≤ 2072 → Apart (fr0 m0 + BitVec.ofNat 64 o) l (Kraken.label! t.1).toBitVec t.2.length :=
          by
  have hS : 2064 ≤ S := by omega
  have hT := hpre.2.2.2.2.2.2.2.2.2.1 t ht
  have hown := hpre.2.2.2.2.2.2.2.2.2.2.1 t ht
  refine ⟨offStack_callee hpre hSr hrsp ⟨hT.2.2.1, hT.2.2.2⟩, fun i hi ho => ?_, fun o l ho hol =>
    apart_symm (apart_frame hpre hS hT.2.2.2 ho hol)⟩
  rcases hrt.2 _ ho with h | h
  · exact hown i hi h
  · have := hT.2.1 i hi
    have h' : (m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)).isNone := h
    rw [Option.isNone_iff_eq_none.mp h'] at this
    cases this

/-- The result's 24 bytes on the frame at `o`: mapped, and `Regions`' for a call entered at the frame's base. -/
theorem frame_res_ok (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt σ0 m0 σ d) (hrsp : rspOf d = fr0 m0) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {o : Nat}
        (ho : 8 ≤ o)
    (ho' : o + 24 ≤ 2064) :
    Mapped d.dmem (fr0 m0 + BitVec.ofNat 64 o) 24 ∧ Regions σ d Sr [(fr0 m0 + BitVec.ofNat 64 o, 24)] := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hos, hno⟩ := frame_rng hpre hSr hrt hrsp ho ho'
  refine ⟨fun i hi => ?_, fun r hr => ?_, List.pairwise_singleton _ _⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk.getRt (frame_mine hpre hS (by omega)).not_own0 (frame_mine hpre hS (by omega)).1
  rw [List.mem_singleton.mp hr]
  refine ⟨hos, hno, fun l hl i hi hin => ?_⟩
  rw [inRange_iff (by rw [frame_off hpre hS (by omega)]; omega), frame_off hpre hS (by omega)] at hin
  exact (frame_byte hpre hS (a := gotAddr l + BitVec.ofNat 64 i) (by omega) (by omega)).2.2 l hl i hi rfl

/-- **`format_inner`'s two constants** at a call entered at the frame's base: as at the entry, off the callee's
stack, not the runtime's, apart from the 24 bytes of the frame at `o`. -/
theorem fmt_consts (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt σ0 m0 σ d) (hrsp : rspOf d = fr0 m0) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrod : ∀ a, Rod σ0 S m0 a → d.dmem.get? a = m0.dmem.get? a) {o : Nat} (ho : o + 24 ≤ 2064) :
    FmtConstsAt d.dmem ∧ ∀ r ∈ fmtConstRegions, Mapped d.dmem r.1 r.2 ∧ OffStack d Sr r.1 r.2 ∧
      (∀ i < r.2, ¬σ.own (off r.1 i)) ∧ Apart (fr0 m0 + BitVec.ofNat 64 o) 24 r.1 r.2 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hfc, hfr⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨?_, ?_⟩, fun r hr => ?_⟩
  · obtain ⟨hB, hO⟩ := hfr _ List.mem_cons_self
    exact BytesAt.rod hrod hfc.1 fun i hi =>
      rod_of_buf (n := 200) hpre hB hO (by rw [← fmtDigits_length]; exact hi)
  · obtain ⟨hB, hO⟩ := hfr _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine WordAt.move hfc.2 fun i hi => ?_
    rw [show addrOf strWriteVtLabel + 24#64 + BitVec.ofNat 64 i =
      addrOf strWriteVtLabel + BitVec.ofNat 64 (24 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact hrod _ (rod_of_buf (n := 32) hpre hB hO (by omega))
  · obtain ⟨⟨hmap, hnw, hap⟩, hown⟩ := hfr r hr
    refine ⟨fun i hi => hk.getRt (hown i hi) (hmap i hi), offStack_callee hpre hSr hrsp ⟨hnw, hap⟩, fun i hi ho' => ?_,
      apart_symm (apart_frame hpre hS hap (by omega) (by omega))⟩
    rcases hrt.2 _ ho' with h | h
    · exact hown i hi h
    · have := hmap i hi
      have h' : (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isNone := h
      rw [Option.isNone_iff_eq_none.mp h'] at this
      cases this

/-- The frame's even offsets are even addresses. -/
theorem frame_even (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {o : Nat} (ho : o < 2072) (he : o % 2 = 0) :
    (fr0 m0 + BitVec.ofNat 64 o).toNat % 2 = 0 := by
  obtain ⟨hS0, -⟩ := stack_facts hpre
  have h16 : (rspOf m0).toNat % 16 = 8 := hpre.2.1
  rw [frame_off hpre hS ho]
  omega

/-- A word a cut's leaf has (`hasWord`) on the frame: a `usize` at the frame's offset. -/
theorem frame_usize {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {o : Nat} {v : Sym} (hw : hasWord c Sy ⟨0, o, 8, v⟩ = true)
    (ho : o + 8 ≤ 2072) : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 o) (v.eval (c.envAt k g st.data)).toNat :=
  usize_has hA hm hw (frame_region hA hc) ho

/-! ## The call -/

/-- **A `format_inner` call** from a cut `A` of A to `B`, the result at the frame's `o`: the result a pending
`String` after `ps`, in the call's new block. -/
theorem a_fmt (hfmt : FormatSpecI rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAr : A.rs.take 10 = rsGb false)
    (hBr : B.rs = A.rs) (hAl : LabsOk A = true) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    (hbn : BornG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat} {ps : List (Nat × String)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call fmtL B.i))
    (hF : AFacts rt σ0 m0 (rA n ps) [] g st1.data)
    (hbl : ∀ s, AAt (rA n ps) st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions ([] ++ s.blocks (rA n ps)) (b + BitVec.ofNat 64 i))
    {o : Nat} (ho' : o + 24 ≤ 2064)
    (hok : callOk2 [] [] [] A B A.rs.length Sy [(0, 0, 2064)] [(0, o, o + 24)] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2064)] ++ [(0, o, o + 24)]).all (coveredP [] (exOf [] []) A B A.rs.length) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrec : ∀ q ∈ (rA n ps).recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1) (hrec2 : ∀ q ∈ (rA n ps).recs, q.1 + q.2 ≤ 2072)
    {sh : FmtShape} {v : Nat} (hPc : ∀ σ, RtOk rt σ0 m0 σ st1.data → FormatPreI rt Sr σ sh v st1.data) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (fun g' d => AFacts rt σ0 m0 (rA n (ps ++ [(o, sh.result v)])) [] g' d ∧ True) g' st2) st1 := by
  have hb0 : (A.envAt k g st.data).regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  refine a_call (l := fmtL) (padF := fun _ => []) (rk := rA n ps) (r' := rA n (ps ++ [(o, sh.result v)]))
    (ws := [(o, 24)]) (σs := []) (res := [])
    (Pc := fun σ _ m => FormatPreI rt Sr σ sh v m) (Qc := fun σ _ m m' => FormatPostI rt Sr σ sh v m m')
    (fun σ _ => hfmt σ sh v) hSr hpre hA0 hB0 hAr (len10 hAr) (by rw [hBr, List.take_length]) hAl hBal hBb hbn hA
    hm hpc hF (by simpa using ho') hok hcv hrsp
    (fun q hq w hw => by rw [List.mem_singleton.mp hw]; exact hrec q hq) hrec2 (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ _ hrt _ _ _ _ _ _ => hPc σ hrt) (fun s hat => ⟨s, [], [], hat, by rw [List.nil_append, List.nil_append],
      fun j hj b sz hb i hi => by simpa using hbl s hat j hj b sz hb i hi,
      fun σ d2 hq => ?_⟩) (Q := fun _ => True) (fun _ => trivial)
  obtain ⟨σ', b, hpost, hstr, hNB, hno, hdf2, hhk⟩ := hq
  refine ⟨σ', b.block 1, _, hpost.give _, fun a h => .inl
      ⟨(o, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩,
    fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
    ⟨[], b.block 1, [], ⟨σ.live, .refl _, hNB.2.2⟩, .refl _, by rw [List.append_nil]⟩,
    fun b' hb i hi => ((hNB.1 b' hb).2.2 i hi).1.imp_right (Or.imp_right False.elim), hdf2, hhk,
    fun _ hat2 => ⟨⟨s.cols, s.names, s.pend ++ [b]⟩, ⟨hat2.1, by simp [hat2.2.1], fun i h h' => ?_,
      fun q hq => by cases hq⟩, ?_⟩⟩
  · simp only [List.length_append, List.length_singleton] at h h'
    rcases Nat.lt_or_ge i ps.length with hi | hi
    · simp only [List.getElem_append_left hi, List.getElem_append_left (show i < s.pend.length by
        rw [hat2.2.1]; exact hi)]
      exact hat2.2.2.1 i hi (by rw [hat2.2.1]; exact hi)
    · obtain rfl : i = ps.length := by omega
      have hl : s.pend.length = ps.length := hat2.2.1
      rw [hrdi1] at hstr
      simpa [List.getElem_append, hl] using hstr
  · exact List.perm_iff_count.mpr fun a => by
      simp only [rA_blocks, List.flatMap_append, List.flatMap_singleton, List.count_append, List.nil_append]
      omega

/-- **`FormatPreI` for `format!("out_{}", v)`**: the leaf's words (the argument at 88, the value at 920), the template
at `tl`, the result at 1416. -/
theorem fmt_lit_pre (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hd : DirtyG c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hw : writesWithin Sy [(0, 0, 2064)] = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hdf : d1.df = false) {σ : RtState} (hrt : RtOk rt σ0 m0 σ d1)
    {tl : Label} {p : String} {v : Nat} (htl : (tl, (FmtShape.lit p).template) ∈ tablesRodataI)
    (hok : (FmtShape.lit p).Ok) (hv : v < 2 ^ 64) (hrdi : Sy.reg .rdi = some (.ptr 0 1416))
    (hrsi : Sy.reg .rsi = some (.label tl)) (hrdx : Sy.reg .rdx = some (.ptr 0 88))
    (hws : [(⟨0, 88, 8, .ptr 0 920⟩ : Write), ⟨0, 96, 8, .label usizeL⟩, ⟨0, 920, 8, .lit v⟩].all
        (hasWord c Sy) = true) :
    FormatPreI rt Sr σ (.lit p) v d1 := by
  have hS : 2064 ≤ S := by omega
  set E := c.envAt k g st.data
  have hb0 : E.regions[0]? = some (fr0 m0, 2072) := frame_region hA hc
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval E = fr0 m0 + BitVec.ofNat 64 o := fun o => by
    show E.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf d1 = fr0 m0 := by
    rw [show rspOf d1 = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hws' := List.all_eq_true.mp hws
  have w88 := hws' ⟨0, 88, 8, .ptr 0 920⟩ (by simp)
  have w96 := hws' ⟨0, 96, 8, .label usizeL⟩ (by simp)
  have w920 := hws' ⟨0, 920, 8, .lit v⟩ (by simp)
  have u88 := frame_usize hA hc hm w88 (by omega)
  have u96 := frame_usize hA hc hm w96 (by omega)
  have u920 := frame_usize hA hc hm w920 (by omega)
  rw [show (Sym.ptr 0 920).eval E = fr0 m0 + BitVec.ofNat 64 920 from hptr 920] at u88
  have hrdi1 : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 1416 := (hm.regs .rdi _ hrdi).trans (hptr 1416)
  have hrdx1 : reg d1 .rdx = fr0 m0 + BitVec.ofNat 64 88 := (hm.regs .rdx _ hrdx).trans (hptr 88)
  have hrsi1 : reg d1 .rsi = (Kraken.label! tl).toBitVec := hm.regs .rsi _ hrsi
  obtain ⟨tos, town, tap⟩ := rod_rng hpre hSr hrt hrsp1 htl
  have hT := hpre.2.2.2.2.2.2.2.2.2.1 _ htl
  have hown := hpre.2.2.2.2.2.2.2.2.2.2.1 _ htl
  obtain ⟨hmap, hreg⟩ := frame_res_ok hpre hSr hrt hrsp1 hk (o := 1416) (by omega) (by omega)
  have hrod := rod_leaf hpre hS hA hc hd hm hw (by rfl)
  obtain ⟨hfc, hfr⟩ := fmt_consts hpre hSr hrt hrsp1 hk hrod (o := 1416) (by omega)
  refine ⟨[(reg d1 .rdx, 16), (fr0 m0 + BitVec.ofNat 64 920, 8)], hok,
    rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp1 hk hrt, hdf, ?_, ⟨fr0 m0 + BitVec.ofNat 64 920, rfl, ?_, ?_, ?_⟩,
    by rw [hrdi1]; exact hmap, by rw [hrdi1]; exact hreg, ?_,
    by rw [hrdx1]; exact frame_even hpre hS (by omega) (by omega), hfc, by rw [hrdi1]; exact hfr⟩
  · rw [hrsi1]
    exact BytesAt.rod hrod hT.1.1 fun i hi => rod_of_buf hpre hT.2 hown hi
  · rw [hrdx1]; exact u88
  · rw [hrdx1, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact u96
  · have e : ((Sym.lit v).eval E).toNat = v := by
      show (BitVec.ofNat 64 v).toNat = v
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    rw [e] at u920
    exact u920
  intro r hr
  rw [hrdi1]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [hrsi1]
    exact ⟨tos, town, tap 1416 24 (by omega) (by omega)⟩
  · rw [hrdx1]
    obtain ⟨h1, h2⟩ := frame_rng hpre hSr hrt hrsp1 (o := 88) (l := 16) (by omega) (by omega)
    exact ⟨h1, h2, frameA_apart hpre hS (by omega) (by omega) (by omega)⟩
  · obtain ⟨h1, h2⟩ := frame_rng hpre hSr hrt hrsp1 (o := 920) (l := 8) (by omega) (by omega)
    exact ⟨h1, h2, frameA_apart hpre hS (by omega) (by omega) (by omega)⟩

/-- **`FormatPreI` for `format!("{}_{}", "in", v)`**: the leaf's words (the arguments at 1416, the `&str` at 928,
the value at 200), the template `.Lanon….39`, the result at 88. -/
theorem fmt_pair_pre (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hd : DirtyG c = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hw : writesWithin Sy [(0, 0, 2064)] = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hdf : d1.df = false) {σ : RtState} (hrt : RtOk rt σ0 m0 σ d1)
    {v : Nat} (hv : v < 2 ^ 64) (hrdi : Sy.reg .rdi = some (.ptr 0 88))
    (hrsi : Sy.reg .rsi = some (.label tmplPair)) (hrdx : Sy.reg .rdx = some (.ptr 0 1416))
    (hws : [(⟨0, 1416, 8, .ptr 0 928⟩ : Write), ⟨0, 1424, 8, .label strL⟩, ⟨0, 1432, 8, .ptr 0 200⟩,
      ⟨0, 1440, 8, .label usizeL⟩, ⟨0, 928, 8, .label inL⟩, ⟨0, 936, 8, .lit 2⟩, ⟨0, 200, 8, .lit v⟩].all
      (hasWord c Sy) = true) :
    FormatPreI rt Sr σ (.pair "in") v d1 := by
  have hS : 2064 ≤ S := by omega
  set E := c.envAt k g st.data
  have hb0 : E.regions[0]? = some (fr0 m0, 2072) := frame_region hA hc
  have hptr : ∀ o : Nat, (Sym.ptr 0 o).eval E = fr0 m0 + BitVec.ofNat 64 o := fun o => by
    show E.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf d1 = fr0 m0 := by
    rw [show rspOf d1 = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hws' := List.all_eq_true.mp hws
  have w0 := hws' ⟨0, 1416, 8, .ptr 0 928⟩ (by simp)
  have w8 := hws' ⟨0, 1424, 8, .label strL⟩ (by simp)
  have w16 := hws' ⟨0, 1432, 8, .ptr 0 200⟩ (by simp)
  have w24 := hws' ⟨0, 1440, 8, .label usizeL⟩ (by simp)
  have w928 := hws' ⟨0, 928, 8, .label inL⟩ (by simp)
  have w936 := hws' ⟨0, 936, 8, .lit 2⟩ (by simp)
  have w200 := hws' ⟨0, 200, 8, .lit v⟩ (by simp)
  have u0 := frame_usize hA hc hm w0 (by omega)
  have u8 := frame_usize hA hc hm w8 (by omega)
  have u16 := frame_usize hA hc hm w16 (by omega)
  have u24 := frame_usize hA hc hm w24 (by omega)
  have u928 := frame_usize hA hc hm w928 (by omega)
  have u936 := frame_usize hA hc hm w936 (by omega)
  have u200 := frame_usize hA hc hm w200 (by omega)
  rw [show (Sym.ptr 0 928).eval E = fr0 m0 + BitVec.ofNat 64 928 from hptr 928] at u0
  rw [show (Sym.ptr 0 200).eval E = fr0 m0 + BitVec.ofNat 64 200 from hptr 200] at u16
  have hrdi1 : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 88 := (hm.regs .rdi _ hrdi).trans (hptr 88)
  have hrdx1 : reg d1 .rdx = fr0 m0 + BitVec.ofNat 64 1416 := (hm.regs .rdx _ hrdx).trans (hptr 1416)
  have hrsi1 : reg d1 .rsi = (Kraken.label! tmplPair).toBitVec := hm.regs .rsi _ hrsi
  have hlit : ∀ x : Nat, x < 2 ^ 64 → ((Sym.lit x).eval E).toNat = x := fun x hx => by
    show (BitVec.ofNat 64 x).toNat = x
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  rw [hlit 2 (by norm_num)] at u936
  rw [hlit v hv] at u200
  have hoff : ∀ o j : Nat, off (fr0 m0 + BitVec.ofNat 64 o) j = fr0 m0 + BitVec.ofNat 64 (o + j) := fun o j => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨tos, town, tap⟩ := rod_rng hpre hSr hrt hrsp1 fmt_rod.1
  obtain ⟨ios, iown, iap⟩ := rod_rng hpre hSr hrt hrsp1 fmt_rod.2.1
  have hT := hpre.2.2.2.2.2.2.2.2.2.1 _ fmt_rod.1
  have hown := hpre.2.2.2.2.2.2.2.2.2.2.1 _ fmt_rod.1
  have hI := hpre.2.2.2.2.2.2.2.2.2.1 _ fmt_rod.2.1
  have hiown := hpre.2.2.2.2.2.2.2.2.2.2.1 _ fmt_rod.2.1
  have hrod := rod_leaf hpre hS hA hc hd hm hw (by rfl)
  obtain ⟨hmap, hreg⟩ := frame_res_ok hpre hSr hrt hrsp1 hk (o := 88) (by omega) (by omega)
  obtain ⟨hfc, hfr⟩ := fmt_consts hpre hSr hrt hrsp1 hk hrod (o := 88) (by omega)
  refine ⟨[(reg d1 .rdx, 32), (fr0 m0 + BitVec.ofNat 64 928, 16),
      ((Kraken.label! inL).toBitVec, "in".utf8ByteSize), (fr0 m0 + BitVec.ofNat 64 200, 8)], trivial,
    rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp1 hk hrt, hdf, ?_,
    ⟨fr0 m0 + BitVec.ofNat 64 928, (Kraken.label! inL).toBitVec, fr0 m0 + BitVec.ofNat 64 200, rfl, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, by rw [hrdi1]; exact hmap, by rw [hrdi1]; exact hreg, ?_,
    by rw [hrdx1]; exact frame_even hpre hS (by omega) (by omega), hfc, by rw [hrdi1]; exact hfr⟩
  · rw [hrsi1]
    exact BytesAt.rod hrod hT.1.1 fun i hi => rod_of_buf hpre hT.2 hown hi
  · rw [hrdx1]; exact u0
  · rw [hrdx1, hoff]; exact u8
  · rw [hrdx1, hoff]; exact u16
  · rw [hrdx1, hoff]; exact u24
  · exact u928
  · rw [hoff]; exact u936
  · exact BytesAt.rod hrod hI.1.1 fun i hi => rod_of_buf hpre hI.2 hiown hi
  · exact u200
  intro r hr
  rw [hrdi1]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [hrsi1]
    exact ⟨tos, town, tap 88 24 (by omega) (by omega)⟩
  · rw [hrdx1]
    obtain ⟨h1, h2⟩ := frame_rng hpre hSr hrt hrsp1 (o := 1416) (l := 32) (by omega) (by omega)
    exact ⟨h1, h2, frameA_apart hpre hS (by omega) (by omega) (by omega)⟩
  · obtain ⟨h1, h2⟩ := frame_rng hpre hSr hrt hrsp1 (o := 928) (l := 16) (by omega) (by omega)
    exact ⟨h1, h2, frameA_apart hpre hS (by omega) (by omega) (by omega)⟩
  · have e : "in".toUTF8.toList.length = "in".utf8ByteSize := String.length_toList_toUTF8 _
    dsimp only at ios iown iap ⊢
    rw [e] at ios iown iap
    exact ⟨ios, iown, iap 88 24 (by omega) (by omega)⟩
  · obtain ⟨h1, h2⟩ := frame_rng hpre hSr hrt hrsp1 (o := 200) (l := 8) (by omega) (by omega)
    exact ⟨h1, h2, frameA_apart hpre hS (by omega) (by omega) (by omega)⟩

/-! ## The steps -/

omit [Host] in
/-- The checks of `chkFmt`, unpacked. -/
theorem chkFmt_spec {A B : Cut2} {res rdx : Nat} {tl : Label} {ws : List Write} (h : chkFmt A B res rdx tl ws = true) :
    Std0 A = true ∧ Std0 B = true ∧ DirtyG A = true ∧ LabsOk A = true ∧ BornG A = true ∧
      A.rs.take 10 = rsGb false ∧ B.rs = A.rs ∧ B.aliases = [] ∧ B.bounds = alignedG ∧ A.born = [6, 53] ∧
      A.rs[53]? = some (104, 3288) ∧ A.rs.length ≤ 54 ∧ (⟨0, 1176, 8, .lit 137⟩ : Write) ∈ A.words ∧
      (⟨0, 1184, 8, .ptr 53 0⟩ : Write) ∈ A.words ∧ ∃ S0, run code jt cutsA A.i A.S =
        some [⟨[], S0, .call fmtL B.i⟩] ∧ A.ret = B.i ∧ callOk2 [] [] [] A B A.rs.length S0 [(0, 0, 2064)]
            [(0, res, res + 24)] [] = true ∧
        (A.dirty ++ [(0, 0, 2064)] ++ [(0, res, res + 24)]).all (coveredP [] (exOf [] []) A B A.rs.length) = true ∧
        S0.reg .rsp = some (.ptr 0 0) ∧ S0.reg .rdi = some (.ptr 0 res) ∧ S0.reg .rsi = some (.label tl) ∧
        S0.reg .rdx = some (.ptr 0 rdx) ∧ ws.all (hasWord A S0) = true ∧
        ((rA 0 cbP).recs.all fun q => untouched S0 0 q.1 q.2) = true := by
  unfold chkFmt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_⟩
  split at h
  case h_2 => cases h
  rename_i S0 i hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨S0, hw, h⟩

omit [Host] in
/-- The checks of `chkPush`, unpacked. -/
theorem chkPush_spec {A B : Cut2} {n o : Nat} (h : chkPush A B n o = true) :
    Std0 A = true ∧ Std0 B = true ∧ LabsOk A = true ∧ A.rs.take 10 = rsGb false ∧ B.rs.take 10 = rsGb false ∧
      B.aliases = [] ∧ B.bounds = alignedG ∧ A.born = [6, 53] ∧ A.rs[53]? = some (104, 3288) ∧ A.rs.length ≤ 54 ∧
      (⟨0, 1176, 8, .lit 137⟩ : Write) ∈ A.words ∧ (⟨0, 1184, 8, .ptr 53 0⟩ : Write) ∈ A.words ∧
      ∃ S0, run code jt cutsA A.i A.S = some [⟨[], S0, .at B.i⟩] ∧
        edgeOk2 [] A B B.rs.length S0 [(0, 0, 2064), (53, 24 * n, 24 * n + 24)] = true ∧
        (A.dirty ++ [(0, 0, 2064), (53, 24 * n, 24 * n + 24)]).all (coveredP [] [] A B 10) = true ∧
        copied S0 53 (24 * n) 0 o 3 = true ∧ ((rA 0 cbP).recs.all fun q => untouched S0 0 q.1 q.2) = true := by
  unfold chkPush at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  split at h
  case h_2 => cases h
  rename_i S0 i hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨S0, hw, h⟩

omit [Host] in
theorem cbP_rec_o {n o : Nat} (ho : o + 24 ≤ 432 ∨ 456 ≤ o ∧ o + 24 ≤ 1176 ∨ 1192 ≤ o) :
    ∀ q ∈ (rA n cbP).recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1 := by
  intro q hq
  simp only [rA_recs, cbP, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> dsimp only <;> omega

/-- **A `format!("out_{}", v)` step**, from a cut `A` to `B`: the result pending at the frame's 1416. -/
theorem fmt_call_lit (hp : Placed code k) (hfmt : FormatSpecI rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {A B : Cut2} {tl : Label} {p : String} {v n : Nat} (hc : chkLit A B tl v = true)
    (htl : (tl, (FmtShape.lit p).template) ∈ tablesRodataI) (hok : (FmtShape.lit p).Ok) (hv : v < 2 ^ 64)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A (fun g d => AFacts rt σ0 m0 (rA n cbP) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (fun g d => AFacts rt σ0 m0 (rA n (cbP ++ [(1416, p ++ displayUsize v)])) [] g d ∧ True) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hA0, hB0, hd, hlO, hbn, hr10, hBr, hBal, hBb, hborn, h53, h54, hw1, hw2, S0, hw, hret, hok2, hcv, hrsp, hrdi,
    hrsi, hrdx, hws, hun⟩ := chkFmt_spec hc
  rw [rA_recs_n 0 n] at hun
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) hw ⟨by show _ = _; rw [← hret]; rfl, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hF : AFacts rt σ0 m0 (rA n cbP) [] g st1.data :=
    AFacts.leafKeep hpre hS hA hA0 hm (callOk2_within hok2) (fun h => .inl h) hun (cbP_recs n)
  obtain ⟨hs1, hs2⟩ := cols_same hA hA0 hm hun
  have h53e := region_of (k := k) (g := g) (d := st.data) h53
  exact a_fmt hfmt hSr hpre hA0 hB0 hr10 hBr hlO hBal hBb hbn hA hm hpc hF
    (fun s hat => born53 (by rw [hborn]; simp) hr10 h53 rfl (cols_of hA hA0 h53e hw1 hw2 hs1 hs2 rfl hat) (no54 h54))
    (by omega) hok2 hcv hrsp hrdi (cbP_rec_o (by omega)) (cbP_recs n) (sh := .lit p) (v := v)
    fun σ hrt => fmt_lit_pre hpre hSr hA hA0 hd hm (callOk2_within hok2) hrsp hF.1 hrt htl hok hv hrdi hrsi hrdx hws

/-- **A `format!("{}_{}", "in", v)` step**, from a cut `A` to `B`: the result pending at the frame's 88. -/
theorem fmt_call_pair (hp : Placed code k) (hfmt : FormatSpecI rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {A B : Cut2} {v n : Nat} (hc : chkPair A B v = true) (hv : v < 2 ^ 64)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A (fun g d => AFacts rt σ0 m0 (rA n cbP) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (fun g d => AFacts rt σ0 m0 (rA n (cbP ++ [(88, "in" ++ "_" ++ displayUsize v)])) [] g d ∧ True) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hA0, hB0, hd, hlO, hbn, hr10, hBr, hBal, hBb, hborn, h53, h54, hw1, hw2, S0, hw, hret, hok2, hcv, hrsp, hrdi,
    hrsi, hrdx, hws, hun⟩ := chkFmt_spec hc
  rw [rA_recs_n 0 n] at hun
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) hw ⟨by show _ = _; rw [← hret]; rfl, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hF : AFacts rt σ0 m0 (rA n cbP) [] g st1.data :=
    AFacts.leafKeep hpre hS hA hA0 hm (callOk2_within hok2) (fun h => .inl h) hun (cbP_recs n)
  obtain ⟨hs1, hs2⟩ := cols_same hA hA0 hm hun
  have h53e := region_of (k := k) (g := g) (d := st.data) h53
  exact a_fmt hfmt hSr hpre hA0 hB0 hr10 hBr hlO hBal hBb hbn hA hm hpc hF
    (fun s hat => born53 (by rw [hborn]; simp) hr10 h53 rfl (cols_of hA hA0 h53e hw1 hw2 hs1 hs2 rfl hat) (no54 h54))
    (by omega) hok2 hcv hrsp hrdi (cbP_rec_o (by omega)) (cbP_recs n) (sh := .pair "in") (v := v)
    fun σ hrt => fmt_pair_pre hpre hSr hA hA0 hd hm (callOk2_within hok2) hrsp hF.1 hrt hv hrdi hrsi hrdx hws

/-- **The push of a `format!` result**, from a cut `A` to `B`: the `String` pending at the frame's `o` into slot
`n`, `keccakColumnsRs`' name `n`. -/
theorem fmt_push_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {A B : Cut2} {n o : Nat}
    (hc : chkPush A B n o = true) (hn : n < 137) (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064) {x : String}
    (hx : keccakColumnsRs.getD n "" = x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A (fun g d => AFacts rt σ0 m0 (rA n (cbP ++ [(o, x)])) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B
      (fun g d => AFacts rt σ0 m0 (rA (n + 1) cbP) [] g d ∧ True) g' st') st := by
  obtain ⟨hA0, hB0, hlO, hr10, hBr10, hBal, hBb, hborn, h53, h54, hw1, hw2, S0, hw, hok, hcv, hcp, hun⟩ :=
    chkPush_spec hc
  rw [rA_recs_n 0 (n + 1)] at hun
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) hw ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E0 := A.envAt k g st.data
  have h53e : E0.regions[53]? = some (g 104, 3288) := region_of h53
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hF := hA.p.1
  have hcol : ∀ s, AAt (rA n (cbP ++ [(o, x)])) st.data.dmem (fr0 m0) s → s.cols = ⟨137, g 104⟩ := fun s hat =>
    cols_of hA hA0 h53e hw1 hw2 (fun _ _ => rfl) (fun _ _ => rfl) rfl hat
  -- the slot's 24 bytes: those of the pending `String`
  have hsame : Same st.data.dmem st1.data.dmem (fr0 m0 + BitVec.ofNat 64 o) (g 104 + BitVec.ofNat 64 (24 * n)) 24 := by
    have := copy_same hm h53e (od := 24 * n) (w := 3) (by omega) hcp (fun i hi => by
      rw [Env.base_eq hb0, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hA.kept.getRt (frame_mine hpre hS (by omega)).not_own0 (frame_mine hpre hS (by omega)).1)
    rwa [Env.base_eq hb0] at this
  have hF1 : AFacts rt σ0 m0 (rA (n + 1) cbP) [] g st1.data := by
    refine a_push (r := rA n (cbP ++ [(o, x)])) (n := n) (m := 1) (pad' := []) hpre hS hA hF hA0 h53e hcol rfl rfl hn
      hm (edgeOk2_within hok) hun (cbP_recs (n + 1)) fun s hat hag => ?_
    have hl : s.pend.length = 2 := hat.2.1
    rcases hps : s.pend with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, rest⟩⟩⟩
    · rw [hps] at hl; cases hl
    · rw [hps] at hl; cases hl
    rotate_left
    · rw [hps] at hl; simp at hl
    have hstr := hat.2.2.1 1 (by simp) (by rw [hl]; decide)
    simp only [hps] at hstr
    refine ⟨p1, ?_, ?_⟩
    · rw [hx]
      refine hstr.move (hsame) (hag.mono fun y hy => ?_)
      simp only [hps, List.mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact .inr (.inr hy)
    · exact List.perm_iff_count.mpr fun a => by
        simp only [rA_blocks, hps, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.take_succ_cons, List.take_zero, List.count_append, List.nil_append]
        omega
  have hbd := alignedG_ok (k := k) (d := st1.data) (g := g) hpre hS hB0 hBr10 (base0 hA hA0).1
    (g46_label hA hlO hr10)
  exact .done _ ⟨g, a_edge (A := A) (B := B) (p := B.rs.length) (le_refl _) hBal hA hF
    (fun s hat => born53 (by rw [hborn]; simp) hr10 h53 rfl (hcol s hat) (no54 h54)) hm hpc hok hcv
    (by rw [hBb]; exact hbd) (P := fun g' d => AFacts rt σ0 m0 (rA (n + 1) cbP) [] g' d ∧ True) ⟨hF1, trivial⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
