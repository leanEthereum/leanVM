module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec

/-!
# `tables`' phase D: `flushes_arith`

`flushes_arith(opcode, multiply)` writes a new `Flushes` at the frame's `fo` (`g_flushesArith`): from a cut of G
whose records have no `Flushes`, to one whose records have `flushesArithRs opcode multiply` there, its blocks the
call's new ones. Its precondition (`flushesArithPre_of`) reads `ARITH_COLUMNS`' and `TOWER_LANES`' tables of
references, the entry's (`refTable_callee`), and the constants the `Flushes` builders read (`flushesConsts_of`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- **A table of references of the entry, for a callee** entered at the frame's base: as `TablesPreI` has it, none
of it the runtime's. -/
theorem refTable_callee (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {l : Label} {refs : List (Label × Nat)}
    (h : RefTableAt σ0 S l refs m0) : RefTableAt σ Sr l refs d1 := by
  obtain ⟨hbuf, hal, hown, hw⟩ := h
  obtain ⟨hmap, hoff, hown', -⟩ := ro_of_buf hpre hSr hrt hrsp hk0 hbuf hown
  have hu : ∀ o, o + 8 ≤ 16 * refs.length → ∀ {v : Nat}, UsizeAt m0.dmem (off (Kraken.label! l).toBitVec o) v →
      UsizeAt d1.dmem (off (Kraken.label! l).toBitVec o) v := fun o ho v hv =>
    ⟨hv.1, BytesAt.rod hrod hv.2 fun j hj => by
      rw [off, addr_add]
      have hl8 : ∀ w, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun _ => rfl
      rw [hl8] at hj
      exact rod_of_buf hpre hbuf hown (by omega)⟩
  exact ⟨⟨hmap, hoff.1, hoff.2⟩, hal, hown', fun i hi =>
    ⟨hu _ (by omega) (hw i hi).1, hu _ (by omega) (hw i hi).2⟩⟩

/-- **The constants a `Flushes` builder reads, for a callee** entered at the frame's base: `E::ONE`, `E::GEN` and
the tables of `FlushesConstsAt`, apart from the frame's ranges `ws` and the new blocks `bs`. -/
theorem flushesConsts_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a)
    {ws : List (Nat × Nat)} (hw : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064) {bs : List (BitVec 64 × Nat)}
    (hbs : ∀ x ∈ bs, NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2) :
    FlushesConstsAt σ Sr (frameAreas m0 ws ++ bs) d1 := by
  have hS : 2064 ≤ S := by omega
  have hT1 : Statement.TablesAt m0 S (clmulRodata ++ squareRodata) := hpre.2.2.2.2.2.2.2.1
  have hO1 := hpre.2.2.2.2.2.2.2.2.1
  have hT2 : Statement.TablesAt m0 S (stateDerivedRodata ++ flushesRodata) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  have hO2 : ∀ t ∈ stateDerivedRodata ++ flushesRodata, ∀ i < t.2.length,
      ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  obtain ⟨hT1', hO1'⟩ := tables_callee hpre hSr hrt hrsp hrod hT1 hO1
  obtain ⟨hT2', hO2'⟩ := tables_callee hpre hSr hrt hrsp hrod hT2 hO2
  have hc := consts_callee hpre hSr hrt hrsp hrod (ws := ws) fun w hw' => by have := hw w hw'; omega
  have harea : ∀ r ∈ frameAreas m0 ws, ∃ o, 8 ≤ o ∧ o + r.2 ≤ 2064 ∧ r = (fr0 m0 + BitVec.ofNat 64 o, r.2) :=
    fun r hr => by
      unfold frameAreas at hr
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
      obtain ⟨h1, h2⟩ := hw w hw'
      exact ⟨w.1, h1, h2, rfl⟩
  have hapT : ∀ {L : List (Label × List UInt8)}, Statement.TablesAt m0 S L →
      (∀ t ∈ L, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i)) → (∀ t ∈ L, 0 < t.2.length) →
      ∀ t ∈ L, ∀ b ∈ frameAreas m0 ws ++ bs, Apart b.1 b.2 (Kraken.label! t.1).toBitVec t.2.length :=
    fun hT hO hp t ht b hb => by
      obtain ⟨-, hmap, hnw, hap⟩ := hT t ht
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨o, h8, ho, he⟩ := harea b hb
        rw [he]
        exact apart_symm (apart_frame_off hpre hS ⟨hnw, hap⟩ (by omega) (by omega))
      · exact apart_symm (newBlk_apart_entry (hbs b hb).1 (hbs b hb).2 (hp t ht) hmap (hO t ht))
  have hsub : ∀ ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata], ∀ t ∈ ts,
      t ∈ clmulRodata ++ squareRodata ∨ t ∈ stateDerivedRodata ++ flushesRodata := fun ts hts t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl | rfl | rfl
    · exact .inl (List.mem_append_left _ ht)
    · exact .inl (List.mem_append_right _ ht)
    · exact .inr (List.mem_append_left _ ht)
    · exact .inr (List.mem_append_right _ ht)
  refine ⟨fun c hc' => ?_, fun ts hts => ⟨fun t ht => (hsub ts hts t ht).elim (hT1' t) (hT2' t),
    fun b hb t ht => ?_, fun t ht => (hsub ts hts t ht).elim (hO1' t) (hO2' t)⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc c hc'
    obtain ⟨hes, -, -, hown⟩ := hpre.2.2.2.2.2.2.1 c hc'
    refine ⟨h1, h2, fun r hr => ?_, h4⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h3 r hr
    · exact newBlk_apart_entry (hbs r hr).1 (hbs r hr).2 (l := 24) (by decide)
        (fun i hi => esAt_mapped hes i (by simpa using hi)) hown
  · rcases hsub ts hts t ht with h | h
    · exact hapT hT1 hO1 rodata_pos t h b hb
    · exact hapT hT2 hO2 rodataF_pos t h b hb

/-- **`flushes_arith`'s precondition** at a callee entered at the frame's base, its result the frame's 48 bytes at
`fo`. -/
theorem flushesArithPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {fo : Nat} (h8 : 8 ≤ fo)
    (hfo : fo + 48 ≤ 2064) (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 fo) {mul : Bool}
    (hrdx : (reg d1 .rdx).toNat % 256 = mul.toNat) : FlushesArithPre rt Sr σ mul d1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h16, hret⟩ := ret_callee hpre hS hrt hrsp
  obtain ⟨hT, hTo, hRc, hRt⟩ := arithRod hpre
  obtain ⟨hT', hTo'⟩ := tables_callee hpre hSr hrt hrsp hrod hT hTo
  have hc : FlushesConstsAt σ Sr (frameAreas m0 [(fo, 48)] ++ []) d1 :=
    flushesConsts_of hpre hSr hrt hrsp hrod (ws := [(fo, 48)]) (by simp; omega) (bs := []) (by simp)
  rw [List.append_nil, show frameAreas m0 [(fo, 48)] = [(fr0 m0 + BitVec.ofNat 64 fo, 48)] from rfl, ← hrdi] at hc
  refine ⟨⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, h16, hret⟩, hrdx, fun i hi => ?_,
    by rw [hrdi]; exact frame_regions hpre hSr hrt hrsp h8 hfo, hc, hT', fun t ht => ?_, hTo',
    refTable_callee hpre hSr hrt hrsp hk0 hrod hRc, refTable_callee hpre hSr hrt hrsp hk0 hrod hRt⟩
  · rw [hrdi, addr_add]
    exact (frame_mine hpre hS (by omega)).getRt hk0
  · obtain ⟨-, -, hnw, hap⟩ := hT t ht
    rw [hrdi]
    exact apart_symm (apart_frame_off hpre hS ⟨hnw, hap⟩ (by omega) (by omega))

omit [Host] in
/-- G's blocks with a new `Flushes`: those of the records without it, then the `Flushes`'. -/
theorem blocks_fl {r : GRecs} (hfl : r.fl = none) (f : FlushesRs) (s : GShape) (sh : FlushesShape) :
    (GShape.blocks { r with fl := some f } { s with fl := sh }).Perm (sh.blocks ++ ([] ++ s.blocks r)) := by
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [GShape.blocks, hfl, List.count_append, Option.isSome_some, Option.isSome_none, ite_true,
    Bool.false_eq_true, ite_false, List.nil_append, List.append_nil]
  omega

/-- **`flushes_arith(opcode, multiply)`**, from a cut `A` of G to `B`: the records `r`, without a `Flushes`, get
`flushesArithRs opcode multiply` at the frame's `r.fo`, the call's new blocks its own; the other records kept. -/
theorem g_flushesArith (hfa : FlushesArithSpec rt Sr) (hSr : flushesArithStack Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {buf : Bool}
    (hAr : A.rs.take 10 = rsGb buf) (hBr : B.rs = A.rs.take 10) (hAl : LabsOk A = true) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) (hbn : BornG A = true) {P0 : (Nat → BitVec 64) → MachineData → Prop} {n : Nat}
    {r : GRecs} (hfl : r.fl = none) (h8 : 8 ≤ r.fo) (hfo : r.fo + 48 ≤ 2064) {op : Nat} {mul : Bool}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A P0 g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call flushesArithLabel B.i))
    (hF : GFacts rt σ0 m0 n r [] g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (fr0 m0) s → ∀ j ∈ A.born, ∀ b sz, (A.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions ([] ++ (r.rb g ++ ([] ++ s.blocks r))) (b + BitVec.ofNat 64 i))
    (hrod : ∀ a, Rod σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B 10 Sy lim [(0, r.fo, r.fo + 48)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, r.fo, r.fo + 48)]).all (coveredP [] (exOf [] []) A B 10) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 r.fo))
    (hrsi : (reg st1.data .rsi).toNat = op) (hrdx : (reg st1.data .rdx).toNat % 256 = mul.toNat)
    (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ r.fo ∨ r.fo + 48 ≤ q.1) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) →
      gC [] [] [] (A.envAt k g st.data) d2 j = g j := by exact fun _ _ _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 B
      (GFacts rt σ0 m0 n { r with fl := some (flushesArithRs op mul) } []) g' st2) st1 := by
  have hS : 2064 ≤ S := by unfold flushesArithStack at hSr; omega
  have hb0 := frame_region (d := st.data) hA hA0
  have hrdi1 : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 r.fo := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((r.fo : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  refine Eventually.mono (g_callG (Sr := flushesArithStack Sr) (l := flushesArithLabel) (B := B) (σs := [])
    (res := []) (padF := fun _ => []) (r := r) (rk := r) (r' := { r with fl := some (flushesArithRs op mul) })
    (ws := [(r.fo, 48)]) (Pc := fun σ _ => FlushesArithPre rt (flushesArithStack Sr) σ mul)
    (Qc := fun σ _ => FlushesArithPost rt (flushesArithStack Sr) σ mul)
    (fun σ _ => hfa _ σ mul le_rfl) hSr hpre hA0 hB0 hAr (le_refl _) hBr hAl hBal hBb hbn hA hm hpc hF
    (by simp; omega) hok hcv hrsp (fun q hq w hw => by rw [List.mem_singleton.mp hw]; exact hrec q hq) hrec2 hg
    (fun _ => rfl) (fun σ s hrt _ _ _ hrsp hk0 hdf =>
      flushesArithPre_of hpre hSr hrt hrsp hk0 hdf hrod h8 hfo hrdi1 hrdx)
    (fun s hat => ⟨s, [], [], hat, by simp, hbl s hat, fun σ d2 hq => ?_⟩) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  obtain ⟨σ', sh, hpost, hflA, hcap, hNB, hno, hdf2, hhk⟩ := hq
  rw [hrsi] at hflA
  refine ⟨σ', sh.blocks, _, hpost.give _, fun a h => .inl
      ⟨(r.fo, 48), List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩,
    fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
    ⟨[], sh.blocks, [], ⟨σ.live, .refl _, hNB.2.2⟩, .refl _, by rw [List.append_nil]⟩,
    fun b hb i hi => ((hNB.1 b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim), hdf2, hhk, fun _ hat2 => ?_⟩
  refine ⟨{ s with fl := sh }, ⟨hat2.1, hat2.2.1, fun f hf => ?_, hat2.2.2.2.1, hat2.2.2.2.2⟩, blocks_fl hfl _ s sh⟩
  obtain rfl := (Option.some.inj hf).symm
  refine ⟨?_, hcap⟩
  show FlushesAt d2.dmem (off (fr0 m0) r.fo) _ sh
  rw [off, ← hrdi1]
  exact hflA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
