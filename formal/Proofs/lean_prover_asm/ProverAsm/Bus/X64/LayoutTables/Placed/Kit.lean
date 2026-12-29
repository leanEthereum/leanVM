module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Entry
public import ProverAsm.Bus.X64.LayoutTables.Placed.RecsX
public import ProverAsm.Bus.X64.LayoutTables.Placed.Model
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public import ProverAsm.Bus.X64.LayoutTables.Recs.New
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees

/-!
# `placed`: the steps every cut shares

The records (`rP`: forms only), the fact carried besides them (`XR`: the form at the frame's `o` of an occupied tree,
once a write has reached the limb), and the steps: a leaf that keeps or moves the records (`leafX`), then an edge
(`p_edge`). `E::ONE`, `E::GEN` and the tables for a
callee from `KeccakPlacedPre` (`consts0`, `tables0`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise movedOk knownCp)

set_option Elab.async false

@[expose] public section

/-- The records: the forms `fs` on the frame, those at `hz` of height `0`. -/
abbrev rP (fs : List (Nat × FormRs)) (hz : List Nat := []) : GRecs := { ts := [], fs := fs, hz := hz, buf := false }

/-- **The fact besides the records**: once `b` (a write has reached the limb), the form at the frame's `o` is an
occupied tree's or of height `0`. -/
def XR (m0 : MachineData) (b : Prop) (o : Nat) (d : MachineData) : Prop := b → RecOK d.dmem (off (frB 384 m0) o)

/-- `RecOK` with the same bytes. -/
theorem RecOK.of_eq {d d' : DataMem} {a : BitVec 64} (h : ∀ x, d'.get? x = d.get? x) (hr : RecOK d a) :
    RecOK d' a := by
  have hs : ∀ (b : BitVec 64) n, Same d d' b b n := fun b n i _ => h _
  rcases hr with hh | ⟨f, n, hf, ho⟩
  · exact .inl (Tables.HeightsAt.move_one hh (hs a 24))
  · exact RecOK.move (Or.inr ⟨f, n, hf, ho⟩) hf (hs a 24) fun x _ => h x

theorem XR.of_eq {m0 d d' : MachineData} {b : Prop} {o : Nat} (h : ∀ x, d'.dmem.get? x = d.dmem.get? x)
    (hx : XR m0 b o d) : XR m0 b o d' := fun hb => (hx hb).of_eq h

/-- More blocks hold a cut's regions from `N` on. -/
theorem blkIn_mono' [Kraken.Labels] {N : Nat} {c : Cut2} {g : Nat → BitVec 64} {L L' : List (BitVec 64 × Nat)}
    (h : BlkIn N c g L) (hL : ∀ x ∈ L, x ∈ L') : BlkIn N c g L' := fun j hj b sz hb =>
  ⟨(h j hj b sz hb).1, fun i hi => by
    obtain ⟨x, hx, hxa⟩ := (h j hj b sz hb).2 i hi
    exact ⟨x, hL x hx, hxa⟩⟩

/-- The writes of a leaf that writes nothing leave every byte. -/
theorem same_of_nil [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState}
    {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) (hw : writesWithin Sy [] = true) :
    ∀ x, d1.dmem.get? x = st.data.dmem.get? x := fun x =>
  hm.sameOutside_within hA.wf hw x fun ⟨_, hq, _⟩ => nomatch hq

/-- **A record's 24 bytes left alone, copied or stored again** by a leaf (`movedRe`). -/
theorem same_movedRe [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H c P g st rel) {Sy : SState}
    {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {fr : BitVec 64} {nf : Nat}
    (hb0 : (c.envAt k g st.data).regions[0]? = some (fr, nf)) {os od : Nat} (h1 : os + 24 ≤ nf) (h2 : od + 24 ≤ nf)
    (hok : movedRe c Sy os od = true) :
    Same st.data.dmem d1.dmem (fr + BitVec.ofNat 64 os) (fr + BitVec.ofNat 64 od) 24 := by
  simp only [movedRe, movedOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with (⟨he, hu⟩ | hcp) | hkn
  · rw [← he]
    exact untouched_same hm hb0 (by omega) hu
  · have hmap : Mapped (c.envAt k g st.data).mem0
        ((c.envAt k g st.data).base 0 + BitVec.ofNat 64 os) (8 * 3) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have hs := copy_same hm hb0 (od := od) (by omega) hcp hmap
    rw [Env.base_eq hb0] at hs
    exact hs
  · exact knownCp_re hA hm hb0 (by omega) (by omega) hkn

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 d1 : MachineData}

/-! ## What `KeccakPlacedPre` gives a callee -/

/-- **`E::ONE` and `E::GEN`** at the entry, none of them the frame's runtime's (`σB`). -/
theorem consts0 (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    ConstsAt (σB σ0 (formBlocks tb)) S [] [(oneLabel, eNew 1 0 0), (genLabel, eGen)] m0 := by
  intro c hc
  obtain ⟨hes, hoff, hap, hown⟩ := h.2.2.2.2.2.2.2.2.2.2.2.1 c hc
  refine ⟨hes, hoff, nofun, fun i hi ho => ho.elim (hown i hi) fun ⟨b, hb, hin⟩ => ?_⟩
  exact Tables.apart_ne (x := ((Kraken.Labels.label! c.1).toBitVec, 24)) (y := b) (hap b (by simp [hb])) hoff.1
    ((tb_facts h).1 b hb).2 (by rw [off]; exact inRange_add hi) hin

/-- **The tables** at the entry, none of them the frame's runtime's (`σB`). -/
theorem tables0 (h : KeccakPlacedPre rt S σ0 place fb tb m0) {ts : List (Label × List UInt8)}
    (hts : ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata]) :
    Statement.TablesAt m0 S ts ∧
      ∀ t ∈ ts, ∀ i < t.2.length, ¬(σB σ0 (formBlocks tb)).own (off (Kraken.label! t.1).toBitVec i) := by
  obtain ⟨hT, hA, hown⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2 ts hts
  refine ⟨hT, fun t ht i hi ho => ho.elim (hown t ht i hi) fun ⟨b, hb, hin⟩ => ?_⟩
  obtain ⟨-, -, hnw, -⟩ := hT t ht
  have hap := hA b (by simp [hb]) t ht
  exact Tables.apart_ne (x := ((Kraken.label! t.1).toBitVec, t.2.length)) (y := b)
    (by unfold Apart at hap ⊢; simp only at hap ⊢; omega) hnw ((tb_facts h).1 b hb).2
    (by rw [off]; exact inRange_add hi) hin

omit [Host] in
theorem clmul_pos : ∀ t ∈ clmulRodata, 0 < t.2.length := by decide +kernel

omit [Host] in
theorem square_pos : ∀ t ∈ squareRodata, 0 < t.2.length := by decide +kernel

/-- **`add`'s precondition** at a callee entered at the frame's base: the result the frame's 24 bytes at `od`, the
two forms its 24 bytes at `os` (`f`, sorted) and `ox` (`f2`), their trees new, live and pairwise apart. -/
theorem formAddPreP (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hC : Ctx 384 S [] (σB σ0 (formBlocks tb)) m0)
    (hSr : Sr + 384 ≤ S) (hrt : RtOk rt (σB σ0 (formBlocks tb)) m0 σ d1) (hrsp : rspOf d1 = frB 384 m0)
    (hk0 : KeptRel (rtRel (σB σ0 (formBlocks tb)).own) m0.dmem d1.dmem) (hkm : KeptMine (σB σ0 (formBlocks tb)) S m0 d1)
        (hdf : d1.df = false)
    {od os ox : Nat}
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 392 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB 384 m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = frB 384 m0 + BitVec.ofNat 64 os)
    (hrdx : reg d1 .rdx = frB 384 m0 + BitVec.ofNat 64 ox) {f f2 : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (frB 384 m0 + BitVec.ofNat 64 os) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (frB 384 m0 + BitVec.ofNat 64 ox) f2 tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk (σB σ0 (formBlocks tb)) m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    FormAddPre rt Sr σ f f2 tf tg d1 := by
  have hpos : ∀ x ∈ formBlocks tf ++ formBlocks tg, 0 < x.2 := fun x hx =>
    (List.mem_append.mp hx).elim Tables.formBlocks_pos Tables.formBlocks_pos
  have hnb : ∀ x ∈ formBlocks tf ++ formBlocks tg,
      x ∈ σ.live ∧ NewBlk (σB σ0 (formBlocks tb)) m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2, hpos x hx⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC hSr hrsp hrt hk0 hw hwp hnb (Kept.refl _) hbp
  have hws : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 0 < w.2 ∧ w.1 + w.2 ≤ 384 + 8 := fun w hw' =>
    ⟨(hw w hw').2.2, (hw w hw').2.1⟩
  have hbn : ∀ x ∈ formBlocks tf ++ formBlocks tg, NewBlk (σB σ0 (formBlocks tb)) m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => (hnb x hx).2
  have hR := callee_rtPre_rt hC hSr hrsp hk0 hrt
  obtain ⟨h16, -⟩ := ret_callee hC h.1.2.2.1 (by decide) hrt hrsp
  have hc := consts_callee hC hSr hrsp hrt hkm (consts0 h) hws hbn
  have hrs : [(reg d1 .rdi, 24), (reg d1 .rsi, 24), (reg d1 .rdx, 24)] =
      frameAreas 384 m0 [(od, 24), (os, 24), (ox, 24)] := by
    simp only [frameAreas, List.map_cons, List.map_nil, hrdi, hrsi, hrdx]
  unfold FormAddPre
  rw [hrs, show reg d1 .rsi = _ from hrsi, show reg d1 .rdx = _ from hrdx]
  refine ⟨hR, hdf, h16, hf, hfs, hg, hA3, hA1, hA2, hA4, fun c hc' => ?_, fun ts hts => ?_⟩
  · exact hc c (by simp only [List.mem_singleton] at hc'; simp [hc'])
  · have hp : ∀ t ∈ ts, 0 < t.2.length := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
      rcases hts with rfl | rfl
      exacts [clmul_pos, square_pos]
    have h0 := tables0 h (ts := ts) (by simp at hts ⊢; tauto)
    exact tables_callee hC hSr hrsp hrt hkm h0.1 h0.2 hp hws hbn

/-- **`add_scaled`'s precondition** at a callee entered at the frame's base: `self` the frame's 24 bytes at `od`
(`f`, sorted), `other` its 24 bytes at `ox` (`f2`), their trees new, live and pairwise apart. -/
theorem addScaledPreP (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hC : Ctx 384 S [] (σB σ0 (formBlocks tb)) m0)
    (hSr : Sr + 384 ≤ S) (hrt : RtOk rt (σB σ0 (formBlocks tb)) m0 σ d1) (hrsp : rspOf d1 = frB 384 m0)
    (hk0 : KeptRel (rtRel (σB σ0 (formBlocks tb)).own) m0.dmem d1.dmem) (hkm : KeptMine (σB σ0 (formBlocks tb)) S m0 d1)
        (hdf : d1.df = false)
    {od ox : Nat} (hw : ∀ w ∈ [(od, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 392 ∧ 0 < w.2)
    (hwp : [(od, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB 384 m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = frB 384 m0 + BitVec.ofNat 64 ox)
    {f f2 : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (frB 384 m0 + BitVec.ofNat 64 od) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (frB 384 m0 + BitVec.ofNat 64 ox) f2 tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk (σB σ0 (formBlocks tb)) m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    AddScaledPre rt Sr σ f f2 tf tg d1 := by
  have hpos : ∀ x ∈ formBlocks tf ++ formBlocks tg, 0 < x.2 := fun x hx =>
    (List.mem_append.mp hx).elim Tables.formBlocks_pos Tables.formBlocks_pos
  have hnb : ∀ x ∈ formBlocks tf ++ formBlocks tg,
      x ∈ σ.live ∧ NewBlk (σB σ0 (formBlocks tb)) m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2, hpos x hx⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC hSr hrsp hrt hk0 hw hwp hnb (Kept.refl _) hbp
  have hnbf : ∀ x ∈ formBlocks tf, NewBlk (σB σ0 (formBlocks tb)) m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx =>
    (hnb x (List.mem_append_left _ hx)).2
  have hwd : ∀ w ∈ [(od, 24)], 0 < w.2 ∧ w.1 + w.2 ≤ 384 + 8 := fun w hw' => by
    rw [List.mem_singleton] at hw'
    subst hw'
    exact ⟨(hw _ List.mem_cons_self).2.2, (hw _ List.mem_cons_self).2.1⟩
  have hR := callee_rtPre_rt hC hSr hrsp hk0 hrt
  obtain ⟨h16, -⟩ := ret_callee hC h.1.2.2.1 (by decide) hrt hrsp
  have hc := consts_callee hC hSr hrsp hrt hkm (consts0 h) hwd hnbf
  have hrs : [(reg d1 .rdi, 24), (reg d1 .rsi, 24)] = frameAreas 384 m0 [(od, 24), (ox, 24)] := by
    simp only [frameAreas, List.map_cons, List.map_nil, hrdi, hrsi]
  have hrd : (reg d1 .rdi, 24) :: formBlocks tf = frameAreas 384 m0 [(od, 24)] ++ formBlocks tf := by
    simp only [frameAreas, List.map_cons, List.map_nil, hrdi, List.singleton_append]
  unfold AddScaledPre
  rw [hrs, hrd, show reg d1 .rdi = _ from hrdi, show reg d1 .rsi = _ from hrsi]
  refine ⟨hR, hdf, h16, hf, hfs, hg, hA3, fun r hr => (hA1 r hr).1, (hA1 _ List.mem_cons_self).2, hA2, hA4,
    fun c hc' => ?_, fun ts hts => ?_⟩
  · exact hc c (by simp only [List.mem_singleton] at hc'; simp [hc'])
  · have hp : ∀ t ∈ ts, 0 < t.2.length := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
      rcases hts with rfl | rfl
      exacts [clmul_pos, square_pos]
    have h0 := tables0 h (ts := ts) (by simp at hts ⊢; tauto)
    exact tables_callee hC hSr hrsp hrt hkm h0.1 h0.2 hp hwd hnbf

/-! ## A leaf -/

/-- **A leaf that keeps or moves the records** (`Held.leafRe`), the fact `XR` moving with the first record. -/
theorem leafX (hC : Ctx 384 S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : At2 k m0 384 (Out 384 [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 384 P r pad g st.data) {b : Prop} {o : Nat} {f0 : FormRs} (hr0 : r.fs[0]? = some (o, f0))
    (hX : XR m0 b o st.data) (hstd : RegsOk 384 8 σ0 S m0 c g) (hbl : BlkIn 8 c g pad)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 8 [] c lim = true)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : RecsIn 384 { r with fs := [] }) (ρ : Nat → Nat)
    (hmv : ((r.fs.map Prod.fst).all fun o => movedRe c Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ 392 ∧ ρ q.1 + 24 ≤ 392)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz) :
    Held rt σ0 m0 384 P (r.reloc ρ) pad g d1 ∧ XR m0 b (ρ o) d1 := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hsame : ∀ q ∈ r.fs, Same st.data.dmem d1.dmem (off (frB 384 m0) q.1) (off (frB 384 m0) (ρ q.1)) 24 :=
    fun q hq => same_movedRe hA hm hb0 (hfr q hq).1 (hfr q hq).2
      (List.all_eq_true.mp hmv q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have hi0 : 0 < r.fs.length := by
    rcases h' : r.fs with _ | ⟨x, l⟩
    · rw [h'] at hr0; cases hr0
    · simp
  have he0 : r.fs[0] = (o, f0) := by
    rw [List.getElem?_eq_getElem hi0] at hr0
    exact Option.some.inj hr0
  refine Held.leafWithWX hC hA hF hstd hbl (W := []) (fun _ h => nomatch h) (fun _ h => nomatch h) hm hw hwo
    hF.2.2.1 fun s hat hag => ⟨s, hat.reloc ρ hag (fun q hq =>
      untouched_same hm hb0 (hrec2 q hq) (List.all_eq_true.mp hun q hq)) hsame hz, .refl _, fun hb => ?_⟩
  have hq0 : (o, f0) ∈ r.fs := he0 ▸ List.getElem_mem hi0
  have hr := hX hb
  rw [show o = r.fs[0].1 by rw [he0]] at hr
  exact recok_leaf hat hi0 hr hag (by rw [he0]; exact hsame _ hq0)

/-- **A leaf that keeps or moves the records, then an edge** from `A` to `B` (the blocks `pad` the code is
filling kept). -/
theorem p_edge (hC : Ctx 384 S [] σ0 m0) {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P Q : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} {b : Prop} {o : Nat} {f0 : FormRs}
    (hA : At2 k m0 384 (Out 384 [] σ0 S m0) (Hp σ0 m0) A
      (fun g d => Held rt σ0 m0 384 P r pad g d ∧ XR m0 b o d) g st (rtRel σ0.own))
    (hr0 : r.fs[0]? = some (o, f0)) (hstd : RegsOk 384 8 σ0 S m0 A g) (hbl : BlkIn 8 A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true) (hw : writesWithin Sy lim = true) (hwo : WriteOk 8 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP σs [] A B 8) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : RecsIn 384 { r with fs := [] }) (ρ : Nat → Nat)
    (hmv : ((r.fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ 392 ∧ ρ q.1 + 24 ≤ 392)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz) (hQ : P g → Q (gOf σs (A.envAt k g st.data))) :
    At2 k m0 384 (Out 384 [] σ0 S m0) (Hp σ0 m0) B
      (fun g d => Held rt σ0 m0 384 Q (r.reloc ρ) pad g d ∧ XR m0 b (ρ o) d)
      (gOf σs (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hF, hX⟩ := hA.p
  obtain ⟨hF', hX'⟩ := leafX hC hA hF hr0 hX hstd hbl hm hw hwo hun hrec2 ρ hmv hfr hz
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hF
  obtain ⟨hdf, hP, hpk, rest⟩ := hF'
  exact held_edge hBl hBal hA hnb (blkIn_mono' hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv hbd
    ⟨⟨hdf, hQ hP, hpk, rest⟩, hX'⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
