module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Add
public import ProverAsm.Bus.X64.LayoutTables.Recs.Free
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees

/-!
# `flushes_arith`: `Form::add_scaled` into an accumulator

The multiply loop sums each lane's products into an accumulator at the frame's 40 with `add_scaled(&mut acc,
&prod)` (weight `E::ONE`, `<Form as Add>::add`), then drops the product. The accumulator is the last record, or,
at a lane's first term, `Form::default()` the leaf has just written (`acc_last`, `acc_empty`); the product, built
inline at the frame's 64, stays among the blocks the code is filling, to be freed after the call. `add_scaled`'s
precondition at a callee entered at the frame's base (`addScaledPreA`), the call (`a_addS`: `Recs.held_call`, the
call taking the accumulator's tree, the sum the last record).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise)

set_option Elab.async false

@[expose] public section

/-- **The last form split off the records**: the records before, the form and its tree, the blocks. -/
theorem gat_popLast {rk : GRecs} {a : Nat × FormRs} {d : DataMem} {fr : BitVec 64} {s : GShape}
    (h : GAt { rk with fs := rk.fs ++ [a] } d fr s) :
    ∃ s0, GAt rk d fr s0 ∧ FormAt d (off fr a.1) a.2 (s.forms.getD rk.fs.length none) ∧
      GShape.blocks { rk with fs := rk.fs ++ [a] } s =
        GShape.blocks rk s0 ++ formBlocks (s.forms.getD rk.fs.length none) ∧
      (a.1 ∈ rk.hz → HeightsAt d (off fr a.1) 1 0) := by
  obtain ⟨t, cols, names, fl, forms, vecs⟩ := s
  obtain ⟨ht, hc, hfl, hl, hfs⟩ := h
  simp only [List.length_append, List.length_cons, List.length_nil] at hl hfs
  obtain ⟨l0, t0, rfl, hl0⟩ : ∃ l0 t0, forms = l0 ++ [t0] ∧ l0.length = rk.fs.length :=
    ⟨forms.dropLast, forms.getLast (List.ne_nil_of_length_pos (by omega)),
      (List.dropLast_append_getLast _).symm, by simp [hl]⟩
  have ha := hfs rk.fs.length (by simp) (by simp; omega)
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
    List.getElem_append_right (show l0.length ≤ rk.fs.length by omega), hl0] at ha
  have hget : (l0 ++ [t0]).getD rk.fs.length none = t0 := by simp [← hl0]
  refine ⟨⟨t, cols, names, fl, l0, vecs⟩, ⟨ht, hc, hfl, hl0, fun i hi hi' => ?_⟩, by rw [hget]; exact ha.1,
    by rw [hget]; simp [GShape.blocks, List.flatMap_append, List.append_assoc], ha.2⟩
  have := hfs i (by simp; omega) (by simp; omega)
  simp only [List.getElem_append_left hi, List.getElem_append_left hi'] at this
  exact this

/-- `r` with its forms where they are. -/
theorem reloc_id (r : GRecs) : r.reloc id = r := by
  cases r
  simp [Tables.GRecs.reloc]

/-- **The accumulator the last record**, of height `0` if 40 is one of `hz`. -/
theorem acc_last {rk : GRecs} {f f2 : FormRs} {d : DataMem} {fr : BitVec 64}
    (hb : (f.add f2).terms.length ≤ 11) (s : GShape) (hat : GAt { rk with fs := rk.fs ++ [(40, f)] } d fr s) :
    ∃ s0, GAt rk d fr s0 ∧ FormAt d (fr + BitVec.ofNat 64 40) f (s.forms.getD rk.fs.length none) ∧
      (s.blocks { rk with fs := rk.fs ++ [(40, f)] }).Perm (formBlocks (s.forms.getD rk.fs.length none) ++
        s0.blocks rk) ∧
      (40 ∈ rk.hz → (HeightsAt d (fr + BitVec.ofNat 64 40) 1 0 ∨ UsizeAt d (fr + BitVec.ofNat 64 40) 0) ∧
        (f.add f2).terms.length ≤ 11) := by
  obtain ⟨s0, h1, h2, h3, h4⟩ := gat_popLast hat
  exact ⟨s0, h1, h2, by rw [h3]; exact List.perm_append_comm, fun hz => ⟨.inl (h4 hz), hb⟩⟩

/-- **The accumulator `Form::default()`**, root and length `0` at the frame's 40, no record. -/
theorem acc_empty {rk : GRecs} {f2 : FormRs} {d : DataMem} {fr : BitVec 64}
    (h0 : UsizeAt d (fr + BitVec.ofNat 64 40) 0) (h16 : UsizeAt d (fr + BitVec.ofNat 64 56) 0)
    (hb : (({} : FormRs).add f2).terms.length ≤ 11) (s : GShape) (hat : GAt rk d fr s) :
    ∃ s0, GAt rk d fr s0 ∧ FormAt d (fr + BitVec.ofNat 64 40) {} ((fun _ => none) s) ∧
      (s.blocks rk).Perm (formBlocks ((fun _ => none) s) ++ s0.blocks rk) ∧
      (40 ∈ rk.hz → (HeightsAt d (fr + BitVec.ofNat 64 40) 1 0 ∨ UsizeAt d (fr + BitVec.ofNat 64 40) 0) ∧
        (({} : FormRs).add f2).terms.length ≤ 11) := by
  refine ⟨s, hat, ⟨h0, ?_, rfl⟩, .refl _, fun _ => ⟨.inr h0, hb⟩⟩
  rw [off, BitVec.add_assoc]
  exact h16

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {mul : Bool} {m0 d1 : MachineData}

/-- **`add_scaled`'s precondition** at a callee entered at the frame's base: `self` the frame's 24 bytes at `od`
(`f`, sorted), `other` its 24 bytes at `ox` (`f2`), their trees new, live and pairwise apart. -/
theorem addScaledPreA (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = frB 688 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) {od ox : Nat}
    (hw : ∀ w ∈ [(od, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2)
    (hwp : [(od, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB 688 m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = frB 688 m0 + BitVec.ofNat 64 ox)
    {f f2 : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (frB 688 m0 + BitVec.ofNat 64 od) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (frB 688 m0 + BitVec.ofNat 64 ox) f2 tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    AddScaledPre rt Sr σ f f2 tf tg d1 := by
  have hpos : ∀ x ∈ formBlocks tf ++ formBlocks tg, 0 < x.2 := fun x hx =>
    (List.mem_append.mp hx).elim Tables.formBlocks_pos Tables.formBlocks_pos
  have hnb : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2, hpos x hx⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC hSr hrsp hrt hk0 hw hwp hnb (Kept.refl _) hbp
  have hnbf : ∀ x ∈ formBlocks tf, NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx =>
    (hnb x (List.mem_append_left _ hx)).2
  have hwd : ∀ w ∈ [(od, 24)], 0 < w.2 ∧ w.1 + w.2 ≤ 696 := fun w hw' => by
    rw [List.mem_singleton] at hw'
    subst hw'
    exact ⟨(hw _ List.mem_cons_self).2.2, (hw _ List.mem_cons_self).2.1⟩
  obtain ⟨hR, h16, -⟩ := frame_callee h hC hSr hrsp hk0 hrt
  have hc := constsA h hC hSr hrsp hrt hkm hwd hnbf
  have hrs : [(reg d1 .rdi, 24), (reg d1 .rsi, 24)] = frameAreas 688 m0 [(od, 24), (ox, 24)] := by
    simp only [frameAreas, List.map_cons, List.map_nil, hrdi, hrsi]
  have hrd : (reg d1 .rdi, 24) :: formBlocks tf = frameAreas 688 m0 [(od, 24)] ++ formBlocks tf := by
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
    obtain ⟨hT, hTa, hTo⟩ := tablesA h hC hSr hrsp hrt hkm (ts := ts) (by simp at hts ⊢; tauto) hp hwd hnbf
    exact ⟨hT, hTa, hTo⟩

/-- **`add_scaled(&mut acc, &other)`**, from a cut `A` (after the leaf that wrote the arguments, the facts `hF`) to
`B`: the accumulator `f` at the frame's 40, the records `r` being `rk` and its tree `tfOf s` (`hacc`: the last
record, or none), `other` (`f2`, at the frame's 64) the blocks the code is filling, `padF g`, which the call keeps;
the sum `f.add f2` the last record, of height `0` if 40 is one of `hz`. -/
theorem a_addS (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 688 A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop}
    {r rk : GRecs} {f f2 : FormRs} (hfs : f.Sorted) {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtA k S σ0 m0 A P0 g st) (hbl : BlkIn 9 A g (padF g)) {Sy : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call addScaledLabel B.i))
    (hF : Held rt σ0 m0 688 P r (padF g) g st1.data) {lim : List (Nat × Nat × Nat)}
    {resM : List (Nat × Nat × Nat)} (hok : callOk2 [] [] resM A B p Sy lim [(0, 40, 64)] [] = true)
    (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, 40, 64)]).all (coveredP [] (exOf [] resM) A B 9) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 40))
    (hrsi : Sy.reg .rsi = some (.ptr 0 64)) {tfOf : GShape → Option Node}
    (hacc : ∀ s, GAt r st1.data.dmem (frB 688 m0) s → ∃ s0, GAt rk st1.data.dmem (frB 688 m0) s0 ∧
      FormAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 40) f (tfOf s) ∧
      (s.blocks r).Perm (formBlocks (tfOf s) ++ s0.blocks rk) ∧
      (40 ∈ rk.hz → (HeightsAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 40) 1 0 ∨
        UsizeAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 40) 0 ∧ f2.terms ≠ []) ∧
        (f.add f2).terms.length ≤ 11))
    {tg : Option Node} (hg : FormAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 64) f2 tg)
    (hpad : (padF g).Perm (formBlocks tg)) (hpadF : ∀ d2, padF (gC [] [] resM (A.envAt k g st.data) d2) = padF g)
    (hrec : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 40 ∨ 64 ≤ q.1) (hrec2 : RecsIn 688 rk)
    (hP : ∀ d2, P (gC [] [] resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtA k S σ0 m0 B
      (fun g d => Held rt σ0 m0 688 P { rk with fs := rk.fs ++ [(40, f.add f2)] } (padF g) g d) g' st2) st1 := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hwi := callOk2_within hok
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 688 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi 40 hrdi
  have hrsi1 := hreg .rsi 64 hrsi
  have hw : ∀ w ∈ [(40, 24), (64, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2 := by decide
  have hwp : [(40, 24), (64, 24)].Pairwise fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 := by
    decide
  refine held_call (l := addScaledLabel) (B := B) (σs := []) (res := []) (resM := resM) (padF := padF)
    (r := r) (rk := rk) (r' := { rk with fs := rk.fs ++ [(40, f.add f2)] }) (ws := [(40, 24)])
    (Pc := fun σ s => AddScaledPre rt (addScaledStack Sr) σ f f2 (tfOf s) tg)
    (Qc := fun σ s => AddScaledPost rt (addScaledStack Sr) σ f f2 (tfOf s))
    (fun σ s => hads _ σ _ _ _ _ le_rfl) hC hSr hBl hBal hA hstd hm hpc hF (fun w hw' => by
      rw [List.mem_singleton] at hw'; subst hw'; decide) hok hcv hrsp
    (fun q hq w hw' => by rw [List.mem_singleton] at hw'; subst hw'; exact hrec q hq) hrec2
    (fun d2 q hq => by rw [hBb] at hq; cases hq) hpadF
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_) hP
  · -- `add_scaled`'s precondition
    obtain ⟨s0, -, hf0, hbs, -⟩ := hacc s hat
    have hsub : ∀ x ∈ formBlocks (tfOf s) ++ formBlocks tg, x ∈ padF g ++ s.blocks r := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ (hbs.mem_iff.mpr (List.mem_append_left _ hx))
      · exact List.mem_append_left _ (hpad.mem_iff.mpr hx)
    have hpw := live_pairwise hrt hperm
    have hp2 : (padF g ++ s.blocks r).Perm (formBlocks tg ++ (formBlocks (tfOf s) ++ s0.blocks rk)) :=
      hpad.append hbs
    have hpw' := (hp2.pairwise_iff fun {a c} h => by unfold Apart at h ⊢; omega).mp
      hpw
    have hpw'' : (formBlocks (tfOf s) ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
      have h1 := (List.pairwise_append.mp hpw').1
      have h2 := (List.pairwise_append.mp (List.pairwise_append.mp hpw').2.1).1
      have h3 := fun a ha b hb => (List.pairwise_append.mp hpw').2.2 b hb a (List.mem_append_left _ ha)
      refine List.pairwise_append.mpr ⟨h2, h1, fun a ha b hb => ?_⟩
      have := h3 a ha b hb
      unfold Apart at this ⊢
      omega
    exact addScaledPreA h hC hSr hrt hrsp1 hk0 hkm hdf hw hwp hrdi1 hrsi1 hf0 hfs hg
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩) hpw''
  · -- the call takes the accumulator's blocks and leaves the other records
    obtain ⟨s0, hat0, -, hbs, hz0⟩ := hacc s hat
    refine ⟨s0, formBlocks (tfOf s), [], hat0, hbs, blkIn_mono hbl fun x hx => List.mem_append_left _ hx,
      fun σ d2 hq => ?_⟩
    obtain ⟨σ', n', hpost, hform, hswap, hhand, -, hht, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n', _, hpost, fun a h => ?_, fun a h hg => ?_,
      ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩,
      fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h with h | h
      · exact .inl ⟨(40, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩
      · exact .inr h
    · rcases h with h | h
      · exact hno a ⟨(reg st1.data .rdi, 24), List.mem_singleton_self _, h⟩
      · exact absurd h hg
    · obtain ⟨h1, h2⟩ := hat2.push (o := 40) (f := f.add f2) (by rw [off, ← hrdi1]; exact hform) fun hd => by
        obtain ⟨hs, hl⟩ := hz0 hd
        have := hht (by rw [hrdi1]; exact hs) hl
        rwa [hrdi1] at this
      exact ⟨_, h1, by rw [h2]; exact List.perm_append_comm.trans (by simp)⟩

/-- **A product built inline at the frame's 64, then `add_scaled` into the accumulator**, from a cut `A` (the key's
buffer region 9, `[x, y]`, and the leaf region 10, the blocks `pad` the code is filling) to `B`: the leaf writes the
product's form, the leaf's words and the call's arguments, leaving the records alone but the accumulator, which it
may store again (`movedRe`); the accumulator (`hacc`, after the leaf) is the last record or none. -/
theorem a_prod (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 688 A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop}
    {r rk : GRecs} {f : FormRs} (hfs : f.Sorted) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P r [(g 50, 16), (g 51, 544)]) g st)
    (hbl : BlkIn 9 A g [(g 50, 16), (g 51, 544)]) (hbk : (A.regions g)[9]? = some (g 50, 16))
    (hblr : (A.regions g)[10]? = some (g 51, 544)) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call addScaledLabel B.i)) {lim : List (Nat × Nat × Nat)}
    {resM : List (Nat × Nat × Nat)} (hok : callOk2 [] [] resM A B p Sy lim [(0, 40, 64)] [] = true)
    (hwo : WriteOk 9 [] A lim = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, 40, 64)]).all (coveredP [] (exOf [] resM) A B 9) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 40))
    (hrsi : Sy.reg .rsi = some (.ptr 0 64))
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrecA : RecsIn 688 { r with fs := [] }) (hmv : ((r.fs.map Prod.fst).all fun o => movedRe A Sy o o) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ 696)
    {ks : List Sym} (hks : ks.length = 2)
    (hwr : (Tables.formW 64 10 ++ (Tables.leafW 10 9 2).take 7 ++ Tables.keyW 9 ks).all (Tables.hasWord A Sy) = true)
    (hlen : Tables.wroteLen Sy 10 = true) {tfOf : GShape → Option Node}
    (hacc : ∀ s, GAt r st1.data.dmem (frB 688 m0) s → ∃ s0, GAt rk st1.data.dmem (frB 688 m0) s0 ∧
      FormAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 40) f (tfOf s) ∧
      (s.blocks r).Perm (formBlocks (tfOf s) ++ s0.blocks rk) ∧
      (40 ∈ rk.hz → (HeightsAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 40) 1 0 ∨
        UsizeAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 40) 0) ∧
        (f.add (.term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0))).terms.length ≤ 11))
    (hrec : ∀ q ∈ rk.recs, q.1 + q.2 ≤ 40 ∨ 64 ≤ q.1) (hrec2 : RecsIn 688 rk)
    (hgk : ∀ d2, gC [] [] resM (A.envAt k g st.data) d2 50 = g 50 ∧ gC [] [] resM (A.envAt k g st.data) d2 51 = g 51)
    (hP : ∀ d2, P g → P (gC [] [] resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtA k S σ0 m0 B
      (fun g2 d => Held rt σ0 m0 688 P { rk with fs := rk.fs ++
        [(40, f.add (.term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0)))] }
        [(g2 50, 16), (g2 51, 544)] g2 d) g' st2) st1 := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hwi := callOk2_within hok
  have hF := Held.leafRe hC hA hA.p hstd hbl hm hwi hwo hun hrecA id hmv (fun q hq => ⟨hfr q hq, hfr q hq⟩)
    (fun _ _ h => h)
  rw [reloc_id] at hF
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hbk0, hbk8⟩ := hA.p.2.2.1 _ (List.mem_cons_self)
  have hform := Tables.inline_form hA hm hb0 (o := 64) (by decide) (rk := 9) (rl := 10) (n := 2) hbk hblr
    (by decide) hbk0 hbk8 hks hwr hlen
  exact a_addS (padF := fun g => [(g 50, 16), (g 51, 544)]) hads hSr h hAs hAd hBl hBal hBb hfs hA hbl hm hpc hF
    hok hlo hcv hrsp hrdi hrsi
    (fun s hat => by
      obtain ⟨s0, h1, h2, h3, h4⟩ := hacc s hat
      exact ⟨s0, h1, h2, h3, fun hz => ⟨(h4 hz).1.imp_right fun h0 => ⟨h0, by simp [FormRs.term]⟩, (h4 hz).2⟩⟩)
    hform (by simp only [formBlocks]; rw [Term.leaf_blocks _ _ (by decide)]; exact List.Perm.swap _ _ [])
    (fun d2 => by rw [(hgk d2).1, (hgk d2).2]) hrec hrec2
    (fun d2 => hP d2 hA.p.2.1)

/-- **A leaf, then `free` of region `rb`** (the block `(b, n)` the code was filling), from a cut `A` to `B`, which
may name values of the leaf as ghosts (`σs`); the other blocks, named by the ghosts after the call (`padF`). -/
theorem a_free (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S) (h : FlushesArithPre rt S σ0 mul m0) {A B : Cut2}
    (hAs : Std A = true) {p0 : Nat} (hBl : B.rs.length ≤ p0) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {P Q : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P r pad) g st) (hbl : BlkIn 9 A g pad)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i)) {rb n : Nat} {b : BitVec 64}
    (hrb : (A.regions g)[rb]? = some (b, n)) (hbp : (b, n) ∈ pad) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs [] [] A B p0 Sy lim [(rb, 0, n)] [] = true)
    (hfo : freeOk σs A B p0 Sy lim rb = true)
    (hwo : WriteOk 9 [] A lim = true)
    (hcv : (A.dirty ++ lim ++ [(rb, 0, n)]).all (coveredP σs (exOf [] []) A B 9) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr rb 0))
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn 688 r)
    (hQ : ∀ d2, P g → Q (gC σs [] [] (A.envAt k g st.data) d2)) {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    (hpadF : ∀ d2, padF (gC σs [] [] (A.envAt k g st.data) d2) = pad.erase (b, n)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtA k S σ0 m0 B
      (fun g' d => Held rt σ0 m0 688 Q r (padF g') g' d) g' st2) st1 := by
  have hS : 688 ≤ S := by omega
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hF := Held.leaf hC hA hA.p hstd hbl hm (callOk2_within hok) hwo hun hrec
  have hrdi1 : reg st1.data .rdi = b := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base rb + BitVec.ofInt 64 0 = b
    rw [Env.base_eq hrb, BitVec.ofInt_ofNat, BitVec.add_zero]
  exact held_free hfree hC hSr hBl hBal hA hstd hm hpc hF
      (fun _ _ => blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hrb hbp hrdi1 hfo hcv hrsp hrec
    (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun d2 => hQ d2 hA.p.2.1) hpadF

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
