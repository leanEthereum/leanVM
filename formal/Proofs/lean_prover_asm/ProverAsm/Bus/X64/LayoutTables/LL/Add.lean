module

public import ProverAsm.Bus.X64.LayoutTables.LL.B
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.FormAdd

/-!
# `layout_limb`: `add(sum, element)`

`E::ONE`, `E::GEN` and the tables `LayoutLimbPre` gives (`consts0`, `tables0`), `add`'s precondition at a callee
entered at the frame's base (`formAddPreL`), and `add` of the last two records (`l_add`): the sum `f` at the frame's
160, of height `0`, and the element `f2` at 184; their sum a record at 216, of height `0` (at most eleven terms).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {e o miss : Option Nat} {m0 d1 : MachineData}

/-- **`E::ONE` and `E::GEN`** at the entry. -/
theorem consts0 (h : LayoutLimbPre rt S σ0 e o miss m0) :
    ConstsAt σ0 S [] [(oneLabel, eNew 1 0 0), (genLabel, eGen)] m0 :=
  ((pre_consts h).sub (areas' := []) fun _ h => nomatch h).1

/-- **The tables** at the entry, none of them the runtime's. -/
theorem tables0 (h : LayoutLimbPre rt S σ0 e o miss m0) {ts : List (Label × List UInt8)}
    (hts : ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata]) :
    Statement.TablesAt m0 S ts ∧ ∀ t ∈ ts, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i) :=
  ⟨((pre_consts h).2 ts hts).1, ((pre_consts h).2 ts hts).2.2⟩

omit [Host] in
theorem clmul_pos : ∀ t ∈ clmulRodata, 0 < t.2.length := by decide +kernel

omit [Host] in
theorem square_pos : ∀ t ∈ squareRodata, 0 < t.2.length := by decide +kernel

/-- **`add`'s precondition** at a callee entered at the frame's base: the result the frame's 24 bytes at `od`, the
two forms its 24 bytes at `os` (`f`, sorted) and `ox` (`f2`), their trees new, live and pairwise apart. -/
theorem formAddPreL (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0)
    (hSr : Sr + 544 ≤ S) (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = frB 544 m0)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false)
    {od os ox : Nat}
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 552 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB 544 m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = frB 544 m0 + BitVec.ofNat 64 os)
    (hrdx : reg d1 .rdx = frB 544 m0 + BitVec.ofNat 64 ox) {f f2 : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (frB 544 m0 + BitVec.ofNat 64 os) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (frB 544 m0 + BitVec.ofNat 64 ox) f2 tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    FormAddPre rt Sr σ f f2 tf tg d1 := by
  have hpos : ∀ x ∈ formBlocks tf ++ formBlocks tg, 0 < x.2 := fun x hx =>
    (List.mem_append.mp hx).elim Tables.formBlocks_pos Tables.formBlocks_pos
  have hnb : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2, hpos x hx⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC hSr hrsp hrt hk0 hw hwp hnb (Kept.refl _) hbp
  have hws : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 0 < w.2 ∧ w.1 + w.2 ≤ 544 + 8 := fun w hw' =>
    ⟨(hw w hw').2.2, (hw w hw').2.1⟩
  have hbn : ∀ x ∈ formBlocks tf ++ formBlocks tg, NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => (hnb x hx).2
  have hR := callee_rtPre_rt hC hSr hrsp hk0 hrt
  obtain ⟨h16, -⟩ := ret_callee hC (pre_al h) (by decide) hrt hrsp
  have hc := consts_callee hC hSr hrsp hrt hkm (consts0 h) hws hbn
  have hrs : [(reg d1 .rdi, 24), (reg d1 .rsi, 24), (reg d1 .rdx, 24)] =
      frameAreas 544 m0 [(od, 24), (os, 24), (ox, 24)] := by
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

/-- **`<Form as Add>::add` of the last two records**, from `A` to `B` (the leaf before the call done, `hF` its
facts): `f` (sorted) at the frame's `os`, `f2` at `ox`, the records before them `rest`, apart from the three; their
sum a record at the frame's `od`, of height `0` when `od` is one of `hz` (then so is `os`, and the sum has at most
eleven terms). -/
theorem l_add (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 544 A = true)
    {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {rest : List (Nat × FormRs)}
    {hz : List Nat} {os ox od : Nat} {f f2 : FormRs} (hfs : f.Sorted) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A P0 g st) (h22 : MissG m0 g) (hbl : BlkIn 7 A g []) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hF : Held rt σ0 m0 544 P (rL (rest ++ [(os, f), (ox, f2)]) hz) [] g st1.data)
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 552 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)} {resM : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] resM A B p Sy lim
      ([(od, 24), (os, 24), (ox, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(od, 24), (os, 24), (ox, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] resM) A B 7) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 od))
    (hrsi : Sy.reg .rsi = some (.ptr 0 os)) (hrdx : Sy.reg .rdx = some (.ptr 0 ox))
    (hrec : ∀ q ∈ rest, ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], q.1 + 24 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : ∀ q ∈ rest, q.1 + 24 ≤ 552)
    (hzd : od ∈ hz → os ∈ hz ∧ (f.add f2).terms.length ≤ 11)
    (hbd : ∀ d2, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC [] [] resM (A.envAt k g st.data) d2) d2)).toNat < q.2)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC [] [] resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtLL k S σ0 m0 B
      (fun g d => Held rt σ0 m0 544 Q (rL (rest ++ [(od, f.add f2)]) hz) [] g d) g' st2) st1 := by
  have hS : 544 ≤ S := by unfold formAddStack at hSr; omega
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs h22).regsOk
  have hwi := callOk2_within hok
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 544 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi od hrdi
  have hrsi1 := hreg .rsi os hrsi
  have hrdx1 := hreg .rdx ox hrdx
  have hget : ∀ {s : GShape} {s0 : GShape} {t0 t1 : Option Node}, s.forms = s0.forms ++ [t0, t1] →
      s0.forms.length = rest.length →
      s.forms.getD rest.length none = t0 ∧ s.forms.getD (rest.length + 1) none = t1 := fun hst hl0 => by
    rw [hst, ← hl0]
    simp
  have hrk : ∀ q ∈ (rL rest hz).recs, ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1 := by
    intro q hq w hw'
    rw [recs_rL] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact hrec x hx w hw'
  refine held_call (l := formAddLabel) (B := B) (σs := []) (res := []) (resM := resM) (padF := fun _ => [])
    (r := rL (rest ++ [(os, f), (ox, f2)]) hz) (rk := rL rest hz)
    (r' := rL (rest ++ [(od, f.add f2)]) hz) (ws := [(od, 24), (os, 24), (ox, 24)])
    (Pc := fun σ s => FormAddPre rt (formAddStack Sr) σ f f2 (s.forms.getD rest.length none)
      (s.forms.getD (rest.length + 1) none))
    (Qc := fun σ s => FormAddPost rt (formAddStack Sr) σ f f2 (s.forms.getD rest.length none)
      (s.forms.getD (rest.length + 1) none))
    (fun σ s => hadd _ σ _ _ _ _ le_rfl) hC hSr hBl hBal hA hstd hm hpc hF (fun w hw' => (hw w hw').2.1) hok hcv
    hrsp hrk (recsIn_rL hrec2) hbd (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_) hQ
  · obtain ⟨s0, t0, t1, -, hf0, hf1, hst, hl0, hbs, -⟩ :=
        (show GAt { rL rest hz with fs := rest ++ [(os, f), (ox, f2)] }
      _ _ s from hat).pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    have hsub : ∀ x ∈ formBlocks t0 ++ formBlocks t1,
        x ∈ [] ++ GShape.blocks (rL (rest ++ [(os, f), (ox, f2)]) hz) s := fun x hx => by
      rw [List.nil_append, show GShape.blocks (rL (rest ++ [(os, f), (ox, f2)]) hz) s = _ from hbs]
      exact List.mem_append_right _ hx
    have hsl : (formBlocks t0 ++ formBlocks t1).Sublist
        ([] ++ GShape.blocks (rL (rest ++ [(os, f), (ox, f2)]) hz) s) := by
      rw [List.nil_append, show GShape.blocks (rL (rest ++ [(os, f), (ox, f2)]) hz) s = _ from hbs]
      exact List.sublist_append_right _ _
    show FormAddPre rt (formAddStack Sr) σ f f2 (s.forms.getD rest.length none)
      (s.forms.getD (rest.length + 1) none) st1.data
    rw [e0, e1]
    exact formAddPreL h hC hSr hrt hrsp1 hk0 hkm hdf hw hwp hrdi1 hrsi1 hrdx1 hf0 hfs hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · obtain ⟨s0, t0, t1, hat0, -, -, hst, hl0, hbs, hz0, -⟩ :=
      (show GAt { rL rest hz with fs := rest ++ [(os, f), (ox, f2)] } _ _ s from hat).pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    refine ⟨s0, formBlocks t0 ++ formBlocks t1, [], hat0, by rw [hbs]; exact List.perm_append_comm,
      blkIn_mono hbl (fun x hx => nomatch hx), fun σ d2 hq => ?_⟩
    beta_reduce at hq
    rw [e0, e1] at hq
    obtain ⟨σ', n', hpost, hform, hswap, hhand, -, hkept, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n', _, hpost, fun x h => ?_, fun x h hg => ?_,
      ⟨_, _, [], hswap, List.Perm.of_eq (List.append_nil _).symm, List.Perm.of_eq (List.append_nil _).symm⟩,
      fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun hag hat2 => ?_⟩
    · rcases h with h | h | h | h
      · exact .inl ⟨(od, 24), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
      · exact .inl ⟨(os, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hrsi1]; exact h⟩
      · exact .inl ⟨(ox, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          by rw [← hrdx1]; exact h⟩
      · exact .inr h
    · rcases h with h | h | h | h
      · exact hno x ⟨(reg st1.data .rdi, 24), List.mem_cons_self, h⟩
      · exact hno x ⟨(reg st1.data .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · exact hno x ⟨(reg st1.data .rdx, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
      · exact absurd h hg
    · have hres : FormAt d2.dmem (off (rspOf m0 - BitVec.ofNat 64 544) od) (f.add f2) n' := by
        rw [off, ← hrdi1]; exact hform
      obtain ⟨h1, h2⟩ := hat2.push (o := od) hres fun hd => by
        obtain ⟨hos, hlen⟩ := hzd hd
        have h0 : HeightsAt st1.data.dmem (reg st1.data .rsi) 1 0 := by rw [hrsi1]; exact hz0 hos
        have := hkept (.inl h0) hlen
        rw [hrdi1] at this
        exact this
      exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
