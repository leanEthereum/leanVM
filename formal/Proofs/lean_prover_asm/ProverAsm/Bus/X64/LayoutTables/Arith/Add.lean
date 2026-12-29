module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Ops
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.FormAdd

/-!
# `flushes_arith`: `<Form as Add>::add` and forms moved

`add`'s precondition at a callee entered at the frame's base (`formAddPreA`), the call on the last two records
(`a_formAdd`: `Recs.held_call`, the call taking the two forms' trees, the sum a record), and a leaf that moves forms
to other frame offsets, then an edge (`a_move`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise movedOk)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {mul : Bool} {m0 d1 : MachineData}

/-- **`frameAl`'s facts** at a `Std` cut whose ghost 17, the frame's base, is `frB`: RSP 8 into the frame and
16-aligned at the entry's return, so the frame offsets 8 past a multiple of 16 are 16-aligned. -/
theorem frameAl_ok (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {c : Cut2} (hc : Std c = true)
    {g : Nat → BitVec 64} (h17 : g 17 = frB 688 m0) {d : MachineData} :
    ∀ q ∈ frameAl, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨hS0, hS1⟩ := (ctx h hS).stack
  have h16 : (rspOf m0).toNat % 16 = 8 := h.1.2.2.1
  have hb : (c.envAt k g d).base 0 = frB 688 m0 := by
    rw [Env.base_eq (n := 696) (show (c.regions g)[0]? = some (g 17, 696) from region_get hc (by decide))]
    exact h17
  have hlo := rsp_sub (x := rspOf m0) (n := 688) (by omega)
  intro q hq
  simp only [frameAl, List.mem_map] at hq
  obtain ⟨o, ho, rfl⟩ := hq
  have ho' : o % 16 = 8 ∧ o < 696 := by
    simp only [frameOs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 15)).toNat < 1
  rw [and15_toNat, hb, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
  omega

/-- **`add`'s precondition** at a callee entered at the frame's base: the result the frame's 24 bytes at `od`, the
two forms its 24 bytes at `os` (`f`, sorted) and `ox` (`f2`), their trees new, live and pairwise apart. -/
theorem formAddPreA (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = frB 688 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) {od os ox : Nat}
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB 688 m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = frB 688 m0 + BitVec.ofNat 64 os)
    (hrdx : reg d1 .rdx = frB 688 m0 + BitVec.ofNat 64 ox) {f f2 : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (frB 688 m0 + BitVec.ofNat 64 os) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (frB 688 m0 + BitVec.ofNat 64 ox) f2 tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    FormAddPre rt Sr σ f f2 tf tg d1 := by
  have hpos : ∀ x ∈ formBlocks tf ++ formBlocks tg, 0 < x.2 := fun x hx =>
    (List.mem_append.mp hx).elim Tables.formBlocks_pos Tables.formBlocks_pos
  have hnb : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2, hpos x hx⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC hSr hrsp hrt hk0 hw hwp hnb (Kept.refl _) hbp
  have hws : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 0 < w.2 ∧ w.1 + w.2 ≤ 696 := fun w hw' =>
    ⟨(hw w hw').2.2, (hw w hw').2.1⟩
  have hbn : ∀ x ∈ formBlocks tf ++ formBlocks tg, NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx => (hnb x hx).2
  obtain ⟨hR, h16, -⟩ := frame_callee h hC hSr hrsp hk0 hrt
  have hc := constsA h hC hSr hrsp hrt hkm hws hbn
  have hrs : [(reg d1 .rdi, 24), (reg d1 .rsi, 24), (reg d1 .rdx, 24)] =
      frameAreas 688 m0 [(od, 24), (os, 24), (ox, 24)] := by
    simp only [frameAreas, List.map_cons, List.map_nil, hrdi, hrsi, hrdx]
  unfold FormAddPre
  rw [hrs, show reg d1 .rsi = _ from hrsi, show reg d1 .rdx = _ from hrdx]
  refine ⟨hR, hdf, h16, hf, hfs, hg, hA3, hA1, hA2, hA4, fun c hc' => ?_, fun ts hts => ?_⟩
  · exact hc c (by simp only [List.mem_singleton] at hc'; simp [hc'])
  · have hp : ∀ t ∈ ts, 0 < t.2.length := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
      rcases hts with rfl | rfl
      exacts [clmul_pos, square_pos]
    obtain ⟨hT, hTa, hTo⟩ := tablesA h hC hSr hrsp hrt hkm (ts := ts) (by simp at hts ⊢; tauto) hp hws hbn
    exact ⟨hT, hTa, hTo⟩

/-- **`<Form as Add>::add` of the last two records** `f` (sorted, at the frame's `os`) and `f2` (at `ox`), from a
cut `A` to `B` (no block being filled): their sum a record at the frame's `od`, of height `0` if `od` is one of `hz`
(then so is `os`, and the sum has at most eleven terms). -/
theorem a_formAdd (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {A B : Cut2} (hAs : Std A = true) (hAd : DirtyOk 688 A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBs : Std B = true) (hBb : ∀ q ∈ B.bounds, q ∈ frameAl)
    {P : (Nat → BitVec 64) → Prop} {rk : GRecs} {od os ox : Nat} {f f2 : FormRs} (hfs : f.Sorted) {g : Nat → BitVec 64}
        {st : MachineState}
    (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P { rk with fs := rk.fs ++ [(os, f), (ox, f2)] } []) g st)
    (hbl : BlkIn 9 A g []) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim
      ([(od, 24), (os, 24), (ox, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hwo : WriteOk 9 [] A lim = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(od, 24), (os, 24), (ox, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP [] (exOf [] []) A B 9) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 od))
    (hrsi : Sy.reg .rsi = some (.ptr 0 os)) (hrdx : Sy.reg .rdx = some (.ptr 0 ox))
    (hun : (({ rk with fs := rk.fs ++ [(os, f), (ox, f2)] } : GRecs).recs.all
      fun q => untouched Sy 0 q.1 q.2) = true)
    (hrecA : RecsIn 688 { rk with fs := rk.fs ++ [(os, f), (ox, f2)] })
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hrec2 : RecsIn 688 rk)
    (hzd : od ∈ rk.hz → os ∈ rk.hz ∧ (f.add f2).terms.length ≤ 11)
    (hP : ∀ d2, P (gC [] [] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtA k S σ0 m0 B
      (Held rt σ0 m0 688 P { rk with fs := rk.fs ++ [(od, f.add f2)] } []) g' st2) st1 := by
  have hS : 688 ≤ S := by unfold formAddStack at hSr; omega
  have hSr' : Sr + 688 ≤ S := by unfold formAddStack at hSr; omega
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hwi := callOk2_within hok
  have hF := Held.leaf hC hA hA.p hstd hbl hm hwi hwo hun hrecA
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hreg : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 688 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi od hrdi
  have hrsi1 := hreg .rsi os hrsi
  have hrdx1 := hreg .rdx ox hrdx
  have hget : ∀ {s : GShape} {s0 : GShape} {t0 t1 : Option Node}, s.forms = s0.forms ++ [t0, t1] →
      s0.forms.length = rk.fs.length →
      s.forms.getD rk.fs.length none = t0 ∧ s.forms.getD (rk.fs.length + 1) none = t1 := fun hst hl0 => by
    rw [hst, ← hl0]
    simp
  refine held_call (l := formAddLabel) (B := B) (σs := []) (res := []) (padF := fun _ => [])
    (r := { rk with fs := rk.fs ++ [(os, f), (ox, f2)] }) (rk := rk) (r' := { rk with fs := rk.fs ++ [(od, f.add f2)] })
    (ws := [(od, 24), (os, 24), (ox, 24)])
    (Pc := fun σ s => FormAddPre rt (formAddStack Sr) σ f f2 (s.forms.getD rk.fs.length none)
      (s.forms.getD (rk.fs.length + 1) none))
    (Qc := fun σ s => FormAddPost rt (formAddStack Sr) σ f f2 (s.forms.getD rk.fs.length none)
      (s.forms.getD (rk.fs.length + 1) none))
    (fun σ s => hadd _ σ _ _ _ _ le_rfl) hC hSr hBl hBal hA hstd hm hpc hF (fun w hw' => (hw w hw').2.1) hok hcv
    hrsp hrec hrec2
    (fun d2 q hq => frameAl_ok h hS hBs (by rw [gC_gok [] [] [] _ d2 17 rfl]; exact base17 hA) q (hBb q hq))
    (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_) hP
  · -- `add`'s precondition
    obtain ⟨s0, t0, t1, -, hf0, hf1, hst, hl0, hbs, -⟩ := hat.pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    have hsub : ∀ x ∈ formBlocks t0 ++ formBlocks t1,
        x ∈ [] ++ GShape.blocks { rk with fs := rk.fs ++ [(os, f), (ox, f2)] } s := fun x hx => by
      rw [hbs]
      exact List.mem_append_right _ (List.mem_append_right _ hx)
    have hsl : (formBlocks t0 ++ formBlocks t1).Sublist
        ([] ++ GShape.blocks { rk with fs := rk.fs ++ [(os, f), (ox, f2)] } s) := by
      rw [hbs]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
    show FormAddPre rt (formAddStack Sr) σ f f2 (s.forms.getD rk.fs.length none)
      (s.forms.getD (rk.fs.length + 1) none) st1.data
    rw [e0, e1]
    exact formAddPreA h hC hSr hrt hrsp1 hk0 hkm hdf hw hwp hrdi1 hrsi1 hrdx1 hf0 hfs
      hf1 (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · -- the call takes the two forms' blocks and leaves the other records
    obtain ⟨s0, t0, t1, hat0, -, -, hst, hl0, hbs, hz0, -⟩ := hat.pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    refine ⟨s0, formBlocks t0 ++ formBlocks t1, [], hat0, by rw [hbs]; exact List.perm_append_comm,
      blkIn_mono hbl (fun x hx => nomatch hx), fun σ d2 hq => ?_⟩
    beta_reduce at hq
    rw [e0, e1] at hq
    obtain ⟨σ', n', hpost, hform, hswap, hhand, -, hht, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n', _, hpost, fun a h => ?_, fun a h hg => ?_,
      ⟨_, _, [], hswap, by rw [List.append_nil], by rw [List.append_nil]⟩,
      fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h with h | h | h | h
      · exact .inl ⟨(od, 24), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
      · exact .inl ⟨(os, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hrsi1]; exact h⟩
      · exact .inl ⟨(ox, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          by rw [← hrdx1]; exact h⟩
      · exact .inr h
    · rcases h with h | h | h | h
      · exact hno a ⟨(reg st1.data .rdi, 24), List.mem_cons_self, h⟩
      · exact hno a ⟨(reg st1.data .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · exact hno a ⟨(reg st1.data .rdx, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
      · exact absurd h hg
    · obtain ⟨h1, h2⟩ := hat2.push (o := od) (by rw [off, ← hrdi1]; exact hform) fun hd => by
        obtain ⟨hs, hl⟩ := hzd hd
        have := hht (.inl (by rw [hrsi1]; exact hz0 hs)) hl
        rwa [hrdi1] at this
      exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩

/-- **A leaf that moves the forms** to the offsets `ρ` gives them, copying or storing again words the cut knows
(`movedRe`), then an edge from `A` to `B` (no block being filled). -/
theorem a_moveRe (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {A B : Cut2} (hAs : Std A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBs : Std B = true) (hBb : ∀ q ∈ B.bounds, q ∈ frameAl)
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P r []) g st) (hbl : BlkIn 9 A g [])
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 9 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP [] [] A B 9) = true)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : RecsIn 688 { r with fs := [] }) (ρ : Nat → Nat)
    (hmv : ((r.fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ 696 ∧ ρ q.1 + 24 ≤ 696)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz) :
    AtA k S σ0 m0 B (Held rt σ0 m0 688 P (r.reloc ρ) []) g st' := by
  have hC := ctx h hS
  have hstd := (std_cut h hC hA hAs).regsOk
  have hF := Held.leafRe hC hA hA.p hstd hbl hm hw hwo hun hrec2 ρ hmv hfr hz
  exact held_edge hBl hBal hA (σ := σ0) (d0 := m0) (L := []) (fun _ h => nomatch h) hbl hm hpc hok hcv
    (fun q hq => frameAl_ok h hS hBs (base17 hA) q (hBb q hq)) hF

/-- **A leaf that moves the forms** to the offsets `ρ` gives them, then an edge from `A` to `B` (no block being
filled). -/
theorem a_move (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {A B : Cut2} (hAs : Std A = true) {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBs : Std B = true) (hBb : ∀ q ∈ B.bounds, q ∈ frameAl)
    {P : (Nat → BitVec 64) → Prop} {r : GRecs} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 A (Held rt σ0 m0 688 P r []) g st) (hbl : BlkIn 9 A g [])
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk 9 [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP [] [] A B 9) = true)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : RecsIn 688 { r with fs := [] }) (ρ : Nat → Nat)
    (hmv : ((r.fs.map Prod.fst).all fun o => movedOk Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ 696 ∧ ρ q.1 + 24 ≤ 696)
    (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz) :
    AtA k S σ0 m0 B (Held rt σ0 m0 688 P (r.reloc ρ) []) g st' :=
  a_moveRe h hS hAs hBl hBal hBs hBb hA hbl hm hpc hok hw hwo hcv hun hrec2 ρ
    (List.all_eq_true.mpr fun o ho => by simp [movedRe, List.all_eq_true.mp hmv o ho]) hfr hz

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
