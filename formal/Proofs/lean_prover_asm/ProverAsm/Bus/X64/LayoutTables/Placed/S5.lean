module

public import ProverAsm.Bus.X64.LayoutTables.Placed.S4

/-!
# `placed`: a term's product, and the second `add`

The product `prod(f, v, 0)` built inline at the frame's 96 and added into the sum with `add_scaled` (`tn2_step`), its
key and leaf freed (`ts_step`, `tf1_step`), the next term or the second `add` (`tf2_step`, `add_step`), back to the
loop's head (`f_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape hasWord usize_has)
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8

set_option Elab.async false

@[expose] public section

/-- The ghosts of a term's head kept by a step that leaves the ghosts 22 to 24 and 40 to 45. -/
theorem gh_keep {place : List Nat} {c : Nat} {es : List (Nat × Nat)} {i : Nat} {g g' : Nat → BitVec 64}
    (hv : ∀ j, (j = 22 ∨ j = 23 ∨ j = 24 ∨ 40 ≤ j ∧ j ≤ 45) → g' j = g j) (hg : GH place c es i g) :
    GH place c es i g' := by
  obtain ⟨⟨⟨h22, h23⟩, hes⟩, h24⟩ := hg
  exact ⟨⟨⟨(hv 22 (by omega)).trans h22, (hv 23 (by omega)).trans h23⟩,
    by rw [← hes]; exact ents_keep fun j h1 h2 => hv j (by omega)⟩, (hv 24 (by omega)).trans h24⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-- **The product built inline and `add_scaled(&sum, &product)`**, from `cTN2 s` to `cTS`: the sum of the first
`i + 1` terms' products. -/
theorem tn2_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {es : List (Nat × Nat)} {i : Nat} (s : Bool)
    (hs : s = false → i = 0) (hl : i < es.length) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 (cTN2 s) (fun g d => Held rt (σT σ0 tb) m0 384 (GK2 place c es i s)
      (rP (recI place fb (kOf m0) c es i s)) [(g 50, 16), (g 51, 544)] g d ∧ XR m0 True 280 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cTS
      (fun g d => Held rt (σT σ0 tb) m0 384 (GH place c es i) (rP (recI place fb (kOf m0) c es (i + 1) true))
        [(g 50, 16), (g 51, 544)] g d ∧ XR m0 True 280 d) g' st') st := by
  have hS : 384 ≤ S := by unfold addScaledStack at hSr; omega
  have hf := place_lt h c
  obtain ⟨⟨hgh, h57, h60⟩, h55, h56⟩ : GK2 place c es i s g := hA.p.1.2.1
  have hA' : AtP k S σ0 tb m0 (cTN2 s) (fun g d => Held rt (σT σ0 tb) m0 384 (GH place c es i)
      (rP (recI place fb (kOf m0) c es i s)) [(g 50, 16), (g 51, 544)] g d ∧ XR m0 True 280 d) g st :=
    hA.reP ⟨Held.monoP hA.p.1 fun hg => hg.1.1, hA.p.2⟩
  have hv : (g 57).toNat < 2 ^ 64 := (g 57).isLt
  have hks : ∀ cc : Cut2, ([Sym.var 55, .var 56].map fun s => (s.eval (cc.envAt k g st.data)).toNat) =
      [min (place.getD c 0) (g 57).toNat, max (place.getD c 0) (g 57).toNat] := fun cc => by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [h55, h56, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := Nat.min_le_left (place.getD c 0) (g 57).toNat; omega),
      Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨hf, hv⟩)]
  have hsum : (sumP (place.getD c 0) es i).add (FormRs.term [min (place.getD c 0) (g 57).toNat,
      max (place.getD c 0) (g 57).toNat] (eNew 1 0 0)) = sumP (place.getD c 0) es (i + 1) := by
    rw [term_prod, sumP_some hl h57]
  have hkeep : ∀ (env : Env) (d2 : MachineData), env.vars = g →
      GH place c es i (gC [] [] accM env d2) := fun env d2 he =>
    gh_keep (fun j hj => by
      rw [gC_var (by simp [exOf, accM]; omega) rfl, he]) hgh
  have hC := ctx h hS
  cases s
  · obtain rfl := hs rfl
    refine At2.walk hp hA' (cuts := cuts) (jt := jt) wTN2f ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    obtain ⟨hr1, hr2, hr3, -, -, -⟩ := tn2_regs
    have hb0 := ((std_cut h hC hA' (by decide)).regsOk).frame' (k := k) (d := st.data)
    obtain ⟨h60', h62'⟩ := h60 rfl
    have h0 := usize_has hA' hm (List.all_eq_true.mp tn2_acc0 ⟨0, 72, 8, .var 60⟩ (by simp [acc0W])) hb0 (by decide)
    have h16 := usize_has hA' hm (List.all_eq_true.mp tn2_acc0 ⟨0, 88, 8, .var 62⟩ (by simp [acc0W])) hb0 (by decide)
    simp only [Sym.eval] at h0 h16
    rw [show ((cTN2 false).envAt k g st.data).vars 60 = g 60 from rfl, h60'] at h0
    rw [show ((cTN2 false).envAt k g st.data).vars 62 = g 62 from rfl, h62'] at h16
    have := p_prod hads hSr h (A := cTN2 false) (B := cTS) (by decide) (by decide) (p := 10) (by decide) rfl rfl
      (fs := recI place fb (kOf m0) c es 0 false) (f1 := sum1 place fb (kOf m0) c) (f := sumP (place.getD c 0) es 0)
      (sum1_ne _ _ _ _) (recI_head ..) (recI_fr _ _ _ _ _ _ _) (sumP_sorted ..) hA'
      (mk_blkIn8 (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => by simpa using hx) rfl rfl
      hm hpc tn2_call.1 (by decide) (by decide) (by decide) hr1 hr2 hr3
      (by simp [recI, movedRe, Tables.movedOk, tn2_un.1]) (ks := [.var 55, .var 56]) rfl tn2_inline.1 tn2_len.1
      (tfOf := fun _ => none) (fun s hat => acc_emptyP h0 h16 s hat)
      (fun d2 => ⟨gC_var (by decide) rfl, gC_var (by decide) rfl⟩) (fun d2 _ => hkeep _ d2 rfl)
    rw [hks, hsum] at this
    exact this
  · refine At2.walk hp hA' (cuts := cuts) (jt := jt) wTN2t ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    obtain ⟨-, -, -, hr1, hr2, hr3⟩ := tn2_regs
    have := p_prod hads hSr h (A := cTN2 true) (B := cTS) (by decide) (by decide) (p := 10) (by decide) rfl rfl
      (fs := recI place fb (kOf m0) c es i true) (f1 := sum1 place fb (kOf m0) c) (f := sumP (place.getD c 0) es i)
      (sum1_ne _ _ _ _) (recI_head ..) (recI_fr _ _ _ _ _ _ _) (sumP_sorted ..) hA'
      (mk_blkIn8 (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => by simpa using hx) rfl rfl
      hm hpc tn2_call.2 (by decide) (by decide) (by decide) hr1 hr2 hr3
      (by
        simp only [recI, ↓reduceIte, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true]
        exact ⟨by simp [movedRe, Tables.movedOk, tn2_un.2], tn2_mv⟩) (ks := [.var 55, .var 56]) rfl tn2_inline.2
      tn2_len.2 (tfOf := fun s => s.forms.getD 1 none) (fun s hat => by
        obtain ⟨s0, h1, h2, h3⟩ := gat_popLastP (rk := rP [(280, sum1 place fb (kOf m0) c)])
          (a := (72, sumP (place.getD c 0) es i)) hat
        exact ⟨s0, h1, h2, (List.Perm.of_eq h3).trans List.perm_append_comm⟩)
      (fun d2 => ⟨gC_var (by decide) rfl, gC_var (by decide) rfl⟩) (fun d2 _ => hkeep _ d2 rfl)
    rw [hks, hsum] at this
    exact this

/-- **`free` of the product's key**, from `cTS` to `cTF1`; the leaves past a null leaf contradict its block. -/
theorem ts_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {es : List (Nat × Nat)} {i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtP k S σ0 tb m0 cTS (fun g d => Held rt (σT σ0 tb) m0 384 (GH place c es i)
      (rP (recI place fb (kOf m0) c es (i + 1) true)) [(g 50, 16), (g 51, 544)] g d ∧ XR m0 True 280 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S σ0 tb m0 cTF1
      (fun g d => Held rt (σT σ0 tb) m0 384 (GH place c es i) (rP (recI place fb (kOf m0) c es (i + 1) true))
        [(g 51, 544)] g d ∧ XR m0 True 280 d) g' st') st := by
  have h51 : g 51 ≠ 0 := (hA.p.1.2.2.1 (g 51, 544) (by simp)).1
  have hb9 : (cTS.envAt k g st.data).base 9 = g 51 := Env.base_eq (n := 544) (show (cTS.regions g)[9]? = _ from rfl)
  have hnull : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.ptr 9 0) (.ptr 9 0)) (.lit 0)).eval
      (cTS.envAt k g st.data) = b → b = false := fun {b} hb => by
    cases b
    · rfl
    · have := (zero_test (.ptr 9 0) hb).mp rfl
      exfalso
      apply h51
      rw [← hb9]
      simpa [Sym.eval] using this
  have hA' : AtP k S σ0 tb m0 cTS (fun g' d => Held rt (σT σ0 tb) m0 384 (GH place c es i)
      (rP (recI place fb (kOf m0) c es (i + 1) true)) [(g 50, 16), (g 51, 544)] g' d ∧ XR m0 True 280 d) g st :=
    hA.reP hA.p
  refine At2.walk hp hA' (cuts := cuts) (jt := jt) wTS ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ => absurd (hnull hcd.2.1) (by decide),
      fun st' ⟨_, hcd, _⟩ => absurd (hnull hcd.2.1) (by decide), fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := ts_regs
  exact p_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := cTS) (B := cTF1) (by decide) (p0 := 9) (by decide)
    rfl rfl (recI_head ..) hA' (mk_blkIn8 (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide)
      fun x hx => by simpa using hx) hm hpc (rb := 8) rfl (by simp) ts_call ts_free (by decide)
          (by decide) hr1 hr2
    (by simp [recI, ts_un.1, ts_un.2]) (recI_fr _ _ _ _ _ _ _)
    (fun d2 hg => gh_keep (fun j _ => gC_var rfl rfl) hg)
    fun d2 => by rw [gC_var (by decide) rfl]; simp

/-- **`free` of the product's leaf**, from `cTF1` to `cTF2`. -/
theorem tf1_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {es : List (Nat × Nat)} {i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtP k S σ0 tb m0 cTF1 (fun g d => Held rt (σT σ0 tb) m0 384 (GH place c es i)
      (rP (recI place fb (kOf m0) c es (i + 1) true)) [(g 51, 544)] g d ∧ XR m0 True 280 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S σ0 tb m0 cTF2
      (fun g d => Held rt (σT σ0 tb) m0 384 (GH place c es i) (rP (recI place fb (kOf m0) c es (i + 1) true)) []
        g d ∧ XR m0 True 280 d) g' st') st := by
  have hA' : AtP k S σ0 tb m0 cTF1 (fun g' d => Held rt (σT σ0 tb) m0 384 (GH place c es i)
      (rP (recI place fb (kOf m0) c es (i + 1) true)) [(g 51, 544)] g' d ∧ XR m0 True 280 d) g st := hA.reP hA.p
  refine At2.walk hp hA' (cuts := cuts) (jt := jt) wTF1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := tf1_regs
  exact p_free (padF := fun _ => []) hfree hSr h (A := cTF1) (B := cTF2) (by decide) (p0 := 8) (by decide)
    rfl rfl (recI_head ..) hA' (mk_blkIn8 (bl := [(51, 544)]) rfl (by decide) (by decide)
      fun x hx => by simpa using hx) hm hpc (rb := 8) rfl (by simp) tf1_call tf1_free (by decide)
          (by decide) hr1 hr2
    (by simp [recI, tf1_un.1, tf1_un.2]) (recI_fr _ _ _ _ _ _ _)
    (fun d2 hg => gh_keep (fun j _ => gC_var rfl rfl) hg) fun d2 => by simp

/-- **After a term**, from `cTF2`: the next term, or after the last the second `add`. -/
theorem tf2_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    {es : List (Nat × Nat)} {i : Nat} (hi : i < 4) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cTF2 (fun g d => Held rt (σT σ0 tb) m0 384 (GH place c es i)
      (rP (recI place fb (kOf m0) c es (i + 1) true)) [] g d ∧ XR m0 True 280 d) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (i + 1 = 4 ∧ ∃ g', AtP k S σ0 tb m0 cAdd (fun g d => Held rt (σT σ0 tb) m0 384 (GE place c es)
        (rP (recI place fb (kOf m0) c es (i + 1) true)) [] g d ∧ XR m0 True 280 d) g' st') ∨
      (i + 1 < 4 ∧ ∃ g', AtP k S σ0 tb m0 cT1 (HT1 rt σ0 place fb tb m0 c es (i + 1)) g' st')) st := by
  obtain ⟨⟨⟨h22, h23⟩, hes⟩, h24⟩ : GH place c es i g := hA.p.1.2.1
  have hfour : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) (.lit 4)).eval
      (cTF2.envAt k g st.data) = b → b = decide (i + 1 = 4) := fun {b} hb => i_four hi (by rw [← h24]; exact hb)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wTF2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · have hi4 : i + 1 = 4 := by simpa using (hfour hcd.1).symm
    exact ⟨hi4, _, p_move h hS (A := cTF2) (B := cAdd) (by decide) (by decide) rfl
      (fs := recI place fb (kOf m0) c es (i + 1) true) (recI_head ..) hA (blkIn_shortP (by decide) rfl) hm hpc
      tf2_cadd (edgeOk2_within tf2_cadd) (by decide) (by decide) (fun q hq => nomatch hq) id
      (by simp [recI, movedRe, Tables.movedOk, tf2_un.1, tf2_un.2])
      (fun q hq => ⟨recI_fr _ _ _ _ _ _ _ q hq, recI_fr _ _ _ _ _ _ _ q hq⟩) (Q := GE place c es) fun hg => hg.1⟩
  · have hi4 : i + 1 < 4 := by
      have : ¬i + 1 = 4 := by simpa using (hfour hcd.1).symm
      omega
    refine ⟨hi4, gOf [(24, .bin .add .W64 (.var 24) (.lit 1))] (cTF2.envAt k g st.data),
      p_move h hS (A := cTF2) (B := cT1) (by decide) (by decide) rfl
      (fs := recI place fb (kOf m0) c es (i + 1) true) (recI_head ..) hA (blkIn_shortP (by decide) rfl) hm hpc
      tf2_loop (edgeOk2_within tf2_loop) (by decide) (by decide) (fun q hq => ?_) id
      (by simp [recI, movedRe, Tables.movedOk, tf2_un.1, tf2_un.2])
      (fun q hq => ⟨recI_fr _ _ _ _ _ _ _ q hq, recI_fr _ _ _ _ _ _ _ q hq⟩) (Q := GH place c es (i + 1))
      fun _ => ⟨⟨⟨h22, h23⟩, by
        rw [← hes]
        exact ents_keep fun j h1 h2 => by
          have hj : List.lookup j [(24, Sym.bin .add .W64 (.var 24) (.lit 1))] = none := by simp; omega
          simp [gOf, sv, hj]
          rfl⟩, by
        show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1) = _
        rw [h24, add1_apply]⟩⟩
    simp only [cT1, mk, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1)).toNat < 4
    rw [h24, add1_apply, BitVec.toNat_ofNat]
    omega

/-- **The second `add`**, from `cAdd` to `cF`: `(acc + prod(f, out(k), 0)) + sum`, the form after write `c`. -/
theorem add_step (hp : Placed code k) (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} (hr : kOf m0 < 2 * placedCellsRs (2 * c))
    {es : List (Nat × Nat)} (hl4 : es.length = 4) (hfm : es.filterMap entSel = keccakPlaceLimbRs c (kOf m0))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cAdd (fun g d => Held rt (σT σ0 tb) m0 384 (GE place c es)
      (rP (recI place fb (kOf m0) c es 4 true)) [] g d ∧ XR m0 True 280 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cF
      (fun g d => Held rt (σT σ0 tb) m0 384 (GL c) (rP [(40, accF place fb (kOf m0) (c + 1))]) [] g d ∧
        XR m0 True 40 d) g' st') st := by
  have hS : 384 ≤ S := by unfold formAddStack at hSr; omega
  obtain ⟨⟨h22, -⟩, -⟩ : GE place c es g := hA.p.1.2.1
  have hA' : AtP k S σ0 tb m0 cAdd (fun g d => Held rt (σT σ0 tb) m0 384 (GE place c es)
      (rP [(280, sum1 place fb (kOf m0) c), (72, sumP (place.getD c 0) es 4)]) [] g d ∧ XR m0 True 280 d) g st := hA
  refine At2.walk hp hA' (cuts := cuts) (jt := jt) wAdd ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := add_regs
  have hsum : (sum1 place fb (kOf m0) c).add (sumP (place.getD c 0) es 4) = accF place fb (kOf m0) (c + 1) := by
    rw [sumP_four hl4 hfm, accF_hit hr]
  have := p_add hadd hSr h (A := cAdd) (B := cF) (by decide) (by decide) (p := 8) (by decide) rfl
    (f := sum1 place fb (kOf m0) c) (f2 := sumP (place.getD c 0) es 4)
    (FormRs.add_sorted (accF_sorted place h.2.2.2.2.1 _ c) _) (add_ne_nil_left (sum1_ne _ _ _ _) _) hA'
    (blkIn_shortP (by decide) rfl) hm hpc (fun o => if o = 72 then 136 else o) (od := 40) (by decide) (by decide)
    add_call (by decide) (by decide) (by decide) hr1 hr2 hr3 hr4
    (by simp [movedRe, Tables.movedOk, add_un, add_kn]) (by omega) (fun d2 q hq => nomatch hq)
    (Q := GL c) fun d2 => by show gC [] [] [] _ d2 22 = _; rw [gC_var rfl rfl]; exact h22
  rw [hsum] at this
  exact this

/-- **Back to the loop's head**, from `cF`: `c + 1`. -/
theorem f_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cF (fun g d => Held rt (σT σ0 tb) m0 384 (GL c)
      (rP [(40, accF place fb (kOf m0) (c + 1))]) [] g d ∧ XR m0 True 40 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S σ0 tb m0 cL (HL rt σ0 place fb tb m0 (c + 1)) g' st')
      st := by
  have h22 : g 22 = BitVec.ofNat 64 c := hA.p.1.2.1
  have h17 : g 17 = frB 384 m0 := base17 hA
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wF ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf [(22, .bin .add .W64 cV (.lit 1))] (cF.envAt k g st.data), ?_⟩, trivial⟩
  exact p_move h hS (A := cF) (B := cL) (by decide) (by decide) rfl (fs := [(40, accF place fb (kOf m0) (c + 1))])
    rfl hA (blkIn_shortP (by decide) rfl) hm hpc f_edge (edgeOk2_within f_edge) (by decide) (by decide)
    (fun q hq => alignP h hS (c := cL) (by decide)
      (g := gOf [(22, .bin .add .W64 cV (.lit 1))] (cF.envAt k g st.data))
      (show gOf [(22, .bin .add .W64 cV (.lit 1))] (cF.envAt k g st.data) 17 = frB 384 m0 from h17)
      (os := [40]) (by decide) q hq) id
    (by simp [movedRe, Tables.movedOk, f_un]) (by simp) (Q := GL (c + 1)) fun _ => by
      show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 1) = _
      rw [h22, add1_apply]

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
