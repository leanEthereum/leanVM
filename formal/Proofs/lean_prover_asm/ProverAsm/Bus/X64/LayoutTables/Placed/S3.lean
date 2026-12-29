module

public import ProverAsm.Bus.X64.LayoutTables.Placed.S2

/-!
# `placed`: the terms' loop's heads

At term 0 (`cT0`) and term `i > 0` (`cT1`, the sum `sumP` of the first `i` terms' products a record at the frame's
72): a term with a column (tag `1`) calls `malloc(16)` for its key; a term without goes on to the next term, or after
the last to the second `add` (`cAdd`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8

set_option Elab.async false

@[expose] public section

/-- The ghosts at term `i`'s head. -/
def GH (place : List Nat) (c : Nat) (es : List (Nat × Nat)) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  GE place c es g ∧ g 24 = BitVec.ofNat 64 i

/-- The ghosts of term `i`, which has a column (`g 57`); at term 0 (`s = false`), the sum's root and length `0`. -/
def GI (place : List Nat) (c : Nat) (es : List (Nat × Nat)) (i : Nat) (s : Bool) (g : Nat → BitVec 64) : Prop :=
  GH place c es i g ∧ entSel (es.getD i (0, 0)) = some (g 57).toNat ∧ (s = false → g 60 = 0 ∧ g 62 = 0)

/-- The records along term `i`: the sum after `acc + prod(f, out(k), 0)` at 280, and the sum of the first `i`
terms' products at 72 once it is a record (`s`). -/
def recI (place : List Nat) (fb : FormRs) (k c : Nat) (es : List (Nat × Nat)) (i : Nat) (s : Bool) :
    List (Nat × FormRs) :=
  if s then [(280, sum1 place fb k c), (72, sumP (place.getD c 0) es i)] else [(280, sum1 place fb k c)]

theorem recI_head (place : List Nat) (fb : FormRs) (k c : Nat) (es : List (Nat × Nat)) (i : Nat) (s : Bool) :
    (recI place fb k c es i s)[0]? = some (280, sum1 place fb k c) := by
  cases s <;> rfl

theorem recI_fr (place : List Nat) (fb : FormRs) (k c : Nat) (es : List (Nat × Nat)) (i : Nat) (s : Bool) :
    ∀ q ∈ recI place fb k c es i s, q.1 + 24 ≤ 392 := by
  cases s <;> simp [recI]

theorem ents_keep {g g' : Nat → BitVec 64} (h : ∀ j, 40 ≤ j → j ≤ 45 → g' j = g j) : ents g' = ents g := by
  simp only [ents, h 40 (by decide) (by decide), h 41 (by decide) (by decide), h 42 (by decide) (by decide),
    h 43 (by decide) (by decide), h 44 (by decide) (by decide), h 45 (by decide) (by decide)]

theorem gC_var [Kraken.Labels] {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {env : Env} {d2 : MachineData} {j : Nat} (hc : (exOf res resM).contains j = false) (hs : σs.lookup j = none) :
    gC σs res resM env d2 j = env.vars j := by
  rw [gC_gok σs res resM env d2 j hc]
  simp [sv, hs, Sym.eval]

theorem i_four {i : Nat} (hi : i < 4) {b : Bool}
    (h : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4) = b) :
    b = decide (i + 1 = 4) := by
  rw [add1_apply, eq_apply] at h
  subst h
  interval_cases i <;> decide

theorem tag_one (x : Nat) {b : Bool}
    (h : (!CmpOp.apply .eq .W32 (BitVec.ofNat 64 (x % 2 ^ 32)) (BitVec.ofNat 64 1)) = b) :
    b = !decide (x % 2 ^ 32 = 1) := by
  rw [eq32_one] at h
  exact h.symm

theorem ents_lt (g : Nat → BitVec 64) (i : Nat) : ((ents g).getD i (0, 0)).2 < 2 ^ 64 := by
  match i with
  | 0 => exact (g 40).isLt
  | 1 => exact (g 42).isLt
  | 2 => show 4 < 2 ^ 64; decide
  | 3 => exact (g 45).isLt
  | _ + 4 => show 0 < 2 ^ 64; decide

theorem ents_len (g : Nat → BitVec 64) : (ents g).length = 4 := rfl

/-- A pair without a column adds nothing to the sum. -/
theorem sumP_none {f : Nat} {es : List (Nat × Nat)} {i : Nat} (hi : i < es.length)
    (h : entSel (es.getD i (0, 0)) = none) : sumP f es (i + 1) = sumP f es i := by
  rw [sumP_succ f es hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  simp [h]

/-- A pair with a column adds its product. -/
theorem sumP_some {f : Nat} {es : List (Nat × Nat)} {i v : Nat} (hi : i < es.length)
    (h : entSel (es.getD i (0, 0)) = some v) : sumP f es (i + 1) = (sumP f es i).add (prod f v 0) := by
  rw [sumP_succ f es hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  simp [h]

theorem entSel_none {e : Nat × Nat} (h : ¬e.1 % 2 ^ 32 = 1) : entSel e = none := by
  unfold entSel
  split
  · exact absurd ‹_› h
  · rfl

theorem entSel_some {e : Nat × Nat} (h : e.1 % 2 ^ 32 = 1) : entSel e = some e.2 := by
  unfold entSel
  split
  · rfl
  · exact absurd h ‹_›

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-- **Term `i`'s tag and column**, as `cT1` loads them from the table. -/
theorem t1_tag {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cT1 P g st) {i : Nat} (hi : i < 4) (h24 : g 24 = BitVec.ofNat 64 i) :
    tagS.eval (cT1.envAt k g st.data) = BitVec.ofNat 64 (((ents g).getD i (0, 0)).1 % 2 ^ 32) ∧
      colS.eval (cT1.envAt k g st.data) = BitVec.ofNat 64 ((ents g).getD i (0, 0)).2 := by
  have hb0 : (cT1.envAt k g st.data).regions[0]? = some (g 17, 392) := by
    show (cT1.regions g)[0]? = _
    rw [region_get (by decide) (by decide)]
    rfl
  have h24' : (cT1.envAt k g st.data).vars 24 = BitVec.ofNat 64 i := h24
  have ld : ∀ w ∈ entW, ∀ m ≤ 8, (cT1.envAt k g st.data).load 0 w.off m =
      BitVec.ofNat 64 ((w.v.eval (cT1.envAt k g st.data)).toNat % 2 ^ (8 * m)) := fun w hw m hm => by
    have hr : w.r = 0 := by simp [entW] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hn : w.n = 8 := by simp [entW] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have ho : w.off + w.n ≤ 392 := by
      simp [entW] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [← hr]
    exact cut_load hA (entW_mem w hw) (by rw [hr]; exact hb0) ho (fun j hj => by
      rw [hr]; exact entW_none w hw j (by omega)) (by omega)
  have l : ∀ (o : Nat) (v : Sym) (m : Nat), m ≤ 8 → (⟨0, o, 8, v⟩ : Write) ∈ entW →
      (cT1.envAt k g st.data).load 0 o m = BitVec.ofNat 64 ((v.eval (cT1.envAt k g st.data)).toNat % 2 ^ (8 * m)) :=
    fun o v m hm hw => ld _ hw m hm
  have hlt : ∀ x : BitVec 64, x.toNat % 2 ^ (8 * 8) = x.toNat := fun x => Nat.mod_eq_of_lt x.isLt
  simp only [tagS, colS, ite_eq_lit h24']
  match i, hi with
  | 0, _ =>
    simp (config := { decide := true }) only [ite_true, ite_false]
    exact ⟨l 152 (.lit 1) 4 (by decide) (by decide),
      (l 160 (.var 40) 8 (by decide) (by decide)).trans (by rw [hlt]; rfl)⟩
  | 1, _ =>
    simp (config := { decide := true }) only [ite_true, ite_false]
    exact ⟨l 168 (.var 41) 4 (by decide) (by decide),
      (l 176 (.var 42) 8 (by decide) (by decide)).trans (by rw [hlt]; rfl)⟩
  | 2, _ =>
    simp (config := { decide := true }) only [ite_true, ite_false]
    exact ⟨l 184 (.var 43) 4 (by decide) (by decide), l 192 (.lit 4) 8 (by decide) (by decide)⟩
  | 3, _ =>
    simp (config := { decide := true }) only [ite_false]
    exact ⟨l 200 (.var 44) 4 (by decide) (by decide),
      (l 208 (.var 45) 8 (by decide) (by decide)).trans (by rw [hlt]; rfl)⟩

/-- The facts at term `i`'s head (`i > 0`): the sum of the first `i` terms' products a record at the frame's 72. -/
abbrev HT1 (rt : Runtime) (σ0 : RtState) (place : List Nat) (fb : FormRs) (tb : Option Node) (m0 : MachineData)
    (c : Nat) (es : List (Nat × Nat)) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Held rt (σT σ0 tb) m0 384 (GH place c es i) (rP (recI place fb (kOf m0) c es i true)) [] g d ∧ XR m0 True 280 d

/-- The facts after `malloc(16)` for term `i`'s key. -/
abbrev HM1 (rt : Runtime) (σ0 : RtState) (place : List Nat) (fb : FormRs) (tb : Option Node) (m0 : MachineData)
    (c : Nat) (es : List (Nat × Nat)) (i : Nat) (s : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HMal rt (σT σ0 tb) m0 384 (GI place c es i s) (rP (recI place fb (kOf m0) c es i s)) [] 50 16 g d ∧
    XR m0 True 280 d

/-- **Term 0**, from `cT0`: its tag `1`, `malloc(16)` for its key. -/
theorem t0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {es : List (Nat × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S σ0 tb m0 cT0 (HT0 rt σ0 place fb tb m0 c es) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S σ0 tb m0 (cTM1 false)
      (HM1 rt σ0 place fb tb m0 c es 0 false) g' st') st := by
  obtain ⟨⟨h22, h23⟩, hes⟩ : GE place c es g := hA.p.1.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := t0_regs
  exact p_mal (padF := fun _ => []) hmal hSr h (A := cT0) (B := cTM1 false) (by decide) (p := 8) (by decide) rfl rfl
    (fs := [(280, sum1 place fb (kOf m0) c)]) rfl hA (fun _ _ => blkIn_shortP (by decide) rfl) hm hpc t0_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) (by simp [t0_un]) (by simp) (fun _ => rfl) (fun _ => rfl)
    fun d2 _ => by
      have hk : ents (gC [(24, .lit 0), (57, .var 40), (60, .lit 0), (62, .lit 0)] [(.rax, 50)] []
          (cT0.envAt k g st.data) d2) = es := by
        rw [← hes]
        exact ents_keep fun j h1 h2 => by
          rw [gC_var (by simp [exOf]; omega) (by simp; omega)]; rfl
      refine ⟨⟨⟨⟨?_, ?_⟩, hk⟩, ?_⟩, ?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [gC_var (by decide) (by decide)]; exact h22
      · rw [gC_var (by decide) (by decide)]; exact h23
      · rw [gC_gok _ _ _ _ d2 24 rfl]; rfl
      · rw [← hes, gC_gok _ _ _ _ d2 57 rfl]
        rfl
      · rw [gC_gok _ _ _ _ d2 60 rfl]; rfl
      · rw [gC_gok _ _ _ _ d2 62 rfl]; rfl

/-- **Term `i`'s head**, from `cT1`: without a column, the next term or after the last the second `add`; with one,
`malloc(16)` for its key. -/
theorem t1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {es : List (Nat × Nat)} {i : Nat} (hi : i < 4)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP k S σ0 tb m0 cT1 (HT1 rt σ0 place fb tb m0 c es i) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (i + 1 = 4 ∧ ∃ g', AtP k S σ0 tb m0 cAdd (fun g d => Held rt (σT σ0 tb) m0 384 (GE place c es)
        (rP (recI place fb (kOf m0) c es (i + 1) true)) [] g d ∧ XR m0 True 280 d) g' st') ∨
      (i + 1 < 4 ∧ ∃ g', AtP k S σ0 tb m0 cT1 (HT1 rt σ0 place fb tb m0 c es (i + 1)) g' st') ∨
      (∃ g', AtP k S σ0 tb m0 (cTM1 true) (HM1 rt σ0 place fb tb m0 c es i true) g' st')) st := by
  have hS : 384 ≤ S := by omega
  obtain ⟨⟨⟨h22, h23⟩, hes⟩, h24⟩ : GH place c es i g := hA.p.1.2.1
  obtain ⟨htag, hcol⟩ := t1_tag hA hi h24
  have hl : i < es.length := by rw [← hes]; exact hi
  have hfour : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.var 24) (.lit 1)) (.lit 4)).eval
      (cT1.envAt k g st.data) = b → b = decide (i + 1 = 4) := fun {b} hb => i_four hi (by rw [← h24]; exact hb)
  have htg : ∀ {b : Bool}, (SBool.not (.cmp .eq .W32 tagS (.lit 1))).eval (cT1.envAt k g st.data) = b →
      b = !decide (((ents g).getD i (0, 0)).1 % 2 ^ 32 = 1) := fun {b} hb => tag_one _ (by
    have hb' : (!CmpOp.apply .eq .W32 (tagS.eval (cT1.envAt k g st.data)) (BitVec.ofNat 64 1)) = b := hb
    rw [htag] at hb'
    exact hb')
  have hkeep : ∀ (σs : List (Nat × Sym)), (∀ j, 40 ≤ j → j ≤ 45 → σs.lookup j = none) →
      ents (gOf σs (cT1.envAt k g st.data)) = es := fun σs hs => by
    rw [← hes]
    exact ents_keep fun j h1 h2 => by simp [gOf, sv, hs j h1 h2]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wT1 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inr (.inl ?_)),
      fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- after the last term, no column: the second `add`
    have h4 := hfour hcd.1
    have ht := htg hcd.2.1
    have hi4 : i + 1 = 4 := by simpa using h4.symm
    have hnone : entSel (es.getD i (0, 0)) = none := entSel_none (by rw [← hes]; simpa using ht.symm)
    refine ⟨hi4, gOf [] (cT1.envAt k g st.data), ?_⟩
    have := p_move h hS (A := cT1) (B := cAdd) (by decide) (by decide) rfl
      (fs := recI place fb (kOf m0) c es i true) (recI_head ..) hA (blkIn_shortP (by decide) rfl) hm hpc t1_cadd
      (edgeOk2_within t1_cadd) (by decide) (by decide) (fun q hq => nomatch hq) id
      (by simp [recI, movedRe, Tables.movedOk, t1_un.1, t1_un.2])
      (fun q hq => ⟨recI_fr _ _ _ _ _ _ _ q hq, recI_fr _ _ _ _ _ _ _ q hq⟩)
      (Q := GE place c es) fun hg => hg.1
    simp only [recI, ↓reduceIte] at this ⊢
    rw [sumP_none hl hnone]
    exact this
  · -- no column: the next term
    have h4 := hfour hcd.1
    have ht := htg hcd.2.1
    have hi4 : i + 1 < 4 := by
      have : ¬i + 1 = 4 := by simpa using h4.symm
      omega
    have hnone : entSel (es.getD i (0, 0)) = none := entSel_none (by rw [← hes]; simpa using ht.symm)
    refine ⟨hi4, gOf [(24, .bin .add .W64 (.var 24) (.lit 1))] (cT1.envAt k g st.data), ?_⟩
    have := p_move h hS (A := cT1) (B := cT1) (by decide) (by decide) rfl
      (fs := recI place fb (kOf m0) c es i true) (recI_head ..) hA (blkIn_shortP (by decide) rfl) hm hpc t1_loop
      (edgeOk2_within t1_loop) (by decide) (by decide) (fun q hq => ?_) id
      (by simp [recI, movedRe, Tables.movedOk, t1_un.1, t1_un.2])
      (fun q hq => ⟨recI_fr _ _ _ _ _ _ _ q hq, recI_fr _ _ _ _ _ _ _ q hq⟩)
      (Q := GH place c es (i + 1)) fun hg => ⟨⟨⟨h22, h23⟩, hkeep _ fun j h1 h2 => by simp; omega⟩, by
        show BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1) = _
        rw [h24, add1_apply]⟩
    · unfold HT1
      simp only [recI, ↓reduceIte] at this ⊢
      rw [sumP_none hl hnone]
      exact this
    · simp only [cT1, mk, List.mem_singleton] at hq
      subst hq
      show (BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1)).toNat < 4
      rw [h24, add1_apply, BitVec.toNat_ofNat]
      omega
  · -- a column: `malloc(16)` for its key
    have ht := htg hcd.1
    have h1 : ((ents g).getD i (0, 0)).1 % 2 ^ 32 = 1 := by simpa using ht.symm
    obtain ⟨hr1, hr2⟩ := t1_regs
    have hv := ents_lt g i
    refine Eventually.mono (p_mal (padF := fun _ => []) hmal hSr h (A := cT1) (B := cTM1 true) (by decide) (p := 8)
      (by decide) rfl rfl (fs := recI place fb (kOf m0) c es i true) (recI_head ..) hA
      (fun _ _ => blkIn_shortP (by decide) rfl) hm hpc t1_call (by decide) (by decide) hr1 hr2 (by decide) (by decide)
      (by simp [recI, t1_un1.1, t1_un1.2]) (recI_fr _ _ _ _ _ _ _) (fun _ => rfl) (fun _ => rfl) fun d2 _ => by
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_, fun h => nomatch h⟩
        · rw [gC_var (by decide) (by decide)]; exact h22
        · rw [gC_var (by decide) (by decide)]; exact h23
        · rw [← hes]
          exact ents_keep fun j h1 h2 => by rw [gC_var (by simp [exOf]; omega) (by simp; omega)]; rfl
        · rw [gC_var (by decide) (by decide)]; exact h24
        · rw [gC_gok _ _ _ _ d2 57 rfl, show sv [(57, colS)] 57 = colS from rfl, hcol, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hv, ← hes]
          exact entSel_some h1) fun _ h => .inr (.inr h)

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
