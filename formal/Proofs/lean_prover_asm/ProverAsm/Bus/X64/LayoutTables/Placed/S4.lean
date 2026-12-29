module

public import ProverAsm.Bus.X64.LayoutTables.Placed.S3

/-!
# `placed`: a term with a column, to its product's leaf

Term `i` with a column `v`: the key `[min(f, v), max(f, v)]` from `malloc(16)`, the leaf from `malloc(544)`
(`tm1_step` to `tm2_step`), with the sum so far at the frame's 72 or, at term 0 (`s = false`), none.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape)
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8

set_option Elab.async false

@[expose] public section

/-- The ghosts of term `i` with its key `[min(f, v), max(f, v)]`, `v` its column (`g 57`). -/
def GK2 (place : List Nat) (c : Nat) (es : List (Nat × Nat)) (i : Nat) (s : Bool) (g : Nat → BitVec 64) : Prop :=
  GI place c es i s g ∧ g 55 = BitVec.ofNat 64 (min (place.getD c 0) (g 57).toNat) ∧
    g 56 = BitVec.ofNat 64 (max (place.getD c 0) (g 57).toNat)

theorem maxS2_toNat [Kraken.Labels] (env : Env) (x y : Sym) :
    ((maxS2 x y).eval env).toNat = max (x.eval env).toNat (y.eval env).toNat := by
  show (if (CmpOp.apply .ult .W64 (x.eval env) (y.eval env) || CmpOp.apply .eq .W64 (x.eval env) (y.eval env))
    = true then y.eval env else x.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [ult_apply, eq_apply]
  by_cases h2 : a = b
  · subst h2; simp
  · have h3 : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
    by_cases h1 : a.toNat < b.toNat <;> simp [h1, h2] <;> omega

theorem Held.monoP [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {F : Nat}
    {P Q : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : Held rt σ0 m0 F P r pad g d) (hPQ : P g → Q g) : Held rt σ0 m0 F Q r pad g d :=
  ⟨h.1, hPQ h.2.1, h.2.2⟩

theorem sumP_four {f : Nat} {es : List (Nat × Nat)} (hl : es.length = 4) {ls : List Nat}
    (hfm : es.filterMap entSel = ls) : sumP f es 4 = FormRs.sum (ls.map (prod f · 0)) := by
  unfold sumP
  rw [List.take_of_length_le (by omega), hfm]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-- **The key's buffer**, from `cTM1 s` to `cTN1 s`: a null block stops at `handle_alloc_error`. -/
theorem tm1_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    {es : List (Nat × Nat)} {i : Nat} (s : Bool) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 (cTM1 s) (HM1 rt σ0 place fb tb m0 c es i s) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 (cTN1 s)
      (fun g d => Held rt (σT σ0 tb) m0 384 (GI place c es i s) (rP (recI place fb (kOf m0) c es i s)) [(g 50, 16)]
        g d ∧ XR m0 True 280 d) g' st') st := by
  cases s
  · refine At2.walk hp hA (cuts := cuts) (jt := jt) wTM1f ⟨rfl, trivial, trivial⟩
      ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
        fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
    have hnz : g 50 ≠ 0 := fun h0 => by
      have := (zero_test (.var 50) hc.1).mpr h0
      cases this
    have hB := p_blk h hS (A := cTM1 false) (B := cTN1 false) (by decide) rfl (by decide) rfl (by decide)
      (by decide) hA hnz (blkIn_shortP (by decide) rfl) hm hpc tm1_edge.1 tm1_within.1 (by decide)
      (fun q hq => nomatch hq)
    exact hB.reP hB.p
  · refine At2.walk hp hA (cuts := cuts) (jt := jt) wTM1t ⟨rfl, trivial, trivial⟩
      ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
        fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
    have hnz : g 50 ≠ 0 := fun h0 => by
      have := (zero_test (.var 50) hc.1).mpr h0
      cases this
    have hB := p_blk h hS (A := cTM1 true) (B := cTN1 true) (by decide) rfl (by decide) rfl (by decide)
      (by decide) hA hnz (blkIn_shortP (by decide) rfl) hm hpc tm1_edge.2 tm1_within.2 (by decide)
      (fun q hq => nomatch hq)
    exact hB.reP hB.p

/-- The ghosts kept by the key's `malloc(544)`. -/
theorem gk2_of {place : List Nat} {c : Nat} {es : List (Nat × Nat)} {i : Nat} {s : Bool} {g : Nat → BitVec 64}
    (hg : GI place c es i s g) (hf : place.getD c 0 < 2 ^ 64) {env : Env} (henv : env.vars = g) (d2 : MachineData) :
    GK2 place c es i s (gC σKey [(.rax, 51)] [] env d2) := by
  obtain ⟨⟨⟨⟨h22, h23⟩, hes⟩, h24⟩, h57, h60⟩ := hg
  have hv : ∀ j, j ≠ 51 → j ≠ 55 → j ≠ 56 → gC σKey [(.rax, 51)] [] env d2 j = g j := fun j h1 h2 h3 => by
    rw [gC_var (by simp [exOf]; omega) (by simp [σKey]; omega), henv]
  have h57' : (g 57).toNat < 2 ^ 64 := (g 57).isLt
  refine ⟨⟨⟨⟨⟨by rw [hv 22 (by decide) (by decide) (by decide)]; exact h22,
    by rw [hv 23 (by decide) (by decide) (by decide)]; exact h23⟩, by
      rw [← hes]; exact ents_keep fun j h1 h2 => hv j (by omega) (by omega) (by omega)⟩,
    by rw [hv 24 (by decide) (by decide) (by decide)]; exact h24⟩,
    by rw [hv 57 (by decide) (by decide) (by decide)]; exact h57, fun hs => ?_⟩, ?_, ?_⟩
  · rw [hv 60 (by decide) (by decide) (by decide), hv 62 (by decide) (by decide) (by decide)]; exact h60 hs
  · rw [gC_gok _ _ _ _ d2 55 rfl, hv 57 (by decide) (by decide) (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [show sv σKey 55 = minS (.var 57) (.var 23) from rfl, minS_toNat]
    show min (env.vars 57).toNat (env.vars 23).toNat = _
    rw [henv, h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := Nat.min_le_left (place.getD c 0) (g 57).toNat; omega), Nat.min_comm]
  · rw [gC_gok _ _ _ _ d2 56 rfl, hv 57 (by decide) (by decide) (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [show sv σKey 56 = maxS2 (.var 57) (.var 23) from rfl, maxS2_toNat]
    show max (env.vars 57).toNat (env.vars 23).toNat = _
    rw [henv, h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨hf, h57'⟩),
      Nat.max_comm]

/-- **The key and `malloc(544)`**, from `cTN1 s` to `cTM2 s`. -/
theorem tn1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {es : List (Nat × Nat)} {i : Nat} (s : Bool)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 (cTN1 s) (fun g d => Held rt (σT σ0 tb) m0 384 (GI place c es i s)
      (rP (recI place fb (kOf m0) c es i s)) [(g 50, 16)] g d ∧ XR m0 True 280 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k S σ0 tb m0 (cTM2 s)
      (fun g d => HMal rt (σT σ0 tb) m0 384 (GK2 place c es i s) (rP (recI place fb (kOf m0) c es i s))
        [(g 50, 16)] 51 544 g d ∧ XR m0 True 280 d) g' st') st := by
  have hf := place_lt h c
  cases s
  · refine At2.walk hp hA (cuts := cuts) (jt := jt) wTN1f ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    obtain ⟨hr1, hr2, -, -⟩ := tn1_regs
    exact p_mal (padF := fun g => [(g 50, 16)]) hmal hSr h (A := cTN1 false) (B := cTM2 false) (by decide) (p := 9)
      (by decide) rfl rfl (recI_head ..) hA
      (fun _ hL => mk_blkIn8 (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc tn1_call.1 (by decide)
      (by decide) hr1 hr2 (by decide) (by decide) (by simp [recI, tn1_un.1]) (recI_fr _ _ _ _ _ _ _) (fun _ => rfl)
      (fun _ => rfl) fun d2 hg => gk2_of hg hf rfl d2
  · refine At2.walk hp hA (cuts := cuts) (jt := jt) wTN1t ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    obtain ⟨-, -, hr1, hr2⟩ := tn1_regs
    exact p_mal (padF := fun g => [(g 50, 16)]) hmal hSr h (A := cTN1 true) (B := cTM2 true) (by decide) (p := 9)
      (by decide) rfl rfl (recI_head ..) hA
      (fun _ hL => mk_blkIn8 (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc tn1_call.2 (by decide)
      (by decide) hr1 hr2 (by decide) (by decide) (by simp [recI, tn1_un.2.1, tn1_un.2.2]) (recI_fr _ _ _ _ _ _ _)
      (fun _ => rfl) (fun _ => rfl) fun d2 hg => gk2_of hg hf rfl d2

/-- **The leaf**, from `cTM2 s` to `cTN2 s`: a null block stops at `handle_alloc_error`. -/
theorem tm2_step (hp : Placed code k) (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hS : 384 ≤ S) {c : Nat}
    {es : List (Nat × Nat)} {i : Nat} (s : Bool) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 (cTM2 s) (fun g d => HMal rt (σT σ0 tb) m0 384 (GK2 place c es i s)
      (rP (recI place fb (kOf m0) c es i s)) [(g 50, 16)] 51 544 g d ∧ XR m0 True 280 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 (cTN2 s)
      (fun g d => Held rt (σT σ0 tb) m0 384 (GK2 place c es i s) (rP (recI place fb (kOf m0) c es i s))
        [(g 50, 16), (g 51, 544)] g d ∧ XR m0 True 280 d) g' st') st := by
  have hA' : AtP k S σ0 tb m0 (cTM2 s) (fun g' d => HMal rt (σT σ0 tb) m0 384 (GK2 place c es i s)
      (rP (recI place fb (kOf m0) c es i s)) [(g 50, 16)] 51 544 g' d ∧ XR m0 True 280 d) g st := hA.reP hA.p
  cases s
  · refine At2.walk hp hA' (cuts := cuts) (jt := jt) wTM2f ⟨rfl, trivial, trivial⟩
      ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
        fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
    have hnz : g 51 ≠ 0 := fun h0 => by
      have := (zero_test (.var 51) hc.1).mpr h0
      cases this
    have hB := p_blk h hS (A := cTM2 false) (B := cTN2 false) (by decide) rfl (by decide) rfl (by decide)
      (by decide) (pad := [(g 50, 16)]) hA' hnz
      (mk_blkIn8 (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => by simpa using hx) hm hpc tm2_edge.1
      tm2_within.1 (by decide) (fun q hq => nomatch hq)
    exact hB.reP hB.p
  · refine At2.walk hp hA' (cuts := cuts) (jt := jt) wTM2t ⟨rfl, trivial, trivial⟩
      ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
        fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
    have hnz : g 51 ≠ 0 := fun h0 => by
      have := (zero_test (.var 51) hc.1).mpr h0
      cases this
    have hB := p_blk h hS (A := cTM2 true) (B := cTN2 true) (by decide) rfl (by decide) rfl (by decide)
      (by decide) (pad := [(g 50, 16)]) hA' hnz
      (mk_blkIn8 (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => by simpa using hx) hm hpc tm2_edge.2
      tm2_within.2 (by decide) (fun q hq => nomatch hq)
    exact hB.reP hB.p

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
