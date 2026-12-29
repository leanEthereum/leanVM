module

public import ProverAsm.Bus.X64.LayoutTables.LL.A

/-!
# `layout_limb`: `b`'s form and the array

After `a`'s two forms (`aP2`), the tag word of `b` (ghost 27) decides: `b` set, `prod(flag, b, 0)`; `b` unset, the
array. `prod(flag, b, 0)` (`bP` to `bN2`, after `a`'s forms, `t`, or alone): the key `[min(flag, b), max(flag, b)]`
and the leaf from two `malloc`s, the form a record at the frame's 128 as the array is built (`cR`), the other
records moved with it (`ρA`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP formW leafW keyW hasWord wroteLen)
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb

set_option Elab.async false

@[expose] public section

/-- A tag word's low bit, as `testb $1` reads it. -/
theorem tag_test [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval env = decide ((env.vars j).toNat % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  generalize env.vars j = x
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A tag word's low bit set, as `testb $1; jne` reads it. -/
theorem tag_not [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0))).eval env =
      decide ((env.vars j).toNat % 2 = 1) := by
  show (!(SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.lit 1)) (.lit 0)).eval env) = _
  rw [tag_test]
  by_cases h : (env.vars j).toNat % 2 = 0
  · simp [h]
  · simp [h]; omega

/-- The records' offsets as the array is built: `col(a, 0)` from 168 to 64, `prod(flag, a, 0)` from 48 to 96. -/
def ρA (o : Nat) : Nat := if o = 168 then 64 else if o = 48 then 96 else o

/-- `a`'s two forms. -/
abbrev aFs (F1 F2 : FormRs) : List (Nat × FormRs) := [(168, F1), (48, F2)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → Prop}

/-- `b`'s tag word's low bit (ghost 27). -/
abbrev BSet (g : Nat → BitVec 64) : Prop := (g 27).toNat % 2 = 1

/-- **After `a`'s two forms**: `b` set, to `prod(flag, b, 0)`; else to the array, the records moved. -/
theorem ap2_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {F1 F2 : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aP2 (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (BSet g ∧ ∃ g', AtLL k S σ0 m0 (bP true)
          (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [] g d) g' st') ∨
      (¬BSet g ∧ ∃ g', AtLL k S σ0 m0 (cR [true, true, false])
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(64, F1), (96, F2)]) [] g d) g' st')) st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAP2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨?_, gOf [] (aP2.envAt k g st.data), ?_⟩),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨?_, gOf [] (aP2.envAt k g st.data), ?_⟩), trivial⟩
  · have h1 : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.var 27) (.lit 1)) (.lit 0))).eval
        (aP2.envAt k g st.data) = true := hc.1
    rw [tag_not] at h1
    exact of_decide_eq_true h1
  · have hB := l_edge h hS (A := aP2) (B := bP true) (by decide) (p := 7) (by decide) rfl hA h22
      (blkIn_short (by decide) rfl) hm hpc ap2_b (edgeOk2_within ap2_b) (by decide +kernel) (by decide +kernel)
      (fun q hq => nomatch hq) id (by simp [movedRe, Tables.movedOk, ap2_un]) (fun q hq => by
        simp at hq; rcases hq with rfl | rfl <;> simp) (fun q hq h => h) (fun h => h)
    exact hB.withP (by simpa using hB.p)
  · have h1 : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.var 27) (.lit 1)) (.lit 0))).eval
        (aP2.envAt k g st.data) = false := hc.1
    rw [tag_not] at h1
    exact of_decide_eq_false h1
  · have hB := l_edge h hS (A := aP2) (B := cR [true, true, false]) (by decide) (p := 7) (by decide) rfl hA h22
      (blkIn_short (by decide) rfl) hm hpc ap2_r (edgeOk2_within ap2_r) (by decide +kernel) (by decide +kernel)
      (fun q hq => nomatch hq) ρA (by simp [movedRe, ρA, ap2_mv]) (fun q hq => by
        simp at hq; rcases hq with rfl | rfl <;> simp [ρA]) (fun q hq h => nomatch h) (fun h => h)
    exact hB.withP hB.p

/-- **`malloc(16)`**, from `bP true` to `bM1 true`. -/
theorem bpt_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F1 F2 : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bP true) (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (bM1 true)
      (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [] 54 16 g d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBPt ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := bpt_regs
  exact l_mal (padF := fun _ => []) hmal hSr h (A := bP true) (B := bM1 true) (by decide) (p := 7) (by decide) rfl
    hA h22 (fun L _ => blkIn_short (by decide) rfl) hm hpc bpt_call (by decide +kernel)
    (by decide +kernel) hr1 hr2 (by decide) (by decide) (by simp [bpt_un])
        (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> simp)
    (fun d2 q hq => by simp [bM1, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => keep_gC (by simp) (by simp) (by simp) hP hP')

/-- **After `malloc(16)`**: a null block stops; a block is region 7 at `bN1 true`. -/
theorem bm1t_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {F1 F2 : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bM1 true) (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [] 54 16 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (bN1 true)
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [(g' 54, 16)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBM1t ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] ((bM1 true).envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 54 ≠ 0 := fun h0 => by
    have := (zero_test (.var 54) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun _ => []) h hS (A := bM1 true) (B := bN1 true) (by decide) rfl (by decide) rfl
    (by decide) (by decide) hA h22 hnz (blkIn_short (by decide) rfl) hm hpc bm1t_edge bm1t_within (by decide)
    (fun q hq => nomatch hq)
  exact hB.withP hB.p

/-- **The key `[min(flag, b), max(flag, b)]` and `malloc(544)`**, from `bN1 true` to `bM2 true`. -/
theorem bn1t_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F1 F2 : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bN1 true) (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [(g 54, 16)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (bM2 true)
      (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [(g 54, 16)] 57 544 g d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBN1t ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := bn1t_regs
  exact l_mal (padF := fun g => [(g 54, 16)]) hmal hSr h (A := bN1 true) (B := bM2 true) (by decide) (p := 8)
    (by decide) rfl hA h22 (fun L hL => mk_blkIn7 rfl (by decide) (by decide) (by simpa using hL)) hm hpc bn1t_call
    (by decide +kernel) (by decide +kernel) hr1 hr2 (by decide) (by decide) (by simp [bn1t_un])
        (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> simp)
    (fun d2 q hq => by simp [bM2, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => keep_gC (by simp) (by simp) (by simp) hP hP')

/-- **After `malloc(544)`**: a null block stops; a block is region 8 at `bN2 true`. -/
theorem bm2t_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {F1 F2 : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bM2 true)
        (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [(g 54, 16)] 57 544 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (bN2 true)
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [(g' 54, 16), (g' 57, 544)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBM2t ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] ((bM2 true).envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 57 ≠ 0 := fun h0 => by
    have := (zero_test (.var 57) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun g => [(g 54, 16)]) h hS (A := bM2 true) (B := bN2 true) (by decide) rfl (by decide) rfl
    (by decide) (by decide) hA h22 hnz (mk_blkIn7 rfl (by decide) (by decide) (by simp)) hm hpc bm2t_edge
    bm2t_within (by decide) (fun q hq => nomatch hq)
  exact hB.withP hB.p

/-- **`prod(flag, b, 0)` built inline**, a record at the frame's 128, the array built, from `bN2 true` to `cR`. -/
theorem bn2t_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {F1 F2 : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bN2 true)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [(g 54, 16), (g 57, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (cR [true, true, true])
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL ([(64, F1), (96, F2)] ++ [(128, prodF g' 58 59)]))
          [] g' d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBN2t ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf [] ((bN2 true).envAt k g st.data), ?_⟩, trivial⟩
  have hB := l_inline (padF := fun g => [(g 54, 16), (g 57, 544)]) h hS (A := bN2 true) (B := cR [true, true, true])
    (by decide) (p := 7) (by decide) rfl rfl hA h22 (mk_blkIn7 rfl (by decide) (by decide) (by simp)) hm hpc
    bn2t_edge (edgeOk2_within bn2t_edge) (by decide +kernel) (by decide +kernel) ρA (by simp [movedRe, ρA, bn2t_mv])
        (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> simp [ρA])
    (fun q hq h => nomatch h) (od := 128) (rk := 7) (rl := 8) (n := 2) (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by simp) (ks := [.var 58, .var 59]) rfl bn2t_inline bn2t_len (List.Perm.swap _ _ _) (fun h => h)
  exact hB.withP hB.p

/-- **`malloc(16)`**, from `bP false` to `bM1 false`. -/
theorem bpf_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bP false) (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ([])) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (bM1 false)
      (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL ([])) [] 54 16 g d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBPf ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := bpf_regs
  exact l_mal (padF := fun _ => []) hmal hSr h (A := bP false) (B := bM1 false) (by decide) (p := 7) (by decide) rfl
    hA h22 (fun L _ => blkIn_short (by decide) rfl) hm hpc bpf_call (by decide +kernel)
    (by decide +kernel) hr1 hr2 (by decide) (by decide) rfl (fun q hq => nomatch hq)
    (fun d2 q hq => by simp [bM1, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => keep_gC (by simp) (by simp) (by simp) hP hP')

/-- **After `malloc(16)`**: a null block stops; a block is region 7 at `bN1 false`. -/
theorem bm1f_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bM1 false) (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL ([])) [] 54 16 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (bN1 false)
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL ([])) [(g' 54, 16)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBM1f ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] ((bM1 false).envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 54 ≠ 0 := fun h0 => by
    have := (zero_test (.var 54) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun _ => []) h hS (A := bM1 false) (B := bN1 false) (by decide) rfl (by decide) rfl
    (by decide) (by decide) hA h22 hnz (blkIn_short (by decide) rfl) hm hpc bm1f_edge bm1f_within (by decide)
    (fun q hq => nomatch hq)
  exact hB.withP hB.p

/-- **The key `[min(flag, b), max(flag, b)]` and `malloc(544)`**, from `bN1 false` to `bM2 false`. -/
theorem bn1f_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bN1 false) (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ([])) [(g 54, 16)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (bM2 false)
      (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL ([])) [(g 54, 16)] 57 544 g d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBN1f ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := bn1f_regs
  exact l_mal (padF := fun g => [(g 54, 16)]) hmal hSr h (A := bN1 false) (B := bM2 false) (by decide) (p := 8)
    (by decide) rfl hA h22 (fun L hL => mk_blkIn7 rfl (by decide) (by decide) (by simpa using hL)) hm hpc bn1f_call
    (by decide +kernel) (by decide +kernel) hr1 hr2 (by decide) (by decide) rfl (fun q hq => nomatch hq)
    (fun d2 q hq => by simp [bM2, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => keep_gC (by simp) (by simp) (by simp) hP hP')

/-- **After `malloc(544)`**: a null block stops; a block is region 8 at `bN2 false`. -/
theorem bm2f_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bM2 false) (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL ([])) [(g 54, 16)] 57 544 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (bN2 false)
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL ([])) [(g' 54, 16), (g' 57, 544)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBM2f ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] ((bM2 false).envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 57 ≠ 0 := fun h0 => by
    have := (zero_test (.var 57) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun g => [(g 54, 16)]) h hS (A := bM2 false) (B := bN2 false) (by decide) rfl
      (by decide) rfl
    (by decide) (by decide) hA h22 hnz (mk_blkIn7 rfl (by decide) (by decide) (by simp)) hm hpc bm2f_edge
    bm2f_within (by decide) (fun q hq => nomatch hq)
  exact hB.withP hB.p

/-- **`prod(flag, b, 0)` built inline**, a record at the frame's 128, the array built, from `bN2 false` to `cR`. -/
theorem bn2f_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bN2 false)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ([])) [(g 54, 16), (g 57, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (cR [false, false, true])
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL ([] ++ [(128, prodF g' 58 59)])) [] g' d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBN2f ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf [] ((bN2 false).envAt k g st.data), ?_⟩, trivial⟩
  have hB := l_inline (padF := fun g => [(g 54, 16), (g 57, 544)]) h hS (A := bN2 false) (B := cR [false, false, true])
    (by decide) (p := 7) (by decide) rfl rfl hA h22 (mk_blkIn7 rfl (by decide) (by decide) (by simp)) hm hpc
    bn2f_edge (edgeOk2_within bn2f_edge) (by decide +kernel) (by decide +kernel) id rfl (fun q hq => nomatch hq)
    (fun q hq h => nomatch h) (od := 128) (rk := 7) (rl := 8) (n := 2) (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by simp) (ks := [.var 58, .var 59]) rfl bn2f_inline bn2f_len (List.Perm.swap _ _ _) (fun h => h)
  exact hB.withP hB.p

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
