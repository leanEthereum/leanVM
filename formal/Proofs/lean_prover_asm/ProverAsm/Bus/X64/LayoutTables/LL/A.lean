module

public import ProverAsm.Bus.X64.LayoutTables.LL.Kit

/-!
# `layout_limb`: `a`'s two forms

With `a` set, from `malloc(8)`'s return (`aM1`): the key `[a]` and the leaf of `col(a, 0)` from two `malloc`s, the form
a record at the frame's 168 (`aP1`); then the key `[min(flag, a), max(flag, a)]` and the leaf of `prod(flag, a, 0)`,
a record at the frame's 48 (`aP2`). The facts `P` the ghosts below 50 hold are kept (`PK`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP formW leafW keyW hasWord wroteLen)
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb

set_option Elab.async false

@[expose] public section

/-- Facts of the ghosts below 50 only: kept by any step that names no ghost below 50. -/
def PK (P : (Nat → BitVec 64) → Prop) : Prop := ∀ g g' : Nat → BitVec 64, (∀ j < 50, g' j = g j) → P g → P g'

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem sv_low {σs : List (Nat × Sym)} (hσ : ∀ q ∈ σs, 50 ≤ q.1) {j : Nat} (hj : j < 50) : sv σs j = .var j := by
  unfold sv
  suffices hn : σs.lookup j = none by rw [hn]; rfl
  induction σs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨a, b⟩ := q
    have h1 : 50 ≤ a := hσ (a, b) List.mem_cons_self
    have hne : (j == a) = false := by simp; omega
    simp only [List.lookup, hne]
    exact ih fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')

theorem gOf_low {σs : List (Nat × Sym)} (hσ : ∀ q ∈ σs, 50 ≤ q.1) {env : Env} {j : Nat} (hj : j < 50) :
    gOf σs env j = env.vars j := by
  unfold gOf
  rw [sv_low hσ hj]
  rfl

theorem gC_low {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hσ : ∀ q ∈ σs, 50 ≤ q.1) (hres : ∀ q ∈ res, 50 ≤ q.2) (hresM : ∀ q ∈ resM, 50 ≤ q.2.2) {env : Env}
    {d2 : MachineData} {j : Nat} (hj : j < 50) : gC σs res resM env d2 j = env.vars j := by
  unfold gC
  rw [List.find?_eq_none.mpr fun q hq => by have := hres q hq; simp; omega,
    List.find?_eq_none.mpr fun q hq => by have := hresM q hq; simp; omega]
  exact (congrArg (·.eval env) (sv_low hσ hj)).trans rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → Prop}

/-- The ghosts at a cut: `missing`'s address, and `P`. -/
abbrev PL (m0 : MachineData) (P : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) : Prop := MissG m0 g ∧ P g

omit [Host] in
theorem pl_keep (hP : PK P) {g g' : Nat → BitVec 64} (hk : ∀ j < 50, g' j = g j) (h : PL m0 P g) : PL m0 P g' :=
  ⟨by unfold MissG; rw [hk 22 (by decide)]; exact h.1, hP g g' hk h.2⟩

/-- **After `malloc(8)`**: a null block stops; a block is region 7 at `aN1`. -/
theorem am1_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aM1 (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL []) [] 50 8 g d) g st) (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 aN1
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL []) [(g' 50, 8)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] (aM1.envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun _ => []) h hS (A := aM1) (B := aN1) (by decide) rfl (by decide) rfl (by decide)
      (by decide) hA h22 hnz
    (blkIn_short (by decide) rfl) hm hpc am1_edge am1_within (by decide) (fun q hq => nomatch hq)
  exact hB.withP hB.p

/-- The ghosts below 50 kept by a call that names none of them. -/
theorem keep_gC {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hσ : ∀ q ∈ σs, 50 ≤ q.1) (hres : ∀ q ∈ res, 50 ≤ q.2) (hresM : ∀ q ∈ resM, 50 ≤ q.2.2) (hP : PK P)
    {c : Cut2} {g : Nat → BitVec 64} {d d2 : MachineData} (h : PL m0 P g) :
    PL m0 P (gC σs res resM (c.envAt k g d) d2) :=
  pl_keep hP (fun _ hj => gC_low hσ hres hresM hj) h

/-- **The key's buffer and `malloc(544)`**, from `aN1` to `aM2`. -/
theorem an1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aN1 (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL []) [(g 50, 8)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 aM2
      (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL []) [(g 50, 8)] 51 544 g d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAN1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := an1_regs
  exact l_mal (padF := fun g => [(g 50, 8)]) hmal hSr h (A := aN1) (B := aM2) (by decide) (p := 8) (by decide) rfl
    hA h22 (fun L hL => mk_blkIn7 rfl (by decide) (by decide) (by simpa using hL)) hm hpc an1_call (by decide +kernel)
    (by decide +kernel) hr1 hr2 (by decide) (by decide) rfl (fun q hq => nomatch hq)
    (fun d2 q hq => by simp [aM2, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => keep_gC (by simp) (by simp) (by simp) hP hP')

/-- **After `malloc(544)`**: a null block stops; a block is region 8 at `aN2`. -/
theorem am2_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aM2 (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL []) [(g 50, 8)] 51 544 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 aN2
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL []) [(g' 50, 8), (g' 51, 544)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] (aM2.envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun g => [(g 50, 8)]) h hS (A := aM2) (B := aN2) (by decide) rfl (by decide) rfl
    (by decide) (by decide) hA h22 hnz
    (mk_blkIn7 rfl (by decide) (by decide) (by simp)) hm hpc am2_edge am2_within (by decide)
    (fun q hq => nomatch hq)
  exact hB.withP hB.p

/-- `col(a, 0)`'s form: the key `[a]`, the value `E::ONE`. -/
abbrev colF (g : Nat → BitVec 64) : FormRs := .term [(g 25).toNat] (eNew 1 0 0)

/-- **`col(a, 0)` built inline**, a record at the frame's 168, from `aN2` to `aP1`. -/
theorem an2_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aN2 (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL []) [(g 50, 8), (g 51, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 aP1
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL [(168, colF g')]) [] g' d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAN2 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf [] (aN2.envAt k g st.data), ?_⟩, trivial⟩
  have hB := l_inline (padF := fun g => [(g 50, 8), (g 51, 544)]) h hS (A := aN2) (B := aP1) (by decide) (p := 7)
      (by decide) rfl rfl hA h22
    (mk_blkIn7 rfl (by decide) (by decide) (by simp)) hm hpc an2_edge (edgeOk2_within an2_edge) (by decide +kernel)
    (by decide +kernel) id rfl (fun q hq => nomatch hq) (fun q hq => nomatch hq) (od := 168) (rk := 7) (rl := 8)
    (n := 1) (by decide) (by decide) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 25]) rfl an2_inline an2_len
    (List.Perm.swap _ _ _) (fun h => h)
  exact hB.withP hB.p

/-- **`malloc(16)`**, from `aP1` to `aM3`. -/
theorem ap1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aP1 (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 aM3
      (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [] 52 16 g d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAP1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := ap1_regs
  exact l_mal (padF := fun _ => []) hmal hSr h (A := aP1) (B := aM3) (by decide) (p := 7) (by decide) rfl
    hA h22 (fun L _ => blkIn_short (by decide) rfl) hm hpc ap1_call (by decide +kernel)
    (by decide +kernel) hr1 hr2 (by decide) (by decide) (by simp [ap1_un]) (fun q hq => by simp at hq; subst hq; simp)
    (fun d2 q hq => by simp [aM3, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => keep_gC (by simp) (by simp) (by simp) hP hP')

/-- **After `malloc(16)`**: a null block stops; a block is region 7 at `aN3`. -/
theorem am3_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {F : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aM3 (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [] 52 16 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 aN3
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [(g' 52, 16)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAM3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] (aM3.envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun _ => []) h hS (A := aM3) (B := aN3) (by decide) rfl (by decide) rfl (by decide)
    (by decide) hA h22 hnz (blkIn_short (by decide) rfl) hm hpc am3_edge am3_within (by decide)
    (fun q hq => nomatch hq)
  exact hB.withP hB.p

/-- **The key `[min(flag, a), max(flag, a)]` and `malloc(544)`**, from `aN3` to `aM4`. -/
theorem an3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aN3 (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [(g 52, 16)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 aM4
      (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [(g 52, 16)] 53 544 g d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAN3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := an3_regs
  exact l_mal (padF := fun g => [(g 52, 16)]) hmal hSr h (A := aN3) (B := aM4) (by decide) (p := 8) (by decide) rfl
    hA h22 (fun L hL => mk_blkIn7 rfl (by decide) (by decide) (by simpa using hL)) hm hpc an3_call
    (by decide +kernel) (by decide +kernel) hr1 hr2 (by decide) (by decide) (by simp [an3_un])
    (fun q hq => by simp at hq; subst hq; simp) (fun d2 q hq => by simp [aM4, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => keep_gC (by simp) (by simp) (by simp) hP hP')

/-- **After `malloc(544)`**: a null block stops; a block is region 8 at `aN4`. -/
theorem am4_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {F : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aM4 (fun g d => HMal rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [(g 52, 16)] 53 544 g d) g st)
    (h22 : MissG m0 g) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 aN4
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [(g' 52, 16), (g' 53, 544)] g' d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAM4 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf [] (aM4.envAt k g st.data), ?_⟩), trivial⟩
  have hnz : g 53 ≠ 0 := fun h0 => by
    have := (zero_test (.var 53) hc.1).mpr h0
    cases this
  have hB := l_blk (padF := fun g => [(g 52, 16)]) h hS (A := aM4) (B := aN4) (by decide) rfl (by decide) rfl
    (by decide) (by decide) hA h22 hnz (mk_blkIn7 rfl (by decide) (by decide) (by simp)) hm hpc am4_edge am4_within
    (by decide) (fun q hq => nomatch hq)
  exact hB.withP hB.p

/-- `prod(flag, a, 0)`'s form: the key `[min(flag, a), max(flag, a)]` (ghosts 55, 56), the value `E::ONE`. -/
abbrev prodF (g : Nat → BitVec 64) (i j : Nat) : FormRs := .term [(g i).toNat, (g j).toNat] (eNew 1 0 0)

/-- **`prod(flag, a, 0)` built inline**, a record at the frame's 48, from `aN4` to `aP2`. -/
theorem an4_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {F : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aN4
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [(g 52, 16), (g 53, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 aP2
      (fun g' d => Held rt σ0 m0 544 (PL m0 P) (rL [(168, F), (48, prodF g' 55 56)]) [] g' d) g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAN4 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf [] (aN4.envAt k g st.data), ?_⟩, trivial⟩
  have hB := l_inline (padF := fun g => [(g 52, 16), (g 53, 544)]) h hS (A := aN4) (B := aP2) (by decide) (p := 7)
    (by decide) rfl rfl hA h22 (mk_blkIn7 rfl (by decide) (by decide) (by simp)) hm hpc an4_edge
    (edgeOk2_within an4_edge) (by decide +kernel) (by decide +kernel) id
    (by simp [movedRe, Tables.movedOk, an4_un]) (fun q hq => by simp at hq; subst hq; simp) (fun q hq h => h) (od := 48)
        (rk := 7)
    (rl := 8) (n := 2) (by decide) (by decide) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 55, .var 56])
    rfl an4_inline an4_len (List.Perm.swap _ _ _) (fun h => h)
  exact hB.withP hB.p

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
