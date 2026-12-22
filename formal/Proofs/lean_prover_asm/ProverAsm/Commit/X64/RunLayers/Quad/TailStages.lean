module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailStage3
public import ProverAsm.Commit.X64.RunLayers.Quad.TailStage2
public import ProverAsm.Commit.X64.RunLayers.Quad.TailStage1

/-!
# The radix-4 closure: a group's last lanes, the schedule's steps

`c1043_step`, `c1098_step`, `c1145_step`: the stages' walks (`TailStage1` to `TailStage3`), each leaf by
`st_leaf`; with `r ≥ 4` the last stage's leaves into `c1181 s true`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- What a stage's step reaches. -/
def AfterSt (k S : Nat) (a : QuadArgs) (m0 : MachineData) (B : Bool → Cut2)
    (P : Bool → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  ∃ b g', At2 k m0 48 (OutB S a m0) (HB a) (B b) (P b) g' st ∧ g' 41 = g 41

omit [Host] in
theorem tw_test {x : BitVec 64} {b : Bool}
    (hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = b) :
    !b = false → x = 0 := fun hb => (and_zero _ hc).mpr (by simpa using hb)

set_option maxHeartbeats 1000000 in
/-- **The first stage** (`c1043`). -/
theorem c1043_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c1043 s) (P1043 S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c1098 s)
      (PSt L1 S a m0 s) g' st' ∧ g' 41 = g 41) st := by
  obtain ⟨i, c, ht, hcn, hrows, hl⟩ := hA.p
  have leaf : ∀ {mul : Bool} {Sy : SState} {st' : MachineState},
      Match ((c1043 s).envAt k g st.data) Sy st'.data → st'.pc = Host.addrOf (k + (c1098 s).i) →
      edgeOkF 18 (σ1 mul) (c1043 s) (c1098 s) 13 Sy frL = true →
      (frD ++ frL).all (covered (σ1 mul) [] (c1043 s) (c1098 s)) = true →
      (mul = false → ((c1043 s).envAt k g st.data).vars (29 + 0) = 0) →
      ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c1098 s) (PSt L1 S a m0 s) g' st' ∧ g' 41 = g 41 :=
    fun {mul Sy st'} hm hpc hok hcov hz =>
      Lone.At2.split (st_leaf (big := false) (mul := mul) h hS rfl rfl rfl rfl rfl rfl
        (fun h => absurd h (by decide)) hA ht hrows hl (fun h => absurd h (by decide)) hm hpc hok hcov
        (fun q hq => .inr ((keys_st mul).1 q hq)) (fun h => absurd h (by decide)) hz (by decide)
        (lan1 mul) fun g' d ht' hr hl' _ => ⟨i, c, ht', hcn, hr, hl'⟩)
  cases s with
  | true =>
    refine At2.walk hp hA (jt := jumpTable code) w1043s ⟨trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (leaf hm hpc e1043sk v1043sk fun _ => tw_test c0 rfl),
      fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc e1043sm v1043sm fun h => absurd h (by decide)),
      trivial⟩
  | false =>
    refine At2.walk hp hA (jt := jumpTable code) w1043n ⟨trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (leaf hm hpc e1043nk v1043nk fun _ => tw_test c0 rfl),
      fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc e1043nm v1043nm fun h => absurd h (by decide)),
      trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The second stage** (`c1098`). -/
theorem c1098_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c1098 s) (PSt L1 S a m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c1145 s)
      (PSt L2 S a m0 s) g' st' ∧ g' 41 = g 41) st := by
  obtain ⟨i, c, ht, hcn, hrows, hl⟩ := hA.p
  have leaf : ∀ {mul : Bool} {Sy : SState} {st' : MachineState},
      Match ((c1098 s).envAt k g st.data) Sy st'.data → st'.pc = Host.addrOf (k + (c1145 s).i) →
      edgeOkF 18 (σ2 mul) (c1098 s) (c1145 s) 13 Sy frL = true →
      (frD ++ frL).all (covered (σ2 mul) [] (c1098 s) (c1145 s)) = true →
      (mul = false → ((c1098 s).envAt k g st.data).vars (29 + 1) = 0) →
      ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c1145 s) (PSt L2 S a m0 s) g' st' ∧ g' 41 = g 41 :=
    fun {mul Sy st'} hm hpc hok hcov hz =>
      Lone.At2.split (st_leaf (big := false) (mul := mul) h hS rfl rfl rfl rfl rfl rfl
        (fun h => absurd h (by decide)) hA ht hrows hl (fun h => absurd h (by decide)) hm hpc hok hcov
        (fun q hq => .inr ((keys_st mul).2.1 q hq)) (fun h => absurd h (by decide)) hz (by decide)
        (lan2 mul) fun g' d ht' hr hl' _ => ⟨i, c, ht', hcn, hr, hl'⟩)
  cases s with
  | true =>
    refine At2.walk hp hA (jt := jumpTable code) w1098s ⟨trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (leaf hm hpc e1098sk v1098sk fun _ => tw_test c0 rfl),
      fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc e1098sm v1098sm fun h => absurd h (by decide)),
      trivial⟩
  | false =>
    refine At2.walk hp hA (jt := jumpTable code) w1098n ⟨trivial, trivial, trivial⟩ ?_
    exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (leaf hm hpc e1098nk v1098nk fun _ => tw_test c0 rfl),
      fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc e1098nm v1098nm fun h => absurd h (by decide)),
      trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The third stage** (`c1145`): on to the outputs, with `r ≥ 4` the rows' first halves. -/
theorem c1145_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c1145 s) (PSt L2 S a m0 s) g st) :
    Eventually (step1 Host.exe) (AfterSt k S a m0 (c1181 s) (P1181 S a m0 s) g) st := by
  obtain ⟨i, c, ht, hcn, hrows, hl⟩ := hA.p
  obtain ⟨_, _, k3, k3B, hchB⟩ := keys_st false
  obtain ⟨_, _, k3', k3B', hchB'⟩ := keys_st true
  have leaf : ∀ {big mul : Bool} {σ : List (Nat × Sym)} {Sy : SState} {st' : MachineState},
      Match ((c1145 s).envAt k g st.data) Sy st'.data → st'.pc = Host.addrOf (k + (c1181 s big).i) →
      edgeOkF 18 σ (c1145 s) (c1181 s big) 13 Sy frL = true →
      (frD ++ frL).all (covered σ [] (c1145 s) (c1181 s big)) = true →
      (∀ q ∈ σ, (big = true ∧ 64 ≤ q.1 ∧ q.1 < 68) ∨ 120 ≤ q.1) →
      (big = true → ∀ j < 4, sv σ (64 + j) = a8 (42 + j)) →
      (mul = false → ((c1145 s).envAt k g st.data).vars (29 + 2) = 0) →
      L3.all (entryOk 120 radix4Schedule 4 L2 (ghS 120) σ twQ (fq 2 mul)) = true →
      (big = true ↔ c + 4 ≤ a.n) →
      AfterSt k S a m0 (c1181 s) (P1181 S a m0 s) g st' :=
    fun {big mul σ Sy st'} hm hpc hok hcov hk hch hz hlan hbig =>
    (Lone.At2.split (st_leaf (big := big) (B := c1181 s big) (LB := L3) (kt := 2) (mul := mul)
      (Sy := Sy) (st' := st') h hS rfl rfl (by cases big <;> rfl) rfl (by cases big <;> rfl) rfl
      (fun hb => by subst hb; rfl) hA ht hrows hl hbig.mp hm hpc hok hcov hk hch hz (by decide) hlan
      (Q := P1181 S a m0 s big) fun g' d ht' hr hl' hch' => ⟨i, c, ht', hcn, hr, hl', hbig, hch'⟩)).elim
      fun g' hg' => ⟨big, g', hg'⟩
  have hks : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, 120 ≤ q.1) →
      ∀ q ∈ σ, (false = true ∧ 64 ≤ q.1 ∧ q.1 < 68) ∨ 120 ≤ q.1 := fun hk q hq => .inr (hk q hq)
  have hkb : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, (64 ≤ q.1 ∧ q.1 < 68) ∨ 120 ≤ q.1) →
      ∀ q ∈ σ, (true = true ∧ 64 ≤ q.1 ∧ q.1 < 68) ∨ 120 ≤ q.1 := fun hk q hq =>
    (hk q hq).imp (fun h => ⟨rfl, h⟩) id
  have nob : ∀ {σ : List (Nat × Sym)}, false = true → ∀ j < 4, sv σ (64 + j) = a8 (42 + j) :=
    fun h => absurd h (by decide)
  by_cases hc4 : c + 4 ≤ a.n
  · have hb : true = true ↔ c + 4 ≤ a.n := ⟨fun _ => hc4, fun _ => rfl⟩
    cases s with
    | true =>
      refine At2.walk hp hA (jt := jumpTable code) w1145s ⟨trivial, trivial, trivial⟩ ?_
      exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (leaf hm hpc b1145sk u1145sk (hkb k3B) (fun _ => hchB)
          (fun _ => tw_test c0 rfl) (lan3B false) hb),
        fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc b1145sm u1145sm (hkb k3B') (fun _ => hchB')
          (fun h => absurd h (by decide)) (lan3B true) hb), trivial⟩
    | false =>
      refine At2.walk hp hA (jt := jumpTable code) w1145n ⟨trivial, trivial, trivial⟩ ?_
      exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (leaf hm hpc b1145nk u1145nk (hkb k3B) (fun _ => hchB)
          (fun _ => tw_test c0 rfl) (lan3B false) hb),
        fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc b1145nm u1145nm (hkb k3B') (fun _ => hchB')
          (fun h => absurd h (by decide)) (lan3B true) hb), trivial⟩
  · have hb : false = true ↔ c + 4 ≤ a.n := ⟨fun h => absurd h (by decide), fun h => absurd h hc4⟩
    cases s with
    | true =>
      refine At2.walk hp hA (jt := jumpTable code) w1145s ⟨trivial, trivial, trivial⟩ ?_
      exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (leaf hm hpc e1145sk v1145sk (hks k3) nob
          (fun _ => tw_test c0 rfl) (lan3 false) hb),
        fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc e1145sm v1145sm (hks k3') nob
          (fun h => absurd h (by decide)) (lan3 true) hb), trivial⟩
    | false =>
      refine At2.walk hp hA (jt := jumpTable code) w1145n ⟨trivial, trivial, trivial⟩ ?_
      exact ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => .done _ (leaf hm hpc e1145nk v1145nk (hks k3) nob
          (fun _ => tw_test c0 rfl) (lan3 false) hb),
        fun st' ⟨hm, _, hpc⟩ => .done _ (leaf hm hpc e1145nm v1145nm (hks k3') nob
          (fun h => absurd h (by decide)) (lan3 true) hb), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
