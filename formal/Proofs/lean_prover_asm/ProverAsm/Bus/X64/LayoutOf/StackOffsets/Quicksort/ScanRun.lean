module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.XCopy

/-!
# `quicksort`'s partitions' scans, run to their ends

A scan to its end `t` runs from the unrolled loop (`a0`, `e0`) or the single-word loop (`b0`, `f0`)
round by round, `t - i` falling, to the pivot's turn (only when `t` is the pivot) or the left part's
copy. From the pivot's turn the scan runs on to `cur`'s end, past the pivot: so every scan reaches the
copy (`part1_run`, `part2_run`), or stops.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- Where a run ends: at `C`, or stopped. -/
abbrev OrStop (Stp C : MachineState → Prop) (st : MachineState) : Prop := C st ∨ Stp st

/-- A step's stop, carried. -/
theorem then_stop {P C : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun st => P st ∨ Stp st) st)
    (k' : ∀ st, P st → Eventually (step1 Host.exe) (OrStop Stp C) st) :
    Eventually (step1 Host.exe) (OrStop Stp C) st :=
  Eventually.bind h fun st h => h.elim (k' st) fun h => .done _ (.inr h)

/-- **The first partition's scan to its end `t`**, from either loop: the pivot's turn when `t` is
the pivot, or the left part's copy. -/
theorem scan1_run (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ pp t : Nat} {A cur B : List Nat} :
    ∀ d i, t - i = d →
      (∀ {g st}, At2 k m0 128 (Out σ S m0) (Hv m0) a0
          (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own) →
        Eventually (step1 Host.exe) (OrStop Stp fun st =>
          (t = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) pv
            (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
          ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
            (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st) ∧
      (∀ {g st}, At2 k m0 128 (Out σ S m0) (Hv m0) b0
          (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own) →
        Eventually (step1 Host.exe) (OrStop Stp fun st =>
          (t = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) pv
            (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
          ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
            (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd
    refine ⟨fun {g st} hA => ?_, fun {g st} hA => ?_⟩
    · have hit : i + 4 ≤ t := hA.p.2.2.2.2.2.2
      refine then_stop (a0_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (a1_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (q1_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (q2_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (q3_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine Eventually.bind (q4_step (Stp := Stp) hp hS hcpy hpre hA) fun st h => ?_
      rcases h with ⟨_, hA⟩ | ⟨_, hA⟩ | h | h | h
      · exact (ih _ (by omega) (i + 4) rfl).1 hA
      · exact (ih _ (by omega) (i + 4) rfl).2 hA
      · exact .done _ (.inl (.inl h))
      · exact .done _ (.inl (.inr h))
      · exact .done _ (.inr h)
    · have hit : i < t := hA.p.2.2.2.2.2.2
      refine then_stop (b0_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (b1_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine Eventually.bind (q5_step (Stp := Stp) hp hS hcpy hpre hA) fun st h => ?_
      rcases h with ⟨_, hA⟩ | h | h | h
      · exact (ih _ (by omega) (i + 1) rfl).2 hA
      · exact .done _ (.inl (.inl h))
      · exact .done _ (.inl (.inr h))
      · exact .done _ (.inr h)

/-- **The first partition's scan from the pivot's turn**, to the left part's copy. -/
theorem pv_run (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ pp : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) pv (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp)) g st
        (rtRel σ.own)) :
    Eventually (step1 Host.exe) (OrStop Stp fun st => ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
      (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st := by
  have hpn : pp < cur.length := hA.p.2.2.2.2.1.2.2.1.1
  have fin : ∀ st, OrStop Stp (fun st =>
      (cur.length = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) pv
        (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
        (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st →
      OrStop Stp (fun st => ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
        (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st := fun _ h =>
    h.imp (fun h => h.resolve_left fun ⟨h, _⟩ => by omega) _root_.id
  refine Eventually.bind (pv_step (Stp := Stp) hp hS hcpy hpre hA) fun st h => ?_
  rcases h with ⟨_, hA⟩ | ⟨_, hA⟩ | h | h
  · exact ((scan1_run hp hS hcpy hpre _ _ rfl).1 hA).mono fin
  · exact ((scan1_run hp hS hcpy hpre _ _ rfl).2 hA).mono fin
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)

/-- **The first partition's scan from a loop's head**, to the left part's copy. -/
theorem part1_run (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ pp i t : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) a0 (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st
        (rtRel σ.own) ∨
      At2 k m0 128 (Out σ S m0) (Hv m0) b0 (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp i t)) g st
          (rtRel σ.own)) :
    Eventually (step1 Host.exe) (OrStop Stp fun st => ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
      (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st := by
  have hr := scan1_run (Stp := Stp) (ℓ := ℓ) (pp := pp) (t := t) (A := A) (cur := cur) (B := B) hp hS hcpy hpre _ i rfl
  refine Eventually.bind (hA.elim hr.1 hr.2) fun st h => ?_
  rcases h with (⟨-, _, hA⟩ | h) | h
  · exact pv_run hp hS hcpy hpre hA
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)

/-- **The equal partition's scan to its end `t`**, from either loop: the pivot's turn when `t` is
the pivot, or the left part's copy. -/
theorem scan2_run (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ pp t : Nat} {A cur B : List Nat} :
    ∀ d i, t - i = d →
      (∀ {g st}, At2 k m0 128 (Out σ S m0) (Hv m0) e0
          (Pq rt σ S m0 e0 (PA0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own) →
        Eventually (step1 Host.exe) (OrStop Stp fun st =>
          (t = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ep
            (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
          ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
            (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st) ∧
      (∀ {g st}, At2 k m0 128 (Out σ S m0) (Hv m0) f0
          (Pq rt σ S m0 f0 (PB0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own) →
        Eventually (step1 Host.exe) (OrStop Stp fun st =>
          (t = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ep
            (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
          ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
            (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd
    refine ⟨fun {g st} hA => ?_, fun {g st} hA => ?_⟩
    · have hit : i + 4 ≤ t := hA.p.2.2.2.2.2.2
      refine then_stop (e0_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (e1_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (r1_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (r2_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (r3_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine Eventually.bind (r4_step (Stp := Stp) hp hS hcpy hpre hA) fun st h => ?_
      rcases h with ⟨_, hA⟩ | ⟨_, hA⟩ | h | h | h
      · exact (ih _ (by omega) (i + 4) rfl).1 hA
      · exact (ih _ (by omega) (i + 4) rfl).2 hA
      · exact .done _ (.inl (.inl h))
      · exact .done _ (.inl (.inr h))
      · exact .done _ (.inr h)
    · have hit : i < t := hA.p.2.2.2.2.2.2
      refine then_stop (f0_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine then_stop (f1_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
      refine Eventually.bind (f2_step (Stp := Stp) hp hS hcpy hpre hA) fun st h => ?_
      rcases h with ⟨_, hA⟩ | h | h | h
      · exact (ih _ (by omega) (i + 1) rfl).2 hA
      · exact .done _ (.inl (.inl h))
      · exact .done _ (.inl (.inr h))
      · exact .done _ (.inr h)

/-- **The equal partition's scan from the pivot's turn**, to the left part's copy. -/
theorem ep_run (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ pp : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ep (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st
        (rtRel σ.own)) :
    Eventually (step1 Host.exe) (OrStop Stp fun st => ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
      (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st := by
  have hpn : pp < cur.length := hA.p.2.2.2.2.1.2.2.1.1
  have fin : ∀ st, OrStop Stp (fun st =>
      (cur.length = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ep
        (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
        (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st →
      OrStop Stp (fun st => ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
        (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st := fun _ h =>
    h.imp (fun h => h.resolve_left fun ⟨h, _⟩ => by omega) _root_.id
  refine Eventually.bind (ep_step (Stp := Stp) hp hS hcpy hpre hA) fun st h => ?_
  rcases h with ⟨_, hA⟩ | ⟨_, hA⟩ | h | h
  · exact ((scan2_run hp hS hcpy hpre _ _ rfl).1 hA).mono fin
  · exact ((scan2_run hp hS hcpy hpre _ _ rfl).2 hA).mono fin
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)

/-- **The equal partition from its start** (`eq0`), to the left part's copy. -/
theorem part2_run (hp : Placed code k) (hS : 128 ≤ S) (hcpy : MemcpySpec (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ pp : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) eq0
      (Pq rt σ S m0 eq0 (PEQ0 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (OrStop Stp fun st => ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
      (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st := by
  refine Eventually.bind (eq0_step (Stp := Stp) hp hS hpre hA) fun st h => ?_
  have fin : ∀ st, OrStop Stp (fun st =>
      (pp = pp ∧ ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ep
        (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
        (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st →
      Eventually (step1 Host.exe) (OrStop Stp fun st => ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp2
        (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st := fun _ h => by
    rcases h with (⟨-, _, hA⟩ | h) | h
    · exact ep_run hp hS hcpy hpre hA
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)
  rcases h with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | h
  · exact Eventually.bind ((scan2_run hp hS hcpy hpre _ _ rfl).1 hA) fin
  · exact Eventually.bind ((scan2_run hp hS hcpy hpre _ _ rfl).2 hA) fin
  · exact ep_run hp hS hcpy hpre hA
  · exact .done _ (.inr h)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
