module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Loop2
public import ProverAsm.Heavy

/-!
# `quicksort` on at most `32` words

The steps chained: the second half's insertion by induction on the words left (`ja_done`, its inner
loop by induction on the hole, `jc_done`), then the first half's (`ia_done`, `ic_done`), the
presorts, the small sort's head and the entry. `small_spec`: `quicksort` meets its contract on at
most `32` words, any limit, given `sort4_stable`'s and `bidirectional_merge`'s with `S - 128` bytes
of stack.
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

/-- The run's end from a state. -/
abbrev Ends [Kraken.Labels] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat)
    (m0 : MachineData)
    (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (Done Stp rt S σ sizes xs m0) st

/-! ## The second half -/

theorem fin2_done (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i : Nat}
    (hnext : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ja
      (Pq rt σ S m0 ja (PJA p (i + 1) m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st)
    (hp : Placed code k) {st : MachineState} (h : Fin2 Stp k rt σ S p i m0 sizes xs e c sp st) :
    Ends Stp rt S σ sizes xs m0 st := by
  rcases h with ⟨g, h⟩ | ⟨g, h⟩ | h
  · exact hnext g st h
  · exact x_step hp hS hpre h
  · exact .done _ (.inr h)

theorem jc_done (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i : Nat}
    (hnext : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ja
      (Pq rt σ S m0 ja (PJA p (i + 1) m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st)
    (j : Nat) : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) jc
      (Pq rt σ S m0 jc (PJC p i j m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st := by
  have hS128 : 128 ≤ S := by omega
  have z2d : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) z2
      (Pq rt σ S m0 z2 (PZ2 p i m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st :=
    fun _ _ hA => Eventually.bind (z2_step hp hS hmg hpre hA) fun _ h =>
      fin2_done hS128 hpre hnext hp h
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hA
    have h2 : 2 ≤ j := hA.p.2.2.2.2.2.2.2.2.1
    refine Eventually.bind (jc_step hp hS128 hpre hA) fun _ ⟨_, hA⟩ => ?_
    refine Eventually.bind (jd_step hp hS hmg hpre hA) fun st h => ?_
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact fin2_done hS128 hpre hnext hp h
    · exact z2d _ _ h
    · exact ih (j - 1) (by omega) _ _ h

theorem ja_done (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p : Nat} (i : Nat) :
    ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA p i m0 sizes xs e c sp)) g st (rtRel σ.own) →
      Ends Stp rt S σ sizes xs m0 st := by
  have hS128 : 128 ≤ S := by omega
  induction h : xs.length - xs.length / 2 - i using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    intro g st hA
    have hi : i < xs.length - xs.length / 2 := hA.p.2.2.2.2.2.2.2.1
    have hnext : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ja
        (Pq rt σ S m0 ja (PJA p (i + 1) m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st :=
      ih (xs.length - xs.length / 2 - (i + 1)) (by omega) (i + 1) rfl
    refine Eventually.bind (ja_step hp hS128 hpre hA) fun _ ⟨_, hA⟩ => ?_
    refine Eventually.bind (jb_step hp hS hmg hpre hA) fun st h => ?_
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact fin2_done hS128 hpre hnext hp h
    · exact Eventually.bind (z2_step hp hS hmg hpre h) fun _ h => fin2_done hS128 hpre hnext hp h
    · exact jc_done hp hS hmg hpre hnext i _ _ h

/-! ## The first half -/

theorem fin1_done (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i : Nat}
    (hnext : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ia
      (Pq rt σ S m0 ia (PIA p (i + 1) m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st)
    {st : MachineState} (h : Fin1 Stp k rt σ S p i m0 sizes xs e c sp st) :
    Ends Stp rt S σ sizes xs m0 st := by
  rcases h with ⟨g, h⟩ | ⟨g, h⟩ | ⟨g, h⟩ | h
  · exact hnext g st h
  · exact ja_done hp hS hmg hpre p g st h
  · exact x_step hp (by omega) hpre h
  · exact .done _ (.inr h)

theorem ic_done (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p i : Nat}
    (hnext : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ia
      (Pq rt σ S m0 ia (PIA p (i + 1) m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st)
    (j : Nat) : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ic
      (Pq rt σ S m0 ic (PIC p i j m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st := by
  have hS128 : 128 ≤ S := by omega
  have z1d : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) z1
      (Pq rt σ S m0 z1 (PZ1 p i m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st :=
    fun _ _ hA => Eventually.bind (z1_step hp hS hmg hpre hA) fun _ h =>
      fin1_done hp hS hmg hpre hnext h
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hA
    have h2 : 2 ≤ j := hA.p.2.2.2.2.2.2.2.2.1
    refine Eventually.bind (ic_step hp hS128 hpre hA) fun _ ⟨_, hA⟩ => ?_
    refine Eventually.bind (id_step hp hS hmg hpre hA) fun st h => ?_
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact fin1_done hp hS hmg hpre hnext h
    · exact z1d _ _ h
    · exact ih (j - 1) (by omega) _ _ h

theorem ia_done (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p : Nat} (i : Nat) :
    ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA p i m0 sizes xs e c sp)) g st (rtRel σ.own) →
      Ends Stp rt S σ sizes xs m0 st := by
  have hS128 : 128 ≤ S := by omega
  induction h : xs.length / 2 - i using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    intro g st hA
    have hi : i < xs.length / 2 := hA.p.2.2.2.2.2.2.2.1
    have hnext : ∀ g st, At2 k m0 128 (Out σ S m0) (Hv m0) ia
        (Pq rt σ S m0 ia (PIA p (i + 1) m0 sizes xs e c sp)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st :=
      ih (xs.length / 2 - (i + 1)) (by omega) (i + 1) rfl
    refine Eventually.bind (ia_step hp hS128 hpre hA) fun _ ⟨_, hA⟩ => ?_
    refine Eventually.bind (ib_step hp hS hmg hpre hA) fun st h => ?_
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact fin1_done hp hS hmg hpre hnext h
    · exact Eventually.bind (z1_step hp hS hmg hpre h) fun _ h => fin1_done hp hS hmg hpre hnext h
    · exact ic_done hp hS hmg hpre hnext i _ _ h

/-! ## The presorts and the head -/

/-- After a presort of `p` words: each half's insertion, or the final merge. -/
theorem pres_done (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {p : Nat} {st : MachineState}
    (h : (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA p p m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA p p m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨
      Stp st) : Ends Stp rt S σ sizes xs m0 st := by
  rcases h with ⟨g, h⟩ | ⟨g, h⟩ | ⟨g, h⟩ | h
  · exact ia_done hp hS hmg hpre p g st h
  · exact ja_done hp hS hmg hpre p g st h
  · exact x_step hp (by omega) hpre h
  · exact .done _ (.inr h)

/-- **The small sort, from its head.** -/
theorem ss_done (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4S Stp rt (S - 128))
    (hmg : MergeS Stp rt (S - 128)) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss (PS m0 xs e c)) g st (rtRel σ.own)) :
    Ends Stp rt S σ sizes xs m0 st := by
  have hS128 : 128 ≤ S := by omega
  have stop : ∀ {st}, Stp st → Ends Stp rt S σ sizes xs m0 st := fun h => .done _ (.inr h)
  refine Eventually.bind (ss_step hp hS h4 hpre hA) fun st h => ?_
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h
  · exact x_step hp hS128 hpre h
  · refine Eventually.bind (s4_step hp hS h4 hpre h) fun st h => ?_
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | h
    · exact Eventually.bind (t1_step hp hS hmg hpre h) fun _ h => pres_done hp hS hmg hpre h
    · refine Eventually.bind (j1_step hp hS h4 hpre h) fun st h => ?_
      rcases h with ⟨_, h⟩ | h
      · exact Eventually.bind (j2_step hp hS hmg hpre h) fun _ h => pres_done hp hS hmg hpre h
      · exact stop h
    · exact stop h
  · refine Eventually.bind (k1_step hp hS h4 hpre h) fun st h => ?_
    rcases h with ⟨_, h⟩ | h
    · refine Eventually.bind (k2_step hp hS hmg hpre h) fun st h => ?_
      rcases h with ⟨_, h⟩ | h
      · refine Eventually.bind (k3_step hp hS h4 hpre h) fun st h => ?_
        rcases h with ⟨_, h⟩ | h
        · refine Eventually.bind (k4_step hp hS h4 hpre h) fun st h => ?_
          rcases h with ⟨_, h⟩ | h
          · refine Eventually.bind (k5_step hp hS hmg hpre h) fun st h => ?_
            rcases h with ⟨_, h⟩ | h
            · exact Eventually.bind (k6_step hp hS hmg hpre h) fun _ h => pres_done hp hS hmg hpre h
            · exact stop h
          · exact stop h
        · exact stop h
      · exact stop h
    · exact stop h
  · exact stop h

/-- **`quicksort` on at most `32` words** meets its contract, for any limit, given
`sort4_stable`'s and `bidirectional_merge`'s contracts with `S - 128` bytes of stack. -/
theorem small_spec (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4S Stp rt (S - 128))
    (hmg : MergeS Stp rt (S - 128)) : QuicksortLeS Stp rt S L 32 := by
  intro σ sizes xs e c sp m0 ⟨hpre, hN⟩
  have hS128 : 128 ≤ S := by omega
  have hl : Kraken.label! quicksortLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hS128 hpre) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (c0_step hp hS128 hpre hA) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (c1_step hp hS128 hpre hA) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (c2_step hp hS128 hpre hN hA) fun _ ⟨_, hA⟩ => ?_
  exact ss_done hp hS h4 hmg hpre hA

end

end

#guard_axioms small_spec

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
