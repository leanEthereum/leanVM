/-
  LeanVM.Guest.B1.Common.KSpecBridge

  Spec states on owned cells from a list of states agreeing with itself, with conditions on the token parameters' and
  returns' states.
-/

module

public import LeanVM.Guest.B1.Common.KSpecOn
public import LeanVM.Guest.B1.Common.KSpecHeap

/-!
# From a list of heap states to a partial heap

`Tree.KSpecOnIO P tk own IO t`: `Tree.KSpecOn` for a subtree whose token parameters' and returns' states meet `IO`
(`Tree.KSpecOnIO.toOn` when `IO` always holds). `Tree.KSpecHs.toOnIO`: a decoration over every heap holding the
states of a list `L` (`Tree.KSpecHs`, a family's form) at its addresses gives spec states on those addresses, when
`L` agrees with itself where its addresses meet.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.EndExec

@[expose] public section

/-- **Spec states of `t` on the cells `own`, its token parameters' and returns' states meeting `IO`.** -/
def Tree.KSpecOnIO (P : Core.Program) (tk : FnId → V → Bool) (own : K → Prop)
    (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop) (t : Tree) : Prop :=
  ∃ Hp : K → Option KeccakState, (∀ A, (Hp A).isSome = true → own A) ∧
    ∀ H : K → KeccakState, HExt Hp H → ∃ d, ∀ ins outs, IO ins outs → t.KSpec P tk H d ins outs

variable {P : Core.Program} {tk : FnId → V → Bool}

theorem Tree.KSpecOnIO.toOn {own : K → Prop} {t : Tree} (h : t.KSpecOnIO P tk own fun _ _ => True) :
    t.KSpecOn P tk own :=
  let ⟨Hp, hs, hd⟩ := h
  ⟨Hp, hs, fun H hH => let ⟨d, hd'⟩ := hd H hH; ⟨d, fun ins outs => hd' ins outs trivial⟩⟩

theorem Tree.KSpecOn.toOnIO {own : K → Prop} {IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop} {t : Tree}
    (h : t.KSpecOn P tk own) : t.KSpecOnIO P tk own IO :=
  let ⟨Hp, hs, hd⟩ := h
  ⟨Hp, hs, fun H hH => let ⟨d, hd'⟩ := hd H hH; ⟨d, fun ins outs _ => hd' ins outs⟩⟩

theorem Tree.KSpecOnIO.mono {own own' : K → Prop} {IO IO' : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop}
    {t : Tree} (h : t.KSpecOnIO P tk own IO) (hs : ∀ A, own A → own' A)
    (hIO : ∀ ins outs, IO' ins outs → IO ins outs) : t.KSpecOnIO P tk own' IO' :=
  let ⟨Hp, hsup, hd⟩ := h
  ⟨Hp, fun A hA => hs A (hsup A hA), fun H hH =>
    let ⟨d, hd'⟩ := hd H hH; ⟨d, fun ins outs h => hd' ins outs (hIO ins outs h)⟩⟩

open Classical in
/-- The partial heap of a list of states: at an address of the list, the state of one entry there. -/
noncomputable def listHp (L : List (K × KeccakState)) (A : K) : Option KeccakState :=
  if h : ∃ q ∈ L, q.1 = A then some (Classical.choose h).2 else none

theorem listHp_isSome {L : List (K × KeccakState)} {A : K} (h : (listHp L A).isSome = true) : ∃ q ∈ L, q.1 = A := by
  unfold listHp at h
  split at h
  · assumption
  · simp at h

/-- **A list of states agreeing with itself gives spec states on its addresses.** -/
theorem Tree.KSpecHs.toOnIO {L : List (K × KeccakState)} {IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop}
    {t : Tree} {own : K → Prop} (h : t.KSpecHs P tk L IO) (hs : ∀ q ∈ L, own q.1)
    (hc : ∀ q ∈ L, ∀ q' ∈ L, q.1 = q'.1 → q.2 = q'.2) : t.KSpecOnIO P tk own IO := by
  refine ⟨listHp L, fun A hA => ?_, fun H hH => h H fun q hq => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := listHp_isSome hA
    exact hs q hq
  · have he : ∃ q' ∈ L, q'.1 = q.1 := ⟨q, hq, rfl⟩
    have hq' := Classical.choose_spec he
    refine (hH q.1 _ ?_).trans (hc _ hq'.1 q hq hq'.2)
    unfold listHp
    split
    · rfl
    · exact absurd he ‹_›

/-- **A family's list form gives spec states on its accesses**, the list agreeing with itself. -/
theorem Tree.KSpecOwn.toOnIO {IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop} {t : Tree}
    (h : ∃ L : List (K × KeccakState), (∀ q ∈ L, ∃ b, (b, q.1) ∈ t.accs P tk) ∧ t.KSpecHs P tk L IO ∧
      ∀ q ∈ L, ∀ q' ∈ L, q.1 = q'.1 → q.2 = q'.2) :
    t.KSpecOnIO P tk (fun A => ∃ b, (b, A) ∈ t.accs P tk) IO :=
  let ⟨_, hs, hK, hc⟩ := h
  hK.toOnIO hs hc

end

end LeanVM.Guest.Memory
