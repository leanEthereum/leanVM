/-
  LeanVM.Guest.B1.Common.KSlot

  A callee's tree decorated on its token accesses at the states its caller passes, covered by owners.
-/

module

public import LeanVM.Guest.B1.Main.MainKO
public import LeanVM.Guest.B1.Common.KSpecAcc
public import LeanVM.Guest.B1.Common.KSpecBridge
public import LeanVM.Guest.B1.Common.KSpecHeap

/-!
# Callees decorated at their states

`KSlot IO t`: `t` has spec states on its token accesses decorating it at every pair of states of its token parameters
and returns that `IO` allows, and its token loads are covered by owners. `KSlot.acc`: at a pair `IO` allows, the
callee's `Tree.KSpecAcc`. `KSlot.ko`: with no condition on the states, `Main.KO`. `tokCover_of_tokOwn`: an owner
is covered. `KSlot.of_plain`: a valid tree of a set of functions without `KECCAK` atoms, token values or token loads,
at any states. `Tree.KSpec.congrH`: a valid tree's decoration reads its heap only at its token accesses;
`Tree.KSpecOnIO.toAccs`: so spec states on any cells give spec states on its token accesses.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- **A tree decorated on its token accesses at the states `IO` allows, covered by owners.** -/
def KSlot (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop) (t : Tree) : Prop :=
  t.KSpecOnIO coreProgram guestTk (Main.accOwn guestTk t) IO ∧ t.TokCover coreProgram guestTk

theorem KSlot.acc {IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop} {t : Tree} (h : KSlot IO t)
    {ins outs : ℕ → KeccakState} (hio : IO ins outs) : t.KSpecAcc coreProgram guestTk ins outs :=
  let ⟨Hp, hs, hd⟩ := h.1
  ⟨Hp, hs, fun H hH => let ⟨d, hd'⟩ := hd H hH; ⟨d, hd' ins outs hio⟩⟩

theorem KSlot.mono {IO IO' : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop} {t : Tree} (h : KSlot IO t)
    (hIO : ∀ ins outs, IO' ins outs → IO ins outs) : KSlot IO' t :=
  ⟨h.1.mono (fun _ h => h) hIO, h.2⟩

theorem KSlot.ko {t : Tree} (h : KSlot (fun _ _ => True) t) : Main.KO t := ⟨h.1.toOn, h.2⟩

/-- An owner is covered. -/
theorem tokCover_of_tokOwn {P : Core.Program} {tk : FnId → V → Bool} :
    ∀ {t : Tree}, t.TokOwn P tk → t.TokCover P tk
  | .node .., h => tokCover_node.mpr (Or.inl h)
  | .phantom .., _ => by rw [Tree.TokCover]; trivial

theorem KSlot.phantom (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop) (f : FnId) (σ : Val) :
    KSlot IO (.phantom f σ) :=
  ⟨Tree.KSpecOn.phantom.toOnIO, by rw [Tree.TokCover]; trivial⟩

/-- **A valid tree of a set of functions without `KECCAK` atoms, token values or token loads** is decorated at any
states. -/
theorem KSlot.of_plain {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true) (hL : plainIn L = true)
    (hL' : noLoadIn L = true) {t : Tree} {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : InL L t.name)
    (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop) : KSlot IO t :=
  ⟨(Tree.KSpecAll.of_plain hM hLM hL hv hn).toOn.toOnIO, Tree.TokCover.of_noLoad hM hLM hL' hv hn⟩

/-! ## Heaps read at the token accesses -/

section Congr

variable {P : Core.Program} {tk : FnId → V → Bool} {rd : Reader} {H H' : K → KeccakState}

mutual
/-- **A valid tree's decoration reads its heap only at its token accesses.** -/
theorem Tree.KSpec.congrH : ∀ (t : Tree) {args rets : List E} (d : KDec) {ins outs : ℕ → KeccakState},
    t.Valid P rd args rets → (∀ a ∈ t.accs P tk, H a.2 = H' a.2) →
    t.KSpec P tk H d ins outs → t.KSpec P tk H' d ins outs
  | .node f σ bufs kids, _, _, .node sp fe ds, _, _, hv, hH, h => by
    rw [Tree.KSpec] at h ⊢
    obtain ⟨hn, fn, es, vs, hf, hw, hp, hr, hc, hl, hk⟩ := h
    obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := hv
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hw] at hw'
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
    have hacc : (Memory.Tree.node f σ bufs kids).accs P tk =
        evAccs tk f σ ((((P.find? f).map Fn.params).getD []).filter (tk f)) es (Tree.accsKids P tk kids) := by
      rw [Tree.accs, LeanVM.Guest.Memory.events_node hf hw]
    refine ⟨hn, fn, es, vs, hf, hw, hp, hr, hc, fun x p off hx ht => ?_,
      Tree.KSpec.congrHKids (calls es) kids ds hkv (fun k hk a ha => hH a ?_) hk⟩
    · rw [hl x p off hx ht]
      obtain ⟨b, hb⟩ := mem_evAccs_load (σ := σ) ht es _ (Tree.accsKids P tk kids) hx
      exact hH _ (hacc ▸ hb)
    · obtain ⟨L1, L2, e⟩ := evAccs_kid (tk := tk) (f := f) es _ kids hkv hk
      rw [hacc, e]
      exact List.mem_append_left _ (List.mem_append_right _ ha)
  | .phantom .., _, _, _, _, _, _, _, h => by rw [Tree.KSpec] at h ⊢; exact h

/-- `Tree.KSpec.congrH` of the callees. -/
theorem Tree.KSpec.congrHKids {σ : Val} {sp : V → KeccakState} : ∀ (cs : List Call) (ks : List Tree)
    (ds : List KDec), Tree.KidsValid P rd σ cs ks → (∀ k ∈ ks, ∀ a ∈ k.accs P tk, H a.2 = H' a.2) →
    Tree.KSpecKids P tk H sp cs ks ds → Tree.KSpecKids P tk H' sp cs ks ds
  | [], [], [], _, _, h => h
  | c :: cs, k :: ks, d :: ds, ⟨_, hkv, hv⟩, hH, h => by
    rw [Tree.KSpecKids] at h ⊢
    refine ⟨fun ht => ?_, Tree.KSpec.congrHKids cs ks ds hv (fun k' hk' => hH k' (List.mem_cons_of_mem _ hk')) h.2⟩
    simp only [ht, ↓reduceIte] at hkv
    exact Tree.KSpec.congrH k d hkv (hH k List.mem_cons_self) (h.1 ht)
  | [], [], _ :: _, _, _, h | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h | _ :: _, _ :: _, [], _, _, h => by
    simp [Tree.KSpecKids] at h
end

open Classical in
/-- **Spec states of a valid tree on any cells give spec states on its token accesses.** -/
theorem Tree.KSpecOnIO.toAccs {t : Tree} {args rets : List E} (hv : t.Valid P rd args rets) {own : K → Prop}
    {IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop} (h : t.KSpecOnIO P tk own IO) :
    t.KSpecOnIO P tk (fun A => ∃ b, (b, A) ∈ t.accs P tk) IO := by
  obtain ⟨Hp, -, hd⟩ := h
  refine ⟨fun A => if ∃ b, (b, A) ∈ t.accs P tk then Hp A else none, fun A hA => ?_, fun H hH => ?_⟩
  · by_cases hA' : ∃ b, (b, A) ∈ t.accs P tk
    · exact hA'
    · simp [hA'] at hA
  · have hext : HExt Hp (fun A => if ∃ b, (b, A) ∈ t.accs P tk then H A else (Hp A).getD (H A)) := by
      intro A s hs
      by_cases hA : ∃ b, (b, A) ∈ t.accs P tk
      · simp only [hA, ↓reduceIte]
        exact hH A s (by simp [hA, hs])
      · simp [hA, hs]
    obtain ⟨d, hd'⟩ := hd _ hext
    exact ⟨d, fun ins outs hio => Tree.KSpec.congrH t d hv
      (fun a ha => by
        have h : ∃ b, (b, a.2) ∈ t.accs P tk := ⟨a.1, ha⟩
        simp only [h, ↓reduceIte]) (hd' ins outs hio)⟩

end Congr

end

end LeanVM.Guest.B1
