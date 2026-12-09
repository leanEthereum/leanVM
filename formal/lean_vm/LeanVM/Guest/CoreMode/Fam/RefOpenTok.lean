/-
  LeanVM.Guest.CoreMode.Fam.RefOpenTok

  The token facts `RefOpen` and `TreeOpen` owe, for the guest: the pass on re-chosen temporaries (`refOpen_retemp`),
  continued creators earlier (`refOpen_before`), and, from an owner cover of a placed root, its heap's agreement, its
  header words no token cell and each creator continued once (`treeOpen_tok`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefLinear
public import LeanVM.Guest.CoreMode.Fam.RefRetempFlow
public import LeanVM.Guest.CoreMode.Fam.RefKinds
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Parameters.Generator

/-!
# The guest's token facts

`refOpen_retemp` and `refOpen_before` are `RefOpen`'s `retemp` and `before` fields; `before` rests on the guest using
its tokens affinely (`TokAffine`). `retokOut_H_none`: the pass stores no creator at a cell no token load stores at.
`treeOpen_tok`: an owner cover of `main`'s placed tree gives `TreeOpen`'s `heap`, `hdr` and `linear`, its other reads
meeting no stored cell.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B2C

@[expose] public section

/-- **`RefOpen.retemp`**: the re-chosen tree keeps the heap's agreement, its token cells and the continuations. -/
theorem refOpen_retemp : ∀ (t : Tree) (rd : Reader), t.Valid coreProgram rd [] [] →
    ∀ (ν : ℕ → FnId → Val → V → E) (pos : ℕ × ℕ), t.TokHeapOk coreProgram guestTk →
    (t.retemp coreProgram fs ν pos).TokHeapOk coreProgram guestTk ∧
      ((t.retemp coreProgram fs ν pos).retokOut coreProgram guestTk).H = (t.retokOut coreProgram guestTk).H ∧
      contOf coreProgram ((t.retemp coreProgram fs ν pos).retokOut coreProgram guestTk).t =
        contOf coreProgram (t.retokOut coreProgram guestTk).t :=
  fun _ _ hv _ pos hok => retemp_retok coreProgram_fresh hv pos hok

/-- **`RefOpen.before`**, the guest using its tokens affinely. -/
theorem refOpen_before (hA : TokAffine coreProgram guestTk) : ∀ (t : Tree) (rd : Reader),
    t.Valid coreProgram rd [] [] → t.TokHeapOk coreProgram guestTk →
    ∀ j w, contOf coreProgram (t.retokOut coreProgram guestTk).t j = some w → w < j :=
  fun _ _ hv hok => before_flow coreProgram_tokTyped (linkNotMore_of_affine coreProgram_tokTyped hA) hv hok.1

/-- **The pass stores no creator at a cell no token load stores at**, on a typed program and a valid tree whose
token loads agree. -/
theorem retokOut_H_none {P : Core.Program} {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {rd : Reader}
    (hTT : TokTyped P tk tr) {t : Tree} (hv : t.Valid P rd [] []) (hacc : AccsOk [] (t.accs P tk)) {A : K}
    (hA : (true, A) ∉ t.accs P tk) : (t.retokOut P tk).H A = none := by
  have h := flow_accs (rd := rd) hTT t [] [] [] 0 (fun _ => none) [] hv rfl (fun A => by simp) hacc
  have h2 := h.2 A
  rw [List.nil_append] at h2
  exact Option.not_isSome_iff_eq_none.mp fun h' => hA (h2.mp h')

/-- **`TreeOpen`'s token facts from an owner cover**: `main`'s placed tree, covered by owners, its other reads
meeting no stored cell, the guest using its tokens affinely. -/
theorem treeOpen_tok (hA : TokAffine coreProgram guestTk) {cert : FnId → V → ℕ} {rd : Reader} {t : Tree}
    (hv : t.Valid coreProgram rd [] []) (hb : t.BufsOk coreProgram)
    (hp : t.Placed coreProgram fs cert (0, t.block fs coreProgram.loop))
    (hbd : t.block fs coreProgram.loop + t.total fs ≤ 2 ^ 64 - 1)
    (h2 : 2 ≤ t.block fs coreProgram.loop) (hc : t.TokCover coreProgram guestTk)
    (hpl : ∀ A ∈ t.plainAddrs coreProgram guestTk, (true, A) ∉ t.accs coreProgram guestTk) :
    t.TokHeapOk coreProgram guestTk ∧
      ((t.retokOut coreProgram guestTk).H (addressOfIndex 0) = none ∧
        (t.retokOut coreProgram guestTk).H (addressOfIndex 1) = none) ∧
      ∀ j j' w, contOf coreProgram (t.retokOut coreProgram guestTk).t j = some w →
        contOf coreProgram (t.retokOut coreProgram guestTk).t j' = some w → j = j' := by
  have hpb : (0, t.block fs coreProgram.loop).1 + t.block fs coreProgram.loop ≤
      (0, t.block fs coreProgram.loop).2 := by simp
  have hbd' : (0, t.block fs coreProgram.loop).2 + t.total fs ≤ 2 ^ 64 - 1 + t.block fs coreProgram.loop := by
    simp only; generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢; omega
  have hown := tokOwn_of_cover t _ hv hb hp hpb hbd' hc
  have hok := tokHeapOk_of_cover coreProgram_tokTyped hv hb hp hpb hbd' hc hpl
  have hlow : ∀ i < 2, (true, addressOfIndex i) ∉ t.accs coreProgram guestTk := fun i hi ha => by
    obtain ⟨k, hk, h1, h3⟩ := accs_cursor hv hb hp hpb hbd' hc _ ha
    simp only at h1 h3
    have hk' : k < 2 ^ 64 - 1 := by generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢; omega
    have hi' : i < 2 ^ 64 - 1 := lt_of_lt_of_le hi (by norm_num)
    have : i = k := gpow_injOn (by simpa using hi') (by simpa using hk') hk
    omega
  refine ⟨hok, ⟨retokOut_H_none coreProgram_tokTyped hv hown.2.1 (hlow 0 (by omega)),
    retokOut_H_none coreProgram_tokTyped hv hown.2.1 (hlow 1 (by omega))⟩,
    linear_flow coreProgram_tokTyped hA hv hok.1 hown.2.1 hown.2.2⟩

end

end LeanVM.Guest.EndExec
