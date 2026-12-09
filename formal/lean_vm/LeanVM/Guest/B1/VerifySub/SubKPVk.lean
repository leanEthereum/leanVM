/-
  LeanVM.Guest.B1.VerifySub.SubKPVk

  `verify_sub`'s `verify_keccak` callee at the deployed frame sizes, decorated at its states, reading, but by its
  token loads, only in its words or off its token cells.
-/

module

public import LeanVM.Guest.B1.VerifySub.SubKOKids
public import LeanVM.Guest.B1.VerifySub.SubKP
public import LeanVM.Guest.B1.KeccakGkr.VkKP
import LeanVM.Guest.B2C.RunsFit
import LeanVM.Guest.B1.Shift.RunShape

/-!
# `verify_keccak` in `verify_sub`, its plain reads

`ChildSegs.vk_kidKP`, `vsKidKP_vk_fs`: `ChildSegs.vk_kidK`, `vsKidK_vk_fs` with each tree also reading, but by its
token loads, only in the callee's words or off its token cells (`Tree.PlainIn`), by `verify_keccak_completeAtBKP_fs`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

variable {cert : FnId → V → ℕ}

/-- **`verify_keccak` on the honest child, exact, decorated and reading off its token cells**, from the shift's end to
the third chain's start. -/
theorem vk_kidKP (hbl : bytecode.length = 2 ^ 23) {fs : FnId → ℕ} {κ Bvk : ℕ}
    (hvk : VkCompleteAtBKP fs cert κ Bvk) (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots)
    (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak» ((S.kids bs sqE tk Q).getD 11 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 11 noKid pv).args ((S.kids bs sqE tk Q).getD 11 noKid pv).Out
      (fun rd t => (t.Every (ExactAt coreProgram rd) ∧ KSlot (S.vsIO.getD 11 fun _ _ => True) t) ∧
        t.PlainIn coreProgram guestTk (Main.RegionL ((S.kids bs sqE tk Q).getD 11 noKid pv).Lin) ∧ True) Bvk := by
  obtain ⟨h9, h24⟩ := S.shift_tau_bounds hbl
  have hcl := S.shiftIn_point_length hbl
  obtain ⟨hpl, hil, ⟨cs, hoc, hcsl, hw⟩, hs'⟩ := vsh_shape (S.runSh' hbl)
  rw [List.length_take, hcl, Nat.min_self] at hpl
  rw [List.take_of_length_le (by omega)] at hw
  have hT : S.sh.1.take S.τ = S.sh.1 := List.take_of_length_le (by omega)
  have hrk : RunsTo (verifyKeccak S.τ (S.sh.1.take S.τ) (keccakOutputWeights cs, S.sh.2.1.2)
      (S.sh.2.2.1, S.sh.2.2.2)) ⟨S.sSh.state, [(S.sh.2.2.2, dsObserve)]⟩ S.xsKk (S.kc.2.1, S.kc.2.2) S.s6 := by
    rw [hT, ← hoc, ← hs']
    exact S.runKk
  have h := hvk S.τ S.sSh.state S.sh.1 cs S.sh.2.2.1 S.xsKk S.kc.2.1 S.kc.2.2 S.sh.2.1.2 S.sh.2.2.2
    ((shRes pv).getD 0 0) (tk 4) (ptr (vb bs 1)) S.s6 (S.cK bs) (vb bs 14) (vb bs 15) (vb bs 12) (vb bs 13)
    (sqE + winTabAt) h9 (by omega) (by omega) hcsl hil ⟨⟨_, _, none⟩, rfl, rfl, rfl⟩ hrk
  rw [hT, ← hw] at h
  exact h.mono le_rfl fun _ _ ht => ⟨⟨ht.1.1, ht.2.1.1, tokCover_of_tokOwn ht.2.1.2⟩, ht.2.2, trivial⟩

end ChildSegs

/-- **`verify_keccak` in `verify_sub` at the deployed instance**, decorated at its states, reading in its words or off
its token cells. -/
theorem vsKidKP_vk_fs :
    VsKidKP LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 11 fn_idx% «verify_keccak» vkBound (fun _ _ => True) :=
  fun {_} hbl {_ _} S bs sqE tk Q pv =>
    S.vk_kidKP hbl (verify_keccak_completeAtBKP_fs (by norm_num) LeanVM.Guest.B2C.runsFit) bs sqE tk Q pv

end
end LeanVM.Guest.B1.VerifySub
