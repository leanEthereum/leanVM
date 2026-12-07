/-
  LeanVM.Guest.B1.Sig.XmssSegDigestC

  The prologue and the message digest of leanXMSS's check inline in `main_loop2` complete.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSegT
import LeanVM.Guest.B1.Sig.CwComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.B1.Sig.SeqComplete
import LeanVM.Guest.B1.Sig.CompleteKit
import LeanVM.Guest.B1.Sig.CodewordComplete
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.NormNum

/-!
# The prologue and the digest, complete

* `sPrologue_complete`: `P` loaded, the index's shifts and windows hinted, the powers set;
* `sDigest_complete`: the randomizer hinted, the message's cells loaded, its `KECCAK`;
* `sDigest_nb`, `sPrologue_nb`: their values below their ends.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## The prologue -/

theorem sPrologue_split : sPrologue = loadS sLxPP sSigner 1 :: ([hintW "lx_index" (runV (val% «main_loop2» "his[0]") 4),
    hintW "lx_windows" (runV (val% «main_loop2» "windows[0]") 4)] ++ (List.range 13).map (fun s => cst ((val% «main_loop2» "powers[0]") + s) (word (2 ^ s) 0))) := rfl

theorem sPrologue_seq : SeqOK (val% «main_loop2» "powers[0]") ((List.range 13).map (fun s => cst ((val% «main_loop2» "powers[0]") + s) (word (2 ^ s) 0))) (val% «main_loop2» "rho") :=
  seqB_ok (by decide +kernel)

theorem sPrologue_nb : NumBelow (val% «main_loop2» "rho") (Stmt.valsList sPrologue) := numBelow_of_nb (by decide +kernel)

/-- **The prologue completes**: `P` loaded, the shifts `his` and the windows' selectors `win`
hinted, the powers set. -/
theorem sPrologue_complete (σ : Val) {P : E} (hld : LoadHolds rd (σ sSigner) 1 P) (his win : Nat → E) :
    Completes C rd (val% «main_loop2» "pp") (val% «main_loop2» "rho") sPrologue σ
      (fun σ' => σ' sLxPP = P ∧ (∀ w < 4, σ' (sHis w) = his w) ∧ (∀ w < 4, σ' (sWin w) = win w) ∧
        ∀ s < 13, σ' (sPower s) = gen ^ s) := by
  rw [sPrologue_split]
  refine Completes.load ⟨(val% «main_loop2» "s3#2"), by norm_num, rfl⟩ hld (by norm_num) (fun σ1 he1 e1 => ?_)
  set σr := updRun (updRun σ1 (val% «main_loop2» "his[0]") 4 his) (val% «main_loop2» "windows[0]") 4 win with hσr
  have hr1 : Ext (val% «main_loop2» "his[0]") (val% «main_loop2» "windows[0]") σ1 (updRun σ1 (val% «main_loop2» "his[0]") 4 his) := updRun_ext σ1 (val% «main_loop2» "his[0]") 4 his
  have hr2 : Ext (val% «main_loop2» "windows[0]") (val% «main_loop2» "powers[0]") (updRun σ1 (val% «main_loop2» "his[0]") 4 his) σr := updRun_ext _ (val% «main_loop2» "windows[0]") 4 win
  have hext : Ext (val% «main_loop2» "his[0]") (val% «main_loop2» "powers[0]") σ1 σr := hr1.trans hr2 (by norm_num) (by norm_num)
  have hhis : ∀ w < 4, σr (sHis w) = his w := fun w hw => by
    rw [show sHis w = V.n ((val% «main_loop2» "his[0]") + w) from rfl, hr2.apply (Or.inl (by omega))]
    exact updRun_at σ1 (val% «main_loop2» "his[0]") 4 his hw
  have hwin : ∀ w < 4, σr (sWin w) = win w := fun w hw => updRun_at _ (val% «main_loop2» "windows[0]") 4 win hw
  have hPr : σr (.n (val% «main_loop2» "pp")) = P := by rw [hext.apply (Or.inl (by norm_num))]; exact e1
  refine Completes.reload (hext.mono le_rfl (by norm_num)) ?_
  refine Completes.append (m := (val% «main_loop2» "powers[0]")) (by norm_num) (by norm_num)
    (numBelow_of_nb (by decide +kernel))
    (completes_atoms (Post := fun σ' => σ' = σr) rfl (Ext.refl _ _ _) rfl (fun a ha => by
      simp only [hintW, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl <;> trivial)) (fun σ2 _ e2 => ?_)
  subst e2
  obtain ⟨σ3, he3, -, hh3⟩ := seq_completes (C := C) (rd := rd) sPrologue_seq σr
  have hh := atomsHold_of_holdsList sPrologue_seq.atoms (hh3 True (fun _ => True) trivial)
  refine ⟨σ3, he3, ⟨?_, fun w hw => ?_, fun w hw => ?_, fun s hs => ?_⟩, hh3⟩
  · rw [show sLxPP = V.n (val% «main_loop2» "pp") from rfl, he3.apply (Or.inl (by norm_num))]; exact hPr
  · rw [show sHis w = V.n ((val% «main_loop2» "his[0]") + w) from rfl, he3.apply (Or.inl (by omega))]; exact hhis w hw
  · rw [show sWin w = V.n ((val% «main_loop2» "windows[0]") + w) from rfl, he3.apply (Or.inl (by omega))]; exact hwin w hw
  · have e := hh.atom (a := .const (.n ((val% «main_loop2» "powers[0]") + s)) (word (2 ^ s) 0)) (by
      simp only [List.mem_map, List.mem_range]
      exact ⟨s, hs, rfl⟩)
    simp only [Atom.Holds] at e
    rw [sPower, e, word_two_pow_eq (by omega), Value.gen_pow_eq_ofK]

/-! ## The digest -/

theorem sDigest_split : sDigest (val% «main_loop2» "rho") = [hintW "randomizer" [.n (val% «main_loop2» "rho")]] ++
    ([cst (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#0") (word (tw 12) 0), addS (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1")) (sHis 0) (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#0"))] ++
      (loadS (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) sSigner 2 :: loadS (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")) sSigner 3 ::
        ((copyS (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4")) (.n (val% «main_loop2» "rho")) :: cst (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[1]") (word 1 0) :: cst (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[2]") (word 0 0) :: cst (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[3]") (word 0 0) ::
          cst (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#5") (word (2 ^ 63) 0) ::
          (List.range 5).map (fun k => cst ((val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6") + k) (word (if k = 0 then 1 else 0) 0))) ++
        [kecS [sLxPP, .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#1"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[1]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[2]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#4[3]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#5"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[1]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[2]"),
          .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[3]"), .n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#6[4]")] (runV (val% «main_loop2» "digest[0]") 1) false false]))) := rfl

theorem sDigest_nb : NumBelow (val% «main_loop2» "s3.i3:verify_lean_xmss.s12.u0.s0#0") (Stmt.valsList (sDigest (val% «main_loop2» "rho"))) := numBelow_of_nb (by decide +kernel)

/-- **The digest completes**, its randomizer `rho` hinted, the message's cells `c`, `d` loaded. -/
theorem sDigest_complete (σ : Val) {rho c d : E} (hld2 : LoadHolds rd (σ sSigner) 2 c)
    (hld3 : LoadHolds rd (σ sSigner) 3 d) :
    Completes C rd (val% «main_loop2» "rho") (val% «main_loop2» "s3.i3:verify_lean_xmss.s12.u0.s0#0") (sDigest (val% «main_loop2» "rho")) σ
      (fun σ' => σ' (.n (val% «main_loop2» "rho")) = rho ∧ σ' (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) = c ∧ σ' (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")) = d) := by
  have hext : Ext (val% «main_loop2» "rho") (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#0") σ (Function.update σ (.n (val% «main_loop2» "rho")) rho) := fun v hv =>
    Function.update_of_ne (hv (val% «main_loop2» "rho") le_rfl (by norm_num)) _ _
  refine Completes.reload (hext.mono le_rfl (by norm_num)) ?_
  rw [sDigest_split]
  refine Completes.append (m := (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#0")) (by norm_num) (by norm_num)
    (by rw [valsList_hint]; exact .cons ⟨(val% «main_loop2» "rho"), by norm_num, rfl⟩ (.nil _)) (hintKeep_complete _ _ _ _ _)
    (fun σ1 _ e1 => ?_)
  subst e1
  have h88 : Function.update σ (.n (val% «main_loop2» "rho")) rho (.n (val% «main_loop2» "rho")) = rho := Function.update_self ..
  have hlow : ∀ k < (val% «main_loop2» "rho"), Function.update σ (.n (val% «main_loop2» "rho")) rho (.n k) = σ (.n k) := fun k hk =>
    Function.update_of_ne (by simp; omega) _ _
  refine Completes.seq (m := (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) (seqB_ok (by decide +kernel)) (by norm_num) (fun σ2 he2 _ => ?_)
  have hag2 := he2.agree
  refine Completes.load ⟨(val% «main_loop2» "s3#2"), by norm_num, rfl⟩ (w := c)
    (by rw [show sSigner = V.n (val% «main_loop2» "s3#2") from rfl, hag2.apply ⟨(val% «main_loop2» "s3#2"), by norm_num, rfl⟩, hlow (val% «main_loop2» "s3#2") (by norm_num)]; exact hld2) (by norm_num)
    (fun σ3 he3 e3 => ?_)
  have hag3 := he3.agree
  refine Completes.load ⟨(val% «main_loop2» "s3#2"), by norm_num, rfl⟩ (w := d)
    (by rw [show sSigner = V.n (val% «main_loop2» "s3#2") from rfl, hag3.apply ⟨(val% «main_loop2» "s3#2"), by norm_num, rfl⟩, hag2.apply ⟨(val% «main_loop2» "s3#2"), by norm_num, rfl⟩, hlow (val% «main_loop2» "s3#2") (by norm_num)]
        exact hld3) (by norm_num) (fun σ4 he4 e4 => ?_)
  have hag4 := he4.agree
  refine Completes.seq (m := (val% «main_loop2» "digest[0]")) (seqB_ok (by decide +kernel)) (by norm_num) (fun σ5 he5 _ => ?_)
  have hag5 := he5.agree
  have v91 : σ5 (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) = c := by
    rw [hag5.apply ⟨(val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2"), by norm_num, rfl⟩, hag4.apply ⟨(val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2"), by norm_num, rfl⟩, e3]
  have v92 : σ5 (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")) = d := by rw [hag5.apply ⟨(val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3"), by norm_num, rfl⟩, e4]
  have v88 : σ5 (.n (val% «main_loop2» "rho")) = rho := by
    rw [hag5.apply ⟨(val% «main_loop2» "rho"), by norm_num, rfl⟩, hag4.apply ⟨(val% «main_loop2» "rho"), by norm_num, rfl⟩,
      hag3.apply ⟨(val% «main_loop2» "rho"), by norm_num, rfl⟩, hag2.apply ⟨(val% «main_loop2» "rho"), by norm_num, rfl⟩, h88]
  refine ((kecS_complete (C := C) (rd := rd) σ5 (val% «main_loop2» "digest[0]") (.inl rfl) rfl (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, by norm_num, rfl⟩) false false).keep
    (Q := fun σ' => σ' (.n (val% «main_loop2» "rho")) = rho ∧ σ' (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#2")) = c ∧ σ' (.n (val% «main_loop2» "s3.i3:verify_lean_xmss.s10#3")) = d) ⟨v88, v91, v92⟩
    (fun σ' he h => ⟨by rw [he.apply (Or.inl (by norm_num))]; exact h.1,
      by rw [he.apply (Or.inl (by norm_num))]; exact h.2.1,
      by rw [he.apply (Or.inl (by norm_num))]; exact h.2.2⟩)).mono le_rfl le_rfl
    (fun σ' h => h.2)

end
end LeanVM.Guest.B1.Sig
