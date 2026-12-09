/-
  LeanVM.Guest.CoreMode.Fam.RefRetokExists

  The construction half of `ref_exists`: from a built reference `r0`, the reference re-tokened by the token words
  of its chains (`refRetok`) and its shadow (`shadowImg`), with the facts `TwoImg` and `twoImg_step` ask of the
  construction (`refRetok_exists`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTwoDiff
public import LeanVM.Guest.CoreMode.Fam.RefStep
public import LeanVM.Guest.CoreMode.Fam.RefKinds
public import LeanVM.Guest.CoreMode.Fam.RefAlign
import LeanVM.Guest.Memory.GuestExtra
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.B2C.KFacts
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.Memory.HonestRead

/-!
# The re-tokened reference and its shadow

`r0`'s tree's `KECCAK` atoms, counted in event order by the pass (`twoN`), continue the steps `contOf` names; the
token word of step `j` is `tokWord (ksOf N cont) j` (`retokW`). `refRetok r0` is `r0` re-tokened by these words
(`twoRef`), `shadowImg r0` the memory of `r0` re-tokened by each plus one. Their run's `KECCAK` steps are the
tree's occurrences (`Ref.trace`), as many as the pass counts (`rank_flow`); the two memories are related
(`related_two`) and differ only at kinded cells (`diff_two`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover.Exec

@[expose] public section

section

open LeanVM.Guest.B2C LeanVM.Guest.End


/-! ## Counts -/

/-- A run's `KECCAK` steps are its `KECCAK` instructions. -/
theorem keccakSteps_count {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ) :
    ∀ (n : ℕ) (r : Registers K), (keccakStepsInRun prog L n r).length = opcodeCountInRun prog L .keccak n r
  | 0, _ => rfl
  | n + 1, r => by
    rw [keccakStepsInRun, opcodeCountInRun]
    cases h1 : prog.fetch r.pc <;> cases h2 : step prog L r <;> simp only [List.length_nil]
    rename_i ins r'
    rw [List.length_append, keccakSteps_count prog L n r']
    split_ifs <;> simp

/-- **A run within `2^30` committed cells takes at most `2^30` `KECCAK` steps.** -/
theorem keccakSteps_le {r : Ref} (h : r.exec.committedSize ≤ 2 ^ 30) :
    (keccakStepsInRun guestProgram r.img r.n Registers.initial).length ≤ 2 ^ 30 := by
  rw [keccakSteps_count]
  have e := committedSize_eq_sizeOf (n := r.T.total fs) r.img r.n r.rows
  change r.exec.committedSize = _ at e
  rw [e] at h
  unfold End.sizeOf at h
  dsimp only at h
  generalize (2 : ℕ) ^ guestProgram.logSize = B at h
  set ex : Execution guestProgram := ⟨logMem (r.T.total fs), r.img, r.n, r.rows⟩ with hex
  have h1 : ex.opcodeCount .keccak ≤ 2 ^ Nat.clog 2 (ex.opcodeCount .keccak) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (ex.opcodeCount .keccak) ≤ 2 ^ max (Nat.clog 2 (ex.opcodeCount .keccak)) 9 :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  change ex.opcodeCount .keccak ≤ _
  omega

/-! ## Occurrences of twins -/

theorem evOccs_length {j j' fp fp' : ℕ} {σ σ' : Val} {Dk Dk' : ℕ → List KOcc}
    (hD : ∀ i, (Dk' i).length = (Dk i).length) :
    ∀ (n : ℕ) (es : List Ev), (evOccs j' fp' σ' Dk' n es).length = (evOccs j fp σ Dk n es).length
  | _, [] => rfl
  | n, e :: es => by
    rw [evOccs, evOccs, List.length_append, List.length_append, evOccs_length hD _ es]
    congr 1
    cases e with
    | atom a => cases a <;> rfl
    | inK _ => rfl
    | call g args rets => exact hD n
    | skip g args => rfl

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {W1 W2 : ℕ → E} {N : ℕ}

mutual
/-- **Twin trees have as many `KECCAK` occurrences.** -/
theorem treeOccs_length_twin (hTT : TokTyped coreProgram tk tr) :
    ∀ (t1 t2 : Tree) (p : ℕ × ℕ), t1.Twin (TV tk W1 W2 N tT) t2 →
      (treeOccs p t2).length = (treeOccs p t1).length
  | .node f σ1 b ks1, .node f' σ2 b' ks2, p, h => by
    rw [twin_node] at h
    obtain ⟨hf, hb, hs, hk⟩ := h
    subst f' b'
    simp only [treeOccs]
    rw [events_tv hTT hs (bufs := b) (ks := ks1), twinKids_map_sz hk]
    exact evOccs_length (fun i => kidsOccs_length_twin hTT ks1 ks2 _ hk i) 0 _
  | .phantom .., .phantom .., _, _ => by simp only [treeOccs]
  | .node .., .phantom .., _, h => (not_twin_np h).elim
  | .phantom .., .node .., _, h => (not_twin_pn h).elim

theorem kidsOccs_length_twin (hTT : TokTyped coreProgram tk tr) :
    ∀ (ks1 ks2 : List Tree) (ps : List (ℕ × ℕ)), Tree.TwinKids (TV tk W1 W2 N tT) ks1 ks2 →
      ∀ i, ((kidsOccs ps ks2).getD i []).length = ((kidsOccs ps ks1).getD i []).length
  | [], [], ps, _, i => by cases ps <;> simp [kidsOccs]
  | k1 :: ks1, k2 :: ks2, [], _, i => by simp [kidsOccs]
  | k1 :: ks1, k2 :: ks2, p :: ps, h, i => by
    rw [twinKids_cons] at h
    cases i with
    | zero => simp only [kidsOccs, List.getD_cons_zero]; exact treeOccs_length_twin hTT k1 k2 p h.1
    | succ i => simp only [kidsOccs, List.getD_cons_succ]; exact kidsOccs_length_twin hTT ks1 ks2 ps h.2 i
  | [], _ :: _, _, h, _ => absurd h (by simp [Tree.TwinKids])
  | _ :: _, [], _, h, _ => absurd h (by simp [Tree.TwinKids])
end

/-- The steps the pass's occurrences continue. -/
noncomputable abbrev retokCont (r0 : Ref) : ℕ → Option ℕ := contOf coreProgram (r0.T.retokOut coreProgram guestTk).t

/-- **The token words of the reference**: step `j`'s, in the order of the chains its occurrences continue. -/
noncomputable abbrev retokW (r0 : Ref) : ℕ → E := tokWord (ksOf (twoN guestTk r0) (retokCont r0))

/-- **The re-tokened reference.** -/
noncomputable abbrev refRetok (r0 : Ref) : Ref := twoRef guestTk r0 (retokW r0)

/-- **The shadow's memory**: `r0` re-tokened by each token word plus one. -/
noncomputable abbrev shadowImg (r0 : Ref) : MemoryImage (twoRef guestTk r0 fun j => retokW r0 j + 1).κ :=
  (twoRef guestTk r0 fun j => retokW r0 j + 1).img

variable {r0 : Ref}

/-- **The reference re-tokened by any words runs as many `KECCAK` steps as the pass counts.** -/
theorem twoRef_len (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram guestTk)
    (h01 : (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 0) = none ∧
      (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 1) = none) (W : ℕ → E) :
    (keccakStepsInRun guestProgram (twoRef guestTk r0 W).img (twoRef guestTk r0 W).n Registers.initial).length =
      twoN guestTk r0 := by
  have hTT := coreProgram_tokTyped
  have hU := coreProgram_keccakUses
  have hout := twoRef_ok hTT hr0 hok h01 W
  rw [← ((twoRef guestTk r0 W).trace hout.ok hout.run).2.length_eq]
  have htw := retok_twin_twoRef hTT hU hr0 hok W
  rw [twin_block htw, treeOccs_length_twin hTT _ _ _ htw]
  have hst : ∀ p, (treeOccs p ((r0.T.retokOut coreProgram guestTk).t.toTree guestTk W)).length =
      (cOccs coreProgram (r0.T.retokOut coreProgram guestTk).t).length := fun p => by
    have := congrArg List.length (treeOccs_strip (W := W) hTT (r0.T.retokOut coreProgram guestTk).t p)
    simpa using this
  have := (rank_flow (rd := r0.rd0) hTT r0.T [] [] hr0.valid [] 0 (fun _ => none) rfl).1
  rw [Nat.zero_add] at this
  exact (hst _).trans this

theorem twoRef_hdr {tk : FnId → V → Bool} (W : ℕ → E) : (twoRef tk r0 W).hdr = r0.hdr := rfl

/-- The header words of a built reference. -/
theorem refOut_hdr {r : Ref} (hr : RefOut r) :
    r.img.read (g ^ 0) = some r.hdr.1 ∧ r.img.read (g ^ 1) = some r.hdr.2 := by
  obtain ⟨rd, hA, hX⟩ := hr.ok.honest
  obtain ⟨I0, hI0, -, hfp, hh⟩ := root_inst (P := coreProgram) (fs := fs) (H := H) (hdr := r.hdr) (T := r.T)
  obtain ⟨h0, h1⟩ := hX.covers.read_hdr hA.toHonest hI0
  rw [hfp, hh] at h0 h1
  have e0 : (addressOfIndex 0 * addressOfIndex 0 : K) = g ^ 0 := by simp [addressOfIndex]
  have e1 : (addressOfIndex 0 * addressOfIndex 1 : K) = g ^ 1 := by simp [addressOfIndex]
  rw [e0] at h0
  rw [e1] at h1
  exact ⟨h0, h1⟩

/-- **The construction half of `ref_exists`**: from a built reference whose tree's heap token cells agree
(`TokHeapOk`) and miss the header words, the table selectors and hint-only values reading no token value, and the
steps the pass's occurrences continue each earlier and continued once, the re-tokened reference `refRetok r0` and
its shadow `shadowImg r0`: the reference meets `Ref.OkPre`, its run halts within `2^30` committed cells, its tree
is `r0`'s with its temporaries re-read, re-tokened by its token words (`retokSrc`), its temporaries re-chosen; the
two memories are related (`Related`) and differ only at kinded cells (`DiffCells`), the token words are distinct, the
shadow's run halts, the reference's run takes as many `KECCAK` steps as the pass counts, at frames below `maxCells`,
and the two hold the public input's words alike. -/
theorem refRetok_exists (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram guestTk)
    (h01 : (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 0) = none ∧
      (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 1) = none)
    (hA : ArmsTok guestTk) (hEx : ∀ f, ∀ p ∈ refExtra f, ¬ Kinded f ⟨[], 0, p.1⟩)
    (hb : ∀ j w, retokCont r0 j = some w → w < j)
    (hl : ∀ j j' w, retokCont r0 j = some w → retokCont r0 j' = some w → j = j') :
    (refRetok r0).iv = r0.iv ∧ (refRetok r0).s = r0.s ∧ (refRetok r0).w = r0.w ∧ (refRetok r0).rows = [] ∧
      RefOut (refRetok r0) ∧ (refRetok r0).κ ≤ 28 ∧
      (∃ ν, (refRetok r0).T = (retokSrc guestTk r0 (retokW r0)).retemp coreProgram fs ν
        (0, (retokSrc guestTk r0 (retokW r0)).block fs coreProgram.loop)) ∧
      Related (retokW r0) (twoN guestTk r0) (refRetok r0).img (shadowImg r0) ∧
      DiffCells (refRetok r0) (shadowImg r0) ∧
      Set.InjOn (retokW r0) (Set.Iio (twoN guestTk r0)) ∧
      (∃ n2, run guestProgram (shadowImg r0) n2 Registers.initial = some (Registers.final guestProgram)) ∧
      (keccakStepsInRun guestProgram (refRetok r0).img (refRetok r0).n Registers.initial).length =
        twoN guestTk r0 ∧
      (∀ k < (refRetok r0).n, ∀ rg, run guestProgram (refRetok r0).img k Registers.initial = some rg →
        ∃ fp < maxCells, rg.fp = g ^ fp) ∧
      (shadowImg r0).read (g ^ 0) = (refRetok r0).img.read (g ^ 0) ∧
      (shadowImg r0).read (g ^ 1) = (refRetok r0).img.read (g ^ 1) := by
  have hTT := coreProgram_tokTyped
  have hU := coreProgram_keccakUses
  have hout := twoRef_ok hTT hr0 hok h01 (retokW r0)
  have hout2 := twoRef_ok hTT hr0 hok h01 (fun j => retokW r0 j + 1)
  have hκ : (refRetok r0).κ ≤ 28 := logMemorySize_le_28 (e := (refRetok r0).exec) hout.size
  have hlen := twoRef_len hr0 hok h01 (retokW r0)
  have hN : twoN guestTk r0 ≤ 2 ^ 30 := hlen ▸ keccakSteps_le hout.size
  refine ⟨rfl, rfl, rfl, rfl, hout, hκ, ⟨_, rfl⟩, related_two hTT hU hEx hr0 hok h01 hA (retokW r0),
    fun c hc => diff_two hTT hU hEx hr0 hok h01 hA (retokW r0) _ c hc, ?_, ⟨_, hout2.run⟩, hlen, ?_, ?_, ?_⟩
  · have hc := chainOk_ksOf (N := twoN guestTk r0) hb hl
    have hs : (ksOf (twoN guestTk r0) (retokCont r0)).size = twoN guestTk r0 := by simp [ksOf]
    have := tokWord_injOn hc (by rw [hs]; exact hN)
    rw [hs] at this
    exact this
  · intro k hk rg hrg
    rcases ((refRetok r0).trace hout.ok hout.run).1 k hk rg hrg with
      ⟨i, -, rfl⟩ | ⟨I, hI, f, σ, bufs, kids, ht, -, -, -, -, rfl⟩
    · exact ⟨0, by unfold maxCells; norm_num, by simp⟩
    · have h2 := (cellsOk_C (honestInsts coreProgram fs H (refRetok r0).hdr (refRetok r0).T)).two_le I hI
      have hw := honest_within hI (by omega)
      have hle := le_two_pow_logMem ((refRetok r0).T.total fs)
      have hmc : 2 ^ (refRetok r0).κ ≤ maxCells := by unfold maxCells; exact Nat.pow_le_pow_right (by norm_num) hκ
      exact ⟨I.fp, by
        have : 2 ^ logMem ((refRetok r0).T.total fs) ≤ maxCells := hmc
        omega, rfl⟩
  · rw [(refOut_hdr hout2).1, (refOut_hdr hout).1, twoRef_hdr, twoRef_hdr]
  · rw [(refOut_hdr hout2).2, (refOut_hdr hout).2, twoRef_hdr, twoRef_hdr]

/-- **A built reference for every node within the budget**, from B1's tree. -/
theorem ref0_exists (hE : Budget.MainExactHyp) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hrel : NodeRelation End.bytecode iv s w) (hlim : GuestLimits s w) (hok : ChildrenOk End.bytecode iv w)
    (hbs : refBudget.size (End.work s w) ≤ 2 ^ 30) :
    ∃ r0 : Ref, r0.iv = iv ∧ r0.s = s ∧ r0.w = w ∧ RefOut r0 := by
  obtain ⟨t, M, h⟩ := refSrc_main hE hrel hlim hok hbs
  exact ⟨refOf iv s w t M, rfl, rfl, rfl, refOf_spec h⟩

end

end

end LeanVM.Guest.EndExec
