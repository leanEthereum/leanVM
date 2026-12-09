/-
  LeanVM.Guest.B1.Main.VsDeployedP

  Each child's `verify_sub` call at the deployed instance by a tree reading in `main`'s words or off its token
  cells, given its callees with token values so (`VsKidsP`).
-/

module

public import LeanVM.Guest.B1.VerifySub.SubKP
public import LeanVM.Guest.B1.Main.VsDeployedK
public import LeanVM.Guest.Budget.ClosedPEKL5P
import LeanVM.Guest.Budget.ClosedP
import LeanVM.Guest.CoreMode.Fam.RefPlain
import LeanVM.Guest.B2C.RunsFit
import LeanVM.Guest.B2C.RunsInj
import LeanVM.Guest.B2C.RunsConsec
import LeanVM.Guest.B1.Whir.CRecHosK
import LeanVM.Guest.ChildShape
import LeanVM.Guest.B1.Exact.Terminal
import LeanVM.Guest.Start

/-!
# `verify_sub` at the deployed instance, reading in `main`'s words or off its token cells

`VsOsKP`, `VsKidsP`: `VsOsK`, `VsKidsK` with each tree reading in its words or off its token cells
(`B1/VerifySub/SubKP`), `open_stacked`'s point buffers off them. `verify_sub_completeBTSEKKP`:
`verify_sub_completeBTSEKK`'s tree also reading in `verify_sub`'s words or off its token cells
(`verify_sub_completeBTGKP`, `verify_tables`' tree by `vt_kidBWPEKS`). `vs_completeRKP`,
`verifySubGoalsTBR_deployedEKP`: at the child's announced stack log and rate, then at the deployed instance, its words
`main`'s. `Budget.vsKPHyp_of`: `Budget.VsKPHyp` from `VsKidsP`. `Budget.vsOsKP_fs`: `VsOsKP` at the deployed instance
(`vs_hos_ofEK` on `open_stacked_completeAtBPE`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`VsOsK`, each tree also reading in `open_stacked`'s words or off its token cells**, its two point buffers
(its results `1`, `2`, `pointCap` words) off them. -/
def VsOsKP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (W : VsWordsOs fs) : Prop :=
  ∀ {bytecode : List K}, bytecode.length = 2 ^ 23 → ∀ {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c), SegSteps S →
    verifyDeferred bytecode iv (Node.statementDigest iv c.statement) c.freshClaim c.proof = true →
    ∀ (bs : List ℕ) (sqE : ℕ) (pv : List (List E × Main.Layout)),
    CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.honQ bs sqE S.tkH).os pv).Lin
      ((S.honQ bs sqE S.tkH).os pv).args ((S.honQ bs sqE S.tkH).os pv).Out
      (fun rd t => (((vsPos bytecode iv c S.layout.stackLanes rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd)) ∧
        KSlot (fun ins _ => ins 1 = S.s7.perm) t) ∧
        t.PlainIn coreProgram guestTk (RegionL ((S.honQ bs sqE S.tkH).os pv).Lin) ∧
        RetsOff rd [1, 2] Whir.pointCap t)
      (osBosAt fs W.Bnd S.μs)

/-- **`verify_sub`'s callees with token values, reading in their words or off their token cells**:
`verify_bus_gkr` (its leaves off them), `verify_shift`, `verify_keccak` and `open_stacked`. `verify_tables`' is
`ChildSegs.vt_kidBWPEKS`. -/
structure VsKidsP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (W : VsWordsOs fs) (Bvk : ℕ) : Prop where
  vbg : VsKidKP fs cert κ 8 fn_idx% «verify_bus_gkr» (Tables.vbgMax fs W.vbg) (fun rd t => RetsOff rd [2] 3 t)
  vsh : VsKidKP fs cert κ 10 fn_idx% «verify_shift» W.Bsh (fun _ _ => True)
  vk : VsKidKP fs cert κ 11 fn_idx% «verify_keccak» Bvk (fun _ _ => True)
  os : VsOsKP fs cert κ W

theorem VsOsKP.toK {κ : ℕ} {W : VsWordsOs fs} (h : VsOsKP fs cert κ W) : VsOsK fs cert κ W :=
  fun {_} hbl {_ _} S hS hvd bs sqE pv => (h hbl S hS hvd bs sqE pv).mono le_rfl fun _ _ h => h.1

/-- `VsKidsP` gives `VsKidsK`. -/
theorem VsKidsP.toK {κ Bvk : ℕ} {W : VsWordsOs fs} (h : VsKidsP fs cert κ W Bvk) : VsKidsK fs cert κ W Bvk :=
  ⟨VsKidKP.toK h.vbg, VsKidKP.toK h.vsh, VsKidKP.toK h.vk, VsOsKP.toK h.os⟩

/-- **`verify_shift` in `verify_sub` at the deployed instance**, decorated at its states, reading in its words or off
its token cells. -/
theorem vsKidKP_vsh_fs : VsKidKP LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 10 fn_idx% «verify_shift»
    LeanVM.Guest.Count.vsWordsOs.Bsh (fun _ _ => True) :=
  fun {_} hbl {_ _} S bs sqE tk Q pv => S.vsh_kidKP hbl 16 bs sqE tk Q pv

/-- **`verify_sub` is complete on an honest child within its own bound by a node popping `childHints`, exact at
every node, decorated on its token accesses, covered by owners, reading in its words or off its token cells**, given
`VsKidsP`, every run fitting its frame, its bound below the order of `g`. -/
theorem verify_sub_completeBTSEKKP {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) (W : VsWordsOs fs)
    {Bvk κ : ℕ} (hκ : 16 ≤ κ) (hfit : ∀ t : Tree, t.Every (RunsFitAt coreProgram fs cert))
    (hP : VsKidsP fs cert κ W Bvk) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement)
      c.freshClaim c.proof = true) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    (hB : vsBoundAt W Bvk S.μs S.rate ≤ 2 ^ 64 - 1) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (((vsTsAny fs W Bvk S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ Main.KO t) ∧ t.PlainIn coreProgram guestTk (RegionL Lin))
      (vsBoundAt W Bvk S.μs S.rate) :=
  (verify_sub_completeBTPEKX hbl W S sqE outE Lin hst
    (X := fun _ t => Main.KO t ∧ t.PlainIn coreProgram guestTk (RegionL Lin))
    ((verify_sub_completeBTGKP hbl W hκ hfit hP.vbg hP.vsh hP.vk S sqE outE Lin hst hexp hout
      (fun _ _ ↦ S.cp_kidBP hbl (by omega) _ _)
      (fun bs pv => (S.vt_kidBWPEKS hbl (by omega) W vtOwnExact bs sqE S.tkH pv).mono le_rfl fun _ _ h =>
        ⟨⟨h.1, h.2.1, tokCover_of_tokOwn h.2.2.1⟩, h.2.2.2⟩)
      (fun bs pv => hP.os hbl S hS hvd bs sqE pv) (fun _ _ h ↦ h.2)
      (fun bs pv => S.term_kidBWE hbl (by omega) W bs sqE S.tkH pv) hB).mono le_rfl
      fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)).mono le_rfl
    fun _ _ h => ⟨⟨h.1.1, h.2.1⟩, h.2.2⟩

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (DeployedLimits ChildrenOk)
open LeanVM.Guest.B1 (CompleteAtDTBR Returns)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vsTsAny vkBound vsExpLin vsArgs VsWordsOs VsKidsP)
open LeanVM.Guest.EndExec (guestTk)
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.Budget (deployedVsT)

@[expose] public section

/-- **`verify_sub` on a child `VsChildOk` holds of**, at its announced stack log and rate, `vs_completeRK`'s tree
also reading in `verify_sub`'s words or off its token cells, given `VsKidsP` and every run fitting its frame. -/
theorem vs_completeRKP {bc : List K} (hbl : bc.length = 2 ^ 23) {fs : FnId → ℕ} {cert : FnId → V → ℕ}
    (W : VsWordsOs fs) {Bvk κ : ℕ} (hκ : 16 ≤ κ) (hfit : ∀ t : Tree, t.Every (RunsFitAt coreProgram fs cert))
    (hP : VsKidsP fs cert κ W Bvk)
    (hB : ∀ μ r, 20 ≤ μ → μ ≤ 30 → 1 ≤ r → r ≤ 4 → vsBoundAt W Bvk μ r ≤ 2 ^ 64 - 1) (iv : Digest256) (c : Child)
    (sqE outE : ℕ) (Lin : Layout) (hok : VsChildOk bc iv c) (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin)
    (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (((20 ≤ (childShape bc c).1 ∧ (childShape bc c).1 ≤ 30 ∧
        vsTsAny fs W Bvk (childShape bc c).1 (childShape bc c).2 t) ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bc iv c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KO t ∧ t.PlainIn coreProgram guestTk (RegionL Lin))
      (vsBoundAt W Bvk (childShape bc c).1 (childShape bc c).2) := by
  obtain ⟨S, hS⟩ := B1.VerifySub.child_segments_steps hbl iv c hok.1 hok.2.2.1 hok.2.2.2
  rw [childShape_of S.hann]
  exact (B1.VerifySub.verify_sub_completeBTSEKKP hbl W hκ hfit hP S hS hok.2.2.1 sqE outE Lin hok.2.1 hexp hout
    (hB _ _ S.hmu20 S.hmu30 S.hr1 S.hr4)).mono le_rfl fun _ _ h ↦ ⟨⟨⟨⟨S.hmu20, S.hmu30, h.1.1.1.1⟩, h.1.1.1.2⟩,
      h.1.1.2⟩, h.1.2, h.2⟩

/-- **Each child's `verify_sub` call at the deployed instance, exact at every node, `KO`, reading in `main`'s words
or off its token cells**, within `vsBoundAt Count.vsWordsOs vkBound` at its announced stack log and rate, by a tree
of `deployedVsT` popping its hints, given `VsKidsP` at `B2C.fs`. -/
theorem verifySubGoalsTBR_deployedEKP {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hK : VsKidsP LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 LeanVM.Guest.Count.vsWordsOs vkBound)
    (hr : NodeRelation bytecode iv s w) (hok : ChildrenOk bytecode iv w) :
    VerifySubGoalsTBR LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 0 iv s w
      (fun rd c t ↦ (((deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode iv w c)) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KO t) ∧
        t.PlainIn coreProgram guestTk (RegionL (hLmain LeanVM.Guest.B2C.fs 0 iv s w)))
      (childBv (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound) w) := by
  intro c hc
  have hmem := List.getElem_mem hc
  set e := etB LeanVM.Guest.B2C.fs (mK0 (hData iv s w) LeanVM.Guest.B2C.fs 0) with he
  set outE := hP LeanVM.Guest.B2C.fs 0 iv s w 6 + 24 * c with hout
  have h := vs_completeRKP bytecode_length LeanVM.Guest.Count.vsWordsOs le_rfl
    (every_runsFitAt LeanVM.Guest.B2C.runsFit) hK vsBound_deployed_lt iv w.children[c] e outE
    (vsExpLin e ++ [(outE, BytecodeClaim.toWords w.children[c].freshClaim)])
    ⟨(hok _ hmem).stackLogAtLeastMinimum, (hok _ hmem).streamWithinCap,
      (hok _ hmem).verifies, (hok _ hmem).openingsAgree⟩
    (fun q hq => List.mem_append_left _ hq) (List.mem_append_right _ (List.mem_singleton_self _))
  have hB : vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound (childShape bytecode w.children[c]).1
      (childShape bytecode w.children[c]).2 = childBv (vsBoundAt LeanVM.Guest.Count.vsWordsOs vkBound) w c := by
    rw [childBv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc, Option.map_some,
      Option.getD_some]
  rw [hB] at h
  have hbc := bytecode_length
  have hlen : ∀ a ∈ w.children, (BytecodeClaim.toWords a.freshClaim).length = 24 := fun a ha => by
    simp [BytecodeClaim.toWords, (kid_shapes hbc hr a ha).1, bytecodeVars]
  -- the child's words are `main`'s
  have hreg : ∀ i, RegionL (vsExpLin e ++ [(outE, BytecodeClaim.toWords w.children[c].freshClaim)]) i →
      RegionL (hLmain LeanVM.Guest.B2C.fs 0 iv s w) i := by
    intro i hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    rcases List.mem_append.mp hq with hq | hq
    · rw [etL_eq] at hq
      exact ⟨q, List.mem_append_right _ hq, h1, h2⟩
    · rw [List.mem_singleton] at hq
      subst hq
      simp only [hlen _ hmem] at h2
      have hk : 24 * c + (i - outE) < ((hOwn iv s w).getD 6 []).length := by
        simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero]
        rw [length_flatMap_const _ _ 24 hlen]
        have : c + 1 ≤ w.children.length := hc
        omega
      have := region_buf LeanVM.Guest.B2C.fs 0 iv s w (i := 6) (by omega) hk
      rwa [show hP LeanVM.Guest.B2C.fs 0 iv s w 6 + (24 * c + (i - outE)) = i by omega] at this
  replace h := h.mono (T' := fun rd t ↦ (((deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd)
      (pvH bytecode iv w c)) ∧ t.Every (ExactAt coreProgram rd)) ∧ KO t) ∧
      t.PlainIn coreProgram guestTk (RegionL (hLmain LeanVM.Guest.B2C.fs 0 iv s w))) le_rfl fun rd t ht ↦
    ⟨⟨⟨⟨fun _ ↦ ⟨by
        have := ht.1.1.1.1; have := ht.1.1.1.2.1; unfold B1.Whir.minOpenLog B1.Whir.openArms; omega, ht.1.1.1⟩, by
      rw [pvH, List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]; exact ht.1.1.2⟩, ht.1.2⟩, ht.2.1⟩,
      ht.2.2.mono hreg⟩
  have e1 : (hm LeanVM.Guest.B2C.fs 0 iv s w).et = ofK (addressOfIndex e) := gen_pow_eq_ofK _
  have e3 : (hm LeanVM.Guest.B2C.fs 0 iv s w).a400 * gen ^ (24 * c) = ofK (addressOfIndex outE) := by
    rw [hout, ← gen_pow_eq_ofK, pow_add]; rfl
  show CompleteAtDTBR _ _ _ _ _ [_, _, _, _, (hm LeanVM.Guest.B2C.fs 0 iv s w).et,
    (hm LeanVM.Guest.B2C.fs 0 iv s w).a400 * gen ^ (24 * c)] _ _ _
  rw [e1, e3]
  refine completeAtDTBR_lin_mono (fun rd hM q hq => ?_) hreg (h.lowMono (by norm_num))
  rcases List.mem_append.mp hq with hq | hq
  · rw [etL_eq] at hq
    exact hM q (List.mem_append_right _ hq)
  · rw [List.mem_singleton] at hq
    subst hq
    have r7 := reads_hLmain LeanVM.Guest.B2C.fs 0 iv s w hM (i := 6) (by omega)
    simp only [hOwn, List.getD_cons_succ, List.getD_cons_zero] at r7
    have := B1.Main.readsAt_flatMap_of w.children hlen r7 c hc
    rw [← gen_pow_eq_ofK, pow_add]
    exact this

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.Budget

@[expose] public section

/-- **`VsKPHyp` from `VsKidsP`** at the deployed instance. -/
theorem vsKPHyp_of (hP : B1.VerifySub.VsKidsP B2C.fs B2C.cert 16 Count.vsWordsOs B1.VerifySub.vkBound) : VsKPHyp :=
  fun _ _ _ hr hok => B1.Main.verifySubGoalsTBR_deployedEKP hP hr hok

/-- **`open_stacked` in `verify_sub` at the deployed instance**, decorated from the third chain's end, reading in its
words or off its token cells, its point buffers off them. -/
theorem vsOsKP_fs : B1.VerifySub.VsOsKP B2C.fs B2C.cert 16 Count.vsWordsOs := by
  intro _ hbl _ _ S hS hvd bs sqE pv
  exact (B1.VerifySub.vs_hos_ofEK B1.VerifySub.open_stacked_completeAtBPE hbl S hS hvd (by norm_num) B2C.runsFit
    B2C.runsConsec B2C.runsInj Count.vsWordsOs bs sqE S.tkH pv).mono le_rfl
    fun _ _ h => ⟨⟨h.1, (h.2 (B1.Main.osBosAt_deployed_le S)).1⟩, (h.2 (B1.Main.osBosAt_deployed_le S)).2⟩

end
end LeanVM.Guest.Budget
