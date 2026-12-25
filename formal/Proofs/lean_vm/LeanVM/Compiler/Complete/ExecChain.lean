/-
  LeanVM.Compiler.Complete.ExecChain

  A chain of `match`es runs tracked (`ts_chain`), given its arms' blocks: the head (its hints,
  the join's `SET`, the first table read, the jump), then stage after stage, each entered at the
  arm `σ` picks and left by the arm's exit, the states joined.
-/

module

public import LeanVM.Compiler.Complete.ExecCtl
public import LeanVM.Compiler.Complete.ExecOpStep
public import LeanVM.Compiler.Complete.ExecChainSel

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable {X : IW}

/-! ## The path through a stage -/

/-- The path from the arms of a `match` from arm `j` on, the events entered before them `en`, the
events after them `K`. -/
def PathA (X : IW) (en : List Ev) (xv : V) (j : ℕ) (arms : List (List Stmt)) (K : List Ev) : Prop :=
  match walkArms X.σ xv j arms with
  | .fall E => en ++ E ++ K = X.es
  | .ret E vs => en ++ E = X.es ∧ vs = X.vs
  | .stuck => False

theorem PathA.hit {en : List Ev} {xv : V} {j : ℕ} {a : List Stmt} {as : List (List Stmt)} {K : List Ev}
    (h : X.PathA en xv j (a :: as) K) (hx : X.σ xv = ofK (addressOfIndex j)) : X.PathK en a K := by
  unfold PathA at h; unfold PathK
  simp only [walkArms, hx, ↓reduceIte] at h
  exact h

theorem PathA.miss {en : List Ev} {xv : V} {j : ℕ} {a : List Stmt} {as : List (List Stmt)} {K : List Ev}
    (h : X.PathA en xv j (a :: as) K) (hx : ¬ X.σ xv = ofK (addressOfIndex j)) :
    X.PathA en xv (j + 1) as K := by
  unfold PathA at h ⊢
  simp only [walkArms, hx, ↓reduceIte] at h
  exact h

theorem PathA.ns {en : List Ev} {xv : V} {j : ℕ} {arms : List (List Stmt)} {K : List Ev}
    (h : X.PathA en xv j arms K) : NS (walkArms X.σ xv j arms) := by
  unfold PathA at h
  split at h
  · next hw => rw [hw]; trivial
  · next hw => rw [hw]; trivial
  · exact h.elim

/-- The path through a `match`: the arm `σ` picks is entered, and from its end the path goes on
after the `match`. -/
theorem PathK.match_ {en : List Ev} {xv : V} {arms : List (List Stmt)} {rest : List Stmt} {K : List Ev}
    (h : X.PathK en (.match_ xv arms :: rest) K) :
    ∃ Kb, X.PathA en xv 0 arms Kb ∧ ∀ Ez, walkArms X.σ xv 0 arms = .fall Ez →
      ∀ enZ, enZ ++ Kb = X.es → X.PathK enZ rest K := by
  unfold PathK at h
  rw [walk_cons, walk1] at h
  cases hw : walkArms X.σ xv 0 arms with
  | stuck => rw [hw] at h; exact h.elim
  | ret Ez vs =>
      rw [hw] at h
      simp only [Out.seq] at h
      refine ⟨[], ?_, fun _ he => by cases he⟩
      unfold PathA; rw [hw]; simpa using h
  | fall Ez =>
      rw [hw] at h
      simp only [Out.seq] at h
      cases hr : walk X.σ rest with
      | stuck => rw [hr] at h; exact h.elim
      | fall Er =>
          rw [hr] at h
          simp only [Out.pre] at h
          refine ⟨Er ++ K, ?_, fun _ _ enZ he => ?_⟩
          · unfold PathA; rw [hw, ← h]; simp
          · unfold PathK; rw [hr, ← he]; simp
      | ret Er vs =>
          rw [hr] at h
          simp only [Out.pre] at h
          refine ⟨Er, ?_, fun _ _ enZ he => ?_⟩
          · unfold PathA; rw [hw, ← h.1]; simp
          · unfold PathK; rw [hr]; exact ⟨he, h.2⟩

/-! ## Where a jump into the stages lands -/

theorem cplArms_land {xv : V} {kj : List Kid → E → E → Prop} {kret khalt : Prop} {ks : List Kid}
    {d f : E} : ∀ (pas : List (List PStmt)) (arms : List (List Stmt)) (j pos : ℕ),
    cplArms X.prog X.Γ (addressOfIndex X.fp) X.σ xv pas arms j pos kj kret khalt ks d f →
    ∃ q, pos ≤ q ∧ q ≤ pos + armsSize pas ∧ d = X.Γ.tgt q ∧ f = ofK (addressOfIndex X.fp)
  | [], _, _, _, h => by simp [cplArms] at h
  | pa :: pas, arms, j, pos, h => by
      cases arms with
      | nil => simp [cplArms] at h
      | cons a as =>
          simp only [cplArms] at h
          split at h
          · exact ⟨pos, le_rfl, by simp [armsSize], h.1, h.2.1⟩
          · obtain ⟨q, h1, h2, h3⟩ := cplArms_land pas as (j + 1) (pos + blockSize pa) h
            exact ⟨q, by omega, by simp [armsSize]; omega, h3⟩

theorem cplStages_land {next : List Kid → Prop} {kret khalt : Prop} {ks : List Kid} {d f : E} :
    ∀ (sts : List (List (List PStmt))) (cms : List Stmt) (pos : ℕ),
    cplStages X.prog X.Γ (addressOfIndex X.fp) X.σ sts cms pos next kret khalt ks d f →
    ∃ q, pos ≤ q ∧ q ≤ pos + stagesSize sts ∧ d = X.Γ.tgt q ∧ f = ofK (addressOfIndex X.fp)
  | [], _, pos, h => by
      simp only [cplStages] at h
      exact ⟨pos, le_rfl, by simp [stagesSize], h.1, h.2.1⟩
  | st :: sts, cms, pos, h => by
      simp only [cplStages] at h
      split at h
      · obtain ⟨q, h1, h2, h3⟩ := cplArms_land st _ 0 pos h
        exact ⟨q, h1, by simp [stagesSize]; omega, h3⟩
      · exact h.elim

/-- An instruction position of the function is within the table. -/
theorem Ok.tgt_lt (hX : X.Ok) (hne : 0 < (blockOps X.pf.fn.body 0).length) {q : ℕ}
    (hq : q ≤ (blockOps X.pf.fn.body 0).length) : X.pc0 + q < X.C.ops.size := by
  obtain ⟨o, ho⟩ : ∃ o, (blockOps X.pf.fn.body 0)[(blockOps X.pf.fn.body 0).length - 1]? = some o :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact hX.end_lt ho hq

theorem Ok.land (hX : X.Ok) (hne : 0 < (blockOps X.pf.fn.body 0).length) {q pc' fp' : ℕ} {d f : E}
    (hq : q ≤ (blockOps X.pf.fn.body 0).length) (hd : d = X.Γ.tgt q) (hf : f = ofK (addressOfIndex X.fp))
    (e1 : g ^ pc' = d.limb 0) (e2 : g ^ fp' = f.limb 0) (hpc : pc' < X.C.ops.size) (hfp : fp' < maxCells) :
    pc' = X.pc0 + q ∧ fp' = X.fp :=
  tgt_land hX (hX.tgt_lt hne hq) (by rw [e1, hd]) (by rw [e2, hf]) hpc hfp

theorem Ok.kjOk (hX : X.Ok) (hne : 0 < (blockOps X.pf.fn.body 0).length) {q : ℕ} {d f : E}
    (hq : q ≤ (blockOps X.pf.fn.body 0).length) (hd : d = X.Γ.tgt q) (hf : f = ofK (addressOfIndex X.fp)) :
    ∃ pc' fp', g ^ pc' = d.limb 0 ∧ g ^ fp' = f.limb 0 ∧ pc' < X.C.ops.size ∧ fp' < maxCells :=
  ⟨X.pc0 + q, X.fp, by rw [hd, tgt_limb]; rfl, by rw [hf, limb_ofK], hX.tgt_lt hne hq, hX.fp_lt⟩

theorem At.fresh {en : List Ev} {nb nc : ℕ} {st : MSt} {a : Track} (hA : X.At en nb nc st a) :
    X.At en nb nc st.fresh a :=
  ⟨hA.inv.cong rfl rfl hA.inv.hq (grows_refl _) rfl rfl ⟨hA.inv.minv.S, hA.inv.minv.H, hA.inv.minv.ones⟩,
    hA.calls, hA.res, hA.lastU⟩

theorem SelExit.mono {ps : List PStmt} {ex ex' : ℕ} (h : X.SelExit ps ex') (he : ex ≤ ex') : X.SelExit ps ex :=
  fun hh x first dst ps' k hk hl => h hh x first dst ps' k hk (by omega)

theorem chkArms_cur {cx : MCx} : ∀ (pas : List (List PStmt)) (arms : List (List Stmt)) (pos j n : ℕ)
    (more : Bool) (base : MSt) (ws : List MSt), chkArms cx pas arms pos j n more base = some ws →
    ∀ w ∈ ws, w.cur = none
  | [], [], _, _, _, _, _, ws, h => by simp only [chkArms, Option.some.injEq] at h; subst h; simp
  | [], _ :: _, _, _, _, _, _, _, h => by simp [chkArms] at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp [chkArms] at h
  | pa :: pas, a :: as, pos, j, n, more, base, ws, h => by
      simp only [chkArms] at h
      split at h
      · next w hw =>
        split at h
        · next ws' hws =>
          simp only [Option.some.injEq] at h
          subst h
          intro w' hw'
          rcases List.mem_cons.mp hw' with rfl | hw'
          · exact chkL_cur _ _ _ _ _ _ hw
          · exact chkArms_cur pas as _ _ _ _ _ ws' hws w' hw'
        · cases h
      · cases h

/-- A tracked segment's end is within the program and the cells, from a start that is. -/
theorem TSeg.bound' {n pc fp pc' fp' : ℕ} {a a' : Track} (h : TSeg X.prog X.L X.C n pc fp a pc' fp' a')
    (hpc : pc < X.C.ops.size) (hfp : fp < maxCells) : pc' < X.C.ops.size ∧ fp' < maxCells := by
  cases n with
  | zero => cases h; exact ⟨hpc, hfp⟩
  | succ n => exact TSeg.bound h (Nat.succ_pos n)

/-! ## The arms of a stage -/

/-- How a jump into a stage's arms leaves: by the arm's exit, past its fall-through, at the
arm's end state; by the frame's return or `main`'s end. -/
def AOut (X : IW) (ck : List (Opcode → ℕ)) (kret khalt : Prop) (xv : V) (pas : List (List PStmt))
    (arms : List (List Stmt)) (j pos : ℕ) (ws : List MSt) (kj : List Kid → E → E → Prop) (nb : ℕ)
    (Ke : List Ev) (pc1 fp1 : ℕ) (a : Track) : Prop :=
  ∃ m pc' fp' a', TSeg X.prog X.L X.C m pc1 fp1 a pc' fp' a' ∧ LeanVM.Compiler.Grows a a' ∧
    ((∃ w ∈ ws, ∃ d' f', g ^ pc' = d'.limb 0 ∧ g ^ fp' = f'.limb 0 ∧ (opsArms X.σ xv pas arms j).2 = true ∧
        X.Mid w [] Ke (nb + (pbArms X.cx X.σ xv pas arms j pos).length)
          (fun nc' => kj (X.ksOf ck nc') d' f') a') ∨
      (retRegs X.L (addressOfIndex X.fp) = some ⟨g ^ pc', g ^ fp'⟩ ∧ kret ∧ X.Fin a') ∨
      ((⟨g ^ pc', g ^ fp'⟩ : Registers K) = Registers.final X.prog ∧ khalt ∧ X.Fin a'))

theorem arms_tr (hX : X.Ok) {ck : List (Opcode → ℕ)} {kret khalt : Prop} {xv : V}
    (hne : 0 < (blockOps X.pf.fn.body 0).length) :
    ∀ (pas : List (List PStmt)), (∀ pa ∈ pas, X.TL ck X.Fin kret khalt pa) →
    ∀ (arms : List (List Stmt)) (j pos n : ℕ) (more : Bool) (base : MSt) (ws : List MSt)
      (kj : List Kid → E → E → Prop) (d f : E) (pc1 fp1 : ℕ) (en : List Ev) (nb nc : ℕ) (a : Track)
      (K : List Ev) (Fpost : List RHint),
    CodeAt (blockOps X.pf.fn.body 0) pos (armsOps pas pos) →
    pos + armsSize pas ≤ (blockOps X.pf.fn.body 0).length →
    chkArms X.cx pas arms pos j n more base = some ws →
    cplArms X.prog X.Γ (addressOfIndex X.fp) X.σ xv pas arms j pos kj kret khalt (X.ksOf ck nc) d f →
    X.KJOk kj →
    g ^ pc1 = d.limb 0 → g ^ fp1 = f.limb 0 → pc1 < X.C.ops.size → fp1 < maxCells →
    X.At en nb nc base.fresh a → X.PathA en xv j arms K →
    X.PairsL nb (pbArms X.cx X.σ xv pas arms j pos ++ Fpost) →
    nb + (pbArms X.cx X.σ xv pas arms j pos).length + Fpost.length = X.bufs.length →
    ((opsArms X.σ xv pas arms j).2 = true → ∀ w ∈ ws, w.res = true → Fpost = []) →
    ((opsArms X.σ xv pas arms j).2 = false → Fpost = []) →
    ((opsArms X.σ xv pas arms j).2 = true → ∀ pa ∈ pas, X.SelExit pa (if more then 2 else 1)) →
    (∀ v ∈ armSels X.σ xv j arms, v ∈ X.reads) →
    X.AOut ck kret khalt xv pas arms j pos ws kj nb K pc1 fp1 a
  | [], _, arms, j, pos, n, more, base, ws, kj, d, f, pc1, fp1, en, nb, nc, a, K, Fpost, _, _, _, hcpl, _, _, _,
      _, _, _, _, _, _, _, _, _, _ => by
      simp [cplArms] at hcpl
  | pa :: pas, hT, arms, j, pos, n, more, base, ws, kj, d, f, pc1, fp1, en, nb, nc, a, K, Fpost, hat, hle, hc,
      hcpl, hkb, e1, e2, hpc, hfp, hA, hp, hpr, hlen, hF1, hF2, hsel, hsk => by
      cases arms with
      | nil => simp [cplArms] at hcpl
      | cons ar as =>
      simp only [armsOps, codeAt_append, blockOps_length] at hat
      simp only [chkArms] at hc
      split at hc
      swap
      · cases hc
      next w hw =>
      split at hc
      swap
      · cases hc
      next ws' hws =>
      simp only [Option.some.injEq] at hc
      subst hc
      simp only [cplArms] at hcpl
      by_cases hx : X.σ xv = ofK (addressOfIndex j)
      · simp only [hx, ↓reduceIte] at hcpl
        obtain ⟨hd, hf, hb⟩ := hcpl
        have eo : opsArms X.σ xv (pa :: pas) (ar :: as) j = opsL X.σ pa ar := by simp [opsArms, hx]
        have ep : pbArms X.cx X.σ xv (pa :: pas) (ar :: as) j pos = pbL X.cx X.σ pa ar pos := by
          simp [pbArms, hx]
        obtain ⟨rfl, rfl⟩ := hX.land hne (q := pos) (by simp [armsSize] at hle; omega) hd hf e1 e2 hpc hfp
        rw [ep] at hpr hlen
        rw [eo] at hF1 hF2
        have T := hT pa (by simp) pos _ ar ar base.fresh w _ kj en nb nc a K Fpost hat.1 hw hb hkb ⟨[], rfl⟩ hA
          (hp.hit hx) hpr hlen (fun h1 h2 => hF1 h1 w (by simp) h2) hF2
          (fun h => (hsel (by rw [eo]; exact h) pa (by simp)).mono (by cases more <;> simp; split <;> omega))
          (fun v hv => hsk v (by simp only [armSels, hx, ↓reduceIte]; exact hv))
        obtain ⟨m, pc', fp', a', hs, hg, hxo⟩ := T
        refine ⟨m, pc', fp', a', hs, hg, ?_⟩
        rw [eo, ep]
        rcases hxo with ⟨rfl, rfl, hN⟩ | ⟨d', f', e1', e2', hk⟩ | hr | hh
        · exact Or.inl ⟨w, by simp, _, _, by rw [tgt_limb]; rfl, by rw [limb_ofK], hN.1, hN.2⟩
        · exact Or.inl ⟨w, by simp, d', f', e1', e2', hk.1, hk.2⟩
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr hh)
      · simp only [hx, ↓reduceIte] at hcpl
        have eo : opsArms X.σ xv (pa :: pas) (ar :: as) j = opsArms X.σ xv pas as (j + 1) := by
          simp [opsArms, hx]
        have ep : pbArms X.cx X.σ xv (pa :: pas) (ar :: as) j pos =
            pbArms X.cx X.σ xv pas as (j + 1) (pos + blockSize pa) := by simp [pbArms, hx]
        rw [ep] at hpr hlen
        rw [eo] at hF1 hF2
        obtain ⟨m, pc', fp', a', hs, hg, hxo⟩ := arms_tr hX hne pas (fun pa' h => hT pa' (by simp [h])) as
          (j + 1) (pos + blockSize pa) n more base ws' kj d f pc1 fp1 en nb nc a K Fpost hat.2
          (by simp [armsSize] at hle; omega) hws hcpl hkb e1 e2 hpc hfp hA (hp.miss hx) hpr hlen
          (fun h1 w' hw' h2 => hF1 h1 w' (by simp [hw']) h2) hF2
          (fun h pa' hpa' => hsel (by rw [eo]; exact h) pa' (by simp [hpa']))
          (fun v hv => hsk v (by simp only [armSels, hx, ↓reduceIte]; exact hv))
        refine ⟨m, pc', fp', a', hs, hg, ?_⟩
        rw [eo, ep]
        rcases hxo with ⟨w', hw', d', f', e1', e2', hk⟩ | hr | hh
        · exact Or.inl ⟨w', by simp [hw'], d', f', e1', e2', hk⟩
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr hh)

/-! ## The stages -/

/-- How a jump into the stages leaves: past the last stage at the join, the state after it; by
the frame's return or `main`'s end. -/
def SOut (X : IW) (ck : List (Opcode → ℕ)) (kret khalt : Prop) (sts : List (List (List PStmt)))
    (cms : List Stmt) (pos : ℕ) (next : List Kid → Prop) (st' : MSt) (cs' : List Stmt) (nb : ℕ)
    (Ke : List Ev) (pc1 fp1 : ℕ) (a : Track) : Prop :=
  ∃ m pc' fp' a', TSeg X.prog X.L X.C m pc1 fp1 a pc' fp' a' ∧ LeanVM.Compiler.Grows a a' ∧
    ((pc' = X.pc0 + (pos + stagesSize sts) ∧ fp' = X.fp ∧
        (opsStages X.σ sts (cms.take sts.length)).2 = true ∧ cs' = cms.drop sts.length ∧
        X.Mid st' cs' Ke (nb + (pbStages X.cx X.σ sts (cms.take sts.length) pos).length)
          (fun nc' => next (X.ksOf ck nc')) a') ∨
      (retRegs X.L (addressOfIndex X.fp) = some ⟨g ^ pc', g ^ fp'⟩ ∧ kret ∧ X.Fin a') ∨
      ((⟨g ^ pc', g ^ fp'⟩ : Registers K) = Registers.final X.prog ∧ khalt ∧ X.Fin a'))

theorem stages_tr (hX : X.Ok) {ck : List (Opcode → ℕ)} {kret khalt : Prop}
    (hne : 0 < (blockOps X.pf.fn.body 0).length) :
    ∀ (sts : List (List (List PStmt))), (∀ pas ∈ sts, ∀ pa ∈ pas, X.TL ck X.Fin kret khalt pa) →
    ∀ (fs : List ℕ) (cms : List Stmt) (pos : ℕ) (next : List Kid → Prop) (st st' : MSt) (cs' : List Stmt)
      (d f : E) (pc1 fp1 : ℕ) (en : List Ev) (nb nc : ℕ) (a : Track) (K : List Ev) (Fpost : List RHint),
    CodeAt (blockOps X.pf.fn.body 0) pos (stagesOps sts pos) →
    pos + stagesSize sts ≤ (blockOps X.pf.fn.body 0).length →
    chkStages X.cx sts pos cms st = some (st', cs') →
    cplStages X.prog X.Γ (addressOfIndex X.fp) X.σ sts (cms.take sts.length) pos next kret khalt
      (X.ksOf ck nc) d f →
    g ^ pc1 = d.limb 0 → g ^ fp1 = f.limb 0 → pc1 < X.C.ops.size → fp1 < maxCells →
    X.At en nb nc st a → st.cur = none → st.hq = [] → X.PathK en cms K →
    X.PairsL nb (pbStages X.cx X.σ sts (cms.take sts.length) pos ++ Fpost) →
    nb + (pbStages X.cx X.σ sts (cms.take sts.length) pos).length + Fpost.length = X.bufs.length →
    ((opsStages X.σ sts (cms.take sts.length)).2 = true → st'.res = true → Fpost = []) →
    ((opsStages X.σ sts (cms.take sts.length)).2 = false → Fpost = []) →
    (sts ≠ [] → chainTied X.cx fs sts cms = true) →
    (∀ i (hi : i < sts.length), fs.getD i 0 + sts[i].length ≤ X.W.slots.size) →
    X.SelsK cms →
    X.SOut ck kret khalt sts cms pos next st' cs' nb K pc1 fp1 a
  | [], _, _, cms, pos, next, st, st', cs', d, f, pc1, fp1, en, nb, nc, a, K, Fpost, _, hle, hc, hcpl, e1, e2,
      hpc, hfp, hA, _, _, hp, _, _, _, _, _, _, _ => by
      simp only [chkStages, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [cplStages] at hcpl
      obtain ⟨hd, hf, hn⟩ := hcpl
      obtain ⟨rfl, rfl⟩ := hX.land hne (q := pos) (by simp [stagesSize] at hle; omega) hd hf e1 e2 hpc hfp
      exact ⟨0, _, _, a, .refl, grows_refl a, Or.inl ⟨by simp [stagesSize], rfl, by simp [opsStages],
        by simp, en, nc, by simpa [pbStages] using hA, by simpa using hp, hn⟩⟩
  | pas :: sts, hT, fs, cms, pos, next, st, st', cs', d, f, pc1, fp1, en, nb, nc, a, K, Fpost, hat, hle, hc, hcpl,
      e1, e2, hpc, hfp, hA, hcur, hhq, hp, hpr, hlen, hF1, hF2, hti, hbd, hsk => by
      match cms, hc, hcpl, hp, hpr, hlen, hF1, hF2, hti, hsk with
      | .match_ xv arms :: cms0, hc, hcpl, hp, hpr, hlen, hF1, hF2, hti, hsk =>
        simp only [stagesOps, codeAt_append, armsOps_length] at hat
        simp only [chkStages] at hc
        split at hc
        · cases hc
        split at hc
        swap
        · cases hc
        next ws hws =>
        split at hc
        · cases hc
        next hall =>
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hall
        have et : (Stmt.match_ xv arms :: cms0).take (pas :: sts).length =
            .match_ xv arms :: cms0.take sts.length := by simp
        have ed : (Stmt.match_ xv arms :: cms0).drop (pas :: sts).length = cms0.drop sts.length := by simp
        unfold SOut
        rw [et] at hcpl hpr hlen hF1 hF2 ⊢
        rw [ed]
        simp only [cplStages] at hcpl
        obtain ⟨Kb, hpa, hcont⟩ := hp.match_
        have hkb : X.KJOk (fun ks d f => cplStages X.prog X.Γ (addressOfIndex X.fp) X.σ sts
            (cms0.take sts.length) (pos + armsSize pas) next kret khalt ks d f) := by
          intro ks d f h
          obtain ⟨q, -, hq2, hd, hf⟩ := cplStages_land sts _ _ h
          exact hX.kjOk hne (by simp [stagesSize] at hle; omega) hd hf
        have hws_res : ∀ w ∈ ws, w.res = true → (joinAll st ws).res = true :=
          (joinAll_q st ws).2.2.2
        have hns0 : NS (walk X.σ (Stmt.match_ xv arms :: cms0)) := hp.ns
        have hnsA : ∀ E, walkArms X.σ xv 0 arms = .fall E → NS (walk X.σ cms0) := by
          intro E hE
          have hwc : walk X.σ (Stmt.match_ xv arms :: cms0) = (walk X.σ cms0).pre E :=
            walk_fall_cons (by rw [walk1]; exact hE)
          rw [hwc, ns_pre] at hns0; exact hns0
        have hlook := look_arms (cx := X.cx) (σ := X.σ) pas xv arms pos 0 arms.length (!sts.isEmpty) st ws
          hws hpa.ns
        have hti0 := chainTied_cons (hti (List.cons_ne_nil _ _))
        have hskA : ∀ v ∈ armSels X.σ xv 0 arms, v ∈ X.reads := fun v hv =>
          hsk v (sels1_pathSels X.σ _ _ v (by simp only [sels1]; exact List.mem_cons_of_mem _ hv))
        have hfall : ∀ E, walkArms X.σ xv 0 arms = .fall E → X.SelsK cms0 := fun E hE v hv =>
          hsk v (by
            rw [pathSels_fall_cons X.σ (show walk1 X.σ (.match_ xv arms) = .fall E by rw [walk1]; exact hE)]
            exact List.mem_append_right _ hv)
        have hselS : (opsArms X.σ xv pas arms 0).2 = true →
            ∀ pa ∈ pas, X.SelExit pa (if (!sts.isEmpty) = true then 2 else 1) := by
          intro hfA' pa hpa
          by_cases hs : sts = []
          · subst hs
            exact exitLast_sel (List.all_eq_true.mp (hti0.1 rfl) pa hpa)
          · obtain ⟨f1, fs', xv1, arms1, rest1, hfs, hcms0, hall1, -⟩ := hti0.2 hs
            have hsts : (!sts.isEmpty) = true := by
              cases sts with
              | nil => exact absurd rfl hs
              | cons _ _ => rfl
            simp only [hsts, ↓reduceIte]
            refine exitTied_sel (List.all_eq_true.mp hall1 pa hpa) (fun x1 hx1 => ?_)
            obtain ⟨_, _, E, hE, _⟩ := hlook.1 hfA'
            have hr : xv1 ∈ X.reads :=
              hfall E hE xv1 (by rw [hcms0]; exact sels1_pathSels X.σ _ _ xv1 (by simp [sels1]))
            have hns1 : NS (walkArms X.σ xv1 0 arms1) := by
              have h1 := hnsA E hE
              rw [hcms0] at h1
              have h2 := ns_head h1
              rwa [walk1] at h2
            obtain ⟨s1, sts', rfl⟩ := List.exists_cons_of_ne_nil hs
            have hl1 : s1.length = arms1.length := by
              obtain ⟨_, _, _, he, hl⟩ := chkStages_len hc
              rw [hcms0] at he
              simp only [List.cons.injEq, Stmt.match_.injEq] at he
              rw [hl, he.1.2]
            have hf1 : fs.getD 1 0 = f1 := by
              cases fs with
              | nil => simp at hfs
              | cons _ t => simp only [List.tail_cons] at hfs; simp [hfs]
            have hb := hbd 1 (by simp)
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, hf1, hl1] at hb
            exact hX.selIn hr hx1 hns1 hb
        have hti' : sts ≠ [] → chainTied X.cx fs.tail sts cms0 = true := fun hs => by
          obtain ⟨f1, fs', _, _, _, hfs, -, -, htie⟩ := hti0.2 hs
          rw [hfs]; exact htie
        have hbd' : ∀ i (hi : i < sts.length), fs.tail.getD i 0 + sts[i].length ≤ X.W.slots.size := by
          intro i hi
          have := hbd (i + 1) (by simp; omega)
          cases fs <;> simpa using this
        have hle1 : pos + armsSize pas ≤ (blockOps X.pf.fn.body 0).length := by
          simp [stagesSize] at hle; omega
        have hle2 : pos + armsSize pas + stagesSize sts ≤ (blockOps X.pf.fn.body 0).length := by
          simp [stagesSize] at hle; omega
        by_cases hfA : (opsArms X.σ xv pas arms 0).2 = true
        · have ep : pbStages X.cx X.σ (pas :: sts) (.match_ xv arms :: cms0.take sts.length) pos =
              pbArms X.cx X.σ xv pas arms 0 pos ++
                pbStages X.cx X.σ sts (cms0.take sts.length) (pos + armsSize pas) := by
            simp [pbStages, hfA]
          have eo2 : (opsStages X.σ (pas :: sts) (.match_ xv arms :: cms0.take sts.length)).2 =
              (opsStages X.σ sts (cms0.take sts.length)).2 := by simp [opsStages, hfA]
          rw [ep] at hpr hlen ⊢
          rw [eo2] at hF1 hF2 ⊢
          have hFa1 : ∀ w ∈ ws, w.res = true →
              pbStages X.cx X.σ sts (cms0.take sts.length) (pos + armsSize pas) ++ Fpost = [] := by
            intro w hw hr
            obtain ⟨_, _, E, hE, _⟩ := hlook.1 hfA
            obtain ⟨hsf, hsr⟩ := look_stages (cx := X.cx) (σ := X.σ) sts (pos + armsSize pas) cms0
              (joinAll st ws) st' cs' hc (hnsA E hE)
            have hjr := hws_res w hw hr
            cases ho : (opsStages X.σ sts (cms0.take sts.length)).2
            · obtain ⟨E2, vs2, -, hq2⟩ := hsr ho
              rw [hq2.2 hjr, hF2 ho]; rfl
            · obtain ⟨-, -, E2, -, hb2⟩ := hsf ho
              obtain ⟨e1, r2⟩ := hb2.2 hjr
              rw [e1, hF1 ho r2]; rfl
          obtain ⟨m, pc', fp', a', hs, hg, hxo⟩ := arms_tr hX hne pas (hT pas (by simp)) arms 0 pos
            arms.length (!sts.isEmpty) st ws _ d f pc1 fp1 en nb nc a Kb
            (pbStages X.cx X.σ sts (cms0.take sts.length) (pos + armsSize pas) ++ Fpost) hat.1 hle1 hws hcpl
            hkb e1 e2 hpc hfp hA.fresh hpa (by rwa [List.append_assoc] at hpr)
            (by rw [List.length_append] at hlen ⊢; omega) (fun _ => hFa1) (fun h => absurd hfA (by simp [h]))
            hselS hskA
          rcases hxo with ⟨w, hw, d', f', e1', e2', -, en', nc', hAw, hpw, hk⟩ | hr | hh
          · obtain ⟨_, _, E, hE, _⟩ := hlook.1 hfA
            have hpc0 := hcont E hE en' hpw.nil_eq
            have hwc : w.cur = none := chkArms_cur pas arms pos 0 arms.length (!sts.isEmpty) st ws hws w hw
            have hAj := hAw.join (hA.inv.minv.mono hg) hw (hall w hw) (by rw [hwc, hcur]) hhq
            have hb := TSeg.bound' hs hpc hfp
            obtain ⟨m2, pc'', fp'', a'', hs2, hg2, hx2⟩ := stages_tr hX hne sts
              (fun pas' h => hT pas' (by simp [h])) fs.tail cms0 (pos + armsSize pas) next (joinAll st ws) st' cs' d' f'
              pc' fp' en' (nb + (pbArms X.cx X.σ xv pas arms 0 pos).length) nc' a' K Fpost hat.2 hle2 hc hk
              e1' e2' hb.1 hb.2 hAj (by cases ws <;> exact hcur) (by cases ws <;> exact hhq) hpc0
              (by rw [List.append_assoc] at hpr; exact hpr.drop)
              (by rw [List.length_append] at hlen; omega) hF1 hF2 hti' hbd' (hfall E hE)
            refine ⟨m + m2, pc'', fp'', a'', hs.trans hs2, grows_trans hg hg2, ?_⟩
            rcases hx2 with ⟨h1, h2, h3, h4, h5⟩ | hr | hh
            · refine Or.inl ⟨by rw [h1]; simp [stagesSize]; omega, h2, h3, h4, ?_⟩
              rw [List.length_append, ← Nat.add_assoc]; exact h5
            · exact Or.inr (Or.inl hr)
            · exact Or.inr (Or.inr hh)
          · exact ⟨m, pc', fp', a', hs, hg, Or.inr (Or.inl hr)⟩
          · exact ⟨m, pc', fp', a', hs, hg, Or.inr (Or.inr hh)⟩
        · have hfA' : (opsArms X.σ xv pas arms 0).2 = false := by simpa using hfA
          have ep : pbStages X.cx X.σ (pas :: sts) (.match_ xv arms :: cms0.take sts.length) pos =
              pbArms X.cx X.σ xv pas arms 0 pos := by simp [pbStages, hfA']
          have eo2 : (opsStages X.σ (pas :: sts) (.match_ xv arms :: cms0.take sts.length)).2 = false := by
            simp [opsStages, hfA']
          rw [ep] at hpr hlen
          obtain ⟨m, pc', fp', a', hs, hg, hxo⟩ := arms_tr hX hne pas (hT pas (by simp)) arms 0 pos
            arms.length (!sts.isEmpty) st ws _ d f pc1 fp1 en nb nc a Kb Fpost hat.1 hle1 hws hcpl
            hkb e1 e2 hpc hfp hA.fresh hpa hpr hlen (fun h => absurd h (by simp [hfA']))
            (fun _ => hF2 eo2) hselS hskA
          rcases hxo with ⟨w, hw, d', f', e1', e2', hfa, -⟩ | hr | hh
          · exact absurd hfa hfA
          · exact ⟨m, pc', fp', a', hs, hg, Or.inr (Or.inl hr)⟩
          · exact ⟨m, pc', fp', a', hs, hg, Or.inr (Or.inr hh)⟩
      | [], hc, _, _, _, _, _, _, _, _ => simp [chkStages] at hc
      | .atom _ :: _, hc, _, _, _, _, _, _, _, _ => simp [chkStages] at hc
      | .ite .. :: _, hc, _, _, _, _, _, _, _, _ => simp [chkStages] at hc
      | .call .. :: _, hc, _, _, _, _, _, _, _, _ => simp [chkStages] at hc
      | .callIf .. :: _, hc, _, _, _, _, _, _, _, _ => simp [chkStages] at hc
      | .dispatch .. :: _, hc, _, _, _, _, _, _, _, _ => simp [chkStages] at hc
      | .ret _ :: _, hc, _, _, _, _, _, _, _, _ => simp [chkStages] at hc

/-- One piece, then another entered by its jump, the landing within the program and the cells. -/
theorem TOut.bindJB {pc e1 e2 : ℕ} {a : Track} {N1 N : Track → Prop} {kj1 kj : E → E → Track → Prop}
    {kr kh : Track → Prop} (h1 : X.TOut pc a e1 N1 kj1 kr kh) (hpc : pc < X.C.ops.size) (hfp0 : X.fp < maxCells)
    (hn : ∀ a1, N1 a1 → False)
    (h2 : ∀ d f a1 pc1 fp1, kj1 d f a1 → g ^ pc1 = d.limb 0 → g ^ fp1 = f.limb 0 → pc1 < X.C.ops.size →
      fp1 < maxCells → LeanVM.Compiler.Grows a a1 →
      ∃ n pc' fp' a', TSeg X.prog X.L X.C n pc1 fp1 a1 pc' fp' a' ∧ LeanVM.Compiler.Grows a1 a' ∧
        ((pc' = X.pc0 + e2 ∧ fp' = X.fp ∧ N a') ∨
          (∃ d fv, g ^ pc' = d.limb 0 ∧ g ^ fp' = fv.limb 0 ∧ kj d fv a') ∨
          (retRegs X.L (addressOfIndex X.fp) = some ⟨g ^ pc', g ^ fp'⟩ ∧ kr a') ∨
          ((⟨g ^ pc', g ^ fp'⟩ : Registers K) = Registers.final X.prog ∧ kh a'))) :
    X.TOut pc a e2 N kj kr kh := by
  obtain ⟨n, pc', fp', a', hs, hg, hx⟩ := h1
  rcases hx with ⟨-, -, hn'⟩ | ⟨d, f, e1', e2', hk⟩ | ⟨hr, hk⟩ | ⟨hf, hk⟩
  · exact (hn a' hn').elim
  · have hb := TSeg.bound' hs hpc (hfp0)
    obtain ⟨m, pc'', fp'', a'', hs2, hg2, hx2⟩ := h2 d f a' pc' fp' hk e1' e2' hb.1 hb.2 hg
    exact ⟨n + m, pc'', fp'', a'', hs.trans hs2, grows_trans hg hg2, hx2⟩
  · exact ⟨n, pc', fp', a', hs, hg, Or.inr (Or.inr (Or.inl ⟨hr, hk⟩))⟩
  · exact ⟨n, pc', fp', a', hs, hg, Or.inr (Or.inr (Or.inr ⟨hf, hk⟩))⟩

/-! ## The chain -/

/-- **A chain of `match`es runs tracked**, given its arms' blocks and its stages' tables within
the slots. -/
theorem ts_chain (hX : X.Ok) (hH : HeadTrackedStmt) {ck : List (Opcode → ℕ)} {kret khalt : Prop}
    {h : List LHint} {join x entry one sfp : Cell} {firsts : List ℕ} {stages : List (List (List PStmt))}
    (hT : ∀ st ∈ stages, ∀ pa ∈ st, X.TL ck X.Fin kret khalt pa)
    (hbnd : ∀ i (hi : i < stages.length), firsts.getD i 0 + stages[i].length ≤ X.W.slots.size) :
    X.TS ck X.Fin kret khalt (.chain h join x entry one sfp firsts stages) := by
  intro pos exit cs csk csk' st st' next kj en nb nc a K Fpost hat hc hcpl hkb hcur hA hp hpr hlen hF1
    hF2 hex hsl hsk
  have hall := codeAt_le hat (by simp [stmtOps])
  rw [stmtOps_length] at hall
  simp only [stmtOps, List.cons_append, List.nil_append, codeAt_cons] at hat
  obtain ⟨h0, h1, h2, hsat⟩ := hat
  obtain ⟨hpos, -⟩ := hX.code h0
  obtain ⟨hpos1, -⟩ := hX.code h1
  obtain ⟨hpos2, -⟩ := hX.code h2
  have hne : 0 < (blockOps X.pf.fn.body 0).length := by simp [stmtSize] at hall; omega
  simp only [chkS] at hc
  obtain ⟨hnh, hc⟩ := ite_none hc
  have hnh' : noHints X.cx (pos + 1) 2 = true := by revert hnh; cases noHints X.cx (pos + 1) 2 <;> simp
  split at hc
  swap
  · cases hc
  next st1 xv arms rest h1d =>
  split at hc
  swap
  · cases hc
  next st2 h2f =>
  obtain ⟨hcnd, hcS⟩ := ite_none hc
  have hcnd' : st2.has x = true ∧ st2.has one = true ∧ st2.has sfp = true := by
    revert hcnd; cases st2.has x <;> cases st2.has one <;> cases st2.has sfp <;> simp
  have hop : (hintsAt X.cx pos).all opHint = true := by
    unfold fireH at h2f; simpa using (ite_none h2f).1
  obtain ⟨as', hcsk', hbd⟩ := drain_bq h1d
  have hcskE : ctrlSplit csk = some (.match_ xv arms, rest) := by rw [hcsk', ctrlSplit_atoms]; rfl
  have hcnd2 : isCell X.cx xv x = true ∧ chainTied X.cx firsts stages (.match_ xv arms :: rest) = true := by
    revert hcnd; cases isCell X.cx xv x <;> cases chainTied X.cx firsts stages (.match_ xv arms :: rest) <;> simp
  have hskM : X.SelsK (.match_ xv arms :: rest) := fun v hv => hsk v (by rw [hcsk', pathSels_atoms]; exact hv)
  have hsel0 : X.SelIn x (firsts.headD 0) := by
    have hne0 : stages ≠ [] := fun he => chainTied_ne (he ▸ hcnd2.2)
    obtain ⟨pas0, sts0, rfl⟩ := List.exists_cons_of_ne_nil hne0
    have hl0 : pas0.length = arms.length := by
      obtain ⟨_, _, _, he, hl⟩ := chkStages_len hcS
      simp only [List.cons.injEq, Stmt.match_.injEq] at he
      rw [hl, he.1.2]
    have hb0 := hbnd 0 (by simp)
    have e : firsts.getD 0 0 = firsts.headD 0 := by cases firsts <;> rfl
    have hns : NS (walkArms X.σ xv 0 arms) := by
      have h1 := hp.ns
      rw [hcsk', walk_atoms, ns_pre] at h1
      have h2 := ns_head h1
      rwa [walk1] at h2
    refine hX.selIn (hskM xv (sels1_pathSels X.σ _ _ xv (by simp [sels1]))) hcnd2.1 hns ?_
    simp only [List.getElem_cons_zero, e, hl0] at hb0
    exact hb0
  have hpbS : pbS X.cx X.σ (.chain h join x entry one sfp firsts stages) csk pos =
      bufsAt X.cx pos ++ pbStages X.cx X.σ stages ((Stmt.match_ xv arms :: rest).take stages.length) (pos + 3) := by
    simp only [pbS, hcskE]
  have hopsS : opsS X.σ (.chain h join x entry one sfp firsts stages) csk =
      (chainHead + (opsStages X.σ stages ((Stmt.match_ xv arms :: rest).take stages.length)).1,
        (Stmt.match_ xv arms :: rest).drop stages.length,
        (opsStages X.σ stages ((Stmt.match_ xv arms :: rest).take stages.length)).2) := by
    simp only [opsS, hcskE]
  have hpairs : X.PairsAt pos nb := by
    rw [hpbS, List.append_assoc] at hpr
    exact hpr.take
  have hres2 : st.res = true → st2.res = true ∧ IW.bufsOf (hintsAt X.cx pos) = [] := fun r =>
    ⟨((fireH_bq h2f).2 ((hbd.2 r).2)).2, ((fireH_bq h2f).2 ((hbd.2 r).2)).1⟩
  have hnxt : IW.bufsOf (hintsAt X.cx pos) ≠ [] → X.nxtOf nb nc = X.I.cur + (X.bufs.take nb).sum := by
    intro hne'
    exact nxtOf_nil (hA.take_nil fun r => hne' (hres2 r).2) nb
  obtain ⟨as, a2, rfl, hhint, hg2, hI2⟩ := hH X hX pos hpos _ _ st st1 st2 h1d h2f hop en nb _ a hA.inv
    hp.lead hpairs hnxt
  obtain ⟨as0, rfl⟩ := hcur
  have hcs : ctrlSplit (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.match_ xv arms :: rest)) =
      some (.match_ xv arms, rest) := by rw [ctrlSplit_atoms, ctrlSplit_atoms]; rfl
  have hopsS' : (opsS X.σ (.chain h join x entry one sfp firsts stages)
      (as0.map Stmt.atom ++ (as.map Stmt.atom ++ Stmt.match_ xv arms :: rest))).2.1 =
        (Stmt.match_ xv arms :: rest).drop stages.length := by simp only [opsS, hcs]
  simp only [cplS, hcs] at hcpl
  obtain ⟨hset, hslot, hjmp⟩ := hcpl
  have hcur2 : st2.cur = none := by rw [(fireH_cur h2f).1]; exact drain_cur h1d
  have hhq2 : st2.hq = [] := (fireH_cur h2f).2
  have hnoh1 := fun a' => hX.noHint hpos1 (by simpa using noHints_at hnh' (i := 0) (by omega)) a'
  have hnoh2 := fun a' => hX.noHint hpos2 (by simpa using noHints_at hnh' (i := 1) (by omega)) a'
  have hload0 : ∀ o1 o2 o3, loadOk X.cx none o1 o2 o3 = true → ∀ b,
      (X.M (X.fp + o1)).limb 0 * g ^ o2 = g ^ b → b < X.U → ∀ a' : Track, a'.W b ∨ a'.W (X.fp + o3) := by
    intro o1 o2 o3 hl; simp [loadOk] at hl
  -- the join's `SET`
  have T0 := hX.op_run (P := True) (KJ := fun _ _ => False) h0 ⟨hset, trivial⟩ (fun _ _ h => h.elim)
    (fun _ _ _ h => by cases h) hhint hg2 hI2 (st' := st2.add join) (cur := none) rfl
    (fun o1 o2 o3 hl b hb hbU => hload0 o1 o2 o3 hl b hb hbU a2) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
  refine TOut.bind (T0.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ h => h.elim) (fun _ h => h.elim))
    (fun a1 hN1 => ?_) (fun _ _ _ (h : False ∧ _) => h.1.elim)
  -- the first table read
  have hx3 : (st2.add join).has x = true := MSt.has_add.mpr (Or.inr hcnd'.1)
  have T1 := hX.op_run (P := True) (KJ := fun _ _ => False) h1 ⟨hslot, trivial⟩ (fun _ _ h => h.elim)
    (fun x' first' dst' he => by cases he; exact hsel0) (hnoh1 a1) (grows_refl _) hN1.2
    (st' := (st2.add join).add entry) (cur := none) (by simp [opIn, need, hx3])
    (fun o1 o2 o3 hl b hb hbU => hload0 o1 o2 o3 hl b hb hbU a1) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
  refine TOut.bind (T1.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ h => h.elim) (fun _ h => h.elim))
    (fun a3 hN3 => ?_) (fun _ _ _ (h : False ∧ _) => h.1.elim)
  -- the jump into the first stage
  have hcells : ((st2.add join).add entry).has one = true ∧ ((st2.add join).add entry).has entry = true ∧
      ((st2.add join).add entry).has sfp = true :=
    ⟨MSt.has_add.mpr (Or.inr (MSt.has_add.mpr (Or.inr hcnd'.2.1))), MSt.has_add.mpr (Or.inl rfl),
      MSt.has_add.mpr (Or.inr (MSt.has_add.mpr (Or.inr hcnd'.2.2)))⟩
  have T2 := hX.op_run (P := False) h2 hjmp
    (fun d fv hk => by
      obtain ⟨q, -, hq2, hd, hf⟩ := cplStages_land stages _ _ hk
      exact hX.kjOk hne (by simp [stmtSize] at hall; omega) hd hf)
    (fun _ _ _ h => by cases h) (hnoh2 a3) (grows_refl _) hN3.2
    (st' := (st2.add join).add entry) (cur := none) (by simp [opIn, need, hcells])
    (fun o1 o2 o3 hl b hb hbU => hload0 o1 o2 o3 hl b hb hbU a3) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
  refine TOut.bindJB (T2.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ h => h.elim) (fun _ h => h.elim))
    (hX.end_lt h0 (by simp [stmtSize] at hall; omega)) hX.fp_lt (fun _ (h : False ∧ _) => h.1.elim)
    (fun d f a4 pc1 fp1 hk e1 e2 hpc hfp _ => ?_)
  obtain ⟨hk, hI4⟩ := hk
  rw [nxtOf_add] at hI4
  have hA4 : X.At (en ++ as.map .atom) (nb + (IW.bufsOf (hintsAt X.cx pos)).length) nc
      ((st2.add join).add entry) a4 :=
    ⟨hI4, by rw [calls_atomsEv]; exact hA.calls, fun hh => (hres2 (hA.res hh)).1, hA.lastU⟩
  obtain ⟨m, pc', fp', a', hs, hg, hx⟩ := stages_tr hX hne stages hT firsts _ (pos + 3) _
    ((st2.add join).add entry) st' csk' d f pc1 fp1 (en ++ as.map .atom)
    (nb + (IW.bufsOf (hintsAt X.cx pos)).length) nc a4 K Fpost
    (by simpa using hsat) (by simp [stmtSize] at hall; omega) hcS hk e1 e2 hpc hfp hA4 hcur2 hhq2 hp.atoms
    (by rw [hpbS, List.append_assoc] at hpr; exact hpr.drop)
    (by rw [hpbS, List.length_append] at hlen; simp only [bufsAt] at hlen; omega)
    (fun ho hr => hF1 (by rw [hopsS]; exact ho) hr) (fun ho => hF2 (by rw [hopsS]; exact ho))
    (fun _ => hcnd2.2) hbnd hskM
  refine ⟨m, pc', fp', a', hs, hg, ?_⟩
  rcases hx with ⟨h1', h2', h3', h4', h5'⟩ | hr | hh
  · refine Or.inl ⟨by rw [h1']; simp [stmtSize]; omega, h2', by rw [hopsS]; exact h3',
      ⟨[], by rw [hopsS', h4']; rfl⟩, ?_⟩
    rw [hpbS, List.length_append, ← Nat.add_assoc, hopsS']
    exact h5'
  · exact Or.inr (Or.inr (Or.inl hr))
  · exact Or.inr (Or.inr (Or.inr hh))

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.ts_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.ts_chain
