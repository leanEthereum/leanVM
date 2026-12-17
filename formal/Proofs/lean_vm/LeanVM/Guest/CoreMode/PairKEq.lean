/-
  LeanVM.Guest.CoreMode.PairKEq

  The pairing's pass for the kernel (`pairGoK`) is the pass (`pairGo`).
-/

module

public import LeanVM.Guest.CoreMode.PairDefs

/-!
# The kernel's pass is the pass

Each case of `PairDefs.lean`'s pass for the kernel equals the original's, case by case (`normK_eq`, `scanK_eq`,
`hintsPK_eq`, `visitK_eq`, `stepK_eq`), so the whole pass does (`pairGoK_eq`, `pairRunK_eq`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Bridge
open LeanVM.Guest.Exec (Trie natSeq natSeq_eq)
open LeanVM.Guest.Check (getF)

public section

theorem stopLK_eq (a : Atom) : stopLK a = stopL a := by
  cases a <;> first | rfl | (simp only [stopL, isLoad, isKeccak, Bool.or_false]; rfl)

theorem normStepK_eq {stopK stop : Atom → Bool} (hs : ∀ a, stopK a = stop a) (r : Zip → Option Zip) (z : Zip) :
    normStepK stopK r z = normStepG stop r z := by
  obtain ⟨up, k, cur⟩ := z
  cases cur with
  | nil =>
    cases up with
    | nil => rfl
    | cons e up => obtain ⟨k', c, ss⟩ := e; rfl
  | cons s ss =>
    cases s with
    | atom a =>
      change @Bool.rec (fun _ ↦ Option Zip) (natSeq (Nat.succ k) (normNextK r up ss)) (some ⟨up, k, .atom a :: ss⟩)
        (stopK a) = _
      rw [hs a]
      simp only [normStepG]
      cases stop a <;> rfl
    | _ => rfl

theorem normK_eq {stopK stop : Atom → Bool} (hs : ∀ a, stopK a = stop a) : ∀ f, normK stopK f = normG stop f
  | 0 => rfl
  | f + 1 => funext fun z ↦ by
    show normStepK stopK (normK stopK f) z = normStepG stop (normG stop f) z
    rw [normK_eq hs f, normStepK_eq hs]

theorem nL_eqK (P : PairCtx) : normK stopLK P.X.fuel = P.nL := normK_eq stopLK_eq _

theorem findReadB_eq (p off : ℕ) : ∀ l, findReadB p off l = (findRead p off l).isSome
  | [] => rfl
  | (p', off', w) :: l => by
    change @Bool.rec (fun _ ↦ Bool) (findReadB p off l) true (@Bool.rec (fun _ ↦ Bool) false (Nat.beq off off')
      (Nat.beq p p')) = _
    simp only [findRead]
    cases Nat.beq p p' <;> cases Nat.beq off off' <;> simp [findReadB_eq p off l]

theorem plainV_eq (v : V) : plainV v = (v.path.isEmpty && Nat.beq v.tag 0) := by
  obtain ⟨path, tag, idx⟩ := v
  cases path <;> rfl

theorem isReadK_eq (R : Trie (List (ℕ × ℕ × Wit))) (d p : V) (off : ℕ) :
    isReadK R d p off = isRead R (.load d p off) := by
  change @Bool.rec (fun _ ↦ Bool) false (@Bool.rec (fun _ ↦ Bool) false (@Option.rec _ (fun _ ↦ Bool) false
    (findReadB p.idx off) (getF R d.idx)) (plainV p)) (plainV d) = (readWitT R d p off).isSome
  unfold readWitT vnum
  rw [plainV_eq, plainV_eq]
  cases (d.path.isEmpty && Nat.beq d.tag 0) <;> cases (p.path.isEmpty && Nat.beq p.tag 0) <;>
    simp only [Bool.cond_true, Bool.cond_false]
  · rfl
  · rfl
  · rfl
  · cases getF R d.idx with
    | none => rfl
    | some l => exact findReadB_eq p.idx off l

theorem isFarK_any (d : V) : ∀ F : List ℕ, isFarK F d = F.any (Nat.beq d.idx)
  | [] => rfl
  | k :: F => by
    show @Bool.rec (fun _ ↦ Bool) (isFarK F d) true (Nat.beq d.idx k) = _
    rw [isFarK_any d F, List.any_cons]
    cases Nat.beq d.idx k <;> rfl

theorem isFarK_eq (F : List ℕ) (d p : V) (off : ℕ) : isFarK F d = isFarRead F (.load d p off) :=
  isFarK_any d F

theorem stopSK_eq (R : Trie (List (ℕ × ℕ × Wit))) (F : List ℕ) (a : Atom) : stopSK R F a = stopS R F a := by
  cases a with
  | load d p off =>
    change @Bool.rec (fun _ ↦ Bool) true (isFarK F d) (isReadK R d p off) = stopS R F (.load d p off)
    rw [isReadK_eq, isFarK_eq F d p off]
    simp only [stopS, flowAtom, isLoad, isKeccak, Bool.true_and, Bool.false_or, Bool.or_false]
    cases isRead R (.load d p off) <;> cases isFarRead F (.load d p off) <;> rfl
  | hint h => simp only [stopS, isLoad, isKeccak, isFarRead, Bool.false_and, Bool.or_false]; rfl
  | _ => rfl

theorem nS_eqK (P : PairCtx) : normK (stopSK P.R P.F) P.X.fuel = P.nS := normK_eq (stopSK_eq P.R P.F) _

theorem locAtK_eq (X : AlignCtx) (i : ℕ) : locAtK X i = X.locAt i := by
  unfold locAtK AlignCtx.locAt
  generalize X.extra = l
  induction l with
  | nil => cases getF X.loc (Nat.div i 64) <;> rfl
  | cons p l ih =>
    have e : (i == p.1) = Nat.beq i p.1 := rfl
    simp only [List.lookup, e]
    cases Nat.beq i p.1
    · exact ih
    · rfl

theorem hintsAtK_eq (pc : ℕ) (hs : List (ℕ × List Prover.Exec.Hint)) : hintsAtK pc hs = hintsAt pc hs := by
  rcases hs with _ | ⟨⟨q, l⟩, hs⟩
  · rfl
  · simp only [hintsAtK, hintsAt]
    cases Nat.beq q pc <;> rfl

theorem spanPK_eq (i : ℕ) (l : List (ℕ × Zip)) : spanPK i l = spanP i l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hK : spanPK i (a :: l) = Bool.rec (motive := fun _ ↦ List (ℕ × Zip) × List (ℕ × Zip)) ([], a :: l)
        (Prod.casesOn (motive := fun _ ↦ List (ℕ × Zip) × List (ℕ × Zip)) (spanPK i l) fun h t ↦ (a :: h, t))
        (Nat.beq a.1 i) := rfl
    have hS : spanP i (a :: l) = bif Nat.beq a.1 i then (match spanP i l with | (h, t) => (a :: h, t))
        else ([], a :: l) := rfl
    rw [hK, hS, ih]
    cases Nat.beq a.1 i <;> rfl

theorem zeroAtK_eq (X : AlignCtx) (o : ℕ) : zeroAtK X o = X.zeroAt o := by
  unfold zeroAtK statK AlignCtx.zeroAt AlignCtx.statOf
  rcases getF X.stat o with _ | (⟨k0, k1, k2⟩ | e) <;> rfl

theorem nzAtK_eq (X : AlignCtx) (o : ℕ) : nzAtK X o = X.nzAt o := by
  unfold nzAtK statK AlignCtx.nzAt AlignCtx.statOf
  rcases getF X.stat o with _ | (⟨k0, k1, k2⟩ | e) <;> rfl

theorem selfAtK_eq (X : AlignCtx) (o : ℕ) : selfAtK X o = X.selfAt o := by
  unfold selfAtK statK AlignCtx.selfAt AlignCtx.statOf
  rcases getF X.stat o with _ | (⟨k0, k1, k2⟩ | e)
  · rfl
  · rcases k0 with _ | _ | k0 <;> rcases k1 with _ | k1 <;> rcases k2 with _ | k2 <;> simp [Nat.beq]
  · cases e <;> rfl

theorem pcAtK_eq (X : AlignCtx) (o : ℕ) : pcAtK X o = X.pcAt o := by
  unfold pcAtK statK AlignCtx.pcAt AlignCtx.statOf
  rcases getF X.stat o with _ | (⟨k0, k1, k2⟩ | e)
  · rfl
  · cases k1 <;> cases k2 <;> rfl
  · rfl

theorem nextAtK_eq (X : AlignCtx) (o : ℕ) : nextAtK X o = X.nextAt o := by
  unfold nextAtK statK AlignCtx.nextAt AlignCtx.statOf
  rcases getF X.stat o with _ | (⟨k0, k1, k2⟩ | e) <;> rfl

theorem entOkK_eq (X : AlignCtx) (t : ℕ) (f : FnId) : entOkK X t f = X.entOk t f := by
  unfold entOkK AlignCtx.entOk
  cases getF X.ents t <;> rfl

theorem siteAtK_eq (X : AlignCtx) (q : ℕ) (args rets : List V) : siteAtK X q args rets = X.siteAt q args rets := by
  unfold siteAtK AlignCtx.siteAt
  cases getF X.sites q with
  | none => rfl
  | some s => simp only [B2C.natsBeqOn_eq, Trie.rec_eq_cond]

theorem fwdJK_eq (X : AlignCtx) (i oc od of : ℕ) : fwdJK X i oc od of = fwdJ X i oc od of := by
  unfold fwdJK fwdJ
  rw [nzAtK_eq, selfAtK_eq, pcAtK_eq]
  cases X.pcAt od <;> rfl

theorem headStepK_eq (P : PairCtx) (i oc od of : ℕ) (tabs : List (ℕ × Zip × ℕ)) (z : Zip) :
    headStepK P i oc od of tabs z = headStepH P i oc od of tabs z := by
  obtain ⟨up, k, cur⟩ := z
  rcases cur with _ | ⟨s, ss⟩
  · rfl
  cases s with
  | atom a => rfl
  | ite c zb nb =>
    show hsIte P i oc od of _ _ ss c = _
    simp only [hsIte, headStepH, Trie.rec_eq_cond, locAtK_eq, selfAtK_eq, pcAtK_eq, nL_eqK]
    cases Nat.beq (P.X.locAt c.idx) oc && P.X.selfAt of
    · rfl
    · cases P.X.pcAt od <;> cases P.nL _ <;> cases P.nL _ <;> rfl
  | match_ x arms =>
    show hsMatch P i oc od of tabs _ ss x arms = _
    simp only [hsMatch, headStepH, Trie.rec_eq_cond, nzAtK_eq, selfAtK_eq]
    cases P.X.nzAt oc && P.X.selfAt of
    · rfl
    · cases getF P.X.arms od <;> rfl
  | call f args rets =>
    show hsCall P i oc od of _ ss f args rets = _
    simp only [hsCall, headStepH, Trie.rec_eq_cond, siteAtK_eq, pcAtK_eq, nL_eqK, nzAtK_eq, entOkK_eq]
    cases P.X.siteAt of args rets <;> cases P.X.pcAt od <;> cases P.nL _ <;> rfl
  | callIf c f args =>
    show hsCallIf P i oc od of _ ss c f args = _
    simp only [hsCallIf, headStepH, Trie.rec_eq_cond, locAtK_eq, pcAtK_eq, nL_eqK, entOkK_eq, nextAtK_eq, siteAtK_eq]
    cases Nat.beq (P.X.locAt c.idx) oc
    · rfl
    · cases P.X.pcAt od <;> cases P.nL _ <;> cases P.X.siteAt of args [] <;> rfl
  | dispatch x fs args rets =>
    show hsDispatch P i oc od of _ ss args rets = _
    simp only [hsDispatch, headStepH, Trie.rec_eq_cond, siteAtK_eq, nL_eqK, nzAtK_eq]
    cases P.X.siteAt of args rets <;> cases P.nL _ <;> rfl
  | ret vs =>
    show hsRet P oc od of = _
    simp only [hsRet, headStepH, Trie.rec_eq_cond, nzAtK_eq, selfAtK_eq, pcAtK_eq]

theorem jumpStepK_eq (P : PairCtx) (i oc od of : ℕ) (tabs : List (ℕ × Zip × ℕ)) (z zs : Zip) :
    jumpStepK P i oc od of tabs z zs = jumpStepH P i oc od of tabs z zs := by
  unfold jumpStepK jumpStepH
  simp only [zeroAtK_eq, fwdJK_eq, pcAtK_eq, headStepK_eq, Trie.rec_eq_cond]
  cases P.X.zeroAt oc
  · cases fwdJ P.X i oc od of
    · rfl
    · cases P.X.pcAt od <;> rfl
  · rfl

theorem cellsAtK_eq (X : AlignCtx) (o1 o2 o3 : ℕ) (d p : V) (off : ℕ) :
    cellsAtK X o1 o2 o3 d p off = cellsAt X o1 o2 o3 d p off := by
  unfold cellsAtK cellsAt
  rw [locAtK_eq, locAtK_eq]
  cases Nat.beq (X.locAt p.idx) o1 <;> cases Nat.beq off o2 <;> cases Nat.beq (X.locAt d.idx) o3 <;> rfl

theorem scanStepK_eq (P : PairCtx) (o1 o2 o3 : ℕ) (r : Zip → Option (Zip × Bool)) (z : Zip) :
    scanStepK P o1 o2 o3 r z = scanStep P o1 o2 o3 r z := by
  obtain ⟨up, k, cur⟩ := z
  cases cur with
  | nil => rfl
  | cons s ss =>
    cases s with
    | atom a =>
      cases a with
      | load d p off =>
        change scanLoadK P o1 o2 o3 r up k ss d p off = _
        unfold scanLoadK
        rw [cellsAtK_eq, isReadK_eq, isFarK_eq P.F d p off, nL_eqK,
          show zNext up k ss = (⟨up, k, .atom (.load d p off) :: ss⟩ : Zip).next ss from rfl]
        simp only [scanStep, stopS, flowAtom, isLoad, isKeccak, Bool.true_and, Bool.false_or, Bool.or_false]
        cases cellsAt P.X o1 o2 o3 d p off <;> cases isRead P.R (.load d p off) <;>
          cases isFarRead P.F (.load d p off) <;>
          cases P.nL ((⟨up, k, .atom (.load d p off) :: ss⟩ : Zip).next ss) <;> rfl
      | _ => rfl
    | _ => rfl

theorem scanK_eq (P : PairCtx) (o1 o2 o3 : ℕ) : ∀ f, scanK P o1 o2 o3 f = scan P o1 o2 o3 f
  | 0 => rfl
  | f + 1 => funext fun z ↦ by
    show scanStepK P o1 o2 o3 (scanK P o1 o2 o3 f) z = scanStep P o1 o2 o3 (scan P o1 o2 o3 f) z
    rw [scanK_eq P o1 o2 o3 f, scanStepK_eq]

theorem hintStepK_eq (P : PairCtx) (r : Zip → Option Zip) (h : Prover.Exec.Hint) (z : Zip) :
    hintStepK P r h z = hintStepH P r h z := by
  unfold hintStepK hintStepH
  rw [nS_eqK]
  cases isaFlowHint h
  · rfl
  · cases P.nS z with
    | none => rfl
    | some z' =>
      obtain ⟨up, k, cur⟩ := z'
      cases cur with
      | nil => rfl
      | cons s ss =>
        cases s with
        | atom a =>
          cases a with
          | hint hc =>
            change @Bool.rec (fun _ ↦ Option Zip) none (@Option.rec _ (fun _ ↦ Option Zip) none r
              (normK stopLK P.X.fuel (zNext up k ss))) (compiles P.X.locAt hc h) = _
            rw [nL_eqK, show zNext up k ss = (⟨up, k, .atom (.hint hc) :: ss⟩ : Zip).next ss from rfl]
            simp only [Option.bind_some]
            cases compiles P.X.locAt hc h <;> cases P.nL ((⟨up, k, .atom (.hint hc) :: ss⟩ : Zip).next ss) <;> rfl
          | _ => rfl
        | _ => rfl

theorem hintsPK_eq (P : PairCtx) : ∀ hs, hintsPK P hs = hintsStepH P hs
  | [] => rfl
  | h :: hs => funext fun z ↦ by
    show hintStepK P (hintsPK P hs) h z = hintStepH P (hintsStepH P hs) h z
    rw [hintsPK_eq P hs, hintStepK_eq]

theorem kindNoneK_eq (P : PairCtx) (i : ℕ) : kindNoneK P i = P.kindOk i none := by
  unfold kindNoneK PairCtx.kindOk
  cases hasB P.O i <;> cases hasB P.S i <;> rfl

theorem kindK_eq (P : PairCtx) (i : ℕ) (b : Bool) : kindK P i b = P.kindOk i (some b) := by
  unfold kindK PairCtx.kindOk
  cases b <;> cases hasB P.O i <;> cases hasB P.S i <;> rfl

theorem allKeyK_eq (c : Zip) : ∀ here : List (ℕ × Zip), allKeyK here c = allKey here c
  | [] => rfl
  | p :: here => by
    change @Bool.rec (fun _ ↦ Bool) false (allKeyK here c) (Zip.keyEq p.2 c) = (Zip.keyEq p.2 c && allKey here c)
    rw [allKeyK_eq c here]
    cases Zip.keyEq p.2 c <;> rfl

theorem visitK_eq (P : PairCtx) (ins : OffsetInstruction) (i i' : ℕ) (h1 : List Prover.Exec.Hint)
    (hs' : List (ℕ × List Prover.Exec.Hint)) (rest : List (ℕ × Zip)) (tabs : List (ℕ × Zip × ℕ)) (c : Zip) :
    visitK P ins i i' h1 hs' rest tabs c = visitH P ins i i' h1 hs' rest tabs c := by
  unfold visitK visitH
  rw [nL_eqK, hintsPK_eq]
  cases P.nL c with
  | none => rfl
  | some c' =>
  simp only [Option.bind_some]
  change @Option.rec Zip (fun _ ↦ Option (St × Option (ℕ × Zip))) none (visitK2 P ins i i' hs' rest tabs c)
    (hintsStepH P h1 c') = _
  cases hintsStepH P h1 c' with
  | none => rfl
  | some z =>
    change visitK2 P ins i i' hs' rest tabs c z = _
    simp only [Option.bind_some]
    cases ins with
    | jump oc od of =>
      change @Bool.rec (fun _ ↦ Option (St × Option (ℕ × Zip))) none (@Option.rec _ (fun _ ↦ Option (St × Option (ℕ × Zip)))
        none (visitJump3 P i i' oc od of hs' rest tabs c z) (normK (stopSK P.R P.F) P.X.fuel z)) (kindNoneK P i) = _
      rw [kindNoneK_eq, nS_eqK]
      cases P.kindOk i none <;> cases P.nS z
      all_goals first | rfl | (simp only [visitJump3, jumpStepK_eq]; rfl)
    | deref o1 o2 o3 m =>
      cases m with
      | cell =>
        change visitDeref P i i' o1 o2 o3 hs' rest tabs c z = _
        unfold visitDeref
        rw [scanK_eq, kindNoneK_eq]
        simp only [plainStep]
        cases scan P o1 o2 o3 P.X.fuel z with
        | none => cases P.kindOk i none <;> cases jtd P.X o1 o2 o3 && !hasB P.S i <;> rfl
        | some q =>
          obtain ⟨z', b⟩ := q
          simp only [kindK_eq]
          cases P.kindOk i (some b) <;> rfl
      | _ =>
        change visitOther P i i' hs' rest tabs c z = _
        unfold visitOther
        rw [kindNoneK_eq]
        simp only [plainStep]
        cases P.kindOk i none <;> rfl
    | keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f =>
      change visitKeccak P i i' out f hs' rest tabs c z = _
      unfold visitKeccak
      rw [kindNoneK_eq, show locAtK P.X = P.X.locAt from funext (locAtK_eq P.X), nL_eqK, nS_eqK]
      simp only [plainStep]
      cases P.kindOk i none
      · rfl
      · cases P.nS z with
        | none => rfl
        | some z1 =>
          dsimp only [Option.bind_some]
          cases keccakStep P.X.locAt P.nL out f z1 <;> rfl
    | _ =>
      change visitOther P i i' hs' rest tabs c z = _
      unfold visitOther
      rw [kindNoneK_eq]
      simp only [plainStep]
      cases P.kindOk i none <;> rfl

theorem stepK_eq (P : PairCtx) (ins : OffsetInstruction) (st : St) : stepK P ins st = stepIH P ins st := by
  obtain ⟨i, hs, cur, pend, tabs⟩ := st
  show natSeq (Nat.succ i) (stepKB P ins i hs cur pend tabs) = stepIK P ins i hs cur pend tabs
  unfold stepIK
  rw [natSeq_eq, natSeq_eq]
  change @Prod.rec _ _ (fun _ ↦ Option (St × Option (ℕ × Zip))) (stepKC P ins i hs cur tabs (Nat.succ i)) (spanPK i pend) = _
  rw [spanPK_eq]
  cases spanP i pend with
  | mk here rest =>
    change @Prod.rec _ _ (fun _ ↦ Option (St × Option (ℕ × Zip))) (stepKD P ins i cur tabs (Nat.succ i) here rest)
      (hintsAtK (Nat.add P.X.entry i) hs) = _
    rw [hintsAtK_eq]
    cases hintsAt (Nat.add P.X.entry i) hs with
    | mk h1 hs' =>
      have hv : ∀ c, stepKSome P ins i (Nat.succ i) h1 hs' rest tabs here c =
          bif allKey here c then visitH P ins i (Nat.succ i) h1 hs' rest tabs c else none := fun c ↦ by
        change @Bool.rec (fun _ ↦ Option (St × Option (ℕ × Zip))) none (visitK P ins i (Nat.succ i) h1 hs' rest tabs c)
          (allKeyK here c) = _
        rw [allKeyK_eq, visitK_eq]
        cases allKey here c <;> rfl
      cases cur with
      | none =>
        cases here with
        | nil => rfl
        | cons p ps => exact hv p.2
      | some c => exact hv c

theorem pairGoK_eq (P : PairCtx) : ∀ (code : List OffsetInstruction) (st : St) (acc : List (ℕ × Zip)),
    pairGoK P code st acc = pairGo P code st acc
  | [], _, _ => rfl
  | ins :: code, st, acc => by
    show goK P ins (pairGoK P code) st acc = (stepIH P ins st).bind fun p ↦ pairGo P code p.1 (p.2.toList ++ acc)
    unfold goK
    rw [stepK_eq]
    cases stepIH P ins st with
    | none => rfl
    | some p =>
      obtain ⟨st', o⟩ := p
      show pairGoK P code st' _ = _
      rw [pairGoK_eq P code]
      cases o <;> rfl

theorem pairRunK_eq (P : PairCtx) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : pairRunK P body code d = pairRun P body code d := by
  rw [pairRunK, pairRun, pairGoK_eq]

end

end LeanVM.Guest.CoreMode
