module

public import LeanVM.Guest.CoreMode.FrameK
public import LeanVM.Guest.CoreMode.FrameSlice
public import LeanVM.Guest.CoreMode.PairDefs
public import LeanVM.Guest.Pow
import LeanVM.Guest.TrieExact
import LeanVM.Guest.Bridge.JumpCellsPack
import LeanVM.Guest.Bridge.AlignRun
import Mathlib.Data.Nat.Bitwise

/-!
# The kernel's frame walk is the frame walk

`frameRunC_eq`: `FK.frameRunC` over a code's chunks is `frameRun` over the code, wherever its stores'
and oracle's bits are `Fn.S`'s and `Fn.Ob`'s. `frameOk_of_K` and `frameWinS_of_K` give the generated
checks' statements (`frameOk`, `frameWinS`) from `FK.frameOkK` and `FK.frameWinK`, which the kernel
decides; `oracleChk_of_offsT` gives the oracle's check from the pairing's oracle being the list's.
-/

namespace LeanVM.Guest.CoreMode.FK

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.CoreMode
open LeanVM.Guest.Check (getF setF getF_eq setF_eq)
open LeanVM.Prover.Exec (Hint)
open LeanVM.Semantics (DerefMode)

public section

/-! ## The primitives -/

theorem natF_eq {β : Type} (n : ℕ) (k : ℕ → β) : natF n k = k n := rfl

theorem hasU_eq (t : Trie Unit) (o : ℕ) : hasU t o = has t o := by
  simp only [hasU, has, getF_eq]
  cases t.get o <;> rfl

theorem and_eq (a b : Bool) : (bif a then b else false) = (a && b) := by cases a <;> rfl

theorem or_eq (a b : Bool) : (bif a then true else b) = (a || b) := by cases a <;> rfl

theorem andK_eq (a b : Bool) : andK a b = (a && b) := by cases a <;> rfl

theorem orK_eq (a b : Bool) : orK a b = (a || b) := by cases a <;> rfl

theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp)

theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) :=
  Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])

theorem hqLim_eq : hqLim = 16384 := rfl

theorem lim_eq : Bits.lim = 16383 := rfl

theorem bhas_eq (s o : ℕ) : bhas s o = Bits.has s o := by
  simp only [bhas, Bits.has, Nat.testBit, beq_dec]
  show decide ((s >>> o) &&& 1 = 1) = (1 &&& s >>> o != 0)
  rw [Nat.land_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (s >>> o) with h | h <;> simp [h]

theorem hasW_eq (A : FSt) (o : ℕ) : bhas A.w o = A.hasW o := bhas_eq _ _

theorem hasT_eq (A : FSt) (o : ℕ) : bhas A.tk o = A.hasT o := bhas_eq _ _

theorem badd_eq (s o : ℕ) : badd s o = Bits.add s o := by
  simp only [badd, Bits.add, lim_eq, Trie.rec_eq_cond, blt_dec]
  show (bif decide (o < 16383) then s ||| 1 <<< o else s) = _
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases h : o < 16383 <;> simp [h]

theorem ofNatsR_go (l : List ℕ) (s : ℕ) :
    List.rec (motive := fun _ ↦ ℕ → ℕ) (fun s ↦ s) (fun o _ ih s ↦ natF (Nat.lor s (Nat.shiftLeft 1 o)) ih) l s =
      l.foldl (fun s o ↦ s ||| 2 ^ o) s := by
  induction l generalizing s with
  | nil => rfl
  | cons o l ih =>
    rw [List.foldl_cons, ← ih]
    show List.rec (motive := fun _ ↦ ℕ → ℕ) _ _ l (s ||| 1 <<< o) = _
    rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem ofNatsR_eq (l : List ℕ) : ofNatsR l = Bits.ofNats l := ofNatsR_go l 0

theorem containsK_eq (l : List ℕ) (a : ℕ) : containsK l a = l.contains a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [containsK] at ih ⊢
    rw [List.contains_cons, ← ih, Trie.rec_eq_cond, beq_dec]
    by_cases h : x = a
    · subst h; simp
    · simp [h, Ne.symm h]

theorem findK_eq (t : PowTree) (k : ℕ) : findK t k = t.find k := rfl

theorem cons4_eq {α : Type} (x : α) (l : List α) : cons4 x l = (x :: l).take 4 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rfl

theorem cons2_eq {α : Type} (x : α) (l : List α) : cons2 x l = x :: l.take 1 := by
  rcases l with _ | ⟨a, l⟩ <;> rfl

theorem memFindK_eq (m : List (ℕ × ℕ × Sym)) (q off : ℕ) : memFindK m q off = memFind m q off := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨q', off', v⟩ := e
    simp only [memFindK] at ih ⊢
    rw [ih, memFind, Trie.rec_eq_cond, beq_dec, beq_dec]
    by_cases h1 : q' = q <;> by_cases h2 : off' = off <;> simp [h1, h2]

theorem forceK_eq {β : Type} (A : FSt) (k : FSt → β) : forceK A k = k A := by
  obtain ⟨⟨env, mem, prev⟩, w, nz, hq, hs, cp, one, tk, hk⟩ := A
  rfl

theorem optF_eq {β : Type} (o : Option FSt) (k : Option FSt → β) : optF o k = k o := by
  cases o with
  | none => rfl
  | some A => exact forceK_eq A (fun A ↦ k (some A))

theorem symNzK_eq (o : Option Sym) : symNzK o = FSt.symNz o := by
  rcases o with _ | (_ | _ | _) <;> rfl

theorem isOneK_eq (o : Option Sym) : isOneK o = isOne o := by
  rcases o with _ | (_ | e | _) <;> try rfl
  cases e <;> rfl

theorem nzOfK_eq (A : FSt) (o : ℕ) : nzOfK A o = A.nzOf o := by
  simp only [nzOfK, FSt.nzOf, Trie.rec_eq_cond, bhas_eq, getF_eq, symNzK_eq]
  cases Bits.has A.nz o <;> rfl

theorem oneOfK_eq (A : FSt) (a b c : ℕ) : oneOfK A a b c = oneOf A a b c := by
  simp only [oneOfK, oneOf, Trie.rec_eq_cond, getF_eq, setF_eq, isOneK_eq, envDepth]
  cases isOne (A.st.env.get a) <;> cases isOne (A.st.env.get b) <;> rfl

theorem addQ_eq (A : FSt) (q o : ℕ) : A.addQ q o = { A with hq := addQK A.hq q o } := by
  simp only [FSt.addQ, addQK, Trie.rec_eq_cond, setF_eq, hqLim_eq, hqKey, blt_dec, Nat.add_eq, Nat.mul_eq]
  by_cases h : o < 16384 <;> simp [h]

theorem addS_eq (A : FSt) (q o : ℕ) : A.addS q o = { A with hs := addQK A.hs q o } := by
  simp only [FSt.addS, addQK, Trie.rec_eq_cond, setF_eq, hqLim_eq, hqKey, blt_dec, Nat.add_eq, Nat.mul_eq]
  by_cases h : o < 16384 <;> simp [h]

theorem hasQK_eq (A : FSt) (q o : ℕ) : hasQK A.hq q o = A.hasQ q o := by
  simp only [hasQK, FSt.hasQ, Trie.rec_eq_cond, hasU_eq, hqLim_eq, hqKey, blt_dec, Nat.add_eq, Nat.mul_eq]
  by_cases h : o < 16384 <;> simp [h]

theorem addK_eq (A : FSt) (q o : ℕ) : A.addK q o = { A with hk := addQK A.hk q o } := by
  simp only [FSt.addK, addQK, Trie.rec_eq_cond, setF_eq, hqLim_eq, hqKey, blt_dec, Nat.add_eq, Nat.mul_eq]
  by_cases h : o < 16384 <;> simp [h]

theorem hasKK_eq (A : FSt) (q o : ℕ) : hasQK A.hk q o = A.hasK q o := by
  simp only [hasQK, FSt.hasK, Trie.rec_eq_cond, hasU_eq, hqLim_eq, hqKey, blt_dec, Nat.add_eq, Nat.mul_eq]
  by_cases h : o < 16384 <;> simp [h]

theorem nextK_eq (run : FRun) (i : ℕ) (c : HC) (cur : Option FSt) (pend : FPend) :
    nextK run i c cur pend = run (i + 1) c cur pend := by
  simp only [nextK, optF_eq, headSeq_eq]

theorem immNzK_eq (k0 k1 : ℕ) : immNzK k0 k1 = Mode.immNz k0 k1 := by
  simp only [immNzK, Mode.immNz, Trie.rec_eq_cond, beq_dec, blt_dec]
  have e0 : (k0 != 0) = !decide (k0 = 0) := by cases h : decide (k0 = 0) <;> simp_all
  have e1 : (k1 != 0) = !decide (k1 = 0) := by cases h : decide (k1 = 0) <;> simp_all
  rw [e0, e1]
  by_cases h0 : k0 = 0 <;> by_cases h1 : k1 = 0 <;> simp [h0, h1]

theorem symOfK_eq (F : Facts) (k0 k1 : ℕ) : symOfK F k0 k1 = F.symOf k0 k1 := by
  simp only [symOfK, Facts.symOf, Trie.rec_eq_cond, findK_eq, beq_dec]
  by_cases h0 : k0 = 0 <;> by_cases h1 : k1 = 0 <;> by_cases h2 : k0 = 1 <;> simp [h0, h1, h2]
  cases F.pows.find k0 <;> rfl

/-! ## Jumps -/

theorem allK_eq {α : Type} (p : α → Bool) (l : List α) : allK p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [allK] at ih ⊢
    rw [andK_eq, ih, List.all_cons]

theorem listEqK_eq : ∀ (l m : List ℕ), listEqK l m = (l == m)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: l, y :: m => by
    show Bool.rec (motive := fun _ ↦ Bool) false (listEqK l m) (Nat.beq x y) = _
    rw [listEqK_eq l m, Trie.rec_eq_cond, and_eq, beq_dec, List.cons_beq_cons]
    by_cases h : x = y <;> simp [h]

theorem addGrpK_eq (k : ℕ) (ts : List ℕ) (A : FSt) : ∀ pend : FPend, addGrpK k ts A pend = addGrpF k ts A pend
  | [] => rfl
  | (k', us, B) :: gs => by
    rw [addGrpF_cons, ← addGrpK_eq k ts A gs]
    show Bool.rec (motive := fun _ ↦ FPend) (headSeq (addGrpK k ts A gs) fun gs' ↦ (k', us, B) :: gs')
      (forceK (B.meet A) fun C ↦ (k', us, C) :: gs)
      (Bool.rec (motive := fun _ ↦ Bool) (Nat.beq k k') (listEqK ts us) (Nat.beq k 0)) = _
    simp only [Trie.rec_eq_cond, listEqK_eq, beq_dec, forceK_eq, headSeq_eq]
    by_cases hk : k = 0 <;> by_cases hkk : k = k' <;> simp [hk, hkk]

theorem tgtK_eq {β : Type} (s : Option Sym) (o : ℕ) (k : Tgt → β) : tgtK s o k = k (tgtOf s o) := by
  rcases s with _ | (_ | e | e) <;> rfl

theorem selfK_eq (F : Facts) (t : Tgt) : selfK F t = F.self t := by
  rcases t with (_ | e) | (_ | e) | o <;> rfl

theorem calleeOkK_eq (A : FSt) (q : ℕ) (G : Mode.Sig) (T : TSig) : calleeOkK A q G T = calleeOk A q G T := by
  simp only [calleeOkK, calleeOk, Trie.rec_eq_cond, and_eq, allK_eq]
  have h1 : hasQK A.hq q = (A.hasQ q ·) := funext fun o ↦ hasQK_eq A q o
  have h1' : hasQK A.hk q = (A.hasK q ·) := funext fun o ↦ hasKK_eq A q o
  rw [h1, h1']
  rcases hG : G.self with _ | o
  · cases G.entry.all (A.hasQ q ·) <;> cases T.tin.all (A.hasK q ·) <;> rfl
  · have h2 : hasQK A.hs q o = A.hasS q o := by
      simp only [hasQK, FSt.hasS, Trie.rec_eq_cond, and_eq, hasU_eq, hqLim_eq, hqKey, blt_dec, Nat.add_eq, Nat.mul_eq]
      rfl
    simp only [h2, Bool.and_assoc]

theorem retsQK_eq (A : FSt) (q : ℕ) : ∀ os : List ℕ, addRets A q os = { A with hq := retsQK A.hq q os }
  | [] => rfl
  | o :: os => by
    show addRets (A.addQ q o) q os = { A with hq := (addQK A.hq q o).seq (retsQK · q os) }
    rw [Trie.seq_eq, retsQK_eq _ q os, addQ_eq]

theorem retsKK_eq (A : FSt) (q : ℕ) : ∀ os : List ℕ, addTRets A q os = { A with hk := retsQK A.hk q os }
  | [] => rfl
  | o :: os => by
    show addTRets (A.addK q o) q os = { A with hk := (addQK A.hk q o).seq (retsQK · q os) }
    rw [Trie.seq_eq, retsKK_eq _ q os, addK_eq]

theorem tsigAtK_eq (Fn : FFun) (pc : ℕ) : tsigAtK Fn pc = Fn.tsigAt pc := by
  simp only [tsigAtK, FFun.tsigAt, tsigOf, getF_eq]
  cases Fn.tsigs.get pc <;> rfl

theorem sigsAtK_eq (sigs : Trie Mode.Sig) : ∀ pcs : List ℕ, sigsAtK sigs pcs = sigsAt sigs pcs
  | [] => rfl
  | pc :: pcs => by
    show Option.casesOn (motive := fun _ ↦ Option (List Mode.Sig)) (getF sigs pc) none
      (fun G ↦ Option.casesOn (motive := fun _ ↦ Option (List Mode.Sig)) (sigsAtK sigs pcs) none fun Gs ↦
        some (G :: Gs)) = _
    rw [sigsAtK_eq sigs pcs, getF_eq, sigsAt]
    rcases sigs.get pc with _ | G <;> rcases sigsAt sigs pcs with _ | Gs <;> rfl

theorem callPcsK_eq (Fn : FFun) (i : ℕ) (pt : Tgt) : callPcsK Fn i pt = callPcs Fn i pt := by
  rcases pt with e | e | o
  · simp only [callPcsK, callPcs, Trie.rec_eq_cond, blt_dec]
    by_cases h : e < pcLim <;> simp [h]
  · rfl
  · simp only [callPcsK, callPcs, getF_eq]
    rcases Fn.tgt.get i with _ | k <;> rfl

theorem jumpExF_eq (Fn : FFun) (i : ℕ) (A : FSt) (pt ft : Tgt) : jumpExF Fn i A pt ft =
    if Fn.F.self ft then
      (match pt with
      | .gp e => if Fn.F.fpOne && e == Fn.halt && decide (e < pcLim) then some ([], A) else none
      | .cell _ => match Fn.tgt.get i with
        | some k => (Fn.arms.get k).map fun ts ↦ (ts, A)
        | none => none
      | .fpg _ => none)
    else
      (match ft, pt with
      | .fpg e, .gp e' =>
        if e' == Fn.entry && decide (e < pcLim) && tailOk Fn.sig Fn.tsig A e then some ([], A) else none
      | _, _ => none) := rfl

theorem callF_nil (Fn : FFun) (i : ℕ) (A : FSt) (q : ℕ) (pt : Tgt) : callF Fn i A q [] pt = none := by
  unfold callF
  rcases callPcs Fn i pt with _ | pcs
  · rfl
  · dsimp only
    rcases sigsAt Fn.sigs pcs with _ | _ | ⟨G, Gs⟩ <;> try rfl
    dsimp only
    split_ifs <;> rfl

/-- **A taken jump**: `jumpK` is `jumpF` of `jumpExit`. -/
theorem jumpK_eq (Fn : FFun) (i : ℕ) (A : FSt) (d f : ℕ) (pend : FPend) :
    jumpK Fn i A d f pend = jumpF Fn i A (jumpExit Fn.F Fn.entry Fn.len i A.st d f) pend := by
  simp only [jumpK, jumpExit, jumpKind, Trie.rec_eq_cond, and_eq, beq_dec, getF_eq, tgtK_eq, Tgt.seq_eq, selfK_eq]
  by_cases h01 : d = 0 ∧ f = 1
  · obtain ⟨rfl, rfl⟩ := h01
    simp only [decide_true, and_self, ite_true, jumpF, exitF, allK_eq]
    have : bhas A.w = A.hasW := funext fun o ↦ hasW_eq A o
    have h' : bhas A.tk = A.hasT := funext fun o ↦ hasT_eq A o
    rw [this, h']
    cases Fn.sig.ret.all A.hasW && Fn.tsig.tout.all A.hasT <;> rfl
  · have h : (decide (d = 0) && decide (f = 1)) = false := by simpa using h01
    rw [h, Bool.cond_false, ite_eq_right h01]
    generalize tgtOf (A.st.env.get d) d = pt
    generalize tgtOf (A.st.env.get f) f = ft
    have hgrp : ∀ k ts (B : FSt), grpK k ts B pend = some (B.force fun B ↦ addGrpF k ts B pend) := fun k ts B ↦ by
      simp only [grpK, forceK_eq, FSt.force_eq, addGrpK_eq]
    cases hs : Fn.F.self ft
    · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
      rcases ft with e | e | q
      · simp only [otherJ, jumpF, exitF]
        rw [jumpExF_eq]
        simp only [hs, Bool.false_eq_true, ite_false]
      · rcases pt with e' | e' | o
        · simp only [otherJ, Trie.rec_eq_cond, and_eq, beq_dec, blt_dec, jumpF, exitF]
          rw [jumpExF_eq]
          simp only [hs, Bool.false_eq_true, ite_false]
          cases hc : (decide (e' = Fn.entry) && decide (e < pcLim) && tailOk Fn.sig Fn.tsig A e) <;>
            simp_all
        · simp only [otherJ, jumpF, exitF]
          rw [jumpExF_eq]
          simp only [hs, Bool.false_eq_true, ite_false]
        · simp only [otherJ, jumpF, exitF]
          rw [jumpExF_eq]
          simp only [hs, Bool.false_eq_true, ite_false]
      · simp only [otherJ, memFindK_eq]
        rcases h0 : Sym.expo (memFind A.st.mem q 0) with _ | r
        · simp only [jumpF, exitF]
          rw [jumpExF_eq]
          simp only [hs, Bool.false_eq_true, ite_false]
        · rcases h1 : memFind A.st.mem q 1 with _ | (_ | e | (_ | e))
          all_goals try (simp only [jumpF, exitF]; rw [jumpExF_eq]; simp only [hs, Bool.false_eq_true, ite_false]; done)
          case some.some.fpg.succ =>
            simp only [Trie.rec_eq_cond, beq_dec, jumpF, exitF, Nat.add_one_ne_zero, decide_false]
            rw [jumpExF_eq]
            simp only [hs, Bool.false_eq_true, ite_false]
          simp only [Trie.rec_eq_cond, and_eq, beq_dec, blt_dec, Nat.add_eq, Nat.sub_eq, decide_true]
          by_cases hr : Fn.entry + i < r ∧ r < Fn.entry + Fn.len
          · have : (decide (Fn.entry + i < r) && decide (r < Fn.entry + Fn.len)) = true := by simpa using hr
            simp only [hr, and_self, ite_true]
            simp only [callK, callPcsK_eq, jumpF, exitF, callF]
            rcases hp : callPcs Fn i pt with _ | pcs
            · rfl
            · simp only [sigsAtK_eq]
              rcases sigsAt Fn.sigs pcs with _ | (_ | ⟨G, Gs⟩)
              · rfl
              · rfl
              · simp only [callGo, Trie.rec_eq_cond, and_eq, allK_eq, blt_dec]
                have hc : (fun p : Mode.Sig × TSig ↦ calleeOkK A q p.1 p.2) = (fun p ↦ calleeOk A q p.1 p.2) :=
                  funext fun p ↦ calleeOkK_eq A q p.1 p.2
                have ht : pcs.map (tsigAtK Fn) = pcs.map Fn.tsigAt := List.map_congr_left fun pc _ ↦ tsigAtK_eq Fn pc
                rw [hc, ht]
                cases ((G :: Gs).zip (pcs.map Fn.tsigAt)).all (fun p ↦ calleeOk A q p.1 p.2) <;>
                  by_cases hi : i < r - Fn.entry <;>
                  simp [hi, hgrp, tagF, pastAll, incrF, retsQK_eq, retsKK_eq]
          · have : (decide (Fn.entry + i < r) && decide (r < Fn.entry + Fn.len)) = false := by simpa using hr
            simp only [this, Bool.cond_false, hr, ite_false, jumpF, exitF, callF_nil]
    · simp only [Bool.cond_true, ite_true]
      rcases pt with e | e | o
      · simp only [selfJ, Trie.rec_eq_cond, and_eq, beq_dec, blt_dec, Nat.add_eq, Nat.sub_eq]
        by_cases hr : Fn.entry + i < e ∧ e < Fn.entry + Fn.len
        · have : (decide (Fn.entry + i < e) && decide (e < Fn.entry + Fn.len)) = true := by simpa using hr
          simp only [hr, jumpF, exitF, tagF]
          by_cases hi : i < e - Fn.entry <;> simp [hi, hgrp, pastAll, incrF]
        · have : (decide (Fn.entry + i < e) && decide (e < Fn.entry + Fn.len)) = false := by simpa using hr
          simp only [this, Bool.cond_false, hr, ite_false, jumpF, exitF]
          rw [jumpExF_eq]
          simp only [hs, ite_true]
          by_cases h1 : e = Fn.halt
          · subst h1
            cases Fn.F.fpOne <;> by_cases h2 : Fn.halt < pcLim <;> simp [h2]
          · cases Fn.F.fpOne <;> simp [h1]
      · simp only [selfJ, jumpF, exitF]
        rw [jumpExF_eq]
        simp only [hs, ite_true]
      · simp only [selfJ, jumpF, exitF, tagF, getF_eq]
        rw [jumpExF_eq]
        simp only [hs, ite_true]
        rcases Fn.tgt.get i with _ | k
        · rfl
        · dsimp only
          rcases Fn.arms.get k with _ | (_ | ⟨t, ts⟩)
          · rfl
          · rfl
          · simp only [Option.map_some, Trie.rec_eq_cond, blt_dec]
            by_cases hi : i < t <;> simp [hi, hgrp]

/-! ## One instruction -/

/-- `offF` past the hints and the residuals. -/
noncomputable def offB (Fn : FFun) (i : ℕ) (A : FSt) (ins : OffsetInstruction) (pend : FPend) : FRes :=
  match ins with
  | .jump c d f =>
    if A.hasW c && A.hasW d && A.hasW f then
      optSeq (A.st.env.get c) fun cv ↦
        if isZero cv then some (some A, pend)
        else if isNonzero cv then
          (jumpF Fn i A (jumpExit Fn.F Fn.entry Fn.len i A.st d f) pend).map fun p ↦ (none, p)
        else (jumpF Fn i A (jumpExit Fn.F Fn.entry Fn.len i A.st d f) pend).map fun p ↦ (some A, p)
    else none
  | ins => (stepF Fn.Ob Fn.OTb Fn.S Fn.ST i A ins).map fun A ↦ (some (execF Fn.F (Fn.entry + i) A ins), pend)

theorem offF_eq (Fn : FFun) (i : ℕ) (hs : List Hint) (A : FSt) (ins : OffsetInstruction) (pend : FPend) :
    offF Fn i hs A ins pend = (stepHintsF A hs).bind fun A ↦ offB Fn i (addNzs A ((Fn.nzr.get i).getD [])) ins pend := by
  unfold offF
  rcases stepHintsF A hs with _ | A
  · rfl
  · cases ins <;> rfl

/-- On with what an offset's step gives. -/
def contF (run : FRun) (i : ℕ) (c : HC) (r : FRes) : FRes := r.bind fun p ↦ run (i + 1) c p.1 p.2

theorem addCopies_append (A : FSt) (l₁ l₂ : List Atom) :
    addCopies A (l₁ ++ l₂) = addCopies (addCopies A l₁) l₂ := by
  induction l₁ generalizing A with
  | nil => rfl
  | cons x l ih => cases x <;> exact ih _

theorem addCopies_rangeFact (A : FSt) (env : Trie Sym) (y : ℕ) (l : List (ℕ × OffsetInstruction)) :
    addCopies A (rangeFact env y l) = A := by
  unfold rangeFact
  split
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl
  · rfl

theorem addCopies_neFacts (A : FSt) (p : ℕ) (l : List (ℕ × OffsetInstruction)) : addCopies A (neFacts p l) = A := by
  unfold neFacts
  split
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl
  · rfl

theorem execF_xor (F : Facts) (pc : ℕ) (A : FSt) (a b c : ℕ) :
    execF F pc A (.xor a b c) = { A with st := A.st.push A.st.env A.st.mem pc (.xor a b c) } := by
  simp only [execF, nonJump]
  split <;> rfl

theorem execF_set (F : Facts) (pc : ℕ) (A : FSt) (o k0 k1 : ℕ) :
    execF F pc A (.set o k0 k1) =
      { A with st := (A.st.push ((F.symOf k0 k1).elim A.st.env fun v ↦ A.st.env.set v envDepth o) A.st.mem pc
        (.set o k0 k1)) } := by
  simp only [execF, nonJump]
  have h1 : ∀ X : FSt, addCopies X (if k0 = 1 ∧ k1 = 0 then neFacts o A.st.prev else []) = X := fun X ↦ by
    split
    · exact addCopies_neFacts _ _ _
    · rfl
  rw [h1]
  cases F.symOf k0 k1 <;> rfl

theorem execF_mul (F : Facts) (pc : ℕ) (A : FSt) (a b c : ℕ) :
    execF F pc A (.mul a b c) =
      { A with st := A.st.push (mulEnv F A.st.env a b c) A.st.mem pc (.mul a b c), cp := mulCp A a b c } := by
  simp only [execF, nonJump, mulFacts]
  rw [addCopies_append]
  simp only [mulCp, Trie.rec_eq_cond, isOneK_eq, getF_eq, setF_eq]
  have h1 : ∀ X : FSt, addCopies X (if a = b ∧ b = c then [Atom.bool c] else []) = X := fun X ↦ by
    split <;> rfl
  rw [h1]
  cases isOne (A.st.env.get b) <;> cases isOne (A.st.env.get a) <;> rfl

theorem execF_deref (F : Facts) (pc : ℕ) (A : FSt) (a o d : ℕ) (m : DerefMode) :
    execF F pc A (.deref a o d m) =
      { A with st := A.st.push (derefMem pc A.st a o d m).1 (derefMem pc A.st a o d m).2 pc (.deref a o d m) } := by
  simp only [execF, nonJump]
  split
  · rw [addCopies_rangeFact]
  · rfl

theorem goK_eq (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (env : Trie Sym)
    (mem : List (ℕ × ℕ × Sym)) (pc : ℕ) (ins : OffsetInstruction) (w nz : ℕ) (hq hs : Trie Unit) (cp one : Trie ℕ)
    (tk : ℕ) (hk : Trie Unit) :
    goK run i c pend A env mem pc ins w nz hq hs cp one tk hk =
      run (i + 1) c (some ⟨A.st.push env mem pc ins, w, nz, hq, hs, cp, one, tk, hk⟩) pend := by
  simp only [goK, nextK_eq, St.push, cons2_eq]

theorem mulEnvK_eq (F : Facts) (env : Trie Sym) (a b c : ℕ) : mulEnvK F env a b c = mulEnv F env a b c := by
  simp only [mulEnvK, Trie.rec_eq_cond, containsK_eq]
  unfold mulEnv
  cases F.scaled.contains a <;> rfl

theorem iXor_eq (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a b o : ℕ) :
    iXor Fn run i c pend A a b o = contF run i c (offB Fn i A (.xor a b o) pend) := by
  simp only [iXor, offB, stepF, contF, Trie.rec_eq_cond, and_eq, hasW_eq, goK_eq, badd_eq, oneOfK_eq, Nat.add_eq]
  cases ha : A.hasW a <;> cases hb : A.hasW b <;> simp [execF_xor, FSt.addW]

theorem iSet_eq (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (o k0 k1 : ℕ) :
    iSet Fn run i c pend A o k0 k1 = contF run i c (offB Fn i A (.set o k0 k1) pend) := by
  simp only [iSet, offB, stepF, contF, Trie.rec_eq_cond, goK_eq, badd_eq, immNzK_eq, symOfK_eq, setF_eq,
    Option.map_some, Option.bind_some, execF_set, Nat.add_eq]
  cases Mode.immNz k0 k1 <;> cases Fn.F.symOf k0 k1 <;> simp [FSt.addW, FSt.addNz]

theorem cellMem_eq {β : Type} (pc : ℕ) (A : FSt) (a o d : ℕ) (k : Trie Sym → List (ℕ × ℕ × Sym) → β) :
    cellMem A a o d k = k (derefMem pc A.st a o d .cell).1 (derefMem pc A.st a o d .cell).2 := by
  simp only [cellMem, derefMem, memFindK_eq, Trie.rec_eq_cond, beq_dec, getF_eq, setF_eq, cons4_eq]
  rcases memFind A.st.mem a o with _ | v
  · by_cases h : o = 0
    · subst h
      rcases A.st.env.get d with _ | v <;> rfl
    · simp [h]
  · simp only [learn]
    rcases A.st.env.get d with _ | v <;> rfl

theorem nextF_st (A B : FSt) (a o c : ℕ) : (nextF A B a o c).st = B.st := by
  unfold nextF
  split
  · split_ifs <;> rfl
  · rfl

theorem ownWK_eq (A : FSt) (a o : ℕ) : ownWK A a o = ownW A a o := by
  simp only [ownWK, ownW, getF_eq, Trie.rec_eq_cond, and_eq, blt_dec, hasW_eq, Nat.add_eq]
  rcases A.st.env.get a with _ | (_ | e | e) <;> rfl

theorem cellNext_eq (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a o d : ℕ) (B : FSt)
    (hst : B.st = A.st) (hhs : B.hs = A.hs) (hcp : B.cp = A.cp) (hone : B.one = A.one) :
    cellNext Fn run i c pend A a o d B.w B.nz B.hq B.tk B.hk =
      run (i + 1) c (some (execF Fn.F (Fn.entry + i) (nextF A (if d == a then B.addS a o else B) a o d)
        (.deref a o d .cell))) pend := by
  obtain ⟨st, w, nz, hq, hs, cp, one, tk, hk⟩ := B
  simp only at hst hhs hcp hone
  subst hst hhs hcp hone
  rw [execF_deref, nextF_st]
  simp only [cellNext, cellMem_eq (Fn.entry + i), Trie.seq_eq, derefGo, goK_eq, Trie.rec_eq_cond, beq_dec, getF_eq,
    setF_eq, blt_dec, Nat.add_eq]
  by_cases hda : d = a
  · subst hda
    simp only [decide_true, Bool.cond_true, beq_self_eq_true, ite_true, addS_eq]
    unfold nextF
    rcases A.st.env.get d with _ | (_ | e | e)
    · rfl
    · rfl
    · rfl
    · by_cases hl : e + o < pcLim
      · cases hw : Bits.has w d <;> cases ht : Bits.has tk d <;> cases ho : Bits.has A.w (e + o) <;>
          cases hot : Bits.has A.tk (e + o) <;>
          simp [hl, hw, ht, ho, hot, nextW, nextT, bhas_eq, FSt.hasW, FSt.hasT, FSt.addW, FSt.addT, badd_eq]
      · simp [hl]
  · have : (d == a) = false := by simpa using hda
    simp only [hda, decide_false, Bool.cond_false, this, Bool.false_eq_true, ite_false]
    unfold nextF
    rcases A.st.env.get a with _ | (_ | e | e)
    · rfl
    · rfl
    · rfl
    · by_cases hl : e + o < pcLim
      · cases hw : Bits.has w d <;> cases ht : Bits.has tk d <;> cases ho : Bits.has A.w (e + o) <;>
          cases hot : Bits.has A.tk (e + o) <;>
          simp [hl, hw, ht, ho, hot, nextW, nextT, bhas_eq, FSt.hasW, FSt.hasT, FSt.addW, FSt.addT, badd_eq]
      · simp [hl]

theorem cellF_parts (O OT i : ℕ) (A : FSt) (a o c : ℕ) :
    (cellF O OT i A a o c).st = A.st ∧ (cellF O OT i A a o c).hs = A.hs ∧ (cellF O OT i A a o c).cp = A.cp ∧
      (cellF O OT i A a o c).one = A.one := by
  unfold cellF
  split_ifs <;> simp [FSt.addNz, FSt.addW, FSt.addT, addQ_eq, addK_eq]

theorem iDerefCell_eq (Fn : FFun) (ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a o d : ℕ)
    (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j) (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) :
    iDerefCell Fn ob otb run i c pend A a o d =
      run (i + 1) c (some (execF Fn.F (Fn.entry + i) (derefF Fn.Ob Fn.OTb i A a o d .cell) (.deref a o d .cell)))
        pend := by
  obtain ⟨h1, h2, h3, h4⟩ := cellF_parts Fn.Ob Fn.OTb i A a o d
  simp only [derefF]
  rw [← cellNext_eq Fn run i c pend A a o d _ h1 h2 h3 h4]
  simp only [iDerefCell, Trie.rec_eq_cond, hasW_eq, hasT_eq, hasQK_eq, hasKK_eq, hO, hOT, Bool.cond_eq_ite]
  unfold cellF
  split_ifs <;> simp [FSt.addNz, FSt.addW, FSt.addT, addQ_eq, addK_eq, badd_eq]

theorem iDeref_eq (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a o d : ℕ)
    (m : DerefMode) (hS : ∀ j, bhas sb j = has Fn.S j) (hST : ∀ j, bhas stb j = has Fn.ST j) (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j)
    (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) :
    iDeref Fn sb stb ob otb run i c pend A a o d m = contF run i c (offB Fn i A (.deref a o d m) pend) := by
  simp only [iDeref, offB, stepF, contF, Trie.rec_eq_cond, and_eq, or_eq, hasW_eq, hasT_eq, hS, hST, ownWK_eq]
  cases ha : A.hasW a <;> cases hs : has Fn.S i <;> cases hst : has Fn.ST i <;> cases hd : A.hasW d <;>
    cases ht : A.hasT d <;> cases ho : ownW A a o <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
      Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true, Option.map_none, Option.bind_none,
      Option.map_some, Option.bind_some] <;>
    cases m <;>
    first
    | exact iDerefCell_eq Fn ob otb run i c pend A a o d hO hOT
    | simp [derefGo, goK_eq, execF_deref, derefF, derefMem, cons4_eq, addQ_eq, FSt.addNz, badd_eq, Nat.add_eq]

theorem iJump_eq (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (x d f : ℕ) :
    iJump Fn run i c pend A x d f = contF run i c (offB Fn i A (.jump x d f) pend) := by
  simp only [iJump, offB, contF, Trie.rec_eq_cond, and_eq, hasW_eq, getF_eq]
  cases hx : A.hasW x <;> cases hd : A.hasW d <;> cases hf : A.hasW f <;> simp only [Bool.false_and,
    Bool.true_and, Bool.and_false, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true,
    Option.bind_none]
  rw [optSeq_eq, optSeq_eq]
  simp only [iJump2, Trie.rec_eq_cond, nextK_eq, jumpK_eq]
  cases isZero (A.st.env.get x)
  · cases isNonzero (A.st.env.get x)
    · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
      cases jumpF Fn i A (jumpExit Fn.F Fn.entry Fn.len i A.st d f) pend <;> rfl
    · simp only [Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true]
      cases jumpF Fn i A (jumpExit Fn.F Fn.entry Fn.len i A.st d f) pend <;> rfl
  · rfl

theorem iKeccak_eq (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (ins : OffsetInstruction)
    (h : ∀ x d f, ins ≠ .jump x d f) :
    iKeccak Fn run i c pend A ins = contF run i c (offB Fn i A ins pend) := by
  have e : offB Fn i A ins pend =
      (stepF Fn.Ob Fn.OTb Fn.S Fn.ST i A ins).map fun A ↦ (some (execF Fn.F (Fn.entry + i) A ins), pend) := by
    cases ins <;> first | rfl | exact absurd rfl (h _ _ _)
  rw [e]
  simp only [iKeccak, contF, nextK_eq]
  cases stepF Fn.Ob Fn.OTb Fn.S Fn.ST i A ins <;> rfl

theorem iMul_eq (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a b o : ℕ) :
    iMul Fn run i c pend A a b o = contF run i c (offB Fn i A (.mul a b o) pend) := by
  rw [← iKeccak_eq Fn run i c pend A _ fun _ _ _ h ↦ by cases h]
  simp only [iMul, Trie.rec_eq_cond, and_eq, hasW_eq]
  cases hab : (A.hasW a && A.hasW b)
  · rfl
  · simp only [mulGo, iKeccak, stepF, hab, ite_true, goK_eq, badd_eq, nzOfK_eq, mulEnvK_eq, Nat.add_eq, Bool.cond_true]
    cases h3 : A.nzOf a <;> cases h4 : A.nzOf b <;> simp [execF_mul, FSt.addW, FSt.addNz, nextK_eq, mulCp]

theorem insK_eq (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (ins : OffsetInstruction) (pend : FPend)
    (A : FSt) (hS : ∀ j, bhas sb j = has Fn.S j) (hST : ∀ j, bhas stb j = has Fn.ST j) (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j)
    (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) :
    insK Fn sb stb ob otb run i c ins pend A = contF run i c (offB Fn i A ins pend) := by
  cases ins with
  | xor a b o => exact iXor_eq ..
  | mul a b o => exact iMul_eq ..
  | set o k0 k1 => exact iSet_eq ..
  | deref a o d m => exact iDeref_eq Fn sb stb ob otb run i c pend A a o d m hS hST hO hOT
  | jump x d f => exact iJump_eq ..
  | keccak => exact iKeccak_eq _ _ _ _ _ _ _ fun _ _ _ h ↦ by cases h

/-! ## The pass -/

theorem nzrK_eq (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (ins : OffsetInstruction) (pend : FPend)
    (A : FSt) (hS : ∀ j, bhas sb j = has Fn.S j) (hST : ∀ j, bhas stb j = has Fn.ST j) (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j)
    (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) :
    nzrK Fn sb stb ob otb run i c ins pend A = contF run i c (offB Fn i (addNzs A ((Fn.nzr.get i).getD [])) ins pend) := by
  simp only [nzrK, getF_eq]
  rcases Fn.nzr.get i with _ | os
  · exact insK_eq Fn sb stb ob otb run i c ins pend A hS hST hO hOT
  · simp only [forceK_eq, Option.getD_some]
    exact insK_eq Fn sb stb ob otb run i c ins pend _ hS hST hO hOT

theorem contF_bind (run : FRun) (i : ℕ) (c : HC) (x : Option FSt) (f : FSt → FRes) :
    contF run i c (x.bind f) = Option.casesOn (motive := fun _ ↦ FRes) x none fun A ↦ contF run i c (f A) := by
  cases x <;> rfl

theorem offK_eq (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (ins : OffsetInstruction) (pend : FPend)
    (hs : List Hint) (A : FSt) (hS : ∀ j, bhas sb j = has Fn.S j) (hST : ∀ j, bhas stb j = has Fn.ST j) (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j)
    (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) :
    offK Fn sb stb ob otb run i c ins pend hs A = contF run i c (offF Fn i hs A ins pend) := by
  rw [offF_eq, contF_bind]
  cases hs with
  | nil => exact nzrK_eq Fn sb stb ob otb run i c ins pend A hS hST hO hOT
  | cons h t =>
    simp only [offK]
    rcases stepHintsF A (h :: t) with _ | B
    · rfl
    · simp only [forceK_eq]
      exact nzrK_eq Fn sb stb ob otb run i c ins pend B hS hST hO hOT

theorem advK_eq (c : HC) (pc : ℕ) : advK c pc = advC c pc := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    show advStep pc p rest (advK rest pc) = (p :: rest).dropWhile _
    rw [ih, List.dropWhile_cons, advStep, Trie.rec_eq_cond, blt_dec]
    by_cases h : p.1 < pc <;> simp [h, advC]

theorem hintsK_eq (c : HC) (pc : ℕ) : hintsK c pc = hintsC c pc := by
  rcases c with _ | ⟨⟨p, h⟩, rest⟩
  · rfl
  · simp only [hintsK, hintsC, Trie.rec_eq_cond, beq_dec]
    by_cases hp : p = pc <;> simp [hp]

theorem popF_of_popsK (i : ℕ) : ∀ (pend : FPend), popsK i pend = false → popF i pend = (none, pend)
  | [], _ => rfl
  | (k, ts, B) :: gs, h => by
    rcases ts with _ | ⟨t, ts⟩
    · simp [popsK] at h
    · simp only [popsK, orK_eq, beq_dec, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      rw [popF_cons, popF_of_popsK i gs h.2]
      simp [h.1]

/-- `passF` past the cut. -/
theorem joinK_eq (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (ins : OffsetInstruction) (cur : Option FSt)
    (pend : FPend) (hS : ∀ j, bhas sb j = has Fn.S j) (hST : ∀ j, bhas stb j = has Fn.ST j) (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j)
    (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) :
    joinK Fn sb stb ob otb run i c ins cur pend = (match joinF i cur pend with
      | (none, pend) => run (i + 1) c none pend
      | (some A, pend) => contF run i c (offF Fn i (hintsC c (Fn.entry + i)) A ins pend)) := by
  simp only [joinK, Trie.rec_eq_cond, hintsK_eq, Nat.add_eq]
  cases hp : popsK i pend
  · have hj : joinF i cur pend = (cur, pend) := by
      unfold joinF
      rw [popF_of_popsK i pend hp]
    simp only [Bool.cond_false, hj]
    rcases cur with _ | A
    · rfl
    · exact offK_eq Fn sb stb ob otb run i c ins pend _ A hS hST hO hOT
  · simp only [Bool.cond_true]
    rcases joinF i cur pend with ⟨_ | A, p⟩
    · rfl
    · simp only [forceK_eq, headSeq_eq]
      exact offK_eq Fn sb stb ob otb run i c ins p _ A hS hST hO hOT

theorem cont_eq (run : FRun) (i : ℕ) (c : HC) (r : FRes) :
    (match r with
      | some (cur, pend) => optFSeq cur fun cur ↦ headSeq pend fun pend ↦ natSeq (i + 1) fun i ↦ run i c cur pend
      | none => none) = contF run i c r := by
  rcases r with _ | ⟨cur, pend⟩
  · rfl
  · simp only [optFSeq_eq, headSeq_eq, natSeq_eq, contF, Option.bind_some]

/-- **One offset**: `passK` is `passF`. -/
theorem passK_eq (Fn : FFun) (sb stb ob otb : ℕ) (ins : OffsetInstruction) (run : FRun) (i : ℕ) (c : HC)
    (cur : Option FSt) (pend : FPend) (hS : ∀ j, bhas sb j = has Fn.S j) (hST : ∀ j, bhas stb j = has Fn.ST j) (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j)
    (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) :
    passK Fn sb stb ob otb ins run i c cur pend = passF Fn ins run i c cur pend := by
  unfold passK passF cutF
  rw [headSeq_eq, headSeq_eq, advK_eq, Nat.add_eq]
  generalize advC c (Fn.entry + i) = c'
  have hj : ∀ cur pend, joinK Fn sb stb ob otb run i c' ins cur pend =
      (match joinF i cur pend with
        | (none, pend) => natSeq (i + 1) fun i ↦ run i c' none pend
        | (some A, pend) =>
          match offF Fn i (hintsC c' (Fn.entry + i)) A ins pend with
          | some (cur, pend) => optFSeq cur fun cur ↦ headSeq pend fun pend ↦ natSeq (i + 1) fun i ↦
              run i c' cur pend
          | none => none) := fun cur pend ↦ by
    rw [joinK_eq Fn sb stb ob otb run i _ ins cur pend hS hST hO hOT]
    rcases joinF i cur pend with ⟨_ | A, p⟩
    · simp only [natSeq_eq]
    · dsimp only
      exact (cont_eq run i _ _).symm
  rcases Fn.cutAt i with _ | cc
  · dsimp only
    exact hj cur pend
  · dsimp only
    simp only [Trie.rec_eq_cond, and_eq]
    cases curSub cc.1 cur && pendSub cc.2 pend
    · rfl
    · exact hj _ _

theorem runOn_eq (Fn : FFun) (sb stb ob otb : ℕ) (hS : ∀ j, bhas sb j = has Fn.S j) (hST : ∀ j, bhas stb j = has Fn.ST j)
    (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j)
    (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) (run : FRun) :
    ∀ code : List OffsetInstruction,
      runOn Fn sb stb ob otb run code = List.rec (motive := fun _ ↦ FRun) run (fun ins _ run ↦ passF Fn ins run) code
  | [] => rfl
  | ins :: code => by
    show passK Fn sb stb ob otb ins (runOn Fn sb stb ob otb run code) = passF Fn ins _
    funext i c cur pend
    rw [passK_eq Fn sb stb ob otb ins _ i c cur pend hS hST hO hOT, runOn_eq Fn sb stb ob otb hS hST hO hOT run code]

theorem rec_append (Fn : FFun) (run : FRun) :
    ∀ l₁ l₂ : List OffsetInstruction,
      List.rec (motive := fun _ ↦ FRun) run (fun ins _ run ↦ passF Fn ins run) (l₁ ++ l₂) =
        List.rec (motive := fun _ ↦ FRun)
          (List.rec (motive := fun _ ↦ FRun) run (fun ins _ run ↦ passF Fn ins run) l₂)
          (fun ins _ run ↦ passF Fn ins run) l₁
  | [], _ => rfl
  | ins :: l₁, l₂ => by
    exact congrArg (passF Fn ins) (rec_append Fn run l₁ l₂)

/-- **The pass over the chunks is the pass over the code.** -/
theorem frameRunC_eq (Fn : FFun) (sb stb ob otb : ℕ) (hS : ∀ j, bhas sb j = has Fn.S j) (hST : ∀ j, bhas stb j = has Fn.ST j)
    (hO : ∀ j, bhas ob j = Bits.has Fn.Ob j)
    (hOT : ∀ j, bhas otb j = Bits.has Fn.OTb j) :
    ∀ C : List (List OffsetInstruction), frameRunC Fn sb stb ob otb C = frameRun Fn C.flatten
  | [] => rfl
  | ch :: C => by
    show runOn Fn sb stb ob otb (frameRunC Fn sb stb ob otb C) ch = frameRun Fn (ch ++ C.flatten)
    rw [runOn_eq Fn sb stb ob otb hS hST hO hOT, frameRunC_eq Fn sb stb ob otb hS hST hO hOT C]
    exact (rec_append Fn endK ch C.flatten).symm

/-! ## The stores and the oracle as bits -/

theorem has_ofNats_go (j : ℕ) : ∀ (l : List ℕ) (s : ℕ), Bits.has s j = true →
    Bits.has (l.foldl (fun s o ↦ s ||| 2 ^ o) s) j = true
  | [], _, h => h
  | o :: l, s, h => has_ofNats_go j l _ (by simp_all [Bits.has, Nat.testBit_or])

theorem has_ofNats_of_mem {l : List ℕ} {j : ℕ} (h : j ∈ l) : Bits.has (Bits.ofNats l) j = true := by
  unfold Bits.ofNats
  suffices ∀ s, Bits.has (l.foldl (fun s o ↦ s ||| 2 ^ o) s) j = true from this 0
  induction l with
  | nil => cases h
  | cons o l ih =>
    intro s
    rcases List.mem_cons.mp h with rfl | h
    · exact has_ofNats_go j l _ (by simp [Bits.has, Nat.testBit_or, Nat.testBit_two_pow_self])
    · exact ih h _

theorem trieGo_unit {k : ℕ} : ∀ (l : List (ℕ × Unit)) (t : Trie Unit),
    (∀ p ∈ l, p.1 + 1 < 2 ^ indexDepth) → (getF t k = some () ∨ (k, ()) ∈ l) → getF (Check.trieGo l t) k = some ()
  | [], _, _, h => h.resolve_right (by simp)
  | p :: l, t, hb, h => by
    rw [Check.trieGo_cons]
    refine trieGo_unit l _ (fun q hq ↦ hb q (List.mem_cons_of_mem _ hq)) ?_
    rw [Check.getF_setF_eq _ _ _ (hb p List.mem_cons_self)]
    by_cases hk : k = p.1
    · exact .inl (by rw [ite_eq_left hk])
    · rw [ite_eq_right hk]
      rcases h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl hk
        · exact .inr h

theorem keysOk_spec : ∀ {l : List ℕ}, keysOk l = true → ∀ x ∈ l, x + 1 < 2 ^ indexDepth
  | [], _, _, h => by cases h
  | y :: l, h, x, hx => by
    simp only [keysOk, andK_eq, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [indexDepth]; omega
    · exact keysOk_spec h.2 x hx

theorem has_offsT {l : List ℕ} (hk : keysOk l = true) (j : ℕ) : has (offsT l) j = Bits.has (Bits.ofNats l) j := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have h' : getF (offsT l) j = some () := by
      simp only [has, Option.isSome_iff_exists] at h
      obtain ⟨u, hu⟩ := h
      rw [getF_eq, hu]
    have := Bridge.getF_trieOf h'
    simp only [List.mem_map, Prod.mk.injEq] at this
    obtain ⟨x, hx, rfl, -⟩ := this
    exact has_ofNats_of_mem hx
  · intro h
    have hm := Bits.has_ofNats h
    have hb := keysOk_spec hk
    have := trieGo_unit (k := j) (l.map fun o ↦ (o, ())) .nil (by simpa using hb) (.inr (by simpa using hm))
    simp only [has, offsT, Bridge.trieOf]
    rw [← getF_eq, this]
    rfl

theorem storesOk {T : Trie Unit} {Sl : List ℕ} (hS : T = offsT Sl) (hk : keysOk Sl = true) :
    ∀ j, bhas (ofNatsR Sl) j = has T j := fun j ↦ by
  rw [hS, has_offsT hk, bhas_eq, ofNatsR_eq]

theorem oracleBits (Fn : FFun) : ∀ j, bhas (ofNatsR Fn.Ol) j = Bits.has Fn.Ob j := fun j ↦ by
  rw [bhas_eq, ofNatsR_eq]
  rfl

theorem tokBits (Fn : FFun) : ∀ j, bhas (ofNatsR Fn.OTl) j = Bits.has Fn.OTb j := fun j ↦ by
  rw [bhas_eq, ofNatsR_eq]
  rfl

/-- **The oracles' check**, from the pairing's oracle the trie of a list `Lo` holding the walk's, and the token
oracle the trie of the walk's list. -/
theorem oracleChk_of_sub {Fn : FFun} {Lo : List ℕ} (hO : Fn.O = offsT Lo) (hOT : Fn.OT = offsT Fn.OTl)
    (h : oraclesK Fn Lo = true) : oracleChk Fn = true := by
  simp only [oraclesK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hk, hsub⟩, hkt⟩, hdis⟩ := h
  simp only [oracleChk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨fun j hj ↦ ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
  · rw [hO, has_offsT hk]
    rw [ofNatsR_eq, ofNatsR_eq] at hsub
    exact Bits.has_of_sub hsub (has_ofNats_of_mem hj)
  · rw [hOT, has_offsT hkt]
    rw [ofNatsR_eq, ofNatsR_eq] at hdis
    have h1 := has_ofNats_of_mem (l := Fn.Ol) hj
    have h0 := congrArg (Nat.testBit · j) (Nat.eq_of_beq_eq_true hdis)
    simp only [Nat.testBit_and, Nat.zero_testBit] at h0
    unfold Bits.has at h1 ⊢
    simpa [h1] using h0
  · rw [hOT, has_offsT hkt]
    exact has_ofNats_of_mem hj

/-! ## The generated checks -/

/-- **`frameOk` from the kernel's walk.** -/
theorem frameOk_of_K' {Fn : FFun} {Sl STl Lo : List ℕ} {C : List (List OffsetInstruction)} (hS : Fn.S = offsT Sl)
    (hST : Fn.ST = offsT STl) (hO : Fn.O = offsT Lo) (hOT : Fn.OT = offsT Fn.OTl) (h : frameOkK Fn Sl STl Lo C = true) :
    frameOk Fn C.flatten = true := by
  simp only [frameOkK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hks, hkst⟩, hko⟩, he⟩, ha⟩, hr⟩ := h
  rw [frameRunC_eq Fn _ _ _ _ (storesOk hS hks) (storesOk hST hkst) (oracleBits Fn) (tokBits Fn)] at hr
  simp only [frameOk, Bool.and_eq_true]
  exact ⟨⟨⟨oracleChk_of_sub hO hOT hko, he⟩, ha⟩, hr⟩

theorem lenC_go {α : Type} : ∀ (C : List (List α)) (n : ℕ),
    List.rec (motive := fun _ ↦ ℕ → ℕ) (fun n ↦ n) (fun ch _ ih n ↦ ih (Bridge.lenTR ch n)) C n = C.flatten.length + n
  | [], n => by simp
  | ch :: C, n => by
    show List.rec (motive := fun _ ↦ ℕ → ℕ) _ _ C (Bridge.lenTR ch n) = _
    rw [lenC_go C, Bridge.lenTR_eq, List.flatten_cons, List.length_append]
    omega

/-- **The code's length**, from the kernel's count over its chunks. -/
theorem len_of_K {α : Type} {C : List (List α)} {N : ℕ} (h : Nat.beq (lenC C) N = true) : C.flatten.length = N := by
  have := lenC_go C 0
  simp only [Nat.add_zero] at this
  rw [← this]
  exact Nat.eq_of_beq_eq_true h

theorem slice_chunks {α : Type} (C : List (List α)) (p p' : ℕ) :
    Bridge.slice C (p, 0) (p', 0) = ((C.drop p).take (p' - p)).flatten := by
  simp [Bridge.slice]

/-- **A window from the kernel's walk**, between chunk boundaries. -/
theorem frameWinS_of_K' {Fn : FFun} {Sl STl : List ℕ} {C : List (List OffsetInstruction)} {p p' a b : ℕ}
    (hS : Fn.S = offsT Sl) (hST : Fn.ST = offsT STl) (h : frameWinK Fn Sl STl C p p' a b = true) :
    frameWinS Fn C (p, 0) (p', 0) a b = true := by
  simp only [frameWinK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hks, hkst⟩, hpp⟩, hab⟩, hl⟩, hw⟩ := h
  have hlen := lenC_go ((C.drop p).take (p' - p)) 0
  simp only [Nat.add_zero] at hlen
  simp only [frameWinS, Bridge.sliceOk, Bool.and_eq_true, slice_chunks, Bridge.lenTR_eq, Nat.add_zero]
  refine ⟨⟨⟨⟨⟨hpp, by simp⟩, by simp⟩, hab⟩, ?_⟩, ?_⟩
  · simpa [lenC, hlen] using hl
  · simp only [frameWinOnK, frameRunC_eq Fn _ _ _ _ (storesOk hS hks) (storesOk hST hkst) (oracleBits Fn) (tokBits Fn)]
      at hw
    exact hw

/-! ## Powers of `g` -/

open LeanVM.Parameters in
theorem find_okW {g : PowTree} (hg : g.OkW) {k e : ℕ} (h : g.find k = some e) :
    e < 2 ^ 20 ∧ K.ofBits k = Pow.gpowW e := by
  induction g with
  | leaf => exact absurd h (by simp [PowTree.find])
  | node k' e' l r ihl ihr =>
    have hf : (PowTree.node k' e' l r).find k =
        (bif k == k' then some e' else bif Nat.blt k k' then l.find k else r.find k) :=
      PowTree.find_node ..
    rw [hf] at h
    simp only [Bool.cond_eq_ite, beq_iff_eq] at h
    split_ifs at h with h1 h2
    · subst h1
      obtain rfl := Option.some.inj h
      exact ⟨hg.1, hg.2.1⟩
    · exact ihl hg.2.2.1 h
    · exact ihr hg.2.2.2 h

/-- **A function's powers of `g`**, each one of the guest's. -/
theorem okW_of_powSub {g : PowTree} (hg : g.OkW) : ∀ {t : PowTree}, powSubB g t = true → t.OkW
  | .leaf, _ => trivial
  | .node k e l r, h => by
    simp only [powSubB, andK_eq, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h
    obtain ⟨he, hf, hl, hr⟩ := h
    have hf' : g.find k = some e := by
      rw [← findK_eq]
      revert hf
      cases findK g k with
      | none => intro hf; cases hf
      | some x => intro hf; simp only [beq_dec, decide_eq_true_eq] at hf; rw [hf]
    exact ⟨he, (find_okW hg hf').2, okW_of_powSub hg hl, okW_of_powSub hg hr⟩

/-! ### The generated checks' forms

Stated of a function's data as its fields, so that the elaborator matches the data's definition
against them by unfolding it once; stated of `Fn.S` and `Fn.O`, its `rfl`s would read the projections
and unfold the stores' and oracle's tries, building them. -/

section Gen

variable {F : Facts} {entry len : ℕ} {sig : Mode.Sig} {sigs : Trie Mode.Sig} {halt : ℕ}
  {hints : List (ℕ × List Hint)} {nzr : Trie (List ℕ)} {tgt : Trie ℕ} {arms calls : Trie (List ℕ)}
  {O : Trie Unit} {Ol : List ℕ} {S : Trie Unit} {cutW : ℕ} {cuts : Trie (Option FSt × FPend)} {tsig : TSig}
  {tsigs : Trie TSig} {OT : Trie Unit} {OTl : List ℕ} {ST : Trie Unit}

/-- A function's data, of its fields. -/
local notation "FnL" =>
  (FFun.mk F entry len sig sigs halt hints nzr tgt arms calls O Ol S cutW cuts tsig tsigs OT OTl ST)

/-- **`frameOk` from the kernel's walk.** -/
theorem frameOk_of_K {Sl STl Lo : List ℕ} {C : List (List OffsetInstruction)} (hS : S = offsT Sl)
    (hST : ST = offsT STl) (hO : O = offsT Lo) (hOT : OT = offsT OTl) (h : frameOkK FnL Sl STl Lo C = true) :
    frameOk FnL C.flatten = true :=
  frameOk_of_K' hS hST hO hOT h

/-- **A window from the kernel's walk**, between chunk boundaries. -/
theorem frameWinS_of_K {Sl STl : List ℕ} {C : List (List OffsetInstruction)} {p p' a b : ℕ} (hS : S = offsT Sl)
    (hST : ST = offsT STl) (h : frameWinK FnL Sl STl C p p' a b = true) : frameWinS FnL C (p, 0) (p', 0) a b = true :=
  frameWinS_of_K' hS hST h

/-- **The oracles' check**, from the pairing's oracle the trie of a list `Lo` holding the walk's, and the token
oracle the trie of the walk's list. -/
theorem oracleChk_of_offsT {Lo : List ℕ} (hO : O = offsT Lo) (hOT : OT = offsT OTl) (h : oraclesK FnL Lo = true) :
    oracleChk FnL = true :=
  oracleChk_of_sub hO hOT h

end Gen

end

end LeanVM.Guest.CoreMode.FK
