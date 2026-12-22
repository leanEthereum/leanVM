/-
  LeanVM.Guest.CoreMode.FaRetK

  `faRetOk` for the kernel (`faRetK`): one walk of the code by the frame walk's step, checking at each return that the
  walk's state there has the cells the body's frame runs need written. Likewise the residual divisors (`nzrOkK`) and
  the frame runs' cells at a loop's tail call (`faTailK`), and the frame walk with the three in one walk (`frameCoreK`).
-/

module

public import LeanVM.Guest.CoreMode.Core
import LeanVM.Guest.CoreMode.FrameKEq
public import LeanVM.Guest.CoreMode.FrameK

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Bridge (stmtsOf)
open LeanVM.Guest.Exec (Trie)

@[expose] public section

/-! ## The cells at a return

`faRetOk` checks, at each return, the frame runs of the body against the walk's state there (`faRetAt`): the cells
it reads are the same at every return. `needL` lists them, looking a value up among the body's defined values by
number (`dstT`), so that a return's check is one test of its written cells (`Bits.sub`). -/

/-- The numbers of the values an atom of the body defines, below the tries' depth, as a trie. -/
noncomputable def dstT (body : List Stmt) : Trie Unit :=
  keysT (((stmtsOf body).flatMap fun s ↦ match s with
    | .atom a => atomDst a
    | _ => []).filterMap vnum |>.filter fun k ↦ Nat.blt (k + 1) (2 ^ Exec.indexDepth)) .nil

/-- `dstIn body v`, by `v`'s number in `D` (`dstT body`) where it has one below the tries' depth. -/
noncomputable def dstInF (D : Trie Unit) (body : List Stmt) (v : V) : Bool :=
  match vnum v with
  | some k => bif Nat.blt (k + 1) (2 ^ Exec.indexDepth) then (Check.getF D k).isSome else dstIn body v
  | none => dstIn body v

theorem dstInF_of {body : List Stmt} {v : V} (h : dstIn body v = true) : dstInF (dstT body) body v = true := by
  unfold dstInF
  cases hv : vnum v with
  | none => exact h
  | some k =>
    simp only
    cases hk : Nat.blt (k + 1) (2 ^ Exec.indexDepth)
    · exact h
    · simp only [Bool.cond_true]
      refine getF_keysT_of _ _ (fun n hn ↦ ?_) (Or.inl ?_)
      · simpa using (List.mem_filter.1 hn).2
      · obtain ⟨s, hs, hsv⟩ := List.any_eq_true.1 h
        refine List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨v, List.mem_flatMap.2 ⟨s, hs, ?_⟩, hv⟩, hk⟩
        cases s <;> simp_all

/-- `faRetAt`'s check of a frame run's values from `k` on, the run's cells from `c`. -/
noncomputable def runW (body : List Stmt) (D : Trie Unit) (A : FSt) (c : ℕ) : ℕ → List V → Bool
  | _, [] => true
  | k, v :: vs => (!dstInF D body v || A.hasW (c + k)) && runW body D A c (k + 1) vs

theorem runW_spec {body : List Stmt} {A : FSt} {c : ℕ} : ∀ (k : ℕ) (l : List V),
    runW body (dstT body) A c k l = true → ∀ j (hj : j < l.length),
      (!dstIn body l[j] || A.hasW (c + (k + j))) = true
  | _, [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k, v :: vs, h, j, hj => by
    simp only [runW, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      cases hd : dstIn body v
      · rfl
      · simpa [dstInF_of hd] using h.1
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact runW_spec (k + 1) vs h.2 j (by simpa using hj)

/-- `faRetAt`, its frame run's values by `runW`. -/
noncomputable def faRetAtF (X : Bridge.AlignCtx) (body : List Stmt) (D : Trie Unit) (fas : List (ℕ × ℕ)) (A : FSt) :
    Stmt → Bool
  | .atom (.frameAddr p (r :: rs)) => runW body D A (X.locAt r.idx) 0 (r :: rs) &&
      fas.all fun q ↦ !(decide (p = V.n q.1) && Nat.ble (rs.length + 1) q.2) || A.hasW (X.locAt r.idx + q.2)
  | _ => true

theorem faRetAt_of_F {X : Bridge.AlignCtx} {body : List Stmt} {fas : List (ℕ × ℕ)} {A : FSt} {s : Stmt}
    (h : faRetAtF X body (dstT body) fas A s = true) : faRetAt X body fas A s = true := by
  cases s <;> try rfl
  rename_i a
  cases a <;> try rfl
  rename_i p l
  cases l
  · rfl
  rename_i r rs
  simp only [faRetAtF, Bool.and_eq_true] at h
  simp only [faRetAt, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun k hk ↦ ?_, List.all_eq_true.1 h.2⟩
  have := runW_spec 0 (r :: rs) h.1 k (by simpa using hk)
  rw [Nat.zero_add] at this
  rw [List.getElem?_eq_getElem (by simpa using hk)]
  exact this

/-- The cells `runW` reads written, from the run's value `k` on: `c + k` for each value an atom of the body defines. -/
noncomputable def needRun (body : List Stmt) (D : Trie Unit) (c : ℕ) : ℕ → List V → List ℕ
  | _, [] => []
  | k, v :: vs => bif dstInF D body v then (c + k) :: needRun body D c (k + 1) vs else needRun body D c (k + 1) vs

theorem runW_of_need {body : List Stmt} {D : Trie Unit} {A : FSt} {c : ℕ} : ∀ (k : ℕ) (l : List V),
    (∀ o ∈ needRun body D c k l, A.hasW o = true) → runW body D A c k l = true
  | _, [], _ => rfl
  | k, v :: vs, h => by
    simp only [runW, Bool.and_eq_true]
    cases hd : dstInF D body v
    · simp only [needRun, hd, Bool.cond_false] at h
      exact ⟨rfl, runW_of_need (k + 1) vs h⟩
    · simp only [needRun, hd, Bool.cond_true, List.mem_cons, forall_eq_or_imp] at h
      exact ⟨by rw [h.1]; rfl, runW_of_need (k + 1) vs h.2⟩

/-- `x :: l` when `b`, else `l`: a constant, so that a walk's step returns to the kernel's outer loop. -/
def consIf (b : Bool) (x : ℕ) (l : List ℕ) : List ℕ := Bool.rec l (x :: l) b

/-- The frame run cells of `fas` past a run of `n` values from cell `c`, its pointer `V.n kp`: `c + i` for each
`(kp, i)` with `n ≤ i`. -/
noncomputable def fasCells (kp n c : ℕ) (fas : List (ℕ × ℕ)) : List ℕ :=
  List.rec (motive := fun _ ↦ List ℕ) [] (fun q _ ih ↦ consIf (Nat.beq kp q.1 && Nat.ble n q.2) (Nat.add c q.2) ih) fas

theorem mem_fasCells {kp n c : ℕ} {q : ℕ × ℕ} : ∀ {fas : List (ℕ × ℕ)}, q ∈ fas → q.1 = kp → n ≤ q.2 →
    c + q.2 ∈ fasCells kp n c fas
  | _ :: _, .head _, h1, h2 => by
    subst h1
    show _ ∈ consIf _ _ _
    simp [consIf, Nat.ble_eq_true_of_le h2, Nat.add_eq]
  | x :: _, .tail _ hq, h1, h2 => by
    show _ ∈ consIf _ _ _
    cases Nat.beq kp x.1 && Nat.ble n x.2
    · exact mem_fasCells hq h1 h2
    · exact List.mem_cons_of_mem _ (mem_fasCells hq h1 h2)

/-- The cells `faRetAtF` reads written at a statement: its run's (`needRun`), and the frame run cells `fas` past
it (`fasCells`), its pointer `V.n kp` read by its fields. -/
noncomputable def needAt (X : Bridge.AlignCtx) (body : List Stmt) (D : Trie Unit) (fas : List (ℕ × ℕ)) :
    Stmt → List ℕ
  | .atom (.frameAddr p (r :: rs)) => needRun body D (X.locAt r.idx) 0 (r :: rs) ++
      bif p.path.isEmpty && Nat.beq p.tag 0 then fasCells p.idx (rs.length + 1) (X.locAt r.idx) fas else []
  | _ => []

theorem faRetAtF_of_need {X : Bridge.AlignCtx} {body : List Stmt} {D : Trie Unit} {fas : List (ℕ × ℕ)} {A : FSt}
    {s : Stmt} (h : ∀ o ∈ needAt X body D fas s, A.hasW o = true) : faRetAtF X body D fas A s = true := by
  cases s <;> try rfl
  rename_i a
  cases a <;> try rfl
  rename_i p l
  cases l
  · rfl
  rename_i r rs
  simp only [faRetAtF, Bool.and_eq_true]
  refine ⟨runW_of_need 0 _ fun o ho ↦ h o (List.mem_append_left _ ho), List.all_eq_true.2 fun q hq ↦ ?_⟩
  by_cases hp : p = V.n q.1
  · subst hp
    cases hb : Nat.ble (rs.length + 1) q.2
    · simp
    · have hw := h (X.locAt r.idx + q.2) (List.mem_append_right _ (mem_fasCells hq rfl (Nat.le_of_ble_eq_true hb)))
      simp [hw]
  · simp [hp]

/-- **The cells the frame runs need written at a return**, every statement's (`needAt`). -/
noncomputable def needL (X : Bridge.AlignCtx) (body : List Stmt) (fas : List (ℕ × ℕ)) : List ℕ :=
  stmtsFold (fun s acc ↦ needAt X body (dstT body) fas s ++ acc) body []

theorem mem_needL {X : Bridge.AlignCtx} {body : List Stmt} {fas : List (ℕ × ℕ)} {s : Stmt} {o : ℕ}
    (hs : s ∈ stmtsOf body) (ho : o ∈ needAt X body (dstT body) fas s) : o ∈ needL X body fas := by
  rw [needL, stmtsFold_eq]
  generalize stmtsOf body = l at hs
  induction l with
  | nil => cases hs
  | cons t l ih =>
    rw [List.foldr_cons, List.mem_append]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact .inl ho
    · exact .inr (ih hs)

/-- **A state with the cells `needL` lists written passes `faRetAt`** at every statement. -/
theorem faRetAt_of_sub {X : Bridge.AlignCtx} {body : List Stmt} {fas : List (ℕ × ℕ)} {A : FSt}
    (h : Bits.sub (Bits.ofNats (needL X body fas)) A.w = true) : stmtsAll (faRetAt X body fas A) body = true :=
  stmtsAll_of fun _ hs ↦ faRetAt_of_F (faRetAtF_of_need fun _ ho ↦
    Bits.has_of_sub h (FK.has_ofNats_of_mem (mem_needL hs ho)))

/-! ## The walk

`retRunF` is the frame walk (`frameRun`, by `passF`) failing at a return whose state (`retStAt`, as `retSt` reads it)
fails `P`; where it goes through, each return's state passes `P` (`retRunF_spec`). `retRunC` is the same walk over the
code's chunks by the kernel's step (`FK.passK`, `retRunC_eq`). -/

/-- A return: `JUMP _ 0 1`. -/
def isRetJ (ins : OffsetInstruction) : Bool :=
  OffsetInstruction.casesOn (motive := fun _ ↦ Bool) ins (fun _ _ _ ↦ false) (fun _ _ _ ↦ false)
    (fun _ _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ od of ↦ Nat.beq od 0 && Nat.beq of 1)
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ false)

/-- The state at offset `i` that `retSt` reads, from the live path and pending groups before it. -/
noncomputable def retStAt (Fn : FFun) (i : ℕ) (cur : Option FSt) (pend : FPend) : Option FSt :=
  match cutF Fn i cur pend with
  | some (c1, p1) => (joinF i c1 p1).1
  | none => none

theorem retSt_eq (Fn : FFun) (code : List OffsetInstruction) (i : ℕ) :
    retSt Fn code i = (preF Fn code i).bind fun S ↦ retStAt Fn i S.1 S.2 := by
  unfold retSt retStAt
  rcases preF Fn code i with _ | ⟨cur, pend⟩ <;> rfl

/-- The state at offset `i` passes `P`. -/
noncomputable def retStOk (Fn : FFun) (P : FSt → Bool) (i : ℕ) (cur : Option FSt) (pend : FPend) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) (retStAt Fn i cur pend) false P

/-- One offset of the walk: at a return, its state's check `P`; then the frame walk's step. -/
noncomputable def retPassF (Fn : FFun) (P : FSt → Bool) (ins : OffsetInstruction) (run : FK.FRun) : FK.FRun :=
  fun i c cur pend ↦ bif isRetJ ins && !retStOk Fn P i cur pend then none else passF Fn ins run i c cur pend

/-- **The frame walk checking `P` at each return**, over `code`. -/
noncomputable def retRunF (Fn : FFun) (P : FSt → Bool) (code : List OffsetInstruction) : FK.FRun :=
  List.rec (motive := fun _ ↦ FK.FRun) FK.endK (fun ins _ run ↦ retPassF Fn P ins run) code

theorem passF_bind (Fn : FFun) (ins : OffsetInstruction) (run : FK.FRun) (i : ℕ) (c : FK.HC) (cur : Option FSt)
    (pend : FPend) : passF Fn ins run i c cur pend =
      (passF Fn ins FK.endK i c cur pend).bind fun p ↦ run (i + 1) (advC c (Fn.entry + i)) p.1 p.2 := by
  unfold passF
  simp only [Exec.headSeq_eq]
  rcases cutF Fn i cur pend with _ | ⟨cur', pend'⟩
  · rfl
  · dsimp only
    rcases joinF i cur' pend' with ⟨_ | A, p⟩
    · simp only [Exec.natSeq_eq, FK.endK, Option.bind_some]
    · dsimp only
      rcases offF Fn i (hintsC (advC c (Fn.entry + i)) (Fn.entry + i)) A ins p with _ | ⟨cur'', p''⟩
      · rfl
      · simp only [optFSeq_eq, Exec.natSeq_eq, FK.endK, Option.bind_some]

/-- **Where the walk goes through, each return's state passes `P`**, after the frame walk over the code before it. -/
theorem retRunF_spec (Fn : FFun) (P : FSt → Bool) : ∀ (code : List OffsetInstruction) (i : ℕ) (c : FK.HC)
    (cur : Option FSt) (pend : FPend) (r : Option FSt × FPend), retRunF Fn P code i c cur pend = some r →
    ∀ j a, code[j]? = some (.jump a 0 1) → ∃ S, frameRun Fn (code.take j) i c cur pend = some S ∧
      retStOk Fn P (i + j) S.1 S.2 = true
  | [], _, _, _, _, _, _, j, a, hj => by simp at hj
  | ins :: code, i, c, cur, pend, r, h, j, a, hj => by
    change (bif isRetJ ins && !retStOk Fn P i cur pend then none else
      passF Fn ins (retRunF Fn P code) i c cur pend) = some r at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      refine ⟨(cur, pend), rfl, ?_⟩
      rw [Nat.add_zero]
      cases hr : retStOk Fn P i cur pend
      · rw [hr] at h
        cases h
      · rfl
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      have hg : (isRetJ ins && !retStOk Fn P i cur pend) = false := by
        cases hb : (isRetJ ins && !retStOk Fn P i cur pend)
        · rfl
        · rw [hb] at h
          cases h
      rw [hg, Bool.cond_false, passF_bind] at h
      obtain ⟨p, hp, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨S, hS, hok⟩ := retRunF_spec Fn P code (i + 1) _ p.1 p.2 r hr j a hj
      refine ⟨S, ?_, by rwa [show i + (j + 1) = i + 1 + j by omega]⟩
      change passF Fn ins (frameRun Fn (code.take j)) i c cur pend = some S
      rw [passF_bind, hp, Option.bind_some]
      exact hS

/-- `retPassF` for the kernel, at `P = (Bits.sub N ·.w)`: the frame walk's step `FK.passK`, the stores and oracle as
bits `sb`, `ob`. -/
noncomputable def retPassK (Fn : FFun) (sb ob N : ℕ) (ins : OffsetInstruction) (run : FK.FRun) : FK.FRun :=
  fun i c cur pend ↦ Bool.rec (motive := fun _ ↦ FK.FRes) (FK.passK Fn sb ob ins run i c cur pend)
    (Option.casesOn (motive := fun _ ↦ FK.FRes) (retStAt Fn i cur pend) none fun A ↦
      Bool.rec (motive := fun _ ↦ FK.FRes) none (FK.passK Fn sb ob ins run i c cur pend) (Bits.sub N A.w))
    (isRetJ ins)

/-- **`retRunF` over the code's chunks, for the kernel.** -/
noncomputable def retRunC (Fn : FFun) (sb ob N : ℕ) (C : List (List OffsetInstruction)) : FK.FRun :=
  List.rec (motive := fun _ ↦ FK.FRun) FK.endK
    (fun ch _ rest ↦ List.rec (motive := fun _ ↦ FK.FRun) rest (fun ins _ run ↦ retPassK Fn sb ob N ins run) ch) C

theorem retPassK_eq (Fn : FFun) (sb ob N : ℕ) (hS : ∀ j, FK.bhas sb j = has Fn.S j)
    (hO : ∀ j, FK.bhas ob j = Bits.has Fn.Ob j) (ins : OffsetInstruction) (run : FK.FRun) :
    retPassK Fn sb ob N ins run = retPassF Fn (fun A ↦ Bits.sub N A.w) ins run := by
  funext i c cur pend
  simp only [retPassK, retPassF, retStOk, FK.passK_eq Fn sb ob ins run i c cur pend hS hO]
  cases isRetJ ins
  · rfl
  · rcases retStAt Fn i cur pend with _ | A
    · rfl
    · dsimp only
      cases Bits.sub N A.w <;> rfl

theorem retRec_append (step : OffsetInstruction → FK.FRun → FK.FRun) (run : FK.FRun) :
    ∀ l₁ l₂ : List OffsetInstruction,
      List.rec (motive := fun _ ↦ FK.FRun) run (fun ins _ r ↦ step ins r) (l₁ ++ l₂) =
        List.rec (motive := fun _ ↦ FK.FRun) (List.rec (motive := fun _ ↦ FK.FRun) run (fun ins _ r ↦ step ins r) l₂)
          (fun ins _ r ↦ step ins r) l₁
  | [], _ => rfl
  | ins :: l₁, l₂ => congrArg (step ins) (retRec_append step run l₁ l₂)

theorem retRecK_eq (Fn : FFun) (sb ob N : ℕ) (hS : ∀ j, FK.bhas sb j = has Fn.S j)
    (hO : ∀ j, FK.bhas ob j = Bits.has Fn.Ob j) (run : FK.FRun) : ∀ ch : List OffsetInstruction,
    List.rec (motive := fun _ ↦ FK.FRun) run (fun ins _ r ↦ retPassK Fn sb ob N ins r) ch =
      List.rec (motive := fun _ ↦ FK.FRun) run (fun ins _ r ↦ retPassF Fn (fun A ↦ Bits.sub N A.w) ins r) ch
  | [] => rfl
  | ins :: ch => by
    show retPassK Fn sb ob N ins _ = retPassF Fn _ ins _
    rw [retRecK_eq Fn sb ob N hS hO run ch, retPassK_eq Fn sb ob N hS hO]

theorem retRunC_eq (Fn : FFun) (sb ob N : ℕ) (hS : ∀ j, FK.bhas sb j = has Fn.S j)
    (hO : ∀ j, FK.bhas ob j = Bits.has Fn.Ob j) :
    ∀ C : List (List OffsetInstruction), retRunC Fn sb ob N C = retRunF Fn (fun A ↦ Bits.sub N A.w) C.flatten
  | [] => rfl
  | ch :: C => by
    show List.rec (motive := fun _ ↦ FK.FRun) (retRunC Fn sb ob N C) (fun ins _ run ↦ retPassK Fn sb ob N ins run) ch =
      List.rec (motive := fun _ ↦ FK.FRun) FK.endK (fun ins _ run ↦ retPassF Fn (fun A ↦ Bits.sub N A.w) ins run)
        (ch ++ C.flatten)
    rw [retRec_append, retRecK_eq Fn sb ob N hS hO, retRunC_eq Fn sb ob N hS hO C]
    rfl

/-! ## The check -/

theorem mem_keys_of_get : ∀ {t : Trie Unit} {n : ℕ}, t.get n = some () → n ∈ Bits.keys t
  | .nil, _, h => by simp at h
  | .node v l r, n, h => by
    rw [Exec.Trie.get_node] at h
    simp only [Bits.keys, List.mem_append, List.mem_map]
    split_ifs at h with h0 h1
    · subst h0 h
      simp
    · exact .inl (.inr ⟨n / 2, mem_keys_of_get h, by omega⟩)
    · exact .inr ⟨n / 2 - 1, mem_keys_of_get h, by omega⟩

/-- A trie of units' keys as bits, for the walk's stores (`FK.passK`). -/
theorem bhas_keys (t : Trie Unit) (j : ℕ) : FK.bhas (FK.ofNatsR (Bits.keys t)) j = has t j := by
  rw [FK.bhas_eq, FK.ofNatsR_eq, has]
  cases hg : t.get j with
  | none =>
    cases hb : Bits.has (Bits.ofNats (Bits.keys t)) j
    · rfl
    · rw [Bits.get_of_mem_keys (Bits.has_ofNats hb)] at hg
      cases hg
  | some u => exact FK.has_ofNats_of_mem (mem_keys_of_get (by rw [hg]))

/-- **`faRetOk` for the kernel** (`faRetOk_of_K`): where frame run cells are guaranteed (`faNeed`), the frame walk over
the code's chunks `C`, each return's state with the cells `needL` lists written. -/
noncomputable def faRetK (Cf : CFun) (C : List (List OffsetInstruction)) : Bool :=
  !faNeedK Cf || FK.andK (Mode.pcsIncrK Cf.frame.hints)
    (FK.natF (FK.ofNatsR (needL Cf.X Cf.fn.body Cf.H.fas)) fun N ↦
      (retRunC Cf.frame (FK.ofNatsR (Bits.keys Cf.frame.S)) (FK.ofNatsR Cf.frame.Ol) N C 0 Cf.frame.hints
        (some (entryF Cf.frame)) []).isSome)

/-- `faRetOk` from a walk of the code checking the cells `needL` lists at each return. -/
theorem faRetOk_of_run {Cf : CFun} {code : List OffsetInstruction} {r : Option FSt × FPend}
    (hd : Mode.pcsIncr Cf.frame.hints = true)
    (hr : retRunF Cf.frame (fun A ↦ Bits.sub (Bits.ofNats (needL Cf.X Cf.fn.body Cf.H.fas)) A.w) code 0
      Cf.frame.hints (some (entryF Cf.frame)) [] = some r) : faRetOk Cf code = true := by
  unfold faRetOk
  cases hf : faNeed Cf
  · rfl
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range]
  intro i _
  split
  · rename_i a hc
    obtain ⟨S, hS', hok⟩ := retRunF_spec Cf.frame _ code 0 _ _ _ r hr i a hc
    have hpre : preF Cf.frame code i = some S := by
      rw [preF, ← frameRun_eq hd _ 0 Cf.frame.hints _ _ ⟨hd, fun _ hx ↦ hx, fun _ hx _ ↦ hx⟩]
      exact hS'
    rw [Nat.zero_add] at hok
    rw [retSt_eq, hpre, Option.bind_some]
    unfold retStOk at hok
    rcases hA : retStAt Cf.frame i S.1 S.2 with _ | A
    · rw [hA] at hok
      cases hok
    · rw [hA] at hok
      exact faRetAt_of_sub hok
  · rfl

theorem faRetOk_of_K {Cf : CFun} {C : List (List OffsetInstruction)} (h : faRetK Cf C = true) :
    faRetOk Cf C.flatten = true := by
  unfold faRetK at h
  rw [faNeedK_eq] at h
  cases hf : faNeed Cf
  · unfold faRetOk; rw [hf]; rfl
  simp only [hf, Bool.not_true, Bool.false_or, FK.andK_eq, FK.natF_eq, Bool.and_eq_true,
    Option.isSome_iff_exists] at h
  obtain ⟨hd, r, hr⟩ := h
  rw [retRunC_eq Cf.frame _ _ _ (bhas_keys _) (FK.oracleBits _), FK.ofNatsR_eq] at hr
  exact faRetOk_of_run (Mode.pcsIncr_of_K hd) hr

/-! ## The residual divisors, one walk

`nzrOk` asks, at each offset with residual divisors (`FFun.nzr`), the frame walk's state there (`retSt`), which it
computes from the code's start at each such offset. `nzrOkK` walks the code once, checking each offset's divisors
against the walk's state as it passes (`nzrQ`, `nzrOk_of_K`). -/

/-- The residual divisors `os` of offset `i` written in state `A` and nonzero residuals of `res` there. -/
noncomputable def nzrAt (res : Exec.Trie (List Mode.Res)) (i : ℕ) (os : List ℕ) (A : FSt) : Bool :=
  os.all fun o ↦ A.hasW o && ((res.get i).getD []).contains (.nz o)

/-- Offset `i`'s divisors at the walk's state there, from the live path and pending groups before it. -/
noncomputable def nzrQ (Fn : FFun) (res : Exec.Trie (List Mode.Res)) (i : ℕ) (cur : Option FSt) (pend : FPend) :
    Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) (Check.getF Fn.nzr i) true fun os ↦
    Option.casesOn (motive := fun _ ↦ Bool) (retStAt Fn i cur pend) false (nzrAt res i os)

/-- One offset of the walk: its divisors' check `Q`, then the frame walk's step. -/
noncomputable def qPassF (Fn : FFun) (Q : ℕ → Option FSt → FPend → Bool) (ins : OffsetInstruction) (run : FK.FRun) :
    FK.FRun :=
  fun i c cur pend ↦ bif !Q i cur pend then none else passF Fn ins run i c cur pend

/-- **The frame walk checking `Q` at each offset**, over `code`. -/
noncomputable def qRunF (Fn : FFun) (Q : ℕ → Option FSt → FPend → Bool) (code : List OffsetInstruction) : FK.FRun :=
  List.rec (motive := fun _ ↦ FK.FRun) FK.endK (fun ins _ run ↦ qPassF Fn Q ins run) code

theorem qRunF_spec (Fn : FFun) (Q : ℕ → Option FSt → FPend → Bool) : ∀ (code : List OffsetInstruction) (i : ℕ)
    (c : FK.HC) (cur : Option FSt) (pend : FPend) (r : Option FSt × FPend), qRunF Fn Q code i c cur pend = some r →
    ∀ j < code.length, ∃ S, frameRun Fn (code.take j) i c cur pend = some S ∧ Q (i + j) S.1 S.2 = true
  | [], _, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | ins :: code, i, c, cur, pend, r, h, j, hj => by
    change (bif !Q i cur pend then none else passF Fn ins (qRunF Fn Q code) i c cur pend) = some r at h
    have hq : Q i cur pend = true := by
      cases hb : Q i cur pend
      · rw [hb] at h
        cases h
      · rfl
    rw [hq, Bool.not_true, Bool.cond_false, passF_bind] at h
    cases j with
    | zero => exact ⟨(cur, pend), rfl, by rwa [Nat.add_zero]⟩
    | succ j =>
      obtain ⟨p, hp, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨S, hS, hok⟩ := qRunF_spec Fn Q code (i + 1) _ p.1 p.2 r hr j (by simpa using hj)
      refine ⟨S, ?_, by rwa [show i + (j + 1) = i + 1 + j by omega]⟩
      change passF Fn ins (frameRun Fn (code.take j)) i c cur pend = some S
      rw [passF_bind, hp, Option.bind_some]
      exact hS

/-- `qPassF` for the kernel: the frame walk's step `FK.passK`, the stores and oracle as bits `sb`, `ob`. -/
noncomputable def qPassK (Fn : FFun) (sb ob : ℕ) (Q : ℕ → Option FSt → FPend → Bool) (ins : OffsetInstruction)
    (run : FK.FRun) : FK.FRun :=
  fun i c cur pend ↦ Bool.rec (motive := fun _ ↦ FK.FRes) none (FK.passK Fn sb ob ins run i c cur pend) (Q i cur pend)

/-- **`qRunF` over the code's chunks, for the kernel.** -/
noncomputable def qRunC (Fn : FFun) (sb ob : ℕ) (Q : ℕ → Option FSt → FPend → Bool) (C : List (List OffsetInstruction)) :
    FK.FRun :=
  List.rec (motive := fun _ ↦ FK.FRun) FK.endK
    (fun ch _ rest ↦ List.rec (motive := fun _ ↦ FK.FRun) rest (fun ins _ run ↦ qPassK Fn sb ob Q ins run) ch) C

theorem qRecK_eq (Fn : FFun) (sb ob : ℕ) (Q : ℕ → Option FSt → FPend → Bool) (hS : ∀ j, FK.bhas sb j = has Fn.S j)
    (hO : ∀ j, FK.bhas ob j = Bits.has Fn.Ob j) (run : FK.FRun) : ∀ ch : List OffsetInstruction,
    List.rec (motive := fun _ ↦ FK.FRun) run (fun ins _ r ↦ qPassK Fn sb ob Q ins r) ch =
      List.rec (motive := fun _ ↦ FK.FRun) run (fun ins _ r ↦ qPassF Fn Q ins r) ch
  | [] => rfl
  | ins :: ch => by
    show qPassK Fn sb ob Q ins _ = qPassF Fn Q ins _
    rw [qRecK_eq Fn sb ob Q hS hO run ch]
    funext i c cur pend
    simp only [qPassK, qPassF, FK.passK_eq Fn sb ob ins _ i c cur pend hS hO]
    cases Q i cur pend <;> rfl

theorem qRunC_eq (Fn : FFun) (sb ob : ℕ) (Q : ℕ → Option FSt → FPend → Bool) (hS : ∀ j, FK.bhas sb j = has Fn.S j)
    (hO : ∀ j, FK.bhas ob j = Bits.has Fn.Ob j) :
    ∀ C : List (List OffsetInstruction), qRunC Fn sb ob Q C = qRunF Fn Q C.flatten
  | [] => rfl
  | ch :: C => by
    show List.rec (motive := fun _ ↦ FK.FRun) (qRunC Fn sb ob Q C) (fun ins _ run ↦ qPassK Fn sb ob Q ins run) ch =
      List.rec (motive := fun _ ↦ FK.FRun) FK.endK (fun ins _ run ↦ qPassF Fn Q ins run) (ch ++ C.flatten)
    rw [retRec_append, qRecK_eq Fn sb ob Q hS hO, qRunC_eq Fn sb ob Q hS hO C]
    rfl

/-- **`nzrOk` for the kernel** (`nzrOk_of_K`): the frame walk over the code's chunks `C`, each offset's residual
divisors checked against its state as the walk passes it. -/
noncomputable def nzrOkK (Cf : CFun) (res : Exec.Trie (List Mode.Res)) (C : List (List OffsetInstruction)) : Bool :=
  FK.andK (Mode.pcsIncrK Cf.frame.hints)
    (qRunC Cf.frame (FK.ofNatsR (Bits.keys Cf.frame.S)) (FK.ofNatsR Cf.frame.Ol) (nzrQ Cf.frame res) C 0
      Cf.frame.hints (some (entryF Cf.frame)) []).isSome

/-- `nzrOk` from a walk of the code checking each offset's residual divisors. -/
theorem nzrOk_of_run {Cf : CFun} {res : Exec.Trie (List Mode.Res)} {code : List OffsetInstruction}
    {r : Option FSt × FPend} (hd : Mode.pcsIncr Cf.frame.hints = true)
    (hr : qRunF Cf.frame (nzrQ Cf.frame res) code 0 Cf.frame.hints (some (entryF Cf.frame)) [] = some r) :
    nzrOk Cf res code = true := by
  unfold nzrOk
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  obtain ⟨S, hS', hok⟩ := qRunF_spec Cf.frame _ code 0 _ _ _ r hr i (List.mem_range.mp hi)
  have hpre : preF Cf.frame code i = some S := by
    rw [preF, ← frameRun_eq hd _ 0 Cf.frame.hints _ _ ⟨hd, fun _ hx ↦ hx, fun _ hx _ ↦ hx⟩]
    exact hS'
  rw [Nat.zero_add] at hok
  unfold nzrQ at hok
  rcases hn : Check.getF Cf.frame.nzr i with _ | os
  · rfl
  · rw [hn] at hok
    rw [retSt_eq, hpre, Option.bind_some]
    rcases hA : retStAt Cf.frame i S.1 S.2 with _ | A
    · rw [hA] at hok
      cases hok
    · rw [hA] at hok
      exact hok

theorem nzrOk_of_K {Cf : CFun} {res : Exec.Trie (List Mode.Res)} {C : List (List OffsetInstruction)}
    (h : nzrOkK Cf res C = true) : nzrOk Cf res C.flatten = true := by
  unfold nzrOkK at h
  simp only [FK.andK_eq, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨hd, r, hr⟩ := h
  rw [qRunC_eq Cf.frame _ _ _ (bhas_keys _) (FK.oracleBits _)] at hr
  exact nzrOk_of_run (Mode.pcsIncr_of_K hd) hr

/-! ## The frame runs' cells at a loop's tail call, one walk -/

/-- At offset `t`, the walk's state has the cells `N` (bits) written; nothing asked elsewhere. -/
noncomputable def tailQ (Fn : FFun) (t N : ℕ) (i : ℕ) (cur : Option FSt) (pend : FPend) : Bool :=
  Bool.rec (motive := fun _ ↦ Bool) true
    (Option.casesOn (motive := fun _ ↦ Bool) (retStAt Fn i cur pend) false fun A ↦ Bits.sub N A.w) (Nat.beq i t)

/-- `faTailOk` from a walk of the code checking the frame runs' cells at its tail call. -/
theorem faTailOk_of_run {Cf : CFun} {code : List OffsetInstruction} {r : Option FSt × FPend}
    (hd : Mode.pcsIncr Cf.frame.hints = true) (h2 : 2 ≤ code.length)
    (hr : qRunF Cf.frame (tailQ Cf.frame (Nat.sub code.length 2) (Bits.ofNats (runCells Cf.X Cf.fn.body))) code 0
      Cf.frame.hints (some (entryF Cf.frame)) [] = some r) : faTailOk Cf code = true := by
  unfold faTailOk
  obtain ⟨S, hS', hok⟩ := qRunF_spec Cf.frame _ code 0 _ _ _ r hr (code.length - 2) (by omega)
  have hpre : preF Cf.frame code (code.length - 2) = some S := by
    rw [preF, ← frameRun_eq hd _ 0 Cf.frame.hints _ _ ⟨hd, fun _ hx ↦ hx, fun _ hx _ ↦ hx⟩]
    exact hS'
  rw [Nat.zero_add] at hok
  have ht : Nat.beq (code.length - 2) (Nat.sub code.length 2) = true := Nat.beq_refl _
  unfold tailQ at hok
  rw [ht] at hok
  cases faTailL Cf
  · rfl
  simp only [Bool.not_true, Bool.false_or]
  rw [retSt_eq, hpre, Option.bind_some]
  rcases hA : retStAt Cf.frame (code.length - 2) S.1 S.2 with _ | A
  · rw [hA] at hok
    cases hok
  · rw [hA] at hok
    exact List.all_eq_true.mpr fun o ho ↦ Bits.has_of_sub hok (FK.has_ofNats_of_mem ho)

/-- **`faTailOk` for the kernel** (`faTailOk_of_K`): for a loop helper whose frame runs are asked at its tail call
(`faTailL`), the frame walk over the code's chunks `C`, its state at the tail call's `JUMP` (offset `len - 2`) with the frame runs' cells
written. -/
noncomputable def faTailK (Cf : CFun) (C : List (List OffsetInstruction)) : Bool :=
  !faTailL Cf || FK.andK (Nat.ble 2 Cf.frame.len) (FK.andK (Mode.pcsIncrK Cf.frame.hints)
    (FK.natF (FK.ofNatsR (runCells Cf.X Cf.fn.body)) fun N ↦ FK.natF (Nat.sub Cf.frame.len 2) fun t ↦
      (qRunC Cf.frame (FK.ofNatsR (Bits.keys Cf.frame.S)) (FK.ofNatsR Cf.frame.Ol) (tailQ Cf.frame t N) C 0
        Cf.frame.hints (some (entryF Cf.frame)) []).isSome))

theorem faTailOk_of_K {Cf : CFun} {C : List (List OffsetInstruction)} (hlen : Cf.frame.len = C.flatten.length)
    (h : faTailK Cf C = true) : faTailOk Cf C.flatten = true := by
  unfold faTailK at h
  cases hf : faTailL Cf
  · unfold faTailOk; rw [hf]; rfl
  simp only [hf, Bool.not_true, Bool.false_or, FK.andK_eq, FK.natF_eq, Bool.and_eq_true, Nat.ble_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨h2, hd, r, hr⟩ := h
  rw [hlen] at h2 hr
  rw [qRunC_eq Cf.frame _ _ _ (bhas_keys _) (FK.oracleBits _), FK.ofNatsR_eq] at hr
  exact faTailOk_of_run (Mode.pcsIncr_of_K hd) h2 hr


/-! ## The frame run cells at calls

`faCallOk` asks, at each `JUMP` through a call site's callee frame cell and at a loop helper's tail call, the walk's
state there to have the frame run cells at the call written (`facOffs`), a walk of the body for each. `facOffsF`
lists them from the body's frame runs (`faRuns`, by pointer number and first cell) gathered once. -/

/-- A statement's frame run, by its pointer's number and its first value's cell: a `frameAddr (V.n kp) (r :: rs)`. -/
noncomputable def faRunAt (X : Bridge.AlignCtx) : Stmt → List (ℕ × ℕ)
  | .atom (.frameAddr p (r :: _)) => bif p.path.isEmpty && Nat.beq p.tag 0 then [(p.idx, X.locAt r.idx)] else []
  | _ => []

/-- The body's frame runs (`faRunAt`). -/
noncomputable def faRuns (X : Bridge.AlignCtx) (body : List Stmt) : List (ℕ × ℕ) :=
  stmtsFold (fun s acc ↦ faRunAt X s ++ acc) body []

/-- `facOffs` from the body's frame runs `R`. -/
def facOffsF (R : List (ℕ × ℕ)) (fac : List (List ℕ × ℕ × ℕ)) (ks : List ℕ) : List ℕ :=
  fac.flatMap fun q ↦ bif q.1 == ks then
    R.filterMap (fun x ↦ bif Nat.beq x.1 q.2.1 then some (x.2 + q.2.2) else none) else []

theorem mem_foldr_app {α : Type} {f : Stmt → List α} {o : α} : ∀ {l : List Stmt},
    o ∈ l.foldr (fun s acc ↦ f s ++ acc) [] → ∃ s ∈ l, o ∈ f s
  | [], h => by simp at h
  | t :: l, h => by
    rw [List.foldr_cons, List.mem_append] at h
    rcases h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨s, hs, ho⟩ := mem_foldr_app h
      exact ⟨s, List.mem_cons_of_mem _ hs, ho⟩

theorem foldr_app_mem {α : Type} {f : Stmt → List α} {o : α} {s : Stmt} (ho : o ∈ f s) : ∀ {l : List Stmt},
    s ∈ l → o ∈ l.foldr (fun s acc ↦ f s ++ acc) []
  | t :: l, h => by
    rw [List.foldr_cons, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl ho
    · exact .inr (foldr_app_mem ho h)

theorem mem_facOffsF {X : Bridge.AlignCtx} {body : List Stmt} {fac : List (List ℕ × ℕ × ℕ)} {ks : List ℕ} {o : ℕ}
    (h : o ∈ facOffs X body fac ks) : o ∈ facOffsF (faRuns X body) fac ks := by
  rw [facOffs, stmtsFold_eq] at h
  obtain ⟨s, hs, ho⟩ := mem_foldr_app h
  cases s with
  | atom a =>
    cases a with
    | frameAddr p run =>
      cases run with
      | nil => simp [facAt] at ho
      | cons r rs =>
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp ho
        obtain ⟨hq, hc⟩ := List.mem_filter.mp hq'
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, List.isEmpty_iff] at hc
        obtain ⟨⟨⟨hk, hpath⟩, htag⟩, hidx⟩ := hc
        have hrun : (p.idx, X.locAt r.idx) ∈ faRuns X body := by
          rw [faRuns, stmtsFold_eq]
          exact foldr_app_mem (by simp [faRunAt, hpath, htag]) hs
        refine List.mem_flatMap.mpr ⟨q, hq, ?_⟩
        rw [hk, beq_self_eq_true, Bool.cond_true]
        exact List.mem_filterMap.mpr ⟨(p.idx, X.locAt r.idx), hrun, by simp [hidx]⟩
    | _ => simp [facAt] at ho
  | _ => simp [facAt] at ho

/-- `farOffs` from the body's frame runs `R`. -/
noncomputable def farOffsF (X : Bridge.AlignCtx) (R : List (ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (o : ℕ) : List ℕ :=
  far.flatMap fun q ↦ bif Nat.beq (X.locAt q.1) o then
    R.filterMap (fun x ↦ bif Nat.beq x.1 q.2.1 then some (x.2 + q.2.2) else none) else []

theorem mem_farOffsF {X : Bridge.AlignCtx} {body : List Stmt} {far : List (ℕ × ℕ × ℕ)} {o' o : ℕ}
    (h : o ∈ farOffs X body far o') : o ∈ farOffsF X (faRuns X body) far o' := by
  rw [farOffs, stmtsFold_eq] at h
  obtain ⟨s, hs, ho⟩ := mem_foldr_app h
  cases s with
  | atom a =>
    cases a with
    | frameAddr p run =>
      cases run with
      | nil => simp [farAt] at ho
      | cons r rs =>
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp ho
        obtain ⟨hq, hc⟩ := List.mem_filter.mp hq'
        simp only [Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff] at hc
        obtain ⟨⟨⟨hk, hpath⟩, htag⟩, hidx⟩ := hc
        have hrun : (p.idx, X.locAt r.idx) ∈ faRuns X body := by
          rw [faRuns, stmtsFold_eq]
          exact foldr_app_mem (by simp [faRunAt, hpath, htag]) hs
        refine List.mem_flatMap.mpr ⟨q, hq, ?_⟩
        rw [hk, Nat.beq_refl, Bool.cond_true]
        exact List.mem_filterMap.mpr ⟨(p.idx, X.locAt r.idx), hrun, by simp [hidx]⟩
    | _ => simp [farAt] at ho
  | _ => simp [farAt] at ho

/-- At offset `i`, the walk's state has the frame offsets `os` written. -/
noncomputable def offsQ (Fn : FFun) (os : List ℕ) (i : ℕ) (cur : Option FSt) (pend : FPend) : Bool :=
  os.isEmpty || retStOk Fn (fun A ↦ Bits.sub (FK.ofNatsR os) A.w) i cur pend

/-- **Offset `i`'s frame run cells at calls and reads**: at a `JUMP` through a call site's callee frame cell, its
values', at a loop helper's tail call `t` (`lp`), the tail call's values' `tks`, and at a `DEREF` of mode `cell`, the
reads' into its frame cell (`faCallOk`'s check of an offset). -/
noncomputable def callQ (Fn : FFun) (X : Bridge.AlignCtx) (R : List (ℕ × ℕ)) (fac : List (List ℕ × ℕ × ℕ))
    (far : List (ℕ × ℕ × ℕ)) (lp : Bool) (tks : List ℕ) (t : ℕ) (i : ℕ) (ins : OffsetInstruction) (cur : Option FSt)
    (pend : FPend) : Bool :=
  OffsetInstruction.casesOn (motive := fun _ ↦ Bool) ins (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true)
    (fun _ _ o m ↦ DerefMode.casesOn (motive := fun _ ↦ Bool) m (offsQ Fn (farOffsF X R far o) i cur pend) true true)
    (fun _ _ q ↦ (match Check.getF X.sites q with
      | some st => offsQ Fn (facOffsF R fac st.args) i cur pend
      | none => true) && (!(lp && Nat.beq i t) || offsQ Fn (facOffsF R fac tks) i cur pend))
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ true)

/-- `offsW` from `offsQ` at the walk's state before offset `i`, its offsets `os` among the checked `os'`. -/
theorem offsW_of_Q {Cf : CFun} {code : List OffsetInstruction} {i : ℕ} {S : Option FSt × FPend}
    (hpre : preF Cf.frame code i = some S) {os os' : List ℕ} (hsub : ∀ o ∈ os, o ∈ os')
    (h : offsQ Cf.frame os' i S.1 S.2 = true) : offsW Cf code i os = true := by
  unfold offsW
  cases he : os.isEmpty
  swap
  · rfl
  rw [Bool.false_or, retSt_eq, hpre, Option.bind_some]
  obtain ⟨o, ho⟩ : ∃ o, o ∈ os := by
    cases hl : os with
    | nil => rw [hl] at he; cases he
    | cons o _ => exact ⟨o, List.mem_cons_self⟩
  have hF : os'.isEmpty = false := by
    cases hl : os' with
    | nil => have := hsub o ho; rw [hl] at this; cases this
    | cons _ _ => rfl
  rw [offsQ, hF, Bool.false_or, retStOk] at h
  rcases hA : retStAt Cf.frame i S.1 S.2 with _ | A
  · rw [hA] at h; exact absurd h (by simp)
  · rw [hA] at h
    change Bits.sub (FK.ofNatsR _) A.w = true at h
    rw [FK.ofNatsR_eq] at h
    show os.all A.hasW = true
    exact List.all_eq_true.mpr fun o ho ↦ Bits.has_of_sub h (FK.has_ofNats_of_mem (hsub o ho))

/-! ## The frame walk and the core route's checks, one walk

`frameOkK`, `nzrOkK`, `faRetK` and `faTailK` each walk the code by the frame walk's step. `frameCoreK` walks it once,
checking at each offset, at the walk's state there, what the last three check (`coreQ`), and gives all four facts
(`frameCore_spec`). -/

/-- One offset of the walk: its check `Q` (of the offset, its instruction and the walk's state), then the frame walk's
step. -/
noncomputable def qiPassF (Fn : FFun) (Q : ℕ → OffsetInstruction → Option FSt → FPend → Bool)
    (ins : OffsetInstruction) (run : FK.FRun) : FK.FRun :=
  fun i c cur pend ↦ bif !Q i ins cur pend then none else passF Fn ins run i c cur pend

/-- **The frame walk checking `Q` at each offset**, over `code`. -/
noncomputable def qiRunF (Fn : FFun) (Q : ℕ → OffsetInstruction → Option FSt → FPend → Bool)
    (code : List OffsetInstruction) : FK.FRun :=
  List.rec (motive := fun _ ↦ FK.FRun) FK.endK (fun ins _ run ↦ qiPassF Fn Q ins run) code

/-- Where `qiRunF` goes through, the frame walk goes through to the same end, and a walk checking `Q'` where `Q`
implies it, and `retRunF` where `Q` implies its check at the returns. -/
theorem qiRunF_imp (Fn : FFun) (Q : ℕ → OffsetInstruction → Option FSt → FPend → Bool)
    (step : OffsetInstruction → FK.FRun → FK.FRun)
    (hstep : ∀ ins run i c cur pend, Q i ins cur pend = true → step ins run i c cur pend = passF Fn ins run i c cur pend) :
    ∀ (code : List OffsetInstruction) (i : ℕ) (c : FK.HC) (cur : Option FSt) (pend : FPend)
      (r : Option FSt × FPend), qiRunF Fn Q code i c cur pend = some r →
      List.rec (motive := fun _ ↦ FK.FRun) FK.endK (fun ins _ run ↦ step ins run) code i c cur pend = some r
  | [], _, _, _, _, _, h => h
  | ins :: code, i, c, cur, pend, r, h => by
    change (bif !Q i ins cur pend then none else passF Fn ins (qiRunF Fn Q code) i c cur pend) = some r at h
    have hq : Q i ins cur pend = true := by
      cases hb : Q i ins cur pend
      · rw [hb] at h; cases h
      · rfl
    rw [hq, Bool.not_true, Bool.cond_false, passF_bind] at h
    obtain ⟨p, hp, hr⟩ := Option.bind_eq_some_iff.mp h
    change step ins _ i c cur pend = some r
    rw [hstep ins _ i c cur pend hq, passF_bind, hp, Option.bind_some]
    exact qiRunF_imp Fn Q step hstep code (i + 1) _ p.1 p.2 r hr

/-- `qiPassF` for the kernel: the frame walk's step `FK.passK`, the stores and oracle as bits `sb`, `ob`. -/
noncomputable def qiPassK (Fn : FFun) (sb ob : ℕ) (Q : ℕ → OffsetInstruction → Option FSt → FPend → Bool)
    (ins : OffsetInstruction) (run : FK.FRun) : FK.FRun :=
  fun i c cur pend ↦ Bool.rec (motive := fun _ ↦ FK.FRes) none (FK.passK Fn sb ob ins run i c cur pend) (Q i ins cur pend)

/-- **`qiRunF` over the code's chunks, for the kernel.** -/
noncomputable def qiRunC (Fn : FFun) (sb ob : ℕ) (Q : ℕ → OffsetInstruction → Option FSt → FPend → Bool)
    (C : List (List OffsetInstruction)) : FK.FRun :=
  List.rec (motive := fun _ ↦ FK.FRun) FK.endK
    (fun ch _ rest ↦ List.rec (motive := fun _ ↦ FK.FRun) rest (fun ins _ run ↦ qiPassK Fn sb ob Q ins run) ch) C

theorem qiRecK_eq (Fn : FFun) (sb ob : ℕ) (Q : ℕ → OffsetInstruction → Option FSt → FPend → Bool)
    (hS : ∀ j, FK.bhas sb j = has Fn.S j) (hO : ∀ j, FK.bhas ob j = Bits.has Fn.Ob j) (run : FK.FRun) :
    ∀ ch : List OffsetInstruction,
    List.rec (motive := fun _ ↦ FK.FRun) run (fun ins _ r ↦ qiPassK Fn sb ob Q ins r) ch =
      List.rec (motive := fun _ ↦ FK.FRun) run (fun ins _ r ↦ qiPassF Fn Q ins r) ch
  | [] => rfl
  | ins :: ch => by
    show qiPassK Fn sb ob Q ins _ = qiPassF Fn Q ins _
    rw [qiRecK_eq Fn sb ob Q hS hO run ch]
    funext i c cur pend
    simp only [qiPassK, qiPassF, FK.passK_eq Fn sb ob ins _ i c cur pend hS hO]
    cases Q i ins cur pend <;> rfl

theorem qiRunC_eq (Fn : FFun) (sb ob : ℕ) (Q : ℕ → OffsetInstruction → Option FSt → FPend → Bool)
    (hS : ∀ j, FK.bhas sb j = has Fn.S j) (hO : ∀ j, FK.bhas ob j = Bits.has Fn.Ob j) :
    ∀ C : List (List OffsetInstruction), qiRunC Fn sb ob Q C = qiRunF Fn Q C.flatten
  | [] => rfl
  | ch :: C => by
    show List.rec (motive := fun _ ↦ FK.FRun) (qiRunC Fn sb ob Q C) (fun ins _ run ↦ qiPassK Fn sb ob Q ins run) ch =
      List.rec (motive := fun _ ↦ FK.FRun) FK.endK (fun ins _ run ↦ qiPassF Fn Q ins run) (ch ++ C.flatten)
    rw [retRec_append, qiRecK_eq Fn sb ob Q hS hO, qiRunC_eq Fn sb ob Q hS hO C]
    rfl

theorem qiRunF_spec (Fn : FFun) (Q : ℕ → OffsetInstruction → Option FSt → FPend → Bool) :
    ∀ (code : List OffsetInstruction) (i : ℕ) (c : FK.HC) (cur : Option FSt) (pend : FPend)
      (r : Option FSt × FPend), qiRunF Fn Q code i c cur pend = some r →
    ∀ j ins, code[j]? = some ins → ∃ S, frameRun Fn (code.take j) i c cur pend = some S ∧ Q (i + j) ins S.1 S.2 = true
  | [], _, _, _, _, _, _, j, ins, hj => by simp at hj
  | ins0 :: code, i, c, cur, pend, r, h, j, ins, hj => by
    change (bif !Q i ins0 cur pend then none else passF Fn ins0 (qiRunF Fn Q code) i c cur pend) = some r at h
    have hq : Q i ins0 cur pend = true := by
      cases hb : Q i ins0 cur pend
      · rw [hb] at h; cases h
      · rfl
    rw [hq, Bool.not_true, Bool.cond_false, passF_bind] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨(cur, pend), rfl, by rwa [Nat.add_zero]⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      obtain ⟨p, hp, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨S, hS, hok⟩ := qiRunF_spec Fn Q code (i + 1) _ p.1 p.2 r hr j ins hj
      refine ⟨S, ?_, by rwa [show i + (j + 1) = i + 1 + j by omega]⟩
      change passF Fn ins0 (frameRun Fn (code.take j)) i c cur pend = some S
      rw [passF_bind, hp, Option.bind_some]
      exact hS

/-- `faCallOk` from a walk of the code checking `callQ` at each offset. -/
theorem faCallOk_of_run {Cf : CFun} {code : List OffsetInstruction} {r : Option FSt × FPend}
    (hd : Mode.pcsIncr Cf.frame.hints = true) (hdom : facDomL Cf.H.fac Cf.H.far [] Cf.fn.body = true)
    (hr : qiRunF Cf.frame (callQ Cf.frame Cf.X (faRuns Cf.X Cf.fn.body) Cf.H.fac Cf.H.far Cf.fn.loop
      ((tailArgs Cf.fn.body).map V.idx) (Nat.sub code.length 2)) code 0 Cf.frame.hints (some (entryF Cf.frame)) [] =
      some r) : faCallOk Cf code = true := by
  unfold faCallOk
  rw [hdom, Bool.true_and]
  refine Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun i hi ↦ ?_))
  rw [List.mem_range] at hi
  obtain ⟨ins, hins⟩ : ∃ ins, code[i]? = some ins := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨S, hS', hq⟩ := qiRunF_spec Cf.frame _ code 0 _ _ _ r hr i ins hins
  have hpre : preF Cf.frame code i = some S := by
    rw [preF, ← frameRun_eq hd _ 0 Cf.frame.hints _ _ ⟨hd, fun _ hx ↦ hx, fun _ hx _ ↦ hx⟩]
    exact hS'
  rw [Nat.zero_add] at hq
  rw [hins]
  cases ins with
  | jump oc od q =>
    simp only [callQ, Bool.and_eq_true] at hq
    simp only [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · cases hst : Check.getF Cf.X.sites q with
      | none => rfl
      | some st =>
        rw [hst] at hq
        exact offsW_of_Q hpre (fun _ ↦ mem_facOffsF) hq.1
    · cases hl : (Cf.fn.loop && Nat.beq i (code.length - 2))
      · rfl
      · have hl' : (Cf.fn.loop && Nat.beq i (Nat.sub code.length 2)) = true := hl
        rw [hl', Bool.not_true, Bool.false_or] at hq
        rw [Bool.not_true, Bool.false_or]
        exact offsW_of_Q hpre (fun _ ↦ mem_facOffsF) hq.2
  | deref a o c m =>
    cases m with
    | cell => exact offsW_of_Q hpre (fun _ ↦ mem_farOffsF) hq
    | pc => rfl
    | fp => rfl
  | _ => rfl

/-- **`faCallOk` for the kernel** (`faCallOk_of_K`): where the certificate names frame run cells at calls or reads, each
before its calls and reads in the body (`facDomL`) and the frame walk over the code's chunks `C` checking them at each
call's `JUMP` and read's `DEREF` (`callQ`). -/
noncomputable def faCallK (Cf : CFun) (C : List (List OffsetInstruction)) : Bool :=
  Cf.H.fac.isEmpty && Cf.H.far.isEmpty || FK.andK (facDomL Cf.H.fac Cf.H.far [] Cf.fn.body)
    (FK.andK (Mode.pcsIncrK Cf.frame.hints) (FK.natF (Nat.sub Cf.frame.len 2) fun t ↦
      (qiRunC Cf.frame (FK.ofNatsR (Bits.keys Cf.frame.S)) (FK.ofNatsR Cf.frame.Ol)
        (callQ Cf.frame Cf.X (faRuns Cf.X Cf.fn.body) Cf.H.fac Cf.H.far Cf.fn.loop ((tailArgs Cf.fn.body).map V.idx) t)
        C 0 Cf.frame.hints (some (entryF Cf.frame)) []).isSome))

theorem faCallOk_of_K {Cf : CFun} {C : List (List OffsetInstruction)} (hlen : Cf.frame.len = C.flatten.length)
    (h : faCallK Cf C = true) : faCallOk Cf C.flatten = true := by
  unfold faCallK at h
  cases hf : (Cf.H.fac.isEmpty && Cf.H.far.isEmpty)
  · rw [hf, Bool.false_or] at h
    simp only [FK.andK_eq, FK.natF_eq, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨hdom, hd, r, hr⟩ := h
    rw [qiRunC_eq Cf.frame _ _ _ (bhas_keys _) (FK.oracleBits _), hlen] at hr
    exact faCallOk_of_run (Mode.pcsIncr_of_K hd) hdom hr
  · unfold faCallOk
    rw [hf]
    rfl

/-- **Offset `i`'s core-route checks**, its instruction `ins`, at the walk's state: its residual divisors (`nzrQ`), at a
return the cells `N` where `fr` (`faRetK`'s), at the tail call `t` the cells `M` where `ft` (`faTailK`'s), and the
frame run cells at calls where `fc` (`callQ`). -/
noncomputable def coreQ (Fn : FFun) (res : Exec.Trie (List Mode.Res)) (fr : Bool) (N : ℕ) (ft : Bool) (t M : ℕ)
    (fc : Bool) (X : Bridge.AlignCtx) (R : List (ℕ × ℕ)) (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ))
    (lp : Bool) (tks : List ℕ) (i : ℕ) (ins : OffsetInstruction) (cur : Option FSt) (pend : FPend) : Bool :=
  nzrQ Fn res i cur pend && (!fr || !isRetJ ins || retStOk Fn (fun A ↦ Bits.sub N A.w) i cur pend) &&
    (!ft || tailQ Fn t M i cur pend) && (!fc || callQ Fn X R fac far lp tks t i ins cur pend)

/-- `k b`, `b` evaluated first. -/
def boolF {β : Type} (b : Bool) (k : Bool → β) : β := Bool.rec (motive := fun _ ↦ β) (k false) (k true) b

theorem boolF_eq {β : Type} (b : Bool) (k : Bool → β) : boolF b k = k b := by cases b <;> rfl

/-- The walk's end: no path falling through and nothing pending. -/
def endOk (o : Option (Option FSt × FPend)) : Bool :=
  match o with
  | some (none, []) => true
  | _ => false

/-- **The frame walk and the core route's checks of a function, in one walk** (`frameCore_spec`): `frameOkK`, the
stores' keys `Sl`, its walk checking `coreQ` at each offset, the cells and flags evaluated first. -/
noncomputable def frameCoreK (Cf : CFun) (Sl : List ℕ) (res : Exec.Trie (List Mode.Res))
    (C : List (List OffsetInstruction)) : Bool :=
  FK.andK (Mode.pcsIncrK Cf.frame.hints) (FK.andK (FK.keysOk Sl) (FK.andK (FK.keysOk Cf.frame.Ol)
    (FK.andK (envOk Cf.frame) (FK.andK (armsOk Cf.frame)
      (boolF (faNeedK Cf) fun fr ↦ boolF (faTailL Cf) fun ft ↦ boolF (!(Cf.H.fac.isEmpty && Cf.H.far.isEmpty)) fun fc ↦
        FK.andK (!ft || Nat.ble 2 Cf.frame.len) (FK.andK (!fc || facDomL Cf.H.fac Cf.H.far [] Cf.fn.body)
          (FK.natF (Bool.rec (motive := fun _ ↦ ℕ) 0 (FK.ofNatsR (needL Cf.X Cf.fn.body Cf.H.fas)) fr) fun N ↦
            FK.natF (Bool.rec (motive := fun _ ↦ ℕ) 0 (FK.ofNatsR (runCells Cf.X Cf.fn.body)) ft) fun M ↦
              FK.natF (Nat.sub Cf.frame.len 2) fun t ↦
                endOk (qiRunC Cf.frame (FK.ofNatsR Sl) (FK.ofNatsR Cf.frame.Ol)
                  (coreQ Cf.frame res fr N ft t M fc Cf.X (faRuns Cf.X Cf.fn.body) Cf.H.fac Cf.H.far Cf.fn.loop
                    ((tailArgs Cf.fn.body).map V.idx)) C 0
                  Cf.frame.hints (some (entryF Cf.frame)) []))))))))

theorem coreQ_parts {Fn : FFun} {res : Exec.Trie (List Mode.Res)} {fr : Bool} {N : ℕ} {ft : Bool} {t M i : ℕ}
    {fc : Bool} {X : Bridge.AlignCtx} {R : List (ℕ × ℕ)} {fac : List (List ℕ × ℕ × ℕ)} {far : List (ℕ × ℕ × ℕ)}
    {lp : Bool} {tks : List ℕ} {ins : OffsetInstruction} {cur : Option FSt} {pend : FPend}
    (h : coreQ Fn res fr N ft t M fc X R fac far lp tks i ins cur pend = true) :
    nzrQ Fn res i cur pend = true ∧ (!fr || !isRetJ ins || retStOk Fn (fun A ↦ Bits.sub N A.w) i cur pend) = true ∧
      (!ft || tailQ Fn t M i cur pend) = true ∧ (!fc || callQ Fn X R fac far lp tks t i ins cur pend) = true := by
  unfold coreQ at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **`frameCoreK`'s facts**: the frame walk accepts the code, the residual divisors, the frame run cells at the
returns and, where the code is the frame walk's length, at the tail call. -/
theorem frameCore_spec {Cf : CFun} {Sl : List ℕ} {res : Exec.Trie (List Mode.Res)} {C : List (List OffsetInstruction)}
    (hS : Cf.frame.S = offsT Sl) (hO : Cf.frame.O = offsT Cf.frame.Ol) (h : frameCoreK Cf Sl res C = true) :
    frameOk Cf.frame C.flatten = true ∧ nzrOk Cf res C.flatten = true ∧ faRetOk Cf C.flatten = true ∧
      (Cf.frame.len = C.flatten.length → faTailOk Cf C.flatten = true) ∧
      (Cf.frame.len = C.flatten.length → faCallOk Cf C.flatten = true) := by
  unfold frameCoreK at h
  simp only [FK.andK_eq, boolF_eq, FK.natF_eq, Bool.and_eq_true] at h
  obtain ⟨hd, hks, hko, he, ha, h2, hdom, hr⟩ := h
  have hd := Mode.pcsIncr_of_K hd
  rw [qiRunC_eq Cf.frame _ _ _ (FK.storesOk hS hks) (FK.oracleBits _)] at hr
  generalize hq : qiRunF Cf.frame _ C.flatten 0 Cf.frame.hints (some (entryF Cf.frame)) [] = o at hr
  obtain ⟨r, rfl⟩ : ∃ r, o = some r := by
    cases o with
    | none => cases hr
    | some r => exact ⟨r, rfl⟩
  -- the frame walk alone
  have hf := qiRunF_imp Cf.frame _ (passF Cf.frame) (fun _ _ _ _ _ _ _ ↦ rfl) _ _ _ _ _ _ hq
  refine ⟨?_, ?_, ?_, fun hlen ↦ ?_, fun hlen ↦ ?_⟩
  · simp only [frameOk, Bool.and_eq_true]
    refine ⟨⟨⟨FK.oracleChk_of_offsT' hO hko, he⟩, ha⟩, ?_⟩
    change frameRun Cf.frame C.flatten 0 _ _ _ = _ at hf
    rw [hf]
    exact hr
  · refine nzrOk_of_run hd (qiRunF_imp Cf.frame _ _ (fun ins run i c cur pend hq ↦ ?_) _ _ _ _ _ _ hq)
    show (bif !nzrQ Cf.frame res i cur pend then none else passF Cf.frame ins run i c cur pend) = _
    rw [(coreQ_parts hq).1]
    rfl
  · cases hfr : faNeed Cf
    · unfold faRetOk; rw [hfr]; rfl
    rw [← faNeedK_eq] at hfr
    rw [hfr] at hq
    refine faRetOk_of_run hd (qiRunF_imp Cf.frame _ _ (fun ins run i c cur pend hq ↦ ?_) _ _ _ _ _ _ hq)
    have hr := (coreQ_parts hq).2.1
    rw [FK.ofNatsR_eq] at hr
    show (bif isRetJ ins && !retStOk Cf.frame _ i cur pend then none else passF Cf.frame ins run i c cur pend) = _
    cases hR : isRetJ ins
    · rfl
    · rw [hR] at hr
      change retStOk _ _ i cur pend = true at hr
      rw [hr]
      rfl
  · cases hft : faTailL Cf
    · unfold faTailOk; rw [hft]; rfl
    rw [hft] at hq h2
    change Nat.ble 2 Cf.frame.len = true at h2
    rw [Nat.ble_eq, hlen] at h2
    rw [hlen] at hq
    refine faTailOk_of_run hd h2 (qiRunF_imp Cf.frame _ _ (fun ins run i c cur pend hq ↦ ?_) _ _ _ _ _ _ hq)
    have ht := (coreQ_parts hq).2.2.1
    rw [FK.ofNatsR_eq] at ht
    change tailQ _ _ _ i cur pend = true at ht
    show (bif !tailQ Cf.frame _ _ i cur pend then none else passF Cf.frame ins run i c cur pend) = _
    rw [ht]
    rfl
  · cases hfc : (Cf.H.fac.isEmpty && Cf.H.far.isEmpty)
    · rw [hfc] at hq hdom
      simp only [Bool.not_false, Bool.not_true, Bool.false_or] at hdom
      rw [hlen] at hq
      refine faCallOk_of_run hd hdom (qiRunF_imp Cf.frame _ _ (fun ins run i c cur pend hq ↦ ?_) _ _ _ _ _ _ hq)
      have hc := (coreQ_parts hq).2.2.2
      simp only [Bool.not_false, Bool.not_true, Bool.false_or] at hc
      show (bif !callQ Cf.frame _ _ _ _ _ _ _ i ins cur pend then none else passF Cf.frame ins run i c cur pend) = _
      rw [hc]
      rfl
    · unfold faCallOk
      rw [hfc]
      rfl
end

end LeanVM.Guest.CoreMode
