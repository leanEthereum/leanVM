/-
  LeanVM.Guest.CoreMode.FaRetK

  `faRetOk` for the kernel (`faRetK`): one walk of the code by the frame walk's step, checking at each return that the
  walk's state there has the cells the body's frame runs need written. Likewise the residual divisors (`nzrOkK`) and
  the frame runs' cells at a loop's tail call (`faTailK`).
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.FrameKEq
public import LeanVM.Guest.TrieFacts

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
    (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ od of ↦ Nat.beq od 0 && Nat.beq of 1)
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
  !faNeedK Cf || FK.andK (FK.pcsIncrK Cf.frame.hints)
    (FK.natF (FK.ofNatsR (needL Cf.X Cf.fn.body Cf.H.fas)) fun N ↦
      (retRunC Cf.frame (FK.ofNatsR (Bits.keys Cf.frame.S)) (FK.ofNatsR Cf.frame.Ol) N C 0 Cf.frame.hints
        (some (entryF Cf.frame)) []).isSome)

theorem faRetOk_of_K {Cf : CFun} {C : List (List OffsetInstruction)} (h : faRetK Cf C = true) :
    faRetOk Cf C.flatten = true := by
  unfold faRetOk
  unfold faRetK at h
  rw [faNeedK_eq] at h
  cases hf : faNeed Cf
  · rfl
  simp only [hf, Bool.not_true, Bool.false_or, FK.andK_eq, FK.natF_eq, Bool.and_eq_true,
    Option.isSome_iff_exists] at h
  obtain ⟨hd, r, hr⟩ := h
  have hd := FK.pcsIncr_of_K hd
  rw [retRunC_eq Cf.frame _ _ _ (bhas_keys _) (FK.oracleBits _), FK.ofNatsR_eq] at hr
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range]
  intro i _
  split
  · rename_i a hc
    obtain ⟨S, hS', hok⟩ := retRunF_spec Cf.frame _ C.flatten 0 _ _ _ r hr i a hc
    have hpre : preF Cf.frame C.flatten i = some S := by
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
  FK.andK (FK.pcsIncrK Cf.frame.hints)
    (qRunC Cf.frame (FK.ofNatsR (Bits.keys Cf.frame.S)) (FK.ofNatsR Cf.frame.Ol) (nzrQ Cf.frame res) C 0
      Cf.frame.hints (some (entryF Cf.frame)) []).isSome

theorem nzrOk_of_K {Cf : CFun} {res : Exec.Trie (List Mode.Res)} {C : List (List OffsetInstruction)}
    (h : nzrOkK Cf res C = true) : nzrOk Cf res C.flatten = true := by
  unfold nzrOkK at h
  simp only [FK.andK_eq, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨hd, r, hr⟩ := h
  have hd := FK.pcsIncr_of_K hd
  rw [qRunC_eq Cf.frame _ _ _ (bhas_keys _) (FK.oracleBits _)] at hr
  unfold nzrOk
  refine List.all_eq_true.mpr fun i hi ↦ ?_
  obtain ⟨S, hS', hok⟩ := qRunF_spec Cf.frame _ C.flatten 0 _ _ _ r hr i (List.mem_range.mp hi)
  have hpre : preF Cf.frame C.flatten i = some S := by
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

/-! ## The frame runs' cells at a loop's tail call, one walk -/

/-- At offset `t`, the walk's state has the cells `N` (bits) written; nothing asked elsewhere. -/
noncomputable def tailQ (Fn : FFun) (t N : ℕ) (i : ℕ) (cur : Option FSt) (pend : FPend) : Bool :=
  Bool.rec (motive := fun _ ↦ Bool) true
    (Option.casesOn (motive := fun _ ↦ Bool) (retStAt Fn i cur pend) false fun A ↦ Bits.sub N A.w) (Nat.beq i t)

/-- **`faTailOk` for the kernel** (`faTailOk_of_K`): for a semantic contract over frame runs (`faTail`), the frame walk
over the code's chunks `C`, its state at the tail call's `JUMP` (offset `len - 2`) with the frame runs' cells
written. -/
noncomputable def faTailK (Cf : CFun) (C : List (List OffsetInstruction)) : Bool :=
  !faTail Cf || FK.andK (Nat.ble 2 Cf.frame.len) (FK.andK (FK.pcsIncrK Cf.frame.hints)
    (FK.natF (FK.ofNatsR (runCells Cf.X Cf.fn.body)) fun N ↦ FK.natF (Nat.sub Cf.frame.len 2) fun t ↦
      (qRunC Cf.frame (FK.ofNatsR (Bits.keys Cf.frame.S)) (FK.ofNatsR Cf.frame.Ol) (tailQ Cf.frame t N) C 0
        Cf.frame.hints (some (entryF Cf.frame)) []).isSome))

theorem faTailOk_of_K {Cf : CFun} {C : List (List OffsetInstruction)} (hlen : Cf.frame.len = C.flatten.length)
    (h : faTailK Cf C = true) : faTailOk Cf C.flatten = true := by
  unfold faTailOk
  unfold faTailK at h
  cases hf : faTail Cf
  · rfl
  simp only [hf, Bool.not_true, Bool.false_or, FK.andK_eq, FK.natF_eq, Bool.and_eq_true, Nat.ble_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨h2, hd, r, hr⟩ := h
  have hd := FK.pcsIncr_of_K hd
  rw [hlen] at h2 hr
  rw [qRunC_eq Cf.frame _ _ _ (bhas_keys _) (FK.oracleBits _), FK.ofNatsR_eq] at hr
  obtain ⟨S, hS', hok⟩ := qRunF_spec Cf.frame _ C.flatten 0 _ _ _ r hr (C.flatten.length - 2) (by omega)
  have hpre : preF Cf.frame C.flatten (C.flatten.length - 2) = some S := by
    rw [preF, ← frameRun_eq hd _ 0 Cf.frame.hints _ _ ⟨hd, fun _ hx ↦ hx, fun _ hx _ ↦ hx⟩]
    exact hS'
  rw [Nat.zero_add] at hok
  have ht : Nat.beq (C.flatten.length - 2) (Nat.sub C.flatten.length 2) = true := Nat.beq_refl _
  unfold tailQ at hok
  rw [ht] at hok
  simp only [Bool.not_true, Bool.false_or]
  rw [retSt_eq, hpre, Option.bind_some]
  rcases hA : retStAt Cf.frame (C.flatten.length - 2) S.1 S.2 with _ | A
  · rw [hA] at hok
    cases hok
  · rw [hA] at hok
    exact List.all_eq_true.mpr fun o ho ↦ Bits.has_of_sub hok (FK.has_ofNats_of_mem ho)

end

end LeanVM.Guest.CoreMode
