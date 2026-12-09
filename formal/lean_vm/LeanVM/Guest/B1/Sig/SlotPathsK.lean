/-
  LeanVM.Guest.B1.Sig.SlotPathsK

  The slots' checks of a table of paths, on the recursors and reading the table by parts.
-/

module

public import LeanVM.Guest.B1.Sig.SlotPaths
public import LeanVM.Guest.Located.AtomPc

/-!
# The tables' checks for the kernel

`xPathsOk` and `spPathsOk` walk the statements by structural recursion and read each slot's entries
by dropping the table's prefix. `xPathsOkK`, `spPathsOkK` are the same checks on the recursors
(`nthPosK`, `topOkLK`, `segOkK`, `famOkK`, each equal to its structural form), the table in parts of
`512` entries, each slot's entries read by their slice (`segK`, checked by `readOk`), in pieces of
ranges of slots (`xChainsK_split` and the like) the kernel checks apart. `xPathsOk_of_K`,
`spPathsOk_of_K`: a passing table passes the original checks.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.CoreMode (dropK takeK lenK sliceK sliceOkK dropK_eq takeK_eq lenK_eq sliceK_eq sliceOkK_eq)

@[expose] public section

/-! ## The recursors' forms -/

/-- `Stmt.noRet` on the recursor. -/
noncomputable def noRetK : Stmt → Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Stmt.noRetList` on the recursor. -/
noncomputable def noRetLK : List Stmt → Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Stmt.noRetArms` on the recursor. -/
noncomputable def noRetAK : List (List Stmt) → Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ hz hn ↦ hz && hn) (fun _ _ ha ↦ ha) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ hs hss ↦ hs && hss) true (fun _ _ ha has ↦ ha && has)

/-- `Located.topOk` on the recursors. -/
noncomputable def topOkSK (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
    (fun a ↦ Atom.casesOn (motive := fun _ ↦ Bool) a (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ false) (fun _ ↦ true) (fun _ _ ↦ true))
    (fun _ z n ↦ noRetLK z && noRetLK n) (fun _ arms ↦ noRetAK arms) (fun _ _ _ ↦ true) (fun _ _ _ ↦ false)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false)

/-- `Located.topOkL` on the recursor. -/
noncomputable def topOkLK (ss : List Stmt) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun s _ r ↦ topOkSK s && r) ss

/-- `nthPos` on the recursors. -/
noncomputable def nthPosK {α : Type} (p : α → Bool) (l : List α) : ℕ → ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0)
    (fun a _ r n ↦ cond (p a) (Nat.casesOn (motive := fun _ ↦ ℕ) n 0 fun m ↦ Nat.succ (r m)) (Nat.succ (r n))) l

variable {α : Type} [DecidableEq α]

/-- `segOk` on the recursors. -/
noncomputable def segOkK (t : ℕ) (n : ℕ → Option ℕ) (wrap : Located.AtomPath → α) (arms : List (List Stmt)) :
    ℕ → List (Option α) → Bool :=
  List.rec (motive := fun _ ↦ ℕ → List (Option α) → Bool) (fun _ _ ↦ true)
    (fun a _ r k tbl ↦
      Option.casesOn (motive := fun _ ↦ Bool) (n k) true
          (fun m ↦ tbl.head? == some (some (wrap ⟨t, k, nthPosK stmtKey a m⟩)) &&
            topOkLK (takeK a (nthPosK stmtKey a m))) &&
        r (k + 1) tbl.tail) arms

/-- `famOk` on the recursors. -/
noncomputable def famOkK (ss : List Stmt) (off N B : ℕ) (n : ℕ → Option ℕ) (wrap : Located.AtomPath → α)
    (tbl : List (Option α)) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) (Located.nthK ss (nthPosK stmtKey ss N)) false fun s ↦
    Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (fun _ ↦ false) (fun _ _ _ ↦ false)
      (fun _ arms ↦ (lenK arms 0 == B) && Nat.blt (lenK arms 0) 4294967296 &&
        segOkK (off + nthPosK stmtKey ss N) n wrap arms 0 tbl)
      (fun _ _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ ↦ false)

/-- Entries `b` to `b + B - 1` of a table in parts of `C` entries, by their slice. -/
noncomputable def segK {β : Type} (L : List (List β)) (C b B : ℕ) : List β :=
  sliceK L (Located.cutAt C b) (Located.cutAt C (b + B))

/-- The slice of entries `b` to `b + B - 1` is `B` long. -/
noncomputable def readOk {β : Type} (L : List (List β)) (C b B : ℕ) : Bool :=
  sliceOkK L (Located.cutAt C b) (Located.cutAt C (b + B)) && Nat.beq (lenK (segK L C b B) 0) B

/-- `xSeg` on the recursors. -/
noncomputable def xSegK : List Stmt := takeK (dropK Fn.«main_loop2».core.body xPP) (xEndPos - xPP)

/-- `sphSeg` on the recursors. -/
noncomputable def sphSegK : List Stmt := takeK (dropK Fn.«main_loop3».core.body sphPP) (sphEndPos - sphPP)

end

public section

theorem noRetK_eq : ∀ s : Stmt, noRetK s = s.noRet :=
  Stmt.rec (motive_1 := fun s ↦ noRetK s = s.noRet) (motive_2 := fun ss ↦ noRetLK ss = Stmt.noRetList ss)
    (motive_3 := fun as ↦ noRetAK as = Stmt.noRetArms as)
    (fun _ ↦ rfl)
    (fun _ z n hz hn ↦ by show (noRetLK z && noRetLK n) = _; rw [hz, hn, Stmt.noRet])
    (fun _ arms ha ↦ by show noRetAK arms = _; rw [ha, Stmt.noRet])
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ ↦ rfl) rfl
    (fun s ss hs hss ↦ by show (noRetK s && noRetLK ss) = _; rw [hs, hss, Stmt.noRetList])
    rfl
    (fun a as ha has ↦ by show (noRetLK a && noRetAK as) = _; rw [ha, has, Stmt.noRetArms])

theorem noRetLK_eq : ∀ ss : List Stmt, noRetLK ss = Stmt.noRetList ss
  | [] => rfl
  | s :: ss => by
    show (noRetK s && noRetLK ss) = _
    rw [noRetK_eq, noRetLK_eq ss, Stmt.noRetList]

theorem noRetAK_eq : ∀ as : List (List Stmt), noRetAK as = Stmt.noRetArms as
  | [] => rfl
  | a :: as => by
    show (noRetLK a && noRetAK as) = _
    rw [noRetLK_eq, noRetAK_eq as, Stmt.noRetArms]

theorem topOkSK_eq (s : Stmt) : topOkSK s = Located.topOk s := by
  rcases s with a | ⟨_, z, n⟩ | ⟨_, arms⟩ | _ | _ | _ | _
  · cases a <;> rfl
  · show (noRetLK z && noRetLK n) = _
    rw [noRetLK_eq, noRetLK_eq]; rfl
  · show noRetAK arms = _
    rw [noRetAK_eq]; rfl
  all_goals rfl

theorem topOkLK_eq : ∀ ss : List Stmt, topOkLK ss = Located.topOkL ss
  | [] => rfl
  | s :: ss => by
    show (topOkSK s && topOkLK ss) = _
    rw [topOkSK_eq, topOkLK_eq ss]
    simp only [Located.topOkL, List.all_cons]

theorem nthPosK_eq {α : Type} (p : α → Bool) : ∀ (l : List α) (n : ℕ), nthPosK p l n = nthPos p l n
  | [], _ => rfl
  | a :: l, n => by
    show cond (p a) (Nat.casesOn (motive := fun _ ↦ ℕ) n 0 fun m ↦ Nat.succ (nthPosK p l m))
      (Nat.succ (nthPosK p l n)) = _
    rw [nthPos]
    cases hp : p a <;> cases n <;> simp [nthPosK_eq p l]

variable {α : Type} [DecidableEq α]

theorem segOkK_eq (t : ℕ) (n : ℕ → Option ℕ) (wrap : Located.AtomPath → α) :
    ∀ (arms : List (List Stmt)) (k : ℕ) (tbl : List (Option α)), segOkK t n wrap arms k tbl = segOk t n wrap arms k tbl
  | [], _, _ => rfl
  | a :: as, k, tbl => by
    show (Option.casesOn (motive := fun _ ↦ Bool) (n k) true
          (fun m ↦ tbl.head? == some (some (wrap ⟨t, k, nthPosK stmtKey a m⟩)) &&
            topOkLK (takeK a (nthPosK stmtKey a m))) && segOkK t n wrap as (k + 1) tbl.tail) = _
    rw [segOkK_eq t n wrap as, segOk]
    rcases n k with _ | m
    · rfl
    · simp only [nthPosK_eq, topOkLK_eq, takeK_eq]

theorem famOkK_eq (ss : List Stmt) (off N B : ℕ) (n : ℕ → Option ℕ) (wrap : Located.AtomPath → α)
    (tbl : List (Option α)) : famOkK ss off N B n wrap tbl = famOk ss off N B n wrap tbl := by
  unfold famOkK famOk
  rw [Located.nthK_eq, nthPosK_eq]
  rcases ss[nthPos stmtKey ss N]? with _ | s
  · rfl
  · rcases s with _ | _ | ⟨_, arms⟩ | _ | _ | _ | _
    all_goals try rfl
    show ((lenK arms 0 == B) && Nat.blt (lenK arms 0) 4294967296 &&
      segOkK (off + nthPos stmtKey ss N) n wrap arms 0 tbl) = _
    rw [lenK_eq, Nat.add_zero, segOkK_eq]

theorem xSegK_eq : xSegK = xSeg := (takeK_eq _ _).trans (congrArg (List.take _) (dropK_eq _ _))

theorem sphSegK_eq : sphSegK = sphSeg := (takeK_eq _ _).trans (congrArg (List.take _) (dropK_eq _ _))

/-- **A slice read is the table's entries.** -/
theorem segK_of_read {β : Type} {L : List (List β)} {C b B : ℕ} (hC : 0 < C) (hp : Located.partsOk C L = true)
    (h : readOk L C b B = true) : segK L C b B = (L.flatten.drop b).take B := by
  simp only [readOk, Bool.and_eq_true, Nat.beq_eq, sliceOkK_eq, lenK_eq, Nat.add_zero] at h
  simp only [segK, sliceK_eq] at h ⊢
  exact Located.slice_cutAt hC hp h.1 h.2

end

/-! ## The tables' checks -/

@[expose] public section

/-- leanXMSS's walk to the end of the check, and its randomizer's entry. -/
noncomputable def xHeadK (L : List (List (Option Located.AtomPath))) : Bool :=
  topOkLK (takeK (coreOf fn_idx% «main_loop2»).body 167) &&
    (readOk L 512 0 1 && topOk xSeg 8 1 id (segK L 512 0 1).head?) && decide (8 + nthPos stmtKey xSeg 1 ≤ 167)

/-- leanXMSS's nodes `a` to `a + n - 1`, their arms. -/
noncomputable def xSibsK (L : List (List (Option Located.AtomPath))) (a n : ℕ) : Bool :=
  (List.range' a n).all fun z => (readOk L 512 (1 + 256 * z) 256 &&
    famOkK xSegK 8 (30 + z / 8) 256 (fun _ => some (z % 8)) id (segK L 512 (1 + 256 * z) 256)) &&
    Nat.ble (8 + nthPosK stmtKey xSegK (30 + z / 8)) 167

/-- leanXMSS's chains `a` to `a + n - 1`, their arms. -/
noncomputable def xChainsK (L : List (List (Option Located.AtomPath))) (a n : ℕ) : Bool :=
  (List.range' a n).all fun i => (readOk L 512 (8193 + 256 * i) 256 &&
    famOkK xSegK 8 (2 + i / 4) 256 (fun k => if byteDigit k (i % 4) = 3 then none else some (xChainN k (i % 4))) id
      (segK L 512 (8193 + 256 * i) 256)) &&
    Nat.ble (8 + nthPosK stmtKey xSegK (2 + i / 4)) 167

/-- **`xPathsOk` for the kernel**, the table in parts of `512` entries. -/
noncomputable def xPathsOkK (L : List (List (Option Located.AtomPath))) : Bool :=
  xHeadK L && xSibsK L 0 32 && xChainsK L 0 72

/-- leanSPHINCS's walks to the ends of the checks. -/
noncomputable def spHeadK : Bool :=
  topOkLK (takeK (coreOf fn_idx% «main_loop3»).body (9 + lenK sphSegK 0)) &&
    topOkLK (takeK (coreOf fn_idx% «sp_layer»).body (lenK Fn.«sp_layer».core.body 0 - 1))

/-- leanSPHINCS's FORS trees `a` to `a + n - 1`, their values' arms. -/
noncomputable def spForsK (L : List (List (Option (FnId × Located.AtomPath)))) (a n : ℕ) : Bool :=
  (List.range' a n).all fun ch =>
    (readOk L 512 (spArms * ch) spArms &&
      famOkK sphSegK 9 (3 + (2 * ch + 0)) spArms (fun _ => some 0) w3 (segK L 512 (spArms * ch) spArms)) &&
    Nat.ble (9 + nthPosK stmtKey sphSegK (3 + (2 * ch + 0))) (9 + lenK sphSegK 0) &&
    Nat.ble (9 + nthPosK stmtKey sphSegK (3 + (2 * ch + 1))) (9 + lenK sphSegK 0) &&
    (List.range spHeight).all fun z =>
      readOk L 512 (spArms * (spTrees + spHeight * ch + z)) spArms &&
      if z < spHalf then famOkK sphSegK 9 (3 + (2 * ch + 0)) spArms (fun _ => some (z + 1)) w3
        (segK L 512 (spArms * (spTrees + spHeight * ch + z)) spArms)
      else famOkK sphSegK 9 (3 + (2 * ch + 1)) spArms (fun _ => some (z - spHalf)) w3
        (segK L 512 (spArms * (spTrees + spHeight * ch + z)) spArms)

/-- leanSPHINCS's top siblings, a layer's counter and its nodes' siblings. -/
noncomputable def spRestK (L : List (List (Option (FnId × Located.AtomPath)))) : Bool :=
  Nat.ble (9 + nthPosK stmtKey sphSegK (3 + 2 * spTrees + 8)) (9 + lenK sphSegK 0) &&
    (List.range 2).all (fun z => readOk L 512 (spTopBase + 256 * z) 256 &&
      famOkK sphSegK 9 (3 + 2 * spTrees + 8) 256 (fun _ => some z) w3 (segK L 512 (spTopBase + 256 * z) 256)) &&
    (readOk L 512 (spTopBase + 512) 1 &&
      topOk Fn.«sp_layer».core.body 0 0 wl (segK L 512 (spTopBase + 512) 1).head?) &&
    decide (0 + nthPos stmtKey Fn.«sp_layer».core.body 0 ≤ Fn.«sp_layer».core.body.length - 1) &&
    decide (0 + nthPos stmtKey Fn.«sp_layer».core.body 29 ≤ Fn.«sp_layer».core.body.length - 1) &&
    (List.range 8).all (fun z => readOk L 512 (spTopBase + 513 + 256 * z) 256 &&
      famOkK Fn.«sp_layer».core.body 0 29 256 (fun _ => some z) wl (segK L 512 (spTopBase + 513 + 256 * z) 256))

/-- leanSPHINCS's layer chains `a` to `a + n - 1`, their arms. -/
noncomputable def spChainsK (L : List (List (Option (FnId × Located.AtomPath)))) (a n : ℕ) : Bool :=
  (List.range' a n).all fun i =>
    Nat.ble (0 + nthPosK stmtKey Fn.«sp_layer».core.body (1 + i / 4)) (lenK Fn.«sp_layer».core.body 0 - 1) &&
    (readOk L 512 (spTopBase + 2561 + 256 * i) 256 &&
      famOkK Fn.«sp_layer».core.body 0 (1 + i / 4) 256
        (fun k => if byteDigit k (i % 4) = 3 then none else some (xChainN k (i % 4))) wl
        (segK L 512 (spTopBase + 2561 + 256 * i) 256))

/-- **`spPathsOk` for the kernel**, the table in parts of `512` entries. -/
noncomputable def spPathsOkK (L : List (List (Option (FnId × Located.AtomPath)))) : Bool :=
  spHeadK && spForsK L 0 spTrees && spRestK L && spChainsK L 0 72

end

public section

theorem head?_seg {β : Type} (l : List β) (b : ℕ) : ((l.drop b).take 1).head? = l[b]? := by
  rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by decide), List.getElem?_drop, Nat.add_zero]

/-- A range's check from its two halves. -/
theorem all_range'_split (f : ℕ → Bool) (a n m : ℕ) (h1 : (List.range' a n).all f = true)
    (h2 : (List.range' (a + n) m).all f = true) : (List.range' a (n + m)).all f = true := by
  simp only [List.all_eq_true, List.mem_range'_1] at h1 h2 ⊢
  intro z hz
  by_cases hzn : z < a + n
  · exact h1 z ⟨hz.1, hzn⟩
  · exact h2 z ⟨by omega, by omega⟩

theorem xChainsK_split {L : List (List (Option Located.AtomPath))} {a n m : ℕ} (h1 : xChainsK L a n = true)
    (h2 : xChainsK L (a + n) m = true) : xChainsK L a (n + m) = true := by
  unfold xChainsK at h1 h2 ⊢
  exact all_range'_split _ a n m h1 h2

theorem spForsK_split {L : List (List (Option (FnId × Located.AtomPath)))} {a n m : ℕ} (h1 : spForsK L a n = true)
    (h2 : spForsK L (a + n) m = true) : spForsK L a (n + m) = true := by
  unfold spForsK at h1 h2 ⊢
  exact all_range'_split _ a n m h1 h2

theorem spChainsK_split {L : List (List (Option (FnId × Located.AtomPath)))} {a n m : ℕ}
    (h1 : spChainsK L a n = true) (h2 : spChainsK L (a + n) m = true) : spChainsK L a (n + m) = true := by
  unfold spChainsK at h1 h2 ⊢
  exact all_range'_split _ a n m h1 h2

/-- **A table passing `xPathsOkK` passes `xPathsOk`.** -/
theorem xPathsOk_of_K {L : List (List (Option Located.AtomPath))} (hp : Located.partsOk 512 L = true)
    (h : xPathsOkK L = true) : xPathsOk L.flatten = true := by
  have hr : ∀ {b B}, readOk L 512 b B = true → segK L 512 b B = (L.flatten.drop b).take B :=
    fun hb ↦ segK_of_read (by decide) hp hb
  simp only [xPathsOkK, xHeadK, xSibsK, xChainsK, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1,
    Nat.ble_eq, famOkK_eq, topOkLK_eq, takeK_eq, nthPosK_eq, xSegK_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, hr0, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [xPathsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨⟨h1, ?_⟩, h3⟩, fun z hz ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [hr hr0, head?_seg, ← List.head?_eq_getElem?] at h2
    exact h2
  · obtain ⟨⟨hrz, hf⟩, hd⟩ := h4 z ⟨Nat.zero_le _, by omega⟩
    rw [hr hrz] at hf
    exact ⟨hf, hd⟩
  · obtain ⟨⟨hrz, hf⟩, hd⟩ := h5 i ⟨Nat.zero_le _, by omega⟩
    rw [hr hrz] at hf
    exact ⟨hf, hd⟩

/-- **A table passing `spPathsOkK` passes `spPathsOk`.** -/
theorem spPathsOk_of_K {L : List (List (Option (FnId × Located.AtomPath)))} (hp : Located.partsOk 512 L = true)
    (h : spPathsOkK L = true) : spPathsOk L.flatten = true := by
  have hr : ∀ {b B}, readOk L 512 b B = true → segK L 512 b B = (L.flatten.drop b).take B :=
    fun hb ↦ segK_of_read (by decide) hp hb
  simp only [spPathsOkK, spHeadK, spForsK, spRestK, spChainsK, Bool.and_eq_true, List.all_eq_true,
    List.mem_range'_1, List.mem_range, Nat.ble_eq, famOkK_eq, topOkLK_eq, takeK_eq, nthPosK_eq, sphSegK_eq,
    lenK_eq, Nat.add_zero, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h3, hl⟩, hF⟩, ⟨⟨⟨⟨⟨hTt, hTop⟩, hr0, hC⟩, hC0⟩, hC29⟩, hS⟩⟩, hCh⟩ := h
  simp only [spPathsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, hl⟩, fun ch hch ↦ ?_⟩, hTt⟩, fun z hz ↦ ?_⟩, ?_⟩, hC0⟩, hC29⟩, fun z hz ↦ ?_⟩, fun i hi ↦ ?_⟩
  · obtain ⟨⟨⟨⟨hrc, hf0⟩, ht0⟩, ht1⟩, hzz⟩ := hF ch ⟨Nat.zero_le _, by omega⟩
    rw [hr hrc] at hf0
    refine ⟨⟨⟨hf0, ht0⟩, ht1⟩, fun z hz ↦ ?_⟩
    obtain ⟨hrz, hz'⟩ := hzz z hz
    rw [hr hrz] at hz'
    exact hz'
  · obtain ⟨hrz, hf⟩ := hTop z hz
    rw [hr hrz] at hf
    exact hf
  · rw [hr hr0, head?_seg] at hC
    exact hC
  · obtain ⟨hrz, hf⟩ := hS z hz
    rw [hr hrz] at hf
    exact hf
  · obtain ⟨hc, hrz, hf⟩ := hCh i ⟨Nat.zero_le _, by omega⟩
    rw [hr hrz] at hf
    exact ⟨hc, hf⟩

end

end LeanVM.Guest.B1.Sig
