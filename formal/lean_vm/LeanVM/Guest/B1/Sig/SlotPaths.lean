/-
  LeanVM.Guest.B1.Sig.SlotPaths

  The slots' paths against a table of paths in the decoder's layout, checked arm by arm.
-/

module

public import LeanVM.Guest.B1.Sig.RowsRan

/-!
# The slots' paths, checked against a table

A table of paths in a decoder's layout holds an entry per slot and arm, `none` where no row runs.
It is checked a slot at a time (`famOk`): the slot's `match` (the segment's key statement `N`, a
`match` of `B` arms), and each arm against the slot's entries, in order (`segOk`): the entry is the
path to the arm's key statement `n k` (`nthPos`), the arm's statements before it followed. A slot
outside any `match` is one top-level entry (`topOk`). The walks are linear in the arms and the
table: an entry is not looked up by its index. `xPathsOk`, `spPathsOk` check the two schemes'
tables; with positions equal to the tables' paths' `pcAt` (what the generator's check gives), they
give `XPcsAll` and `SpPcsAll` (`xPcsAll_of`, `spPcsAll_of`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {α : Type} [DecidableEq α]

/-- **Arms against their entries**, arm `k0 + k` against entry `k`: the path `⟨t, k0 + k, i⟩` to the
arm's key statement `n (k0 + k)`, the statements before it followed. -/
def segOk (t : ℕ) (n : ℕ → Option ℕ) (wrap : Located.AtomPath → α) :
    List (List Stmt) → ℕ → List (Option α) → Bool
  | [], _, _ => true
  | a :: as, k, tbl =>
    (match n k with
      | none => true
      | some m => tbl.head? == some (some (wrap ⟨t, k, nthPos stmtKey a m⟩)) &&
          Located.topOkL (a.take (nthPos stmtKey a m))) &&
      segOk t n wrap as (k + 1) tbl.tail

theorem segOk_at {t : ℕ} {n : ℕ → Option ℕ} {wrap : Located.AtomPath → α} :
    ∀ {arms : List (List Stmt)} {k0 : ℕ} {tbl : List (Option α)}, segOk t n wrap arms k0 tbl = true →
      ∀ k (hk : k < arms.length) {m : ℕ}, n (k0 + k) = some m →
        tbl[k]? = some (some (wrap ⟨t, k0 + k, nthPos stmtKey arms[k] m⟩)) ∧
          Located.topOkL (arms[k].take (nthPos stmtKey arms[k] m)) = true
  | [], _, _, _, k, hk, _, _ => absurd hk (by simp)
  | a :: as, k0, tbl, h, k, hk, m, hn => by
    simp only [segOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero =>
      rw [Nat.add_zero] at hn
      rw [hn] at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      simp only [Nat.add_zero, List.getElem_cons_zero]
      exact ⟨by rw [← List.head?_eq_getElem?]; exact h1.1, h1.2⟩
    | succ k =>
      obtain ⟨e1, e2⟩ := segOk_at h2 k (by simpa using hk) (m := m) (by rw [← hn]; congr 1; omega)
      refine ⟨?_, e2⟩
      rw [show tbl[k + 1]? = tbl.tail[k]? by cases tbl <;> simp, e1]
      congr 4
      omega

/-- **A slot in a `match`'s arms, checked**: the segment's key statement `N` is a `match` of `B`
arms, each against its entry. -/
def famOk (ss : List Stmt) (off N B : ℕ) (n : ℕ → Option ℕ) (wrap : Located.AtomPath → α)
    (tbl : List (Option α)) : Bool :=
  match ss[nthPos stmtKey ss N]? with
  | some (.match_ _ arms) =>
    arms.length == B && Nat.blt arms.length 4294967296 && segOk (off + nthPos stmtKey ss N) n wrap arms 0 tbl
  | _ => false

/-- **A top-level slot, checked**: the segment's key statement `N` is no `match`, its path the entry. -/
def topOk (ss : List Stmt) (off N : ℕ) (wrap : Located.AtomPath → α) (o : Option (Option α)) : Bool :=
  (ss[nthPos stmtKey ss N]?).isSome && !isMatchS ss[nthPos stmtKey ss N]? &&
    o == some (some (wrap ⟨off + nthPos stmtKey ss N, 0, 0⟩))

section

variable {body ss : List Stmt} {off T : ℕ} (hss : ∀ t, t < ss.length → body[off + t]? = ss[t]?)
  (hT : Located.topOkL (body.take T) = true)

include hss hT

/-- **What a checked slot in a `match` gives** at arm `k`: its entry, and the walk following it. -/
theorem famOk_at {N B : ℕ} {n : ℕ → Option ℕ} {wrap : Located.AtomPath → α} {tbl : List (Option α)}
    (h : famOk ss off N B n wrap tbl = true) (hTt : off + nthPos stmtKey ss N ≤ T) {k m : ℕ} (hk : k < B)
    (hn : n k = some m) :
    tbl[k]? = some (some (wrap ⟨off + nthPos stmtKey ss N, k,
        nthPos stmtKey (armOf ss (nthPos stmtKey ss N) k) m⟩)) ∧
      Located.PathOkL body ⟨off + nthPos stmtKey ss N, k,
        nthPos stmtKey (armOf ss (nthPos stmtKey ss N) k) m⟩ = true := by
  unfold famOk at h
  split at h
  · rename_i x arms ht
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hB, hl⟩, hs⟩ := h
    have hk' : k < arms.length := by omega
    have harm : armOf ss (nthPos stmtKey ss N) k = arms[k] := by
      simp only [armOf, ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    obtain ⟨e1, e2⟩ := segOk_at hs k hk' (by rw [Nat.zero_add]; exact hn)
    rw [Nat.zero_add] at e1
    rw [harm]
    refine ⟨e1, Located.pathOkL_of hT hTt ?_⟩
    have hb : body[off + nthPos stmtKey ss N]? = some (.match_ x arms) := by
      rw [hss _ (List.getElem?_eq_some_iff.mp ht).1, ht]
    simp only [hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some, e2, hl,
      Bool.and_self]
  · cases h

/-- **What a checked top-level slot gives**: its entry, and the walk following it. -/
theorem topOk_at {N : ℕ} {wrap : Located.AtomPath → α} {o : Option (Option α)} (h : topOk ss off N wrap o = true)
    (hTt : off + nthPos stmtKey ss N ≤ T) :
    o = some (some (wrap ⟨off + nthPos stmtKey ss N, 0, 0⟩)) ∧
      Located.PathOkL body ⟨off + nthPos stmtKey ss N, 0, 0⟩ = true := by
  unfold topOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h0, hnm⟩, h2⟩ := h
  refine ⟨h2, Located.pathOkL_of hT hTt ?_⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h0
  rw [hs] at hnm
  have hb : body[off + nthPos stmtKey ss N]? = some s := by
    rw [hss _ (List.getElem?_eq_some_iff.mp hs).1, hs]
  rw [hb]
  cases s <;> first | rfl | simp [isMatchS] at hnm
end

theorem getElem?_seg {β : Type} (l : List β) {base B k : ℕ} (hk : k < B) :
    l[base + k]? = ((l.drop base).take B)[k]? := by
  rw [List.getElem?_take_of_lt hk, List.getElem?_drop]

/-! ## leanXMSS -/

/-- **leanXMSS's table of paths, checked**: the randomizer's entry, then each node's and each
chain's arms. -/
noncomputable def xPathsOk (paths : List (Option Located.AtomPath)) : Bool :=
  Located.topOkL ((coreOf fn_idx% «main_loop2»).body.take 167) &&
    topOk xSeg 8 1 id paths.head? && decide (8 + nthPos stmtKey xSeg 1 ≤ 167) &&
    (List.range 32).all (fun z => famOk xSeg 8 (30 + z / 8) 256 (fun _ => some (z % 8)) id
      ((paths.drop (1 + 256 * z)).take 256) && decide (8 + nthPos stmtKey xSeg (30 + z / 8) ≤ 167)) &&
    (List.range 72).all (fun i => famOk xSeg 8 (2 + i / 4) 256
      (fun k => if byteDigit k (i % 4) = 3 then none else some (xChainN k (i % 4))) id
      ((paths.drop (8193 + 256 * i)).take 256) && decide (8 + nthPos stmtKey xSeg (2 + i / 4) ≤ 167))

/-- **What a checked table gives at a running slot**: its path there, which the walk follows. -/
theorem xPaths_at {paths : List (Option Located.AtomPath)} (h : xPathsOk paths = true) {s : XSlot} {k : ℕ}
    (hk : k < 256) (hs : xSlotAt s k) :
    paths[Fast.xPcIdx s k]? = some (some (xPathB s k)) ∧
      Located.PathOkL (coreOf fn_idx% «main_loop2»).body (xPathB s k) = true := by
  simp only [xPathsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hT, hr⟩, hrT⟩, hz⟩, hi⟩ := h
  cases s with
  | rand =>
    have hs : k = 0 := hs
    subst hs
    obtain ⟨e, hp⟩ := topOk_at xSeg_at hT hr hrT
    exact ⟨by rw [show Fast.xPcIdx .rand 0 = 0 from rfl, ← List.head?_eq_getElem?]; exact e, hp⟩
  | sib z =>
    have hz' : z < 32 := hs
    obtain ⟨hf, ht⟩ := hz z hz'
    obtain ⟨e, hp⟩ := famOk_at xSeg_at hT hf ht hk (m := z % 8) rfl
    exact ⟨by rw [Fast.xPcIdx, getElem?_seg paths (B := 256) hk, e]; rfl, hp⟩
  | chain i =>
    obtain ⟨hi', h3⟩ := hs
    obtain ⟨hf, ht⟩ := hi i hi'
    obtain ⟨e, hp⟩ := famOk_at xSeg_at hT hf ht hk (m := xChainN k (i % 4)) (by simp [h3])
    exact ⟨by rw [Fast.xPcIdx, getElem?_seg paths (B := 256) hk, e]; rfl, hp⟩

/-- **leanXMSS's positions**, from a checked table of paths whose entries' `KECCAK`s the positions
are. -/
theorem xPcsAll_of {pcs : Array ℕ} {paths : List (Option Located.AtomPath)} (h : xPathsOk paths = true)
    (hat : ∀ i p, paths[i]? = some (some p) → pcs.getD i 0 = Located.pcAt fn_idx% «main_loop2» p) :
    XPcsAll pcs := by
  intro s k hk hs
  obtain ⟨hp, hok⟩ := xPaths_at h hk hs
  exact ⟨hat _ _ hp, hok⟩

/-! ## leanSPHINCS -/

/-- An entry of `main_loop3`. -/
abbrev w3 (p : Located.AtomPath) : FnId × Located.AtomPath := (fn_idx% «main_loop3», p)

/-- An entry of `sp_layer`. -/
abbrev wl (p : Located.AtomPath) : FnId × Located.AtomPath := (fn_idx% «sp_layer», p)

/-- The first entry past the FORS trees'. -/
abbrev spTopBase : ℕ := spArms * spTrees * (spHeight + 1)

/-- Entries `base` to `base + B - 1` of a table. -/
abbrev seg {β : Type} (l : List β) (base B : ℕ) : List β := (l.drop base).take B

/-- `main_loop3`'s checked prefix: up to the check's end. -/
noncomputable abbrev T3 : ℕ := 9 + sphSeg.length

/-- **leanSPHINCS's table of paths, checked**: each FORS value's arms, the top siblings', the
counter's entry, each layer node's and chain's arms. -/
noncomputable def spPathsOk (paths : List (Option (FnId × Located.AtomPath))) : Bool :=
  Located.topOkL ((coreOf fn_idx% «main_loop3»).body.take T3) &&
    Located.topOkL ((coreOf fn_idx% «sp_layer»).body.take (Fn.«sp_layer».core.body.length - 1)) &&
    (List.range spTrees).all (fun ch =>
      famOk sphSeg 9 (3 + (2 * ch + 0)) spArms (fun _ => some 0) w3 (seg paths (spArms * ch) spArms) &&
      decide (9 + nthPos stmtKey sphSeg (3 + (2 * ch + 0)) ≤ T3) &&
      decide (9 + nthPos stmtKey sphSeg (3 + (2 * ch + 1)) ≤ T3) &&
      (List.range spHeight).all fun z =>
        if z < spHalf then famOk sphSeg 9 (3 + (2 * ch + 0)) spArms (fun _ => some (z + 1)) w3
          (seg paths (spArms * (spTrees + spHeight * ch + z)) spArms)
        else famOk sphSeg 9 (3 + (2 * ch + 1)) spArms (fun _ => some (z - spHalf)) w3
          (seg paths (spArms * (spTrees + spHeight * ch + z)) spArms)) &&
    decide (9 + nthPos stmtKey sphSeg (3 + 2 * spTrees + 8) ≤ T3) &&
    (List.range 2).all (fun z =>
      famOk sphSeg 9 (3 + 2 * spTrees + 8) 256 (fun _ => some z) w3 (seg paths (spTopBase + 256 * z) 256)) &&
    topOk Fn.«sp_layer».core.body 0 0 wl paths[spTopBase + 512]? &&
    decide (0 + nthPos stmtKey Fn.«sp_layer».core.body 0 ≤ Fn.«sp_layer».core.body.length - 1) &&
    decide (0 + nthPos stmtKey Fn.«sp_layer».core.body 29 ≤ Fn.«sp_layer».core.body.length - 1) &&
    (List.range 8).all (fun z =>
      famOk Fn.«sp_layer».core.body 0 29 256 (fun _ => some z) wl (seg paths (spTopBase + 513 + 256 * z) 256)) &&
    (List.range 72).all (fun i =>
      decide (0 + nthPos stmtKey Fn.«sp_layer».core.body (1 + i / 4) ≤ Fn.«sp_layer».core.body.length - 1) &&
      famOk Fn.«sp_layer».core.body 0 (1 + i / 4) 256
        (fun k => if byteDigit k (i % 4) = 3 then none else some (xChainN k (i % 4))) wl
        (seg paths (spTopBase + 2561 + 256 * i) 256))

/-- **leanSPHINCS's positions**, from a checked table of paths whose entries' `KECCAK`s the positions
are. -/
theorem spPcsAll_of {pcs : Array ℕ} {paths : List (Option (FnId × Located.AtomPath))} (h : spPathsOk paths = true)
    (hat : ∀ i f p, paths[i]? = some (some (f, p)) → pcs.getD i 0 = Located.pcAt f p) :
    SpPcsAll pcs := by
  simp only [spPathsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, hl⟩, hF⟩, hTt⟩, hTop⟩, hC⟩, hC0⟩, hC29⟩, hS⟩, hCh⟩ := h
  have hsl : ∀ t, t < Fn.«sp_layer».core.body.length →
      (coreOf fn_idx% «sp_layer»).body[0 + t]? = Fn.«sp_layer».core.body[t]? := sl_at
  have mk : ∀ {f s k} {path : SpSlot → ℕ → Located.AtomPath} {base B : ℕ} {q : Located.AtomPath},
      k < B → Fast.spPcIdx s k = base + k → (seg paths base B)[k]? = some (some (f, q)) →
      Located.PathOkL (coreOf f).body q = true → q = path s k → PcAt pcs f path s k := by
    intro f s k path base B q hk hidx he hp hq
    subst hq
    refine ⟨?_, hp⟩
    rw [hidx]
    exact hat _ _ _ (by rw [getElem?_seg paths hk]; exact he)
  refine ⟨fun ch hch k hk => ⟨?_, fun z hz => ?_⟩, fun l _ => ⟨?_, fun i hi k hk h3 => ?_, fun z hz k hk => ?_⟩,
    fun z hz k hk => ?_⟩
  · obtain ⟨⟨⟨hf0, ht0⟩, -⟩, -⟩ := hF ch hch
    obtain ⟨e, hp⟩ := famOk_at sphSeg_at h3 hf0 ht0 hk (m := 0) rfl
    exact mk hk rfl e hp (by simp only [spPathB, sphPathAt])
  · obtain ⟨⟨⟨-, ht0⟩, ht1⟩, hz'⟩ := hF ch hch
    have hzz := hz' z hz
    have hidx : Fast.spPcIdx (.forsSib ch z) k = spArms * (spTrees + spHeight * ch + z) + k := rfl
    by_cases h2 : z < spHalf
    · simp only [h2, ↓reduceIte] at hzz
      obtain ⟨e, hp⟩ := famOk_at sphSeg_at h3 hzz ht0 hk (m := z + 1) rfl
      exact mk hk hidx e hp (by simp only [spPathB, sphPathAt, h2, ↓reduceIte])
    · simp only [h2, ↓reduceIte] at hzz
      obtain ⟨e, hp⟩ := famOk_at sphSeg_at h3 hzz ht1 hk (m := z - spHalf) rfl
      exact mk hk hidx e hp (by simp only [spPathB, sphPathAt, h2, ↓reduceIte])
  · obtain ⟨e, hp⟩ := topOk_at hsl hl hC hC0
    refine ⟨?_, ?_⟩
    · rw [show Fast.spPcIdx (.ctr l) 0 = spTopBase + 512 from rfl]
      exact hat _ _ _ (by rw [e]; simp only [Nat.zero_add]; rfl)
    · simpa only [slPathB, Nat.zero_add] using hp
  · obtain ⟨hc0, hf⟩ := hCh i hi
    obtain ⟨e, hp⟩ := famOk_at hsl hl hf hc0 hk (m := xChainN k (i % 4)) (by simp [h3])
    exact mk hk (by simp only [Fast.spPcIdx, spTopBase]) e hp (by simp only [slPathB, Nat.zero_add])
  · obtain ⟨e, hp⟩ := famOk_at hsl hl (hS z hz) hC29 hk (m := z) rfl
    exact mk hk (by simp only [Fast.spPcIdx, hz, ↓reduceIte, spTopBase]) e hp
      (by simp only [slPathB, Nat.zero_add])
  · obtain ⟨e, hp⟩ := famOk_at sphSeg_at h3 (hTop z hz) hTt hk (m := z) rfl
    exact mk hk (by simp only [Fast.spPcIdx, show ¬ 8 + z < 8 by omega, ↓reduceIte, spTopBase]; omega) e hp
      (by simp only [spPathB, Nat.add_sub_cancel_left])

end
end LeanVM.Guest.B1.Sig
