/-
  LeanVM.Compiler.Sound.Assembled

  The functions of an assembled program, and its jump tables, from the outputs of its placed functions.
-/

module

public import LeanVM.Compiler.Piece
public import LeanVM.Compiler.Sound.Program

/-!
# The functions of an assembled program

`ChainOut`: what each placed function's emission gives, function by function. From it, the functions the program
assembles to (`assemble_toFunctions`, `fnsFrom_of_chainOut`), the jump table slots its `match`es fill
(`fillsOf_of_chainOut`) and, the slots written once each, that the tables hold them (`slotsHold_of_keys`,
`slotsHold_spec`). `seen_of_chainOut`: each
function finds the slots it fills written.
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- What the pieces of a program say of its placed functions. -/
def ChainOut (l : Layout) : Nat → List Placed → List TracedFn → List FnOut → List Nat →
    List CompiledFunction → Prop
  | _, [], [], [], [], [] => True
  | pc, pf :: pfs, tf :: tfs, o :: os, fr :: frs, cf :: cfs =>
      ((emitFn pf.fn).2.toList = o.fills.map (fun x => (x.1, KVal.at tf.core.id x.2)) ∧
        (emitFn pf.fn).1.id = tf.core.id ∧ (emitFn pf.fn).1.frameSize = o.frame ∧
        (emitFn pf.fn).1.code.size = o.size ∧ cf.name = "" ∧ cf.entryPc = pc ∧
        cf.instructionCount = o.size ∧
        chunked (resolvedFn l pc { (emitFn pf.fn).1 with frameSize := fr }) = cf.chunks) ∧
      ChainOut l (pc + o.size) pfs tfs os frs cfs
  | _, _, _, _, _, _ => False

/-- The compiled functions of `fns` laid out from `pc`, resolved at the layout `l`. -/
def fnsFrom (l : Layout) : List Lowered → Nat → List CompiledFunction
  | [], _ => []
  | f :: fs, pc => ⟨"", pc, f.code.size, chunked (resolvedFn l pc f)⟩ :: fnsFrom l fs (pc + f.code.size)

/-- **The functions of an assembled program**, when the layout gives each its entry. -/
theorem assembleAt_toFunctions (l : Layout) (size : Nat) (fns : List Lowered)
    (hent : ∀ pre f post, fns = pre ++ f :: post → l.entry.getD f.id (totalSize pre) = totalSize pre) :
    (assembleAt l size fns).toFunctions = fnsFrom l fns 0 := by
  generalize ha : assembleAt l size fns = a
  have hfns : a.fns.toList = rangesFrom fns 0 := by rw [← ha, assembleAt_fns]
  have hacode : a.code.toList = resolvedFrom l fns 0 := by rw [← ha, assembleAt_code]
  rw [toFunctions_eq, hfns]
  suffices h : ∀ (fs pre : List Lowered), fns = pre ++ fs →
      (rangesFrom fs (totalSize pre)).map a.fnOf = fnsFrom l fs (totalSize pre) by
    simpa [totalSize] using h fns [] rfl
  intro fs
  induction fs with
  | nil => intro _ _; rfl
  | cons f fs ih =>
      intro pre hsplit
      have hgetD := hent pre f fs hsplit
      have hcode : (a.code.extract (totalSize pre) (totalSize pre + f.code.size)).toList =
          resolvedFn l (totalSize pre) f := by
        rw [Array.toList_extract, hacode, hsplit, resolvedFrom_append, resolvedFrom, Nat.zero_add,
          hgetD, List.extract_eq_take_drop, List.drop_left' (resolvedFrom_length l pre 0),
          Nat.add_sub_cancel_left, List.take_left' (resolvedFn_length l _ f)]
      have hrest := ih (pre ++ [f]) (by rw [hsplit, List.append_assoc]; rfl)
      have hs : totalSize (pre ++ [f]) = totalSize pre + f.code.size := by simp [totalSize]
      rw [hs] at hrest
      simp only [rangesFrom, List.map_cons, fnsFrom, Assembled.fnOf, hcode, hrest]

/-- `layout` reads of a function its name, length and frame size. -/
theorem layout_eq_info (fns : List Lowered) (tb : Nat) :
    (layout fns tb).1 = { layoutInfo (fns.map infoOf) tb with gpow := gpowTable (layout fns tb).2 } := by
  suffices h : ∀ (fs : List Lowered) (e fr : FMap Nat) (pc : Nat),
      fs.foldl (fun (x : FMap Nat × FMap Nat × Nat) f =>
        (x.1.insert f.id x.2.2, x.2.1.insert f.id f.frameSize, x.2.2 + f.code.size)) (e, fr, pc) =
      (fs.map infoOf).foldl (fun (x : FMap Nat × FMap Nat × Nat) (i : FnId × Nat × Nat) =>
        (x.1.insert i.1 x.2.2, x.2.1.insert i.1 i.2.2, x.2.2 + i.2.1)) (e, fr, pc) by
    simp only [layout, layoutInfo]
    rw [h]
  intro fs
  induction fs with
  | nil => intro _ _ _; rfl
  | cons f fs ih => intro e fr pc; exact ih _ _ _

/-- A layout's powers, its table of `gpowTable` or none. -/
theorem pow_gpowTable (l : Layout) {n : Nat} (hn : n ≤ 2 ^ 128) :
    ({ l with gpow := gpowTable n } : Layout).pow = ({ l with gpow := #[] } : Layout).pow := by
  funext k
  simp only [Layout.pow]
  by_cases hk : k < n
  · rw [gpowTable_getElem? hk, gpowBits_eq, gpowK_eq (lt_of_lt_of_le hk hn)]
    rfl
  · have : (gpowTable n)[k]? = none := by
      rw [Array.getElem?_eq_none_iff, gpowTable_size]
      omega
    rw [this]
    rfl

theorem resolveOp_gpow (l : Layout) {n : Nat} (hn : n ≤ 2 ^ 128) (pc0 fs : Nat) (o : LOp) :
    resolveOp { l with gpow := gpowTable n } pc0 fs o = resolveOp { l with gpow := #[] } pc0 fs o := by
  have hp := pow_gpowTable l hn
  cases o with
  | set c k =>
      cases k <;> simp only [resolveOp, resolveK] <;> rw [hp]
  | _ => rfl

theorem resolvedFn_gpow (l : Layout) {n : Nat} (hn : n ≤ 2 ^ 128) (pc0 : Nat) (f : Lowered) :
    resolvedFn { l with gpow := gpowTable n } pc0 f = resolvedFn { l with gpow := #[] } pc0 f := by
  simp only [resolvedFn, resolveOp_gpow l hn]

theorem fnsFrom_gpow (l : Layout) {n : Nat} (hn : n ≤ 2 ^ 128) :
    ∀ (fs : List Lowered) (pc : Nat),
      fnsFrom { l with gpow := gpowTable n } fs pc = fnsFrom { l with gpow := #[] } fs pc
  | [], _ => rfl
  | f :: fs, pc => by simp only [fnsFrom, resolvedFn_gpow l hn, fnsFrom_gpow l hn fs]

/-- **The functions `assemble` lays out**, at the layout of their names, lengths and frame sizes,
when the padded size is at most `2^128`. -/
theorem assemble_toFunctions (fns : List Lowered) (slots : Slots)
    (hnd : ((withTables fns slots).1.map (·.id)).Nodup)
    (hsize : (assemble fns slots).size ≤ 2 ^ 128) :
    (assemble fns slots).toFunctions =
      fnsFrom (layoutInfo ((withTables fns slots).1.map infoOf) (withTables fns slots).2)
        (withTables fns slots).1 0 := by
  rw [assemble_def] at hsize ⊢
  rw [assembleAt_toFunctions]
  · rw [layout_eq_info, fnsFrom_gpow _ (by rw [assembleAt_size] at hsize; exact hsize)]
    rfl
  · intro pre f post hsplit
    rw [KMap.getD_eq_getD_getElem?, layout_entry _ hnd hsplit]
    rfl

theorem fillsOf_of_chainOut {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn)
    (os : List FnOut) (frs : List Nat) (cfs : List CompiledFunction) (pc : Nat),
    ChainOut l pc placed tfs os frs cfs →
      fillsOf placed = (tfs.zip os).flatMap fun x => fillsOfOut x.1 x.2
  | [], [], [], [], [], _, _ => rfl
  | pf :: pfs, tf :: tfs, o :: os, fr :: frs, cf :: cfs, pc, ⟨h, hr⟩ => by
      have := fillsOf_of_chainOut pfs tfs os frs cfs _ hr
      simp only [fillsOf, List.flatMap_cons, List.zip_cons_cons] at this ⊢
      rw [h.1, this]
      rfl
  | [], _ :: _, _, _, _, _, h => nomatch h
  | [], [], _ :: _, _, _, _, h => nomatch h
  | [], [], [], _ :: _, _, _, h => nomatch h
  | [], [], [], [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => nomatch h

theorem seen_of_chainOut {S : Slots} {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn)
    (os : List FnOut) (frs : List Nat) (cfs : List CompiledFunction) (pc : Nat),
    ChainOut l pc placed tfs os frs cfs → ((tfs.zip os).all fun x => fillsSeen S x.1.core.id x.2) = true →
      ∀ pf ∈ placed, ∀ x ∈ (emitFn pf.fn).2.toList, S.sees (S.keys.fn pf.fn.id) x.1 = true
  | [], _, _, _, _, _, _, _ => fun _ h => nomatch h
  | pf :: pfs, tf :: tfs, o :: os, fr :: frs, cf :: cfs, pc, ⟨h, hr⟩, hs => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hs
      refine List.forall_mem_cons.mpr ⟨fun x hx => ?_, seen_of_chainOut pfs tfs os frs cfs _ hr hs.2⟩
      rw [h.1, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := List.all_eq_true.mp hs.1 y hy
      rwa [← h.2.1] at this
  | _ :: _, [], _, _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h, _ => nomatch h

theorem fnsFrom_of_chainOut {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn)
    (os : List FnOut) (frs : List Nat) (cfs : List CompiledFunction) (pc : Nat),
    ChainOut l pc placed tfs os frs cfs →
      fnsFrom l (List.zipWith (fun pf fr => { (emitFn pf.fn).1 with frameSize := fr }) placed frs) pc =
        cfs
  | [], [], [], [], [], _, _ => rfl
  | pf :: pfs, tf :: tfs, o :: os, fr :: frs, cf :: cfs, pc, ⟨⟨_, h2, _, h4, h5, h6, h7, h8⟩, hr⟩ => by
      have := fnsFrom_of_chainOut pfs tfs os frs cfs _ hr
      simp only [List.zipWith_cons_cons, fnsFrom]
      rw [h4, this, h8]
      obtain ⟨n, e, c, ch⟩ := cf
      simp only at h5 h6 h7
      rw [h5, h6, h7]
  | [], _ :: _, _, _, _, _, h => nomatch h
  | [], [], _ :: _, _, _, _, h => nomatch h
  | [], [], [], _ :: _, _, _, h => nomatch h
  | [], [], [], [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => nomatch h

theorem chainOut_frames {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn)
    (os : List FnOut) (frs : List Nat) (cfs : List CompiledFunction) (pc : Nat),
    ChainOut l pc placed tfs os frs cfs → frs = os.map (·.frame) →
      List.zipWith (fun pf fr => { (emitFn pf.fn).1 with frameSize := fr }) placed frs =
        placed.map fun pf => (emitFn pf.fn).1
  | [], [], [], [], [], _, _, _ => rfl
  | pf :: pfs, tf :: tfs, o :: os, fr :: frs, cf :: cfs, pc, ⟨⟨_, _, h3, _⟩, hr⟩, hf => by
      simp only [List.map_cons, List.cons.injEq] at hf
      simp only [List.zipWith_cons_cons, List.map_cons]
      rw [chainOut_frames pfs tfs os frs cfs _ hr hf.2, hf.1, ← h3]
  | [], _ :: _, _, _, _, _, h, _ => nomatch h
  | [], [], _ :: _, _, _, _, h, _ => nomatch h
  | [], [], [], _ :: _, _, _, h, _ => nomatch h
  | [], [], [], [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h, _ => nomatch h

/-! ## The outputs of the functions -/

theorem chainOut_length {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn)
    (os : List FnOut) (frs : List ℕ) (cfs : List CompiledFunction) (pc : ℕ),
    ChainOut l pc placed tfs os frs cfs → placed.length = tfs.length
  | [], [], [], [], [], _, _ => rfl
  | _ :: pfs, _ :: tfs, _ :: os, _ :: frs, _ :: cfs, _, ⟨_, hr⟩ => by
      simp [chainOut_length pfs tfs os frs cfs _ hr]
  | [], _ :: _, _, _, _, _, h => nomatch h
  | [], [], _ :: _, _, _, _, h => nomatch h
  | [], [], [], _ :: _, _, _, h => nomatch h
  | [], [], [], [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => nomatch h

theorem chainOut_names {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn)
    (os : List FnOut) (frs : List ℕ) (cfs : List CompiledFunction) (pc : ℕ),
    ChainOut l pc placed tfs os frs cfs →
      placed.map (fun pf => (emitFn pf.fn).1.id) = tfs.map (·.core.id)
  | [], [], [], [], [], _, _ => rfl
  | _ :: pfs, _ :: tfs, _ :: os, _ :: frs, _ :: cfs, _, ⟨⟨_, h2, _⟩, hr⟩ => by
      simp only [List.map_cons, h2, chainOut_names pfs tfs os frs cfs _ hr]
  | [], _ :: _, _, _, _, _, h => nomatch h
  | [], [], _ :: _, _, _, _, h => nomatch h
  | [], [], [], _ :: _, _, _, h => nomatch h
  | [], [], [], [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => nomatch h

/-- What the layout reads of the functions resolved with the frame sizes `frs`. -/
theorem chainOut_infoAt {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn)
    (os : List FnOut) (frs : List ℕ) (cfs : List CompiledFunction) (pc : ℕ),
    ChainOut l pc placed tfs os frs cfs →
      (List.zipWith (fun pf fr => { (emitFn pf.fn).1 with frameSize := fr }) placed frs).map infoOf =
        ((tfs.zip frs).zip os).map fun x => (x.1.1.core.id, x.2.size, x.1.2)
  | [], [], [], [], [], _, _ => rfl
  | _ :: pfs, _ :: tfs, _ :: os, _ :: frs, _ :: cfs, _, ⟨⟨_, h2, _, h4, _⟩, hr⟩ => by
      simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons, infoOf] at *
      rw [chainOut_infoAt pfs tfs os frs cfs _ hr, h2, h4]
  | [], _ :: _, _, _, _, _, h => nomatch h
  | [], [], _ :: _, _, _, _, h => nomatch h
  | [], [], [], _ :: _, _, _, h => nomatch h
  | [], [], [], [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => nomatch h

theorem chainOut_sizes {l : Layout} : ∀ (placed : List Placed) (tfs : List TracedFn)
    (os : List FnOut) (frs : List ℕ) (cfs : List CompiledFunction) (pc : ℕ),
    ChainOut l pc placed tfs os frs cfs →
      totalSize (List.zipWith (fun pf fr => { (emitFn pf.fn).1 with frameSize := fr }) placed frs) =
        (os.map (·.size)).sum
  | [], [], [], [], [], _, _ => rfl
  | _ :: pfs, _ :: tfs, _ :: os, _ :: frs, _ :: cfs, _, ⟨⟨_, _, _, h4, _⟩, hr⟩ => by
      simp only [List.zipWith_cons_cons, totalSize_cons, List.map_cons, List.sum_cons]
      rw [chainOut_sizes pfs tfs os frs cfs _ hr, h4]
  | [], _ :: _, _, _, _, _, h => nomatch h
  | [], [], _ :: _, _, _, _, h => nomatch h
  | [], [], [], _ :: _, _, _, h => nomatch h
  | [], [], [], [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, _, _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => nomatch h

/-! ## The jump tables' slots -/

theorem natsDistinct_go : ∀ (l : List ℕ) (seen : NMap Unit), natsDistinct.go l seen = true →
    l.Nodup ∧ ∀ n ∈ l, seen.get? n = none
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | n :: ns, seen, h => by
      simp only [natsDistinct.go, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨hn, hrest⟩ := h
      obtain ⟨hnd, hfresh⟩ := natsDistinct_go ns _ hrest
      have hn' : seen.get? n = none := by simpa [NMap.contains] using hn
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun m hm => ?_⟩
      · have := hfresh n hm
        rw [NMap.get?_insert, ite_eq_left rfl] at this
        cases this
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hn'
        · have := hfresh m hm
          rw [NMap.get?_insert] at this
          split at this
          · cases this
          · exact this

theorem natsDistinct_nodup {l : List ℕ} (h : natsDistinct l = true) : l.Nodup :=
  (natsDistinct_go l {} h).1

/-- Inserting the pairs of `l` in turn: a key `l` does not name keeps its value. -/
theorem foldl_insert_not_mem {α : Type} : ∀ (l : List (ℕ × α)) (m : NMap α) (i : ℕ),
    i ∉ l.map (·.1) → (l.foldl (fun m x => m.insert x.1 x.2) m).get? i = m.get? i
  | [], _, _, _ => rfl
  | x :: l, m, i, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [List.foldl_cons, foldl_insert_not_mem l _ i h.2, NMap.get?_insert]
      simp [h.1]

/-- Inserting the pairs of `l`, of distinct keys, in turn: each key has its value. -/
theorem foldl_insert_mem {α : Type} : ∀ (l : List (ℕ × α)) (m : NMap α) (i : ℕ) (a : α),
    (l.map (·.1)).Nodup → (i, a) ∈ l → (l.foldl (fun m x => m.insert x.1 x.2) m).get? i = some a
  | [], _, _, _, _, h => nomatch h
  | x :: l, m, i, a, hnd, h => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · rw [foldl_insert_not_mem l _ _ hnd.1, NMap.get?_insert]
        simp
      · exact foldl_insert_mem l _ i a hnd.2 h

theorem entries_eq (t : Tables) : t.entries = (entriesL t.shared).toArray := rfl

theorem entriesL_keys (shared : List (List FnId × ℕ)) :
    (entriesL shared).map (·.1) =
      shared.reverse.flatMap fun x => (List.range x.1.length).map (x.2 + ·) := by
  simp only [entriesL, List.map_flatMap, List.map_map]
  congr 1
  funext x
  obtain ⟨cs, first⟩ := x
  simp only
  rw [List.range_eq_range']
  have : ((fun y : ℕ × FnId => y.1) ∘ fun (x : FnId × ℕ) => (first + x.2, x.1)) =
      (first + ·) ∘ Prod.snd := rfl
  rw [this, ← List.map_map, List.zipIdx_map_snd]

theorem tableSlots_eq (len : ℕ) (fills : List Fill) (entries : List (ℕ × FnId)) :
    tableSlots len fills.toArray entries.toArray = slotsFrom (tableMapL fills entries) len := by
  simp only [tableSlots, slotsFrom, tableMapL, List.foldl_toArray']

theorem tableSlots_get {len : ℕ} {fills : List Fill} {entries : List (ℕ × FnId)}
    (hnd : (fills.map (·.1) ++ entries.map (·.1)).Nodup)
    (hlt : ∀ k ∈ fills.map (·.1) ++ entries.map (·.1), k < len) :
    (∀ x ∈ fills, (tableSlots len fills.toArray entries.toArray)[x.1]? = some x.2) ∧
      ∀ x ∈ entries, (tableSlots len fills.toArray entries.toArray)[x.1]? = some (.entry x.2) := by
  let l : List (ℕ × KVal) := fills ++ entries.map fun x => (x.1, KVal.entry x.2)
  have hkeys : l.map (·.1) = fills.map (·.1) ++ entries.map (·.1) := by simp [l]
  have hm : ((entries.toArray.foldl (fun m (x : ℕ × FnId) => m.insert x.1 (KVal.entry x.2))
      (fills.toArray.foldl (fun m (x : Fill) => m.insert x.1 x.2) ({} : NMap KVal)))) =
      l.foldl (fun m x => m.insert x.1 x.2) {} := by
    simp only [List.foldl_toArray', l, List.foldl_append, List.foldl_map]
  have hget : ∀ i a, (i, a) ∈ l → (tableSlots len fills.toArray entries.toArray)[i]? = some a := by
    intro i a hia
    have hi : i < len := hlt i (hkeys ▸ List.mem_map_of_mem (f := (·.1)) hia)
    simp only [tableSlots]
    rw [show (fun (m : NMap KVal) (x : Fill) => match x with | (i, k) => m.insert i k) =
        fun m x => m.insert x.1 x.2 from rfl,
      show (fun (m : NMap KVal) (x : ℕ × FnId) => match x with | (i, c) => m.insert i (KVal.entry c)) =
        fun m x => m.insert x.1 (KVal.entry x.2) from rfl, hm]
    rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some]
    rw [foldl_insert_mem l {} i a (hkeys ▸ hnd) hia]
    rfl
  refine ⟨fun x hx => hget x.1 x.2 (List.mem_append_left _ hx), fun x hx => ?_⟩
  exact hget x.1 _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun x => (x.1, KVal.entry x.2)) hx))

theorem slotsHold_of_keys {len : ℕ} {fills : List Fill} {t : Tables}
    (hnd : (fills.map (·.1) ++ (entriesL t.shared).map (·.1)).Nodup)
    (hlt : ∀ k ∈ fills.map (·.1) ++ (entriesL t.shared).map (·.1), k < len) :
    slotsHold (tableSlots len fills.toArray t.entries) fills t.shared = true := by
  obtain ⟨hf, he⟩ := tableSlots_get hnd hlt
  rw [entries_eq]
  simp only [slotsHold, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨hf, fun p hp x hx => ?_⟩
  apply he (p.2 + x.2, x.1)
  simp only [entriesL, List.mem_flatMap, List.mem_reverse, List.mem_map]
  exact ⟨p, hp, x, hx, rfl⟩

theorem fillsOfOuts_keys : ∀ (p : List TracedFn) (os : List FnOut), os.length = p.length →
    (fillsOfOuts p os).map (·.1) = os.flatMap fun o => o.fills.map (·.1)
  | [], [], _ => rfl
  | tf :: p, o :: os, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have := fillsOfOuts_keys p os h
      simp only [fillsOfOuts, List.zip_cons_cons, List.flatMap_cons, List.map_append] at this ⊢
      rw [this, fillsOfOut, List.map_map]
      rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem slotsHold_spec {slots : Array KVal} {fills : List Fill}
    {shared : List (List FnId × ℕ)} (h : slotsHold slots fills shared = true) :
    FillsIn slots fills ∧ ∀ p ∈ shared, ∀ j (hj : j < p.1.length),
      slots[p.2 + j]? = some (.entry p.1[j]) := by
  simp only [slotsHold, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun p hp j hj => ?_⟩
  exact h.2 p hp (p.1[j], j) (List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩)

end
end LeanVM.Compiler
