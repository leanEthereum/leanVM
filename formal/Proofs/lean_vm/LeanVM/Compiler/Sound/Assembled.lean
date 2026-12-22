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
`slotsHold_spec`). `jt_of_chunks`: `__jump_tables`' code, checked chunk by chunk.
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
theorem assemble_toFunctions (fns : List Lowered) (slots : Array KVal)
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

/-! ## `__jump_tables`, chunk by chunk -/

theorem chunked_go_range : ∀ (fuel : ℕ) (code : List OffsetInstruction),
    (code.length + chunkSize - 1) / chunkSize ≤ fuel →
      chunked.go fuel code = (List.range ((code.length + chunkSize - 1) / chunkSize)).map
        fun c => (code.drop (c * chunkSize)).take chunkSize
  | 0, code, h => by
      have : (code.length + chunkSize - 1) / chunkSize = 0 := Nat.le_zero.mp h
      rw [this]
      rfl
  | fuel + 1, [], _ => rfl
  | fuel + 1, a :: code, h => by
      have hcs : chunkSize = 2048 := rfl
      have hm : ((a :: code).length + chunkSize - 1) / chunkSize =
          (((a :: code).drop chunkSize).length + chunkSize - 1) / chunkSize + 1 := by
        rw [List.length_drop, hcs]
        simp only [List.length_cons]
        omega
      have hfuel : (((a :: code).drop chunkSize).length + chunkSize - 1) / chunkSize ≤ fuel := by
        omega
      rw [chunked.go]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [chunked_go_range fuel _ hfuel, hm, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.zero_mul, List.drop_zero]
      refine congrArg _ (List.map_congr_left fun c _ => ?_)
      simp only [Function.comp, List.drop_drop, Nat.succ_mul, Nat.add_comm chunkSize]

theorem chunked_eq (code : List OffsetInstruction) :
    chunked code = (List.range ((code.length + chunkSize - 1) / chunkSize)).map
      fun c => (code.drop (c * chunkSize)).take chunkSize := by
  unfold chunked
  exact chunked_go_range _ _ (by rw [show chunkSize = 2048 from rfl]; omega)

theorem drop_zipIdx {α : Type} : ∀ (l : List α) (n k : ℕ),
    (l.zipIdx n).drop k = (l.drop k).zipIdx (n + k)
  | [], _, _ => by simp
  | _ :: _, _, 0 => rfl
  | a :: l, n, k + 1 => by
      simp only [List.zipIdx_cons, List.drop_succ_cons]
      rw [drop_zipIdx l (n + 1) k, Nat.add_right_comm, Nat.add_assoc]

theorem take_zipIdx {α : Type} : ∀ (l : List α) (n k : ℕ),
    (l.zipIdx n).take k = (l.take k).zipIdx n
  | [], _, _ => by simp
  | _ :: _, _, 0 => rfl
  | a :: l, n, k + 1 => by
      simp only [List.zipIdx_cons, List.take_succ_cons]
      rw [take_zipIdx l (n + 1) k]

theorem resolvedFn_jtOf (l : Layout) (base : ℕ) (slots : Array KVal) :
    resolvedFn l 0 (jtOf base slots) = slots.toList.zipIdx.map fun x =>
      resolveOp l 0 (base + slots.size) (.set (base + x.2) x.1) := by
  simp only [resolvedFn, jtOf, Array.toList_map, Array.toList_zipIdx, List.map_map]
  rfl

theorem jtChunk_eq (l : Layout) (base : ℕ) (slots : Array KVal) (c : ℕ) :
    jtChunk l base slots c =
      ((resolvedFn l 0 (jtOf base slots)).drop (c * chunkSize)).take chunkSize := by
  rw [resolvedFn_jtOf, ← List.map_drop, ← List.map_take, drop_zipIdx, Nat.zero_add, jtChunk,
    take_zipIdx]

theorem jtPart_eq (l : Layout) (base : ℕ) (slots : Array KVal) (c a n : ℕ)
    (h : a + n ≤ chunkSize) :
    jtPart l base slots c a n = ((jtChunk l base slots c).drop a).take n := by
  rw [jtPart, jtChunk, ← List.map_drop, ← List.map_take, drop_zipIdx, take_zipIdx, List.drop_take,
    List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

/-- **`__jump_tables`, chunk by chunk**: its compiled function, when each chunk is, each chunk
compared in `jtParts` parts. -/
theorem jt_of_chunks {l : Layout} {base : ℕ} {slots : Array KVal} {cf : CompiledFunction}
    (hhead : jtHead slots cf = true)
    (hchunks : ∀ c < cf.chunks.length, ∀ q < jtParts, jtPartOk l base slots cf c q = true) :
    cf = ⟨"", 0, slots.size, chunked (resolvedFn l 0 (jtOf base slots))⟩ := by
  simp only [jtHead, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨⟨⟨hn, he⟩, hc⟩, hl⟩, hle⟩ := hhead
  obtain ⟨n, e, c, ch⟩ := cf
  simp only at hn he hc hl hle hchunks ⊢
  subst hn he hc
  simp only [CompiledFunction.mk.injEq, true_and]
  have hlen : (resolvedFn l 0 (jtOf base slots)).length = slots.size := by
    simp [resolvedFn, jtOf]
  rw [chunked_eq, hlen]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    have hparts : ∀ q < jtParts, ((jtChunk l base slots i).drop (q * jtPartSize)).take jtPartSize =
        ((ch[i]).drop (q * jtPartSize)).take jtPartSize := by
      intro q hq
      have := hchunks i h1 q hq
      have hq' : q * jtPartSize + jtPartSize ≤ chunkSize := by
        have : jtParts * jtPartSize = chunkSize := rfl
        have : (q + 1) * jtPartSize ≤ jtParts * jtPartSize := Nat.mul_le_mul_right _ hq
        rw [Nat.succ_mul] at this
        omega
      simp only [jtPartOk, decide_eq_true_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h1, Option.getD_some, jtPart_eq _ _ _ _ _ _ hq'] at this
      exact this
    have hall : ∀ (L M : List OffsetInstruction), L.length ≤ chunkSize → M.length ≤ chunkSize →
        (∀ q < jtParts, (L.drop (q * jtPartSize)).take jtPartSize =
          (M.drop (q * jtPartSize)).take jtPartSize) → L = M := by
      intro L M hL hM h
      have hps : jtParts * jtPartSize = chunkSize := rfl
      have key : ∀ k ≤ jtParts, L.take (k * jtPartSize) = M.take (k * jtPartSize) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Nat.succ_mul, ← List.take_append_drop (k * jtPartSize) (L.take _),
              ← List.take_append_drop (k * jtPartSize) (M.take _), List.take_take, List.take_take,
              List.drop_take, List.drop_take, Nat.add_sub_cancel_left,
              Nat.min_eq_left (Nat.le_add_right _ _), ih (by omega), h k (by omega)]
      have := key jtParts le_rfl
      rw [hps, List.take_of_length_le hL, List.take_of_length_le hM] at this
      exact this
    have hlL : (jtChunk l base slots i).length ≤ chunkSize := by
      rw [jtChunk_eq]
      exact List.length_take_le _ _
    simp only [List.getElem_map, List.getElem_range]
    rw [← jtChunk_eq]
    exact (hall _ _ hlL (hle _ (List.getElem_mem h1)) hparts).symm

end
end LeanVM.Compiler
