module

public import ProverAsm.Model.Witness.Columns.Values
import Common.Log2Ceil
import Mathlib.Tactic.SplitIfs

/-!
# The witness build is the specification's

`build_eq`: at the verifier's layout of an execution's sizes, with the tables' columns those of
`colsOf` (the tables' fill, an input) and the run's data agreeing with the rows (`RunAgrees`),
`build` succeeds at every chunk size, its columns (`Witness::columns`) are `colsOf`'s, and its
stack, zero-padded to `2^stackLog` words, is `stackArray`'s. `build_witness` puts it against
`witness?`.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover Bufs

/-- `Shape::new(n, KECCAK_DEPTH).n_log()` is the `KECCAK` table's log-height. -/
theorem nStepsLog_eq (n : Nat) : nStepsLog n = max (log2Ceil n) keccakMinStepsLog := by
  unfold nStepsLog
  rw [keccakMinStepsLog_eq]
  have h9 : log2Ceil (2 ^ 9) = 9 := by rw [log2Ceil_eq_clog, Nat.clog_pow _ _ (by omega)]
  split_ifs with hn
  · rw [h9]
    have := Nat.clog_mono_right 2 (show n ≤ 2 ^ 9 by omega)
    rw [← log2Ceil_eq_clog, ← log2Ceil_eq_clog, h9] at this
    omega
  · have := Nat.clog_mono_right 2 (show 2 ^ 9 ≤ n by omega)
    rw [← log2Ceil_eq_clog, ← log2Ceil_eq_clog, h9] at this
    omega

/-- The committed words: the placed columns rounded up to a whole lane, within the stack. -/
theorem committed_bounds (P sl : Nat) (hsl : 6 ≤ sl) (hP : P ≤ 2 ^ sl) :
    P ≤ committedLanes P sl <<< (sl - 6) ∧ committedLanes P sl <<< (sl - 6) ≤ 2 ^ sl := by
  unfold committedLanes
  rw [Nat.shiftLeft_eq, show Whir.initialFold = 6 from rfl]
  have hD : 0 < 2 ^ (sl - 6) := Nat.two_pow_pos _
  have h64 : 2 ^ sl = 2 ^ (sl - 6) * 64 := by
    rw [show 64 = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
  generalize 2 ^ (sl - 6) = D at hD h64
  have h1 := Nat.div_add_mod (P + D - 1) D
  have h2 := Nat.mod_lt (P + D - 1) hD
  have h3 : (P + D - 1) / D < 65 := Nat.div_lt_of_lt_mul (by rw [h64] at hP; omega)
  constructor
  · rw [Nat.mul_comm]; omega
  · rw [h64, Nat.mul_comm D]; exact Nat.mul_le_mul_right D (show (P + D - 1) / D ≤ 64 by omega)

/-- The layout's facts `build` needs. -/
theorem layout_facts {bytecode : List K} {κ : Nat} {acc : Rows} {L : Layout}
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L) :
    L.logMemory = κ ∧ minLogMem ≤ κ ∧ acc.tabs.size = 6 ∧
      keccakLog L = nStepsLog (acc.tabs.getD 5 #[]).size ∧
      L.placements = (placementsOf (kappasOf L)).1 ∧ L.stackLog = (placementsOf (kappasOf L)).2.1 ∧
      6 ≤ L.stackLog ∧ placedTotal (kappasOf L) ≤ 2 ^ L.stackLog ∧
      L.stackLanes = committedLanes (placedTotal (kappasOf L)) L.stackLog := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := buildLayout_some hL
  simp only [List.length_map, Array.length_toList] at h3
  refine ⟨h1, h2, h3, ?_, h5, h6, ?_, placedTotal_le _ L h6, ?_⟩
  · rw [nStepsLog_eq]
    unfold keccakLog
    rw [h4]
    have hk : opKeccak < acc.tabs.size := by rw [h3]; decide
    have h5' : acc.tabs[opKeccak]? = some acc.tabs[opKeccak] := Array.getElem?_eq_getElem hk
    have hf : tableLogFloors[opKeccak]? = some keccakMinStepsLog := rfl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_map,
      Array.getElem?_toList, Array.getD_eq_getD_getElem?, h5', hf, Option.map_some, Option.getD_some]
    rw [show (5 : Nat) = opKeccak from rfl, h5', Option.getD_some]
  · rw [h6, placementsOf_eq]; exact (Nat.le_max_left _ _).trans' (by decide)
  · rw [h7, placementsOf_eq, h6, placementsOf_eq]

theorem getElem_eq_getD' {α : Type} (a : Array α) {i : Nat} (h : i < a.size) (d : α) :
    a[i] = a.getD i d := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- A window of `q` equal to a column word by word is the column. -/
theorem extract_eq (q col : Array K) (a n : Nat) (h : a + n ≤ q.size) (hc : col.size = n)
    (hv : ∀ j < n, q.getD (a + j) 0 = col.getD j 0) : q.extract a (a + n) = col := by
  apply Array.ext (by simp; omega)
  intro j h1 h2
  rw [Array.getElem_extract, getElem_eq_getD' q (by omega) 0, getElem_eq_getD' col h2 0, hv j (by omega)]

/-- **The stack is the committed words, zero-padded.** -/
theorem stack_eq (L : Layout) (acc : Rows) (hpl : L.placements = (placementsOf (kappasOf L)).1)
    (hlog : L.stackLog = (placementsOf (kappasOf L)).2.1)
    (hmem : acc.mem.size = 2 ^ L.logMemory) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    (img : MemoryImage L.logMemory) (q : Array K) (hqs : placedTotal (kappasOf L) ≤ q.size)
    (hqle : q.size ≤ 2 ^ L.stackLog)
    (hqv : ∀ p < q.size, q.getD p 0 = (stackArray L (colsOf img acc L.tableLogHeights)).getD p 0) :
    stackArray L (colsOf img acc L.tableLogHeights) = q ++ Array.replicate (2 ^ L.stackLog - q.size) 0 := by
  have hstk := stackArray_colsOf acc L hpl hlog hmem hbc img
  apply Array.ext (by rw [hstk.1]; simp; omega)
  intro p h1 h2
  rw [getElem_eq_getD' _ h1 0]
  by_cases hp : p < q.size
  · rw [Array.getElem_append_left hp, getElem_eq_getD' q hp 0, hqv p hp]
  · rw [Array.getElem_append_right (by omega), hstk.2.2 p (by omega)]
    simp

/-- **The columns `Witness::columns` reads back** from the committed words and the `KECCAK` words'
buffers are `colsOf`'s. -/
theorem columns_eq (L : Layout) (acc : Rows) (hpl : L.placements = (placementsOf (kappasOf L)).1)
    (hlog : L.stackLog = (placementsOf (kappasOf L)).2.1)
    (hmem : acc.mem.size = 2 ^ L.logMemory) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    (img : MemoryImage L.logMemory) (q : Array K) (words inputs : Array (Array K))
    (hqs : placedTotal (kappasOf L) ≤ q.size)
    (hqv : ∀ p < q.size, q.getD p 0 = (stackArray L (colsOf img acc L.tableLogHeights)).getD p 0)
    (hws : words.size = keccakOutputWords)
    (hwv : ∀ w < 36, words.getD w #[] = (colsOf img acc L.tableLogHeights).getD (116 + w) #[])
    (his : inputs.size = keccakInputWords)
    (hiv : ∀ v < 27, inputs.getD v #[] = (colsOf img acc L.tableLogHeights).getD (152 + v) #[]) :
    StackWitness.columns ⟨q, words, inputs⟩ (StackLayout.ofLayout L) =
      colsOf img acc L.tableLogHeights := by
  have hklen : (kappasOf L).length = 210 := columnKappas_length _ _ _
  have htile := blocks_tile (kappasOf L)
  have h5mem : qkeccak ∈ blockColsOf (kappasOf L) := (mem_blockColsOf_layout L 5).mpr (by decide)
  have hk5 : (kappasOf L).getD qkeccak 0 = keccakLog L + 6 := kappasOf_getD L (by decide)
  have hsp : ∀ c, (stackedPlacements L)[c]? = if c < 210 then some (if c ∈ blockColsOf (kappasOf L)
      then some (placedPair (kappasOf L) c).2 else none) else none := by
    intro c; rw [stackedPlacements_getElem? (kappasOf L) L hpl, hklen]
  have hsplen : (stackedPlacements L).length = 210 := by
    simp [stackedPlacements, hpl, placementsOf_length, hklen]
  have hcs : (colsOf img acc L.tableLogHeights).size = 210 := by simp [colsOf]
  have hqk : (((stackedPlacements L).getD qkeccak none).map (·.index)).getD 0 =
      offOf (kappasOf L) qkeccak := by
    have h5m' : (5 : Nat) ∈ blockColsOf (kappasOf L) := h5mem
    rw [List.getD_eq_getElem?_getD, hsp]
    simp [h5m', placedPair, qkeccak]
  unfold StackWitness.columns
  simp only [StackLayout.ofLayout, hqk]
  apply Array.ext
  · rw [size_fold_set_add inputs.size (keccakBase + keccakInw) (fun k ↦ inputs.getD k #[]),
      size_fold_set_add words.size (keccakBase + keccakOut) (fun k ↦ words.getD k #[]), hcs]
    simp only [List.size_toArray, List.length_map, List.length_zipIdx, hsplen]
  intro c h1 h2
  rw [hcs] at h2
  rw [getElem_eq_getD' _ h1 #[], getElem_eq_getD' _ (by rw [hcs]; exact h2) #[]]
  rw [getD_fold_set_add inputs.size (keccakBase + keccakInw) 27 (his.trans keccakInputWords_eq)
      (fun k ↦ inputs.getD k #[]) _ (by
        rw [size_fold_set_add words.size (keccakBase + keccakOut) (fun k ↦ words.getD k #[])]
        simp only [List.size_toArray, List.length_map, List.length_zipIdx, hsplen]
        decide) c #[],
    getD_fold_set_add words.size (keccakBase + keccakOut) 36 (hws.trans keccakOutputWords_eq)
      (fun k ↦ words.getD k #[]) _ (by
        simp only [List.size_toArray, List.length_map, List.length_zipIdx, hsplen]
        decide) c #[]]
  rw [show keccakBase + keccakInw = 152 from rfl, show keccakBase + keccakOut = 116 from rfl]
  by_cases hi : 152 ≤ c ∧ c < 152 + 27
  · simp only [hi, and_self, ↓reduceIte]
    rw [hiv _ (by omega), show 152 + (c - 152) = c by omega]
  simp only [hi, ↓reduceIte]
  by_cases hw : 116 ≤ c ∧ c < 116 + 36
  · simp only [hw, and_self, ↓reduceIte]
    rw [hwv _ (by omega), show 116 + (c - 116) = c by omega]
  simp only [hw, ↓reduceIte]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
    hsp c]
  simp only [h2, ↓reduceIte]
  simp only [Option.map_some, Option.getD_some, qkeccakSlotOf_eq, Nat.zero_add]
  rcases hs : keccakSlot c with _ | s
  · -- a column with a block of its own
    have hb : c ∈ blockColsOf (kappasOf L) := (mem_blockColsOf_layout L c).mpr ⟨h2, by
      intro h; rw [keccakSlot_eq] at hs; simp [h] at hs, by
      intro h; by_cases h' : c < 116
      · rw [keccakSlot_eq] at hs; simp [show ¬ (73 ≤ c ∧ c < 87) by omega, show 91 ≤ c by omega, h'] at hs
      · omega⟩
    simp only [hb, ↓reduceIte, placedPair]
    have hpl' := placement_block L hpl hb
    refine extract_eq q _ (offOf (kappasOf L) c) (2 ^ (kappasOf L).getD c 0)
      (by have := htile.1 c hb; omega) ?_ fun j hj ↦ ?_
    · rw [size_colsOf img acc _ hmem hbc h2, kappasOf_getD L h2]
    · rw [hqv _ (by have := htile.1 c hb; omega)]
      exact stack_colsOf L acc hpl hlog hmem hbc img hpl' hj
  · -- a column `q_keccak` carries
    have hc73 : 73 ≤ c ∧ c < 116 := by
      rw [keccakSlot_eq] at hs; split_ifs at hs <;> simp_all <;> omega
    have hkc : kappaAt L.logMemory L.logBytecode L.tableLogHeights c = keccakLog L :=
      kappaAt_keccak _ hc73.1 h2
    obtain ⟨hfit, hval⟩ := colsOf_slot (lb := L.logBytecode) (κ := L.logMemory) img acc
      L.tableLogHeights h2 hs
    rw [hkc] at hfit hval
    simp only [show kappaAt L.logMemory L.logBytecode L.tableLogHeights 5 = keccakLog L + 6 from rfl] at hfit
    have hend := htile.1 qkeccak h5mem
    rw [hk5] at hend
    refine extract_eq q _ (offOf (kappasOf L) qkeccak + s * 2 ^ keccakLog L) (2 ^ keccakLog L)
      (by rw [Nat.add_one_mul] at hfit; omega) ?_ fun j hj ↦ ?_
    · rw [size_colsOf img acc _ hmem hbc h2, hkc]
    · have hlt : s * 2 ^ keccakLog L + j < 2 ^ ((kappasOf L).getD qkeccak 0) := by
        rw [hk5]; rw [Nat.add_one_mul] at hfit; omega
      rw [hqv _ (by rw [Nat.add_one_mul] at hfit; omega), Nat.add_assoc,
        stack_colsOf L acc hpl hlog hmem hbc img (placement_block L hpl h5mem) hlt, hval j hj]
      rfl

/-- Written slots read back. -/
theorem map_getD_eq (a : Array (Option K)) (col : Array K) (hs : a.size = col.size)
    (hv : ∀ j < a.size, a.getD j none = some (col.getD j 0)) : a.map (·.getD 0) = col := by
  apply Array.ext (by simp [hs])
  intro j h1 h2
  have := hv j (by simpa using h1)
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j < a.size by simpa using h1),
    Array.getElem?_eq_getElem h2, Option.getD_some] at this
  simp [this]

theorem mem_some {a : Array (Option K)} (hv : ∀ j < a.size, (a.getD j none).isSome) :
    ∀ x ∈ a, id x = some (x.getD 0) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
  have := hv j hj
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at this
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
  simp [hv]

theorem size_getD_replicate {n m : Nat} (h : n = m) (s w : Nat) :
    ((Array.replicate n (Array.replicate s (none : Option K))).getD w #[]).size =
      if w < m then s else 0 := by
  subst h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

theorem get_replicate_none (q s n m : Nat) (buf : Buf) (p : Nat) :
    Bufs.get ⟨Array.replicate q none, Array.replicate n (Array.replicate s none),
      Array.replicate m (Array.replicate s none)⟩ buf p = none := by
  have hr : ∀ (k : Nat), (Array.replicate k (none : Option K)).getD p none = none := by
    intro k; rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  have hrr : ∀ (k i : Nat), ((Array.replicate k (Array.replicate s (none : Option K))).getD i #[]).getD p
      none = none := by
    intro k i
    rw [Array.getD_eq_getD_getElem? (xs := Array.replicate k _), Array.getElem?_replicate]
    split
    · exact hr s
    · rfl
  cases buf
  · exact hr q
  · exact hrr n _
  · exact hrr m _

/-- **The witness build is the specification's**: at the verifier's layout `L` of the rows' sizes,
with every table's column `fill t i` with a window the one `colsOf` holds (`FillsTables`: the `KECCAK`
input lanes' are not read) and the run's data agreeing with the rows, `build` succeeds at every chunk size `chunk` of the memory fill's parallel loop, its columns
(`Witness::columns`) are `colsOf`'s, the specification's stack is its committed words
zero-padded to `2^stackLog`, and those are the layout's `stackLanes` lanes of `2^(stackLog - 6)`
words. -/
theorem build_eq {κ : Nat} (img : MemoryImage κ) (acc : Rows) (bytecode : List K) (L : Layout)
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    (r : Run) (hr : RunAgrees img acc r) (fill : Nat → Nat → Array K)
    (hfill : FillsTables acc L.tableLogHeights fill)
    (chunk : Nat) (hchunk : 0 < chunk) :
    ∃ w, build chunk fill r (StackLayout.ofLayout L) = some w ∧
      w.columns (StackLayout.ofLayout L) = colsOf img acc L.tableLogHeights ∧
      stackArray L (colsOf img acc L.tableLogHeights) =
        w.q ++ Array.replicate (2 ^ L.stackLog - w.q.size) 0 ∧
      w.q.size = L.stackLanes <<< (L.stackLog - 6) := by
  obtain ⟨hκ, hmin, h6, hsteps, hpl, hlog, hsl, hPle, hlanes⟩ := layout_facts hL
  subst hκ
  obtain ⟨hPq, hqle⟩ := committed_bounds _ _ hsl hPle
  rw [← hlanes] at hPq hqle
  have hcl : committedLen L.stackLog L.stackLanes = some (L.stackLanes <<< (L.stackLog - 6)) := by
    simp [committedLen, logBatch, show Whir.initialFold = 6 from rfl, hsl]
  have hklen : (kappasOf L).length = 210 := columnKappas_length _ _ _
  obtain ⟨wins0, hsplit, hsz0, hwins0⟩ := splitStack_placed (kappasOf L) L hpl
    ⟨Array.replicate (L.stackLanes <<< (L.stackLog - 6)) none,
      Array.replicate keccakOutputWords (Array.replicate (2 ^ L.tableLogHeights.getD opKeccak 0) none),
      Array.replicate keccakInputWords (Array.replicate (2 ^ L.tableLogHeights.getD opKeccak 0) none)⟩
    (by simpa using hPq)
  have h5mem : qkeccak ∈ blockColsOf (kappasOf L) := (mem_blockColsOf_layout L 5).mpr (by decide)
  have hk5 : (kappasOf L).getD qkeccak 0 = keccakLog L + 6 := kappasOf_getD L (by decide)
  have hW := buildWins_getD (kappasOf L) wins0 (keccakLog L) _ rfl (by rw [hsz0, hklen]) hwins0 hk5 h5mem
  have hqk : (virtualWindows wins0 (2 ^ L.tableLogHeights.getD opKeccak 0)).getD qkeccak Win.empty =
      ⟨.stack, offOf (kappasOf L) qkeccak, 2 ^ (keccakLog L + 6)⟩ := by
    rw [virtualWindows_getD_low _ _ (by rw [hsz0, hklen]; omega) (by decide), hwins0]
    simp only [h5mem, ↓reduceIte, hk5]
  simp only [build, StackLayout.ofLayout, hcl, hsplit, Option.bind_some, bind, pure, failure]
  generalize hWd : spareWindows ((virtualWindows wins0 (2 ^ L.tableLogHeights.getD opKeccak 0)).set! qkeccak
    Win.empty) ((virtualWindows wins0 (2 ^ L.tableLogHeights.getD opKeccak 0)).getD qkeccak Win.empty)
    (2 ^ L.tableLogHeights.getD opKeccak 0) = W at hW
  rw [hqk]
  -- the stages' facts
  have hR := hr.keccakRows
  have hn : 2 ^ nStepsLog r.keccakRows = 2 ^ keccakLog L := by rw [hR, hsteps]
  have hhh : 2 ^ keccakLog L = 2 ^ L.tableLogHeights.getD opKeccak 0 := rfl
  have hstp : 0 < 2 ^ keccakLog L := Nat.two_pow_pos _
  have hnot : ¬ (2 ^ (keccakLog L + 6) < qkeccakSlots * 2 ^ L.tableLogHeights.getD opKeccak 0) := by
    rw [qkeccakSlots_eq, Nat.pow_add, ← hhh]; omega
  have hplace : ∀ b, place b ⟨.stack, offOf (kappasOf L) qkeccak,
      qkeccakSlots * 2 ^ L.tableLogHeights.getD opKeccak 0⟩ r.blocks r.keccakRows =
      some (Nat.fold (2 ^ nStepsLog r.keccakRows) (fun x _ b ↦ placeStep ⟨.stack, offOf (kappasOf L) qkeccak,
        qkeccakSlots * 2 ^ L.tableLogHeights.getD opKeccak 0⟩ (2 ^ nStepsLog r.keccakRows)
          (stateSlotsAt r.blocks x) x b) b) := by
    intro b
    have hc : r.blocks.size = r.keccakRows ∧
        qkeccakSlots * 2 ^ L.tableLogHeights.getD opKeccak 0 = qkeccakSlots * 2 ^ nStepsLog r.keccakRows :=
      ⟨hr.blocksSize, by rw [hn]⟩
    simp only [place, hc, and_self, ↓reduceIte]
  have hwin : ∀ c, W.getD c Win.empty = buildWinOf (kappasOf L) (2 ^ keccakLog L) c := hW
  have hmemlen : ∀ c < 4, (W.getD c Win.empty).len = r.mem.len := by
    intro c hc
    rw [hwin, hr.memLen]
    have hb : c ∈ blockColsOf (kappasOf L) := (mem_blockColsOf_layout L c).mpr (by omega)
    unfold buildWinOf
    simp only [show ¬ (73 ≤ c ∧ c < 87) by omega, show ¬ (116 ≤ c ∧ c < 152) by omega,
      show ¬ (152 ≤ c ∧ c < 179) by omega, hb, show c ≠ qkeccak by simp [qkeccak]; omega, ne_eq,
      not_false_eq_true, and_self, ↓reduceIte]
    rw [kappasOf_getD L (by omega)]
    simp [kappaAt, hc]
  have hchk : ((List.range 4).all fun c ↦ (W.getD c Win.empty).len == r.mem.len) = true := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    exact hmemlen
  simp only [hnot, ↓reduceIte, hplace, Option.bind_some, hchk, Bool.not_true, Bool.false_eq_true]
  -- the words the buffers should hold, and the stages
  have hstk := stackArray_colsOf acc L hpl hlog hmem hbc img
  have htile := blocks_tile (kappasOf L)
  have hwt := fun c (hc : c < 210) j (hj : j < (buildWinOf (kappasOf L) (2 ^ keccakLog L) c).len) ↦
    window_target L acc hpl hlog hmem hbc img hc hj
  generalize hb0 : (⟨Array.replicate (L.stackLanes <<< (L.stackLog - 6)) none,
    Array.replicate keccakOutputWords (Array.replicate (2 ^ L.tableLogHeights.getD opKeccak 0) none),
    Array.replicate keccakInputWords (Array.replicate (2 ^ L.tableLogHeights.getD opKeccak 0) none)⟩ : Bufs)
    = b0
  have hlenq : b0.len .stack = L.stackLanes <<< (L.stackLog - 6) := by
    subst hb0; exact Array.size_replicate
  have hlenw : ∀ w, b0.len (.word w) = if w < 36 then 2 ^ keccakLog L else 0 := by
    intro w; subst hb0; exact size_getD_replicate keccakOutputWords_eq _ _
  have hleni : ∀ v, b0.len (.input v) = if v < 27 then 2 ^ keccakLog L else 0 := by
    intro v; subst hb0; exact size_getD_replicate keccakInputWords_eq _ _
  have hgood0 : b0.Good (target L (colsOf img acc L.tableLogHeights)) := by
    subst hb0
    intro buf p v hp
    rw [get_replicate_none] at hp
    cases hp
  -- `split_stack`'s zeroing
  obtain ⟨stA, covA⟩ := zeroTail_stage (T := target L (colsOf img acc L.tableLogHeights)) b0
    (placedTotal (kappasOf L)) fun p hp _ ↦ hstk.2.2 p hp
  generalize hbA : zeroTail b0 (placedTotal (kappasOf L)) = bA at stA covA
  -- the committed states
  obtain ⟨stB, covB⟩ := place_stage (T := target L (colsOf img acc L.tableLogHeights)) bA
    ⟨.stack, offOf (kappasOf L) qkeccak, qkeccakSlots * 2 ^ L.tableLogHeights.getD opKeccak 0⟩
    (2 ^ nStepsLog r.keccakRows) (stateSlotsAt r.blocks) fun x hx k hk _ ↦ by
      rw [hn] at hx ⊢
      have hpl5 := placement_block L hpl h5mem
      have hlt : k * 2 ^ keccakLog L + x < 2 ^ ((kappasOf L).getD qkeccak 0) := by
        rw [hk5, Nat.pow_add]
        have : k + 1 ≤ 2 ^ 6 := by rw [qkeccakSlots_eq] at hk; omega
        have := Nat.mul_le_mul_left (2 ^ keccakLog L) this
        rw [Nat.mul_add_one] at this
        rw [Nat.mul_comm k]; omega
      show _ = (stackArray L _).getD (offOf (kappasOf L) qkeccak + (k * 2 ^ keccakLog L + x)) 0
      rw [stack_colsOf L acc hpl hlog hmem hbc img hpl5 hlt, colsOf_getD img acc _ (by decide)]
      show _ = (qkeccakColumn _ _ _).getD _ 0
      exact stateSlotsAt_eq _ _ _ (by rw [hr.blocksSize, hR]) (fun x hx ↦ hr.blocks x (by omega)) hx hk
  generalize hbB : Nat.fold (2 ^ nStepsLog r.keccakRows) (fun x _ b ↦ placeStep ⟨.stack,
    offOf (kappasOf L) qkeccak, qkeccakSlots * 2 ^ L.tableLogHeights.getD opKeccak 0⟩
    (2 ^ nStepsLog r.keccakRows) (stateSlotsAt r.blocks x) x b) bA = bB at stB covB
  -- the tables' columns
  obtain ⟨stC, covC⟩ := fillTables_stage (T := target L (colsOf img acc L.tableLogHeights)) bB W fill
    fun t ht i hi j hj _ ↦ by
      obtain ⟨h1, -, h3⟩ := tableIndexOf_base ht hi
      simp only [tableWin, hwin] at hj ⊢
      have hk : ¬ (t = opKeccak ∧ keccakIn ≤ i ∧ i < keccakOut) := by
        rintro ⟨rfl, hi1, hi2⟩
        rw [keccakIn_eq] at hi1
        rw [keccakOut_eq] at hi2
        rw [show globalColumnBases.getD opKeccak 0 = 73 from rfl] at hj
        have hnb : 73 + i ∉ blockColsOf (kappasOf L) :=
          fun h ↦ ((mem_blockColsOf_layout L _).mp h).2.2 ⟨by omega, by omega⟩
        unfold buildWinOf at hj
        simp only [show ¬ (73 ≤ 73 + i ∧ 73 + i < 87) by omega, show ¬ (116 ≤ 73 + i ∧ 73 + i < 152) by omega,
          show ¬ (152 ≤ 73 + i ∧ 73 + i < 179) by omega, hnb, false_and, ↓reduceIte, Win.empty] at hj
        omega
      rw [hwt _ h3 j hj, hfill t ht i hi hk, colsOf_table img acc _ ht hi]
  generalize hbC : fillTables bB W fill = bC at stC covC
  -- the memory image's columns
  have hTD : ∀ i < r.mem.len, MemTarget (target L (colsOf img acc L.tableLogHeights)) bC W
      (gPowers r.span) r.mem i := by
    intro i hi c hc _
    have hlen : i < (buildWinOf (kappasOf L) (2 ^ keccakLog L) c).len := by
      rw [← hwin, hmemlen c hc]; exact hi
    rw [hr.memLen] at hi
    rw [hwin c, hwt c (by omega) i hlen, cellValues_eq img acc r hr _ hi hc]
  have hD : Stage (target L (colsOf img acc L.tableLogHeights)) bC
      (if r.mem.len < block then fillMemorySmall bC W (gPowers r.span) r.mem
        else fillMemoryLarge chunk bC W (gPowers r.span) r.mem) ∧
      ∀ i < r.mem.len, ∀ buf p, MemSlot bC W i buf p →
        ((if r.mem.len < block then fillMemorySmall bC W (gPowers r.span) r.mem
          else fillMemoryLarge chunk bC W (gPowers r.span) r.mem).get buf p).isSome := by
    split_ifs with hsmall
    · exact fillMemorySmall_stage bC W _ r.mem hsmall hTD
    · refine fillMemoryLarge_stage chunk hchunk bC W _ r.mem ?_ hTD
      rw [hr.memLen]
      have h10 : 10 ≤ L.logMemory := by
        by_contra hlt
        have := Nat.pow_lt_pow_right (show 1 < 2 by omega) (show L.logMemory < 10 by omega)
        rw [hr.memLen] at hsmall
        exact hsmall (by simpa [block] using this)
      exact Nat.pow_dvd_pow 2 h10
  obtain ⟨stD, covD⟩ := hD
  generalize hbD : (if r.mem.len < block then fillMemorySmall bC W (gPowers r.span) r.mem
    else fillMemoryLarge chunk bC W (gPowers r.span) r.mem) = bD at stD covD
  -- the bytecode counters
  have h4mem : 4 ∈ blockColsOf (kappasOf L) := (mem_blockColsOf_layout L 4).mpr (by decide)
  have hW4 : W.getD 4 Win.empty = ⟨.stack, offOf (kappasOf L) 4, 2 ^ L.logBytecode⟩ := by
    rw [hwin, buildWinOf_of_block h4mem (by decide) (by decide) (by decide), kappasOf_getD L (by decide)]
    rfl
  obtain ⟨stE, covE⟩ := fillBytecode_stage (T := target L (colsOf img acc L.tableLogHeights)) bD W
    (gPowers r.span) r.bytecodeCount fun i hi _ ↦ by
      have hlen : i < (buildWinOf (kappasOf L) (2 ^ keccakLog L) 4).len := by rw [← hwin]; exact hi
      rw [hW4] at hi
      have hi' : i < acc.bc.size := by rw [hbc]; exact hi
      obtain ⟨hlt, hg⟩ := hr.bcCount i hi'
      rw [hwin 4, hwt 4 (by decide) i hlen, getD_gPowers hlt, hg, colsOf_getD img acc _ (by decide)]
      rfl
  generalize hbE : fillBytecode bD W (gPowers r.span) r.bytecodeCount = bE at stE covE
  -- every slot is written
  have hlA : ∀ buf, bA.len buf = b0.len buf := stA.len
  have hlB : ∀ buf, bB.len buf = b0.len buf := fun buf ↦ (stB.len buf).trans (hlA buf)
  have hlC : ∀ buf, bC.len buf = b0.len buf := fun buf ↦ (stC.len buf).trans (hlB buf)
  have hlD : ∀ buf, bD.len buf = b0.len buf := fun buf ↦ (stD.len buf).trans (hlC buf)
  have mD : ∀ buf p, (bD.get buf p).isSome → (bE.get buf p).isSome := stE.mono
  have mC : ∀ buf p, (bC.get buf p).isSome → (bE.get buf p).isSome := fun buf p h ↦ mD _ _ (stD.mono _ _ h)
  have mB : ∀ buf p, (bB.get buf p).isSome → (bE.get buf p).isSome := fun buf p h ↦ mC _ _ (stC.mono _ _ h)
  have mA : ∀ buf p, (bA.get buf p).isSome → (bE.get buf p).isSome := fun buf p h ↦ mB _ _ (stB.mono _ _ h)
  have hW5 : ∀ i < 14, tableWin W 5 i = ⟨.stack, offOf (kappasOf L) qkeccak +
      qkeccakSlots * 2 ^ keccakLog L + i * 2 ^ keccakLog L, 2 ^ keccakLog L⟩ := by
    intro i hi
    simp only [tableWin, show globalColumnBases.getD 5 0 = 73 from rfl, hwin]
    rw [buildWinOf_spare (by omega) (by omega), Nat.add_sub_cancel_left]
  have hcover : ∀ buf p, p < b0.len buf → (bE.get buf p).isSome := by
    intro buf p hp
    cases buf with
    | stack =>
      rw [hlenq] at hp
      by_cases hP : placedTotal (kappasOf L) ≤ p
      · exact mA _ _ (covA p hP (by rw [show b0.q.size = b0.len .stack from rfl, hlenq]; exact hp))
      obtain ⟨c, hc, hin⟩ := htile.2.2 p (by omega)
      obtain ⟨hc210, hns, hnv⟩ := (mem_blockColsOf_layout L c).mp hc
      have hkc := kappasOf_getD L hc210
      rcases (show c < 4 ∨ c = 4 ∨ c = 5 ∨ 6 ≤ c by omega) with h | h | h | h
      · -- the memory image
        have hWc : W.getD c Win.empty = ⟨.stack, offOf (kappasOf L) c, 2 ^ L.logMemory⟩ := by
          rw [hwin, buildWinOf_of_block hc (by simp [qkeccak]; omega) (by omega) (by omega), hkc]
          simp [kappaAt, h]
        have hk : (kappasOf L).getD c 0 = L.logMemory := by rw [hkc]; simp [kappaAt, h]
        rw [hk] at hin
        refine mD _ _ (covD (p - offOf (kappasOf L) c) (by rw [hr.memLen]; omega) _ _
          ⟨c, h, by rw [hWc], ?_, ?_⟩)
        · rw [hWc]; dsimp only; omega
        · rw [hWc, hlC, hlenq]; exact hp
      · -- the bytecode counters
        subst h
        have hk : (kappasOf L).getD 4 0 = L.logBytecode := by rw [hkc]; rfl
        rw [hk] at hin
        have := covE (p - offOf (kappasOf L) 4) (by rw [hW4]; dsimp only; omega)
          (by rw [hW4, hlD, hlenq]; dsimp only; omega)
        rwa [hW4, show offOf (kappasOf L) 4 + (p - offOf (kappasOf L) 4) = p by omega] at this
      · -- `q_keccak`
        have h' : c = qkeccak := h
        subst h'
        rw [hk5] at hin
        have hj : p - offOf (kappasOf L) qkeccak < 64 * 2 ^ keccakLog L := by
          rw [Nat.pow_add] at hin; omega
        have hdm := Nat.div_add_mod (p - offOf (kappasOf L) qkeccak) (2 ^ keccakLog L)
        have hxm := Nat.mod_lt (p - offOf (kappasOf L) qkeccak) hstp
        have hs64 : (p - offOf (kappasOf L) qkeccak) / 2 ^ keccakLog L < 64 :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
        generalize (p - offOf (kappasOf L) qkeccak) / 2 ^ keccakLog L = s at hdm hs64
        generalize (p - offOf (kappasOf L) qkeccak) % 2 ^ keccakLog L = x at hdm hxm
        by_cases hs : s < 50
        · have := covB x (by rw [hn]; exact hxm) s (by rw [qkeccakSlots_eq]; exact hs)
            (by rw [hlA, hlenq]; dsimp only; rw [hn, Nat.mul_comm s]; omega)
          dsimp only at this
          rw [hn, show offOf (kappasOf L) qkeccak + (s * 2 ^ keccakLog L + x) = p by
            rw [Nat.mul_comm s]; omega] at this
          exact mB _ _ this
        · have hi : s - 50 < 14 := by omega
          have hq50 := qkeccakSlots_eq
          have hm := Nat.mul_le_mul_right (2 ^ keccakLog L) (show 50 ≤ s by omega)
          have hsplit' : s * 2 ^ keccakLog L = 50 * 2 ^ keccakLog L + (s - 50) * 2 ^ keccakLog L := by
            rw [← Nat.add_mul]; congr 1; omega
          rw [Nat.mul_comm (2 ^ keccakLog L) s] at hdm
          have hpe : offOf (kappasOf L) qkeccak + qkeccakSlots * 2 ^ keccakLog L +
              (s - 50) * 2 ^ keccakLog L + x = p := by
            rw [hq50]; omega
          have := covC 5 (by decide) (s - 50) (by rw [tableWidths_eq]; simp; omega) x
            (by rw [hW5 _ hi]; exact hxm)
            (by rw [hW5 _ hi, hlB, hlenq]; dsimp only; omega)
          rw [hW5 _ hi] at this
          dsimp only at this
          rw [hpe] at this
          exact mC _ _ this
      · -- a table's column
        obtain ⟨t, ht, i, hi, hti⟩ := exists_table h hc210
        have hWc : tableWin W t i = ⟨.stack, offOf (kappasOf L) c, 2 ^ (kappasOf L).getD c 0⟩ := by
          simp only [tableWin, hti, hwin]
          exact buildWinOf_of_block hc (by simp [qkeccak]; omega) hns (by omega)
        have := covC t ht i hi (p - offOf (kappasOf L) c) (by rw [hWc]; dsimp only; omega)
          (by rw [hWc, hlB, hlenq]; dsimp only; omega)
        rw [hWc, show offOf (kappasOf L) c + (p - offOf (kappasOf L) c) = p by omega] at this
        exact mC _ _ this
    | word w =>
      rw [hlenw] at hp
      split_ifs at hp with hw
      · have hWw : tableWin W 5 (43 + w) = ⟨.word w, 0, 2 ^ keccakLog L⟩ := by
          simp only [tableWin, show globalColumnBases.getD 5 0 + (43 + w) = 116 + w by
            rw [globalColumnBases_eq]; simp; omega, hwin]
          exact buildWinOf_word hw
        have := covC 5 (by decide) (43 + w) (by rw [tableWidths_eq]; simp; omega) p
          (by rw [hWw]; exact hp) (by rw [hWw, hlB, hlenw]; simp only [hw, ↓reduceIte]; omega)
        rw [hWw, Nat.zero_add] at this
        exact mC _ _ this
      · omega
    | input v =>
      rw [hleni] at hp
      split_ifs at hp with hv
      · have hWv : tableWin W 5 (79 + v) = ⟨.input v, 0, 2 ^ keccakLog L⟩ := by
          simp only [tableWin, show globalColumnBases.getD 5 0 + (79 + v) = 152 + v by
            rw [globalColumnBases_eq]; simp; omega, hwin]
          exact buildWinOf_input hv
        have := covC 5 (by decide) (79 + v) (by rw [tableWidths_eq]; simp; omega) p
          (by rw [hWv]; exact hp) (by rw [hWv, hlB, hleni]; simp only [hv, ↓reduceIte]; omega)
        rw [hWv, Nat.zero_add] at this
        exact mC _ _ this
      · omega
  -- the values read back
  have hgood : bE.Good (target L (colsOf img acc L.tableLogHeights)) :=
    stE.good (stD.good (stC.good (stB.good (stA.good hgood0))))
  have hlE : ∀ buf, bE.len buf = b0.len buf := fun buf ↦ (stE.len buf).trans (hlD buf)
  have h0s : b0.words.size = keccakOutputWords ∧ b0.inputs.size = keccakInputWords := by
    subst hb0; simp
  have hws : bE.words.size = keccakOutputWords :=
    stE.sizes.1.trans (stD.sizes.1.trans (stC.sizes.1.trans (stB.sizes.1.trans (stA.sizes.1.trans h0s.1))))
  have his : bE.inputs.size = keccakInputWords :=
    stE.sizes.2.trans (stD.sizes.2.trans (stC.sizes.2.trans (stB.sizes.2.trans (stA.sizes.2.trans h0s.2))))
  have hval : ∀ buf p, p < b0.len buf →
      bE.get buf p = some (target L (colsOf img acc L.tableLogHeights) buf p) := by
    intro buf p hp
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hcover buf p hp)
    rw [hv, hgood buf p v hv]
  have hqsz : bE.q.size = L.stackLanes <<< (L.stackLog - 6) := (hlE .stack).trans hlenq
  have hwk : ∀ c, 116 ≤ c → c < 179 → ((colsOf img acc L.tableLogHeights).getD c #[]).size =
      2 ^ keccakLog L := by
    intro c h1 h2
    rw [size_colsOf img acc _ hmem hbc (by omega), kappaAt_keccak _ (by omega) (by omega)]
    rfl
  have hword : ∀ w < 36, (bE.words.getD w #[]).map (·.getD 0) =
      (colsOf img acc L.tableLogHeights).getD (116 + w) #[] := by
    intro w hw
    have hl : (bE.words.getD w #[]).size = 2 ^ keccakLog L := by
      have := hlE (.word w); rw [hlenw] at this; simpa [Bufs.len, hw] using this
    refine map_getD_eq _ _ (by rw [hl, hwk _ (by omega) (by omega)]) fun j hj ↦ ?_
    have := hval (.word w) j (by rw [hlenw]; simp only [hw, ↓reduceIte]; omega)
    exact this
  have hinput : ∀ v < 27, (bE.inputs.getD v #[]).map (·.getD 0) =
      (colsOf img acc L.tableLogHeights).getD (152 + v) #[] := by
    intro v hv
    have hl : (bE.inputs.getD v #[]).size = 2 ^ keccakLog L := by
      have := hleni v; rw [← hlE] at this; simpa [Bufs.len, hv] using this
    refine map_getD_eq _ _ (by rw [hl, hwk _ (by omega) (by omega)]) fun j hj ↦ ?_
    exact hval (.input v) j (by rw [hleni]; simp only [hv, ↓reduceIte]; omega)
  have hqv : ∀ p < bE.q.size, bE.q.getD p none =
      some ((stackArray L (colsOf img acc L.tableLogHeights)).getD p 0) := fun p hp ↦
    hval .stack p (by rw [← hlE]; exact hp)
  have hqsome := mem_some (a := bE.q) fun p hp ↦ by rw [hqv p hp]; rfl
  have hwsome : ∀ x ∈ bE.words, x.mapM id = some (x.map (·.getD 0)) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Array.mem_iff_getElem.mp hx
    rw [hws, keccakOutputWords_eq] at hw
    refine mapM_eq_some _ _ _ (mem_some fun j hj ↦ ?_)
    have := hval (.word w) j (by
      rw [hlenw]; simp only [hw, ↓reduceIte]
      have := hlE (.word w); rw [hlenw] at this
      simp only [Bufs.len, hw, ↓reduceIte, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (show w < bE.words.size by rw [hws, keccakOutputWords_eq]; exact hw),
        Option.getD_some] at this
      omega)
    simp only [Bufs.get, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (show w < bE.words.size by rw [hws, keccakOutputWords_eq]; exact hw),
      Option.getD_some] at this
    rw [Array.getD_eq_getD_getElem?, this]; rfl
  have hisome : ∀ x ∈ bE.inputs, x.mapM id = some (x.map (·.getD 0)) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Array.mem_iff_getElem.mp hx
    rw [his, keccakInputWords_eq] at hv
    refine mapM_eq_some _ _ _ (mem_some fun j hj ↦ ?_)
    have := hval (.input v) j (by
      rw [hleni]; simp only [hv, ↓reduceIte]
      have := hlE (.input v); rw [hleni] at this
      simp only [Bufs.len, hv, ↓reduceIte, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (show v < bE.inputs.size by rw [his, keccakInputWords_eq]; exact hv),
        Option.getD_some] at this
      omega)
    simp only [Bufs.get, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (show v < bE.inputs.size by rw [his, keccakInputWords_eq]; exact hv),
      Option.getD_some] at this
    rw [Array.getD_eq_getD_getElem?, this]; rfl
  rw [mapM_eq_some bE.q id (·.getD 0) hqsome, Option.bind_some,
    mapM_eq_some bE.words _ (fun x ↦ x.map (·.getD 0)) hwsome, Option.bind_some,
    mapM_eq_some bE.inputs _ (fun x ↦ x.map (·.getD 0)) hisome, Option.bind_some]
  have hqv' : ∀ p < (bE.q.map (·.getD 0)).size, (bE.q.map (·.getD 0)).getD p 0 =
      (stackArray L (colsOf img acc L.tableLogHeights)).getD p 0 := by
    intro p hp
    rw [Array.size_map] at hp
    simp [Array.getD_eq_getD_getElem?, hp]
    have := hqv p hp
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp, Option.getD_some] at this
    rw [this]; rfl
  have hqs : placedTotal (kappasOf L) ≤ (bE.q.map (·.getD 0)).size := by rw [Array.size_map, hqsz]; exact hPq
  refine ⟨_, rfl, columns_eq L acc hpl hlog hmem hbc img _ _ _ hqs hqv' (by simp [hws])
    (fun w hw ↦ ?_) (by simp [his]) (fun v hv ↦ ?_),
    stack_eq L acc hpl hlog hmem hbc img _ hqs (by rw [Array.size_map, hqsz]; exact hqle) hqv',
    by rw [Array.size_map, hqsz]⟩
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_getElem (show w < bE.words.size by rw [hws, keccakOutputWords_eq]; exact hw)]
    rw [← hword w hw, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (show w < bE.words.size by rw [hws, keccakOutputWords_eq]; exact hw)]
    rfl
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_getElem (show v < bE.inputs.size by rw [his, keccakInputWords_eq]; exact hv)]
    rw [← hinput v hv, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (show v < bE.inputs.size by rw [his, keccakInputWords_eq]; exact hv)]
    rfl

end ProverAsm.Model.Witness.Columns

end
