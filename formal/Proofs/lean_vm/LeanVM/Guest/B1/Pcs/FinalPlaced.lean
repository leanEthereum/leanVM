/-
  LeanVM.Guest.B1.Pcs.FinalPlaced

  `pcs_final` is complete, placed: its node at its honest valuation, from its eight callees.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalKids
public import LeanVM.Guest.B1.Pcs.FinalVal
public import LeanVM.Guest.B1.Pcs.FlatGRBK
public import LeanVM.Guest.B1.Pcs.FlatExact
public import LeanVM.Guest.B1.Pcs.LevelBuf
public import LeanVM.Guest.B1.Place.ArmLay
public import LeanVM.Guest.B1.Place.ArmKidsMem
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Common.Find

/-!
# `pcs_final`, placed

`completeAt_flatGRBK` composes `pcs_final` from its eight callees at its honest valuation
`finalVal rd (finalW …)`: its three buffers hold the final polynomial, its scaled copy and the
query records, and a callee reads the caller's words, the buffers and the runs earlier callees
returned.

* `FinalValAt`, `finalVal_at`, `finalVal_gcVals`: the honest valuation's values the composition
  reads.
* `finalLoadOk`, `finalFlat_loads`, `final_loadsAt`: every load of the body is through the record,
  the shape or the inlined grind's table reads, and lies in the caller's words.
* `final_exact`: the body's events are exact at the honest valuation.
* `dispIn`, `dispOk_of_dispIn`, `finalFlat_disp`: the body's dispatches are in range.
* `InRun`: a run inside an entry of a layout; a memory that holds the layout holds the run, and
  the run's cells are in the layout's region.
* `finalWinsE`, `finalWins_sub`, `finalWinPtr_eq`: a query's windows, inside the run of its
  squeeze's decoder, at the pointer the positions' arm left in the records.
* `finalKidsG`: the eight callees, each on the words it reads.
* **`final_hnode`**: `pcs_final` is complete at the frame pointer by its node at the honest
  valuation, its callees' trees of `FinalKidT`, within the words of `finalShp`.
* **`pcs_final_placed_of_tree`**: `PcsFinalPlaced H n`, from the tree's placed statement.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_limb ptr_add)
open LeanVM.Guest.B1.Whir (osParams queryGrind dqwName)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The valuation's values -/

/-- **The values of the honest valuation the composition reads**: the parameters, the record's
start, the selectors and the counts, the buffers, and what the callees take and return. -/
structure FinalValAt (σ : Val) (W : FinalWords) : Prop where
  n0 : σ (.n 0) = W.lv
  n1 : σ (.n 1) = W.ls
  n2 : σ (.n 2) = W.pt
  n3 : σ (.n 3) = W.tabs
  n4 : σ (.n 4) = gen ^ W.yi
  n5 : σ (.n 5) = W.fs0
  n6 : σ (.n 6) = W.cur
  n7 : σ (.n 7) = W.claim
  n8 : σ (.n 8) = gen ^ W.bits
  n10 : σ (.n 10) = gen ^ W.pair
  n11 : σ (.n 11) = gen ^ W.q
  n12 : σ (.n 12) = W.wsel
  n13 : σ (.n 13) = W.fmsg
  n14 : σ (.n 14) = W.hs
  n15 : σ (.n 15) = W.queries
  n36 : σ (.n 36) = gen ^ pcsFold
  n37 : σ (.n 37) = W.p1
  n38 : σ (.n 38) = W.cur1
  n39 : σ (.n 39) = W.claim1
  n40 : σ (.n 40) = W.w0
  n41 : σ (.n 41) = W.pow0
  n42 : σ (.n 42) = W.p2
  n43 : σ (.n 43) = W.cur2
  n94 : σ (.n 94) = gen ^ (W.sq + 2)
  n95 : σ (.n 95) = W.p3
  n96 : σ (.n 96) = 0
  n97 : σ (.n 97) = W.capsel
  n98 : σ (.n 98) = W.r0
  n99 : σ (.n 99) = W.r1
  n100 : σ (.n 100) = W.r2
  n108 : σ (.n 108) = 0
  n110 : σ (.n 110) = W.pt * gen ^ pcsFold
  n111 : σ (.n 111) = W.p4
  n112 : σ (.n 112) = W.claimF
  n114 : σ (.n 114) = W.pt * gen ^ pcsFold
  n115 : σ (.n 115) = W.res

/-- **The honest valuation's values.** -/
theorem finalVal_at (rd : Reader) (W : FinalWords) : FinalValAt (finalVal rd W) W where
  n0 := (finalVal_head (by omega)).trans rfl
  n1 := (finalVal_head (by omega)).trans rfl
  n2 := (finalVal_head (by omega)).trans rfl
  n3 := (finalVal_head (by omega)).trans rfl
  n4 := (finalVal_head (by omega)).trans rfl
  n5 := (finalVal_head (by omega)).trans rfl
  n6 := (finalVal_head (by omega)).trans rfl
  n7 := (finalVal_head (by omega)).trans rfl
  n8 := (finalVal_head (by omega)).trans rfl
  n10 := (finalVal_head (by omega)).trans rfl
  n11 := (finalVal_head (by omega)).trans rfl
  n12 := (finalVal_head (by omega)).trans rfl
  n13 := (finalVal_head (by omega)).trans rfl
  n14 := (finalVal_head (by omega)).trans rfl
  n15 := (finalVal_head (by omega)).trans rfl
  n36 := (finalVal_head (by omega)).trans rfl
  n37 := (finalVal_head (by omega)).trans rfl
  n38 := (finalVal_head (by omega)).trans rfl
  n39 := (finalVal_head (by omega)).trans rfl
  n40 := (finalVal_head (by omega)).trans rfl
  n41 := (finalVal_head (by omega)).trans rfl
  n42 := (finalVal_head (by omega)).trans rfl
  n43 := (finalVal_head (by omega)).trans rfl
  n94 := (finalVal_tail (by omega) (by omega)).trans rfl
  n95 := (finalVal_tail (by omega) (by omega)).trans rfl
  n96 := (finalVal_tail (by omega) (by omega)).trans rfl
  n97 := (finalVal_tail (by omega) (by omega)).trans rfl
  n98 := (finalVal_tail (by omega) (by omega)).trans rfl
  n99 := (finalVal_tail (by omega) (by omega)).trans rfl
  n100 := (finalVal_tail (by omega) (by omega)).trans rfl
  n108 := (finalVal_tail (by omega) (by omega)).trans rfl
  n110 := (finalVal_tail (by omega) (by omega)).trans rfl
  n111 := (finalVal_tail (by omega) (by omega)).trans rfl
  n112 := (finalVal_tail (by omega) (by omega)).trans rfl
  n114 := (finalVal_tail (by omega) (by omega)).trans rfl
  n115 := (finalVal_tail (by omega) (by omega)).trans rfl

/-- The inlined grind's own values at the honest valuation. -/
theorem finalVal_gcVals {rd : Reader} {W : FinalWords} :
    ∀ k, 2 ≤ k → k < gcLen queryGrind →
      finalVal rd W (.n (44 + k - 2)) = gcVals rd queryGrind W.pow0 W.tabs k :=
  fun k h2 hk ↦ finalVal_gc h2 (by rw [gcLen_queryGrind] at hk; exact hk)

/-! ## The loads -/

/-- A load of `pcs_final`'s body, by its pointer's value and its offset: through the record's
start, the shape (the queries' count, the five cells from the squeezes'), or a table read of the
inlined grind. -/
def finalLoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 0) && decide (q.2 < 5)) ||
  (decide (q.1 = .n 1) && (decide (q.2 = lsQ) || decide (lsSqz ≤ q.2 ∧ q.2 < lsSqz + 5))) ||
  gcLoadOk queryGrind 44 q

/-- Every load of the body is one of `finalLoadOk`. -/
theorem finalFlat_loads : (finalFlat.filterMap Stmt.loadS).all finalLoadOk = true := rfl

/-- **The body's loads lie in the caller's words**, at a valuation whose pointers are the honest
ones: the record's start, the shape's two entries or the exponent table. -/
theorem final_loadsAt {rd : Reader} {σ : Val} {lvE lsE sqE : ℕ} {w : E} {L : Layout}
    {wlv w1 w5 : List E} (hlv : (lvE, wlv) ∈ L) (hlvl : wlv.length = 5)
    (hlsq : (lsE + lsQ, w1) ∈ L) (h1l : w1.length = 1) (hls : (lsE + lsSqz, w5) ∈ L)
    (h5l : w5.length = 5) (hsq : (sqE, expTabAllWords) ∈ L)
    (s0 : σ (.n 0) = ptr lvE) (s1 : σ (.n 1) = ptr lsE)
    (G : ∀ j, 2 ≤ j → j < gcLen queryGrind →
      σ (.n (44 + j - 2)) = gcVals rd queryGrind w (ptr sqE * gen ^ winTabAt) j)
    {q : V × ℕ} (hq : finalLoadOk q = true) :
    ∃ j, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex j ∧ RegionL L j := by
  obtain ⟨v, off⟩ := q
  simp only [finalLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with (⟨rfl, h⟩ | ⟨rfl, h⟩) | h
  · exact ⟨lvE + off, by
      show (σ (.n 0)).limb 0 * addressOfIndex off = _
      rw [s0]
      exact ptr_limb _ off, ⟨_, hlv, Nat.le_add_right _ _, by
        show lvE + off < lvE + wlv.length
        omega⟩⟩
  · refine ⟨lsE + off, by
      show (σ (.n 1)).limb 0 * addressOfIndex off = _
      rw [s1]
      exact ptr_limb _ off, ?_⟩
    rcases h with rfl | h
    · exact ⟨_, hlsq, le_rfl, by
        show lsE + lsQ < lsE + lsQ + w1.length
        omega⟩
    · exact ⟨_, hls, by
        show lsE + lsSqz ≤ lsE + off
        omega, by
        show lsE + off < lsE + lsSqz + w5.length
        omega⟩
  · exact gc_loadAt (by decide) hsq G h

/-! ## Exactness -/

/-- The body before the inlined grind. -/
def finalPreA : List Stmt := finalLoads ⧺ finalChecks ⧺ finalMessage

/-- The body after the inlined grind, before its `ret`. -/
def finalPreB : List Stmt := finalQueries 93 ⧺ finalClosing 95

/-- The body before its `ret` around its inlined grind. -/
theorem finalFlat_split :
    finalFlat = finalPreA ++ (gcInlineT queryGrind 44 (.n 41) (.n 3) ++ finalPreB) := rfl

theorem finalPreA_noWin : finalPreA.all noWinS = true := rfl

theorem finalPreB_noWin : finalPreB.all noWinS = true := rfl

/-- **`pcs_final`'s events are exact at a valuation under which its body holds**, with the inlined
grind's honest values on its own. -/
theorem final_exact {C : CallRel} {rd rd0 : Reader} {σ : Val}
    (hdo : ∀ s ∈ finalFlat, DispOk σ s) {kret : List E → Prop}
    (hh : Stmt.HoldsList C rd σ finalBody False kret)
    (hv : ∀ k, 2 ≤ k → k < gcLen queryGrind →
      σ (.n (44 + k - 2)) = gcVals rd0 queryGrind (σ (.n 41)) (σ (.n 3)) k) :
    ∀ e ∈ finalFlat.flatMap (flEvs σ), e.Exact rd σ := by
  obtain ⟨fn, hfind, -, hbody⟩ := pcs_final_body
  exact flat_exact_gc hfind (show fn.body = finalFlat ⧺ [.ret [.n 116, .n 117]] from hbody)
    finalFlat_cflat (by rw [hbody]; exact finalBody_pins) (by decide) finalFlat_split
    finalPreA_noWin finalPreB_noWin hdo (by rw [hbody]; exact hh) hv

/-! ## The dispatches -/

/-- A statement whose dispatch, if it is one, is on a value of `l`, with at least that value's
count of arms. -/
def dispIn (l : List (V × ℕ)) : Stmt → Bool
  | .dispatch x fs _ _ => l.any fun p ↦ decide (p.1 = x) && decide (p.2 ≤ fs.length)
  | _ => true

/-- **A dispatch on a value that is `g^j` below its count is in range.** -/
theorem dispOk_of_dispIn {σ : Val} {l : List (V × ℕ)}
    (hl : ∀ p ∈ l, ∃ j < p.2, j < 2 ^ 64 - 1 ∧ σ p.1 = gen ^ j) {s : Stmt}
    (h : dispIn l s = true) : DispOk σ s := by
  cases s with
  | dispatch x fs a r =>
    simp only [dispIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨p, hp, rfl, hlen⟩ := h
    obtain ⟨j, hj, h64, hx⟩ := hl p hp
    exact dispOk_pow hx (lt_of_lt_of_le hj hlen) h64
  | _ => trivial

/-- The body dispatches on the grind's bits, the final polynomial's selector and the pair. -/
theorem finalFlat_disp :
    finalFlat.all (dispIn [(.n 8, pcsGrindArms), (.n 4, pcsYrCap), (.n 10, pcsPairs)]) = true :=
  rfl

/-- The eight frames the body sets up. -/
theorem finalFlat_callsAt (σ : Val) :
    flatCalls finalFlat σ =
      [⟨foldArms.getD (logG (σ (.n 8))) 0, [.n 5, .n 6, .n 7, .n 2, .n 3, .n 36],
          [.n 37, .n 38, .n 39], true⟩,
        ⟨messageArms.getD (logG (σ (.n 4))) 0, [.n 37, .n 38, .n 13],
          [.n 40, .n 41, .n 42, .n 43], true⟩,
        ⟨positionsArms.getD (logG (σ (.n 10))) 0, [.n 40, .n 42, .n 15, .n 3, .n 94], [.n 95],
          true⟩,
        ⟨(scaledTable.map (·.2)).getD (logG (σ (.n 4))) 0, [.n 13, .n 14], [.n 96], true⟩,
        ⟨fn_idx% «pcs_tree__L0_L5», [.n 15, .n 2, .n 3, .n 11, .n 97, .n 12],
          [.n 98, .n 99, .n 100], true⟩,
        ⟨(finalFoldsTable.map (·.2.1)).getD (logG (σ (.n 4))) 0, [.n 15, .n 14, .n 11],
          [.n 108], true⟩,
        ⟨(closingTable.map (·.2)).getD (logG (σ (.n 4))) 0, [.n 95, .n 43, .n 39, .n 110],
          [.n 111, .n 112], true⟩,
        ⟨(foldFinalMsgNames.map (·.1)).getD (logG (σ (.n 4))) 0, [.n 13, .n 114], [.n 115],
          true⟩] :=
  rfl

/-- `pcs_final` is not a loop. -/
theorem final_not_loop : coreProgram.loop fn_idx% «pcs_final» = false := by decide +kernel

/-! ## Runs inside a layout -/

/-- **A run inside an entry of a layout**: the words `q.2` from the address `q.1`. -/
def InRun (L : Layout) (q : ℕ × List E) : Prop :=
  ∃ b ys k, (b, ys) ∈ L ∧ q.1 = b + k ∧ ∀ j (hj : j < q.2.length), ys[k + j]? = some q.2[j]

/-- An entry is a run inside itself. -/
theorem InRun.self {L : Layout} {q : ℕ × List E} (h : q ∈ L) : InRun L q := by
  obtain ⟨a, xs⟩ := q
  exact ⟨a, xs, 0, h, rfl, fun j hj ↦ by
    rw [Nat.zero_add]
    exact List.getElem?_eq_getElem hj⟩

/-- A memory that holds a layout holds the runs inside it. -/
theorem InRun.reads {rd : Reader} {L : Layout} {q : ℕ × List E} (h : InRun L q)
    (hm : MemL rd L) : ReadsAt rd (ptr q.1) q.2 := by
  obtain ⟨b, ys, k, hb, hq, hy⟩ := h
  obtain ⟨a, xs⟩ := q
  obtain rfl : a = b + k := hq
  exact readsAt_sub (memL_reads hm hb) hy

/-- A cell of a run inside a layout is in the layout's region. -/
theorem InRun.region {L : Layout} {q : ℕ × List E} (h : InRun L q) {i : ℕ} (h1 : q.1 ≤ i)
    (h2 : i < q.1 + q.2.length) : RegionL L i := by
  obtain ⟨b, ys, k, hb, hq, hy⟩ := h
  have hlen : k + (i - q.1) < ys.length :=
    (List.getElem?_eq_some_iff.mp (hy (i - q.1) (by omega))).1
  exact ⟨_, hb, by show b ≤ i; omega, by show i < b + ys.length; omega⟩

/-- A memory that holds three layouts holds a layout of runs inside them. -/
theorem memL_of_subs {rd : Reader} {Lk A B C : Layout}
    (h : ∀ q ∈ Lk, InRun A q ∨ InRun B q ∨ InRun C q) (hA : MemL rd A) (hB : MemL rd B)
    (hC : MemL rd C) : MemL rd Lk :=
  fun q hq ↦ (h q hq).elim (·.reads hA) fun h' ↦ h'.elim (·.reads hB) (·.reads hC)

/-- The region of a layout of runs inside three layouts is in theirs. -/
theorem region_of_subs {Lk A B C : Layout}
    (h : ∀ q ∈ Lk, InRun A q ∨ InRun B q ∨ InRun C q) {i : ℕ} (hi : RegionL Lk i) :
    RegionL A i ∨ RegionL B i ∨ RegionL C i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  rcases h q hq with h' | h' | h'
  · exact Or.inl (h'.region h1 h2)
  · exact Or.inr (Or.inl (h'.region h1 h2))
  · exact Or.inr (Or.inr (h'.region h1 h2))

private theorem fRegionL_nil {i : ℕ} (h : RegionL ([] : Layout) i) : False := by
  obtain ⟨q, hq, -⟩ := h
  exact absurd hq List.not_mem_nil

private theorem fMemL_nil {rd : Reader} : MemL rd ([] : Layout) :=
  fun _ h ↦ absurd h List.not_mem_nil

private theorem m0 {α : Type} {a : α} {l : List α} : a ∈ a :: l := List.Mem.head _
private theorem m1 {α : Type} {a b : α} {l : List α} : a ∈ b :: a :: l :=
  List.Mem.tail _ m0
private theorem m2 {α : Type} {a b c : α} {l : List α} : a ∈ c :: b :: a :: l :=
  List.Mem.tail _ m1
private theorem m3 {α : Type} {a b c d : α} {l : List α} : a ∈ d :: c :: b :: a :: l :=
  List.Mem.tail _ m2
private theorem m4 {α : Type} {a b c d e : α} {l : List α} : a ∈ e :: d :: c :: b :: a :: l :=
  List.Mem.tail _ m3
private theorem m5 {α : Type} {a b c d e f : α} {l : List α} :
    a ∈ f :: e :: d :: c :: b :: a :: l :=
  List.Mem.tail _ m4

private theorem getLastD_concat' (ps : List ℕ) (q : ℕ) : (ps ++ [q]).getLastD 0 = q := by
  simp [List.getLastD_eq_getLast?]

private theorem list8 {α : Type} {l : List α} (h : l.length = 8) :
    ∃ a b c d e f g h', l = [a, b, c, d, e, f, g, h'] := by
  match l, h with
  | [a, b, c, d, e, f, g, h'], _ => exact ⟨a, b, c, d, e, f, g, h', rfl⟩

private theorem fOutsOk_length : ∀ {ks : List Kid} {outs : List (List E × Layout)},
    OutsOk ks outs → outs.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff]
    exact fOutsOk_length h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-! ## The addresses -/

/-- The stream's cursor after the fold rounds' words. -/
def fCur1 (n curE : ℕ) : ℕ := curE + roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold

/-- The stream's cursor after the final polynomial and the query nonce. -/
def fCur2 (n curE : ℕ) : ℕ := fCur1 n curE + (2 ^ residualVars n + 1)

/-- The final polynomial's buffer, `pcs_final` entered at `fp`. -/
def fMsgE (fp : ℕ) : ℕ := fp + LeanVM.Guest.Deployed.fs fn_idx% «pcs_final»

/-- The scaled copy's buffer. -/
def fHsE (fp : ℕ) : ℕ := fMsgE fp + 2 ^ pcsYrCap

/-- The query records' buffer. -/
def fQE (fp : ℕ) : ℕ := fMsgE fp + 2 ^ pcsYrCap + 2 ^ pcsYrCap

/-- **Query `s`'s windows' address**, the positions' arm entered at `p` with the helper's loop
`loop`: inside the run of squeeze `s / (192 / d)`'s decoder. -/
def finalWinsE (cert : FnId → V → ℕ) (n : ℕ) (loop : FnId) (p s : ℕ) : ℕ :=
  sqEb LeanVM.Guest.Deployed.fs cert
    (lpLvP (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1))) loop
    (levelSqueezes n (levelCount n - 1))
    (lpKidsAt LeanVM.Guest.Deployed.fs (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0)
      (levelSqueezes n (levelCount n - 1)) p) s

/-- The pointer the positions' arm leaves for position `k` is to its windows. -/
theorem finalWinPtr_eq (n : ℕ) (loop : FnId) (p k : ℕ) :
    qwPtrAt cert
        (dqwName (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1)))
        (lpDecPos LeanVM.Guest.Deployed.fs
          (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
          (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
          (levelCapDepth n (levelCount n - 1)) p
          (k / (192 / levelDepth n (levelCount n - 1))))
        (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1))
        (k % (192 / levelDepth n (levelCount n - 1))) = ptr (finalWinsE cert n loop p k) := by
  unfold qwPtrAt finalWinsE sqEb lpDecPos
  exact (ptr_add _ _).symm

/-- The final level's numbers: its index, its queries within its squeezes' positions, a position
a squeeze at least, two squeezes at least. -/
theorem final_numbers {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    levelCount n - 1 < levelCount n ∧
      levelQueries n (levelCount n - 1) ≤
        levelSqueezes n (levelCount n - 1) * (192 / levelDepth n (levelCount n - 1)) ∧
      1 ≤ 192 / levelDepth n (levelCount n - 1) ∧ 2 ≤ levelSqueezes n (levelCount n - 1) := by
  obtain ⟨hc2, -⟩ := levelCount_bounds h16 h32
  have hi : levelCount n - 1 < levelCount n := by omega
  obtain ⟨-, -, -, -, hPlt, hPD, -⟩ := levelTables h16 h32 hi
  have hc := finalFoldsOk h16 h32
  simp only [finalFoldsOkG, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hi, hc.1.1, hPD ▸ pairDepth_pos hPlt, levelSqueezes_two h16 h32 hi⟩

/-- **A query's windows are inside the run of its squeeze's decoder**, among the runs the
positions' arm hands back. -/
theorem finalWins_sub {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest) (loop : FnId)
    (p : ℕ) {s : ℕ} (hs : s < levelQueries n (levelCount n - 1)) :
    InRun (lpRuns LeanVM.Guest.Deployed.fs cert
        (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
        (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
        (levelCapDepth n (levelCount n - 1)) H.Q H.word p)
      (finalWinsE cert n loop p s, levelWinsW n (levelCount n - 1)
        (H.pos (levelDepth n (levelCount n - 1)) s)) := by
  obtain ⟨-, hQsq, hper, -⟩ := final_numbers h16 h32
  have hsq : s < levelSqueezes n (levelCount n - 1) *
      sqPer (lpLvP (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1))) :=
    lt_of_lt_of_le hs hQsq
  have hj : s / (192 / levelDepth n (levelCount n - 1)) < levelSqueezes n (levelCount n - 1) :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsq)
  refine ⟨_, _, (s % (192 / levelDepth n (levelCount n - 1))) *
      qwN (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1)),
    sqGroupRuns_mem (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
      (lv := lpLvP (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1)))
      (L := loop) (S0 := H.Q) (w := H.word) hj, rfl, fun t ht ↦ ?_⟩
  have ht' : t < qwN (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1)) := by
    simpa [levelWinsW] using ht
  obtain ⟨-, hlt⟩ := sqEb_split
    (lv := lpLvP (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1))) hsq ht'
  show (qwRunList (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1))
      (H.word (s / (192 / levelDepth n (levelCount n - 1)))))[
      s % (192 / levelDepth n (levelCount n - 1)) *
        qwN (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1)) + t]? = _
  have hlt' : s % (192 / levelDepth n (levelCount n - 1)) *
      qwN (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1)) + t <
      192 / levelDepth n (levelCount n - 1) *
        qwN (levelDepth n (levelCount n - 1)) (levelCapDepth n (levelCount n - 1)) := hlt
  rw [List.getElem?_eq_getElem (by simpa [qwRunList] using hlt')]
  simp only [qwRunList, levelWinsW, List.getElem_map, List.getElem_range]
  rw [qwRunW_at _ ht']
  rfl

/-! ## The callees' words -/

/-- The fold rounds' words: the sponge, the rounds' words in the stream, the level's challenges and
the tables. -/
def fL0 (H : FinalHonest) (n fsE curE ptE sqE : ℕ) : Layout :=
  [(fsE, cellsList H.S), (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds),
    (ptE, H.alphas), (sqE, expTabAllWords)]

/-- The message's words: the sponge after the fold rounds at `a0`, the polynomial and the nonce in
the stream, the polynomial's buffer. -/
def fL1 (H : FinalHonest) (a0 cur1E fmsgE : ℕ) : Layout :=
  [(a0, cellsList H.S1), (cur1E, H.fold ++ [H.nn]), (fmsgE, H.fold)]

/-- The positions' words: the query nonce's permutation at `a1`, the positions and the windows'
pointers in the records, the tables. -/
def fL2 (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (a1 qE sqE p : ℕ) : Layout :=
  [(a1, cellsList H.Q), (qE, finalPosW H n), (qE + qWins, finalWinPtrs cert n loop p),
    (sqE, expTabAllWords)]

/-- The scaled copy's words. -/
def fL3 (H : FinalHonest) (n fmsgE hsE : ℕ) : Layout := [(fmsgE, H.fold), (hsE, finalHsW H n)]

/-- The tree's words, the positions' arm entered at `p2`. -/
def fL4 (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (sqE ptE qE p2 : ℕ) : Layout :=
  [(sqE, expTabAllWords), (ptE, H.alphas),
    (qE, (finalPosW H n).take (levelQueries n (levelCount n - 1))),
    (qE + qWins, (List.range (levelQueries n (levelCount n - 1))).map fun s ↦
      ptr (finalWinsE cert n loop p2 s)),
    (qE + qMark, H.marks), (qE + qFold, H.folds (levelCount n - 1))] ++
  (List.range (levelQueries n (levelCount n - 1))).map fun s ↦
    (finalWinsE cert n loop p2 s,
      levelWinsW n (levelCount n - 1) (H.pos (levelDepth n (levelCount n - 1)) s))

/-- The queries' checks' words. -/
def fL5 (H : FinalHonest) (n qE hsE : ℕ) : Layout :=
  [(qE, (finalPosW H n).take (levelQueries n (levelCount n - 1))),
    (qE + qFold, H.folds (levelCount n - 1)), (hsE, finalHsW H n)]

/-- The closing rounds' words: the sponge the positions left at `a5`, the rounds' words and their
challenges. -/
def fL6 (H : FinalHonest) (n a5 cur2E tlE : ℕ) : Layout :=
  [(a5, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))), (cur2E, foldWords 0 H.crounds),
    (tlE, H.tail)]

/-- The polynomial's evaluation's words. -/
def fL7 (H : FinalHonest) (fmsgE tlE : ℕ) : Layout := [(fmsgE, H.fold), (tlE, H.tail)]

/-- The query records' buffer's words, the positions' arm entered at `p2`. -/
def fBufW (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (p2 : ℕ) : List E :=
  levelQueriesW (finalPosW H n) (finalWinPtrs cert n loop p2) H.marks (H.folds (levelCount n - 1))

/-- `pcs_final`'s three buffers, entered at `fp`. -/
def fBufL (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (fp p2 : ℕ) : Layout :=
  [(fMsgE fp, H.fold), (fHsE fp, finalHsW H n), (fQE fp, fBufW cert H n loop p2)]

/-- The buffer's regions' sizes: the positions and the windows' pointers within the first two,
the marks within the third, the whole within the buffer. -/
theorem fBuf_fit {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (loop : FnId) (p2 : ℕ) :
    (finalPosW H n).length ≤ qWins ∧ (finalWinPtrs cert n loop p2).length ≤ qMark - qWins ∧
      H.marks.length ≤ qFold - qMark ∧ qWins ≤ qMark ∧ qMark ≤ qFold ∧
      (fBufW cert H n loop p2).length ≤ 4 * guest_const% LIG_POS_CAP ∧
      levelQueries n (levelCount n - 1) ≤ (finalPosW H n).length ∧
      levelQueries n (levelCount n - 1) ≤ (finalWinPtrs cert n loop p2).length ∧
      H.marks.length = levelQueries n (levelCount n - 1) := by
  obtain ⟨hi, hQsq, -, -⟩ := final_numbers h16 h32
  have hfit := levelPos_fit h16 h32 hi
  have hpl : (finalPosW H n).length = levelSqueezes n (levelCount n - 1) *
      (192 / levelDepth n (levelCount n - 1)) := by simp [finalPosW]
  have hwl : (finalWinPtrs cert n loop p2).length = levelSqueezes n (levelCount n - 1) *
      (192 / levelDepth n (levelCount n - 1)) := by simp [finalWinPtrs]
  have hml : H.marks.length = levelQueries n (levelCount n - 1) := by
    simp [FinalHonest.marks, hok.queries]
  have hfl : (H.folds (levelCount n - 1)).length = levelQueries n (levelCount n - 1) := by
    simp [FinalHonest.folds, hok.queries]
  have c1 : 2 * qWins ≤ qMark := by decide
  have c2 : qMark + qWins ≤ qFold := by decide
  have c3 : qFold + qWins ≤ 4 * guest_const% LIG_POS_CAP := by decide
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega, hml⟩
  simp only [fBufW, levelQueriesW, List.length_append, List.length_replicate]
  omega

/-! ### Runs of the buffer -/

theorem fBuf_pos {n : ℕ} {H : FinalHonest} (loop : FnId) (fp p2 : ℕ) :
    InRun (fBufL cert H n loop fp p2) (fQE fp, finalPosW H n) :=
  ⟨_, _, 0, m2, rfl, fun j hj ↦ by
    rw [Nat.zero_add]
    exact (levelQueriesW_pos _ _ _ _ hj).trans (List.getElem?_eq_getElem hj)⟩

theorem fBuf_posQ {n : ℕ} {H : FinalHonest} (loop : FnId) (fp p2 : ℕ) :
    InRun (fBufL cert H n loop fp p2)
      (fQE fp, (finalPosW H n).take (levelQueries n (levelCount n - 1))) :=
  ⟨_, _, 0, m2, rfl, fun j hj ↦ by
    have hj' : j < (finalPosW H n).length := by
      rw [List.length_take] at hj
      omega
    rw [Nat.zero_add, List.getElem_take]
    exact (levelQueriesW_pos _ _ _ _ hj').trans (List.getElem?_eq_getElem hj')⟩

theorem fBuf_wins {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (loop : FnId) (fp p2 : ℕ) :
    InRun (fBufL cert H n loop fp p2) (fQE fp + qWins, finalWinPtrs cert n loop p2) := by
  obtain ⟨hp, -⟩ := fBuf_fit (cert := cert) h16 h32 hok loop p2
  exact ⟨_, _, qWins, m2, rfl, fun j hj ↦
    (levelQueriesW_wins _ _ _ _ hp hj).trans (List.getElem?_eq_getElem hj)⟩

theorem fBuf_winsQ {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (loop : FnId) (fp p2 : ℕ) :
    InRun (fBufL cert H n loop fp p2)
      (fQE fp + qWins, (List.range (levelQueries n (levelCount n - 1))).map fun s ↦
        ptr (finalWinsE cert n loop p2 s)) := by
  obtain ⟨hp, -, -, -, -, -, -, hqw, -⟩ := fBuf_fit (cert := cert) h16 h32 hok loop p2
  refine ⟨_, _, qWins, m2, rfl, fun j hj ↦ ?_⟩
  have hjq : j < levelQueries n (levelCount n - 1) := by simpa using hj
  have hjw : j < (finalWinPtrs cert n loop p2).length := by omega
  show (levelQueriesW (finalPosW H n) (finalWinPtrs cert n loop p2) H.marks
      (H.folds (levelCount n - 1)))[qWins + j]? =
    some ((List.range (levelQueries n (levelCount n - 1))).map fun s ↦
      ptr (finalWinsE cert n loop p2 s))[j]
  rw [levelQueriesW_wins _ _ _ _ hp hjw, List.getElem?_eq_getElem hjw]
  simp only [finalWinPtrs, List.getElem_map, List.getElem_range]
  rw [finalWinPtr_eq]

theorem fBuf_marks {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (loop : FnId) (fp p2 : ℕ) : InRun (fBufL cert H n loop fp p2) (fQE fp + qMark, H.marks) := by
  obtain ⟨hp, hw, -, hqm, -⟩ := fBuf_fit (cert := cert) h16 h32 hok loop p2
  exact ⟨_, _, qMark, m2, rfl, fun j hj ↦
    (levelQueriesW_marks _ _ _ _ hp hw hqm hj).trans (List.getElem?_eq_getElem hj)⟩

theorem fBuf_folds {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {H : FinalHonest} (hok : H.Ok n)
    (loop : FnId) (fp p2 : ℕ) :
    InRun (fBufL cert H n loop fp p2) (fQE fp + qFold, H.folds (levelCount n - 1)) := by
  obtain ⟨hp, hw, hm, hqm, hmf, -⟩ := fBuf_fit (cert := cert) h16 h32 hok loop p2
  exact ⟨_, _, qFold, m2, rfl, fun j hj ↦
    (levelQueriesW_folds _ _ _ _ hp hw hm hqm hmf j).trans (List.getElem?_eq_getElem hj)⟩

/-! ### Runs of the caller's words -/

section Caller

variable {n : ℕ} {H : FinalHonest} {Lin : Layout} {curE ptE : ℕ}

/-- The fold rounds' words, in the stream. -/
theorem fStream_rounds
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) :
    InRun Lin (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds) :=
  ⟨_, _, 0, hcur, rfl, fun j hj ↦ by
    rw [Nat.zero_add, List.getElem?_append_left hj]
    exact List.getElem?_eq_getElem hj⟩

/-- The polynomial and the nonce, in the stream. -/
theorem fStream_msg (hok : H.Ok n)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) :
    InRun Lin (fCur1 n curE, H.fold ++ [H.nn]) := by
  have hfw : (foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds).length =
      roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold := by
    rw [length_foldWords, hok.rounds]
  refine ⟨_, _, roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold, hcur, rfl,
    fun j hj ↦ ?_⟩
  rw [← hfw, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]
  exact List.getElem?_eq_getElem hj

/-- The closing rounds' words, in the stream. -/
theorem fStream_close (hok : H.Ok n)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) :
    InRun Lin (fCur2 n curE, foldWords 0 H.crounds) := by
  have hfw : (foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds).length =
      roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold := by
    rw [length_foldWords, hok.rounds]
  have hfn : (H.fold ++ [H.nn]).length = 2 ^ residualVars n + 1 := by
    rw [List.length_append, hok.fold]
    rfl
  refine ⟨_, _, roundLen (levelFoldGrind n (levelCount n - 1)) * pcsFold +
    (2 ^ residualVars n + 1), hcur, (Nat.add_assoc _ _ _), fun j hj ↦ ?_⟩
  rw [← hfw, ← hfn, Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hj

/-- The level's challenges, in the point. -/
theorem fPt_alphas (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) : InRun Lin (ptE, H.alphas) :=
  ⟨_, _, 0, hpt, rfl, fun j hj ↦ by
    rw [Nat.zero_add, List.getElem?_append_left hj]
    exact List.getElem?_eq_getElem hj⟩

/-- The closing rounds' challenges, in the point. -/
theorem fPt_tail (hok : H.Ok n) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) :
    InRun Lin (ptE + pcsFold, H.tail) := by
  have hal : H.alphas.length = pcsFold := (length_foldRun hok.run).trans hok.rounds
  refine ⟨_, _, pcsFold, hpt, rfl, fun j hj ↦ ?_⟩
  rw [← hal, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem hj

end Caller

/-! ### The callees' words, inside the caller's, the buffers and the returned runs -/

section Subs

variable {n : ℕ} {H : FinalHonest} {Lin B C : Layout} {fsE curE ptE sqE : ℕ}

theorem fL0_sub (hfs : (fsE, cellsList H.S) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin)
    (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) (hsq : (sqE, expTabAllWords) ∈ Lin) :
    ∀ q ∈ fL0 H n fsE curE ptE sqE, InRun Lin q ∨ InRun B q ∨ InRun C q := by
  intro q hq
  simp only [fL0, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact Or.inl (InRun.self hfs)
  · exact Or.inl (fStream_rounds hcur)
  · exact Or.inl (fPt_alphas hpt)
  · exact Or.inl (InRun.self hsq)

theorem fL1_sub (hok : H.Ok n)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin) {a0 fmsgE : ℕ}
    (hB : (fmsgE, H.fold) ∈ B) (hC : (a0, cellsList H.S1) ∈ C) :
    ∀ q ∈ fL1 H a0 (fCur1 n curE) fmsgE, InRun Lin q ∨ InRun B q ∨ InRun C q := by
  intro q hq
  simp only [fL1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact Or.inr (Or.inr (InRun.self hC))
  · exact Or.inl (fStream_msg hok hcur)
  · exact Or.inr (Or.inl (InRun.self hB))

theorem fL2_sub (h16 : 16 ≤ n) (h32 : n ≤ 32) (hok : H.Ok n) (loop : FnId) (fp p2 : ℕ)
    (hsq : (sqE, expTabAllWords) ∈ Lin) {a1 : ℕ} (hC : (a1, cellsList H.Q) ∈ C) :
    ∀ q ∈ fL2 cert H n loop a1 (fQE fp) sqE p2,
      InRun Lin q ∨ InRun (fBufL cert H n loop fp p2) q ∨ InRun C q := by
  intro q hq
  simp only [fL2, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (InRun.self hC))
  · exact Or.inr (Or.inl (fBuf_pos loop fp p2))
  · exact Or.inr (Or.inl (fBuf_wins h16 h32 hok loop fp p2))
  · exact Or.inl (InRun.self hsq)

theorem fL3_sub (loop : FnId) (fp p2 : ℕ) :
    ∀ q ∈ fL3 H n (fMsgE fp) (fHsE fp),
      InRun Lin q ∨ InRun (fBufL cert H n loop fp p2) q ∨ InRun C q := by
  intro q hq
  simp only [fL3, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact Or.inr (Or.inl (InRun.self m0))
  · exact Or.inr (Or.inl (InRun.self m1))

theorem fL4_sub (h16 : 16 ≤ n) (h32 : n ≤ 32) (hok : H.Ok n) (loop : FnId) (fp p2 : ℕ)
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) :
    ∀ q ∈ fL4 cert H n loop sqE ptE (fQE fp) p2,
      InRun Lin q ∨ InRun (fBufL cert H n loop fp p2) q ∨
        InRun (lpRuns LeanVM.Guest.Deployed.fs cert
          (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
          (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
          (levelCapDepth n (levelCount n - 1)) H.Q H.word p2) q := by
  intro q hq
  simp only [fL4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨s, hs, rfl⟩
  · exact Or.inl (InRun.self hsq)
  · exact Or.inl (fPt_alphas hpt)
  · exact Or.inr (Or.inl (fBuf_posQ loop fp p2))
  · exact Or.inr (Or.inl (fBuf_winsQ h16 h32 hok loop fp p2))
  · exact Or.inr (Or.inl (fBuf_marks h16 h32 hok loop fp p2))
  · exact Or.inr (Or.inl (fBuf_folds h16 h32 hok loop fp p2))
  · exact Or.inr (Or.inr (finalWins_sub h16 h32 H loop p2 hs))

theorem fL5_sub (h16 : 16 ≤ n) (h32 : n ≤ 32) (hok : H.Ok n) (loop : FnId) (fp p2 : ℕ) :
    ∀ q ∈ fL5 H n (fQE fp) (fHsE fp),
      InRun Lin q ∨ InRun (fBufL cert H n loop fp p2) q ∨ InRun C q := by
  intro q hq
  simp only [fL5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact Or.inr (Or.inl (fBuf_posQ loop fp p2))
  · exact Or.inr (Or.inl (fBuf_folds h16 h32 hok loop fp p2))
  · exact Or.inr (Or.inl (InRun.self m1))

theorem fL6_sub (hok : H.Ok n)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin)
    (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) {a5 : ℕ}
    (hC : (a5, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈ C) :
    ∀ q ∈ fL6 H n a5 (fCur2 n curE) (ptE + pcsFold),
      InRun Lin q ∨ InRun B q ∨ InRun C q := by
  intro q hq
  simp only [fL6, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact Or.inr (Or.inr (InRun.self hC))
  · exact Or.inl (fStream_close hok hcur)
  · exact Or.inl (fPt_tail hok hpt)

theorem fL7_sub (hok : H.Ok n) (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) (loop : FnId)
    (fp p2 : ℕ) :
    ∀ q ∈ fL7 H (fMsgE fp) (ptE + pcsFold),
      InRun Lin q ∨ InRun (fBufL cert H n loop fp p2) q ∨ InRun C q := by
  intro q hq
  simp only [fL7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact Or.inr (Or.inl (InRun.self m0))
  · exact Or.inl (fPt_tail hok hpt)

end Subs

/-! ## The callees -/

/-- The run the fold rounds return, by the frames before the reader. -/
def fA0 (q0 : ℕ → ℕ) (ps : List ℕ) : ℕ := q0 (ps.getD 0 0)

/-- The run the message returns. -/
def fA1 (q0 : ℕ → ℕ) (q1 : ℕ → ℕ → ℕ → ℕ) (fp : ℕ) (ps : List ℕ) : ℕ :=
  q1 (fA0 q0 ps) (fMsgE fp) (ps.getD 1 0)

/-- The positions' last row's run. -/
def fA5 (q0 : ℕ → ℕ) (q1 : ℕ → ℕ → ℕ → ℕ) (i5 : ℕ → E → ℕ) (fp : ℕ) (ps : List ℕ) : ℕ :=
  i5 (ps.getD 2 0) (ptr (fA1 q0 q1 fp ps))

/-- **`pcs_final`'s eight callees**, entered at `fp`, each on the words it reads: `q0`, `q1`, `q6`
give the runs the fold rounds, the message and the closing rounds return, `i5` the positions' last
row's. -/
def finalKidsG (cert : FnId → V → ℕ) (H : FinalHonest) (n : ℕ) (loop : FnId) (q0 : ℕ → ℕ) (q1 : ℕ → ℕ → ℕ → ℕ)
    (i5 : ℕ → E → ℕ) (q6 : ℕ → ℕ → ℕ) (ptE sqE fsE curE fp : ℕ) : List KidG :=
  [{ f := (finalKidNames n).getD 0 0, taken := true
     args := fun _ ↦ [ptr fsE, ptr curE, H.claim, ptr ptE, ptr sqE * gen ^ winTabAt,
       gen ^ pcsFold]
     Lin := fun _ ↦ fL0 H n fsE curE ptE sqE
     Out := fun l rets L ↦
       rets = [] ++ ofK (addressOfIndex (q0 (l.getLastD 0))) :: [ptr (fCur1 n curE), H.claim1] ∧
         L = [(q0 (l.getLastD 0), cellsList H.S1)] },
   { f := (finalKidNames n).getD 1 0, taken := true
     args := fun ps ↦ [ptr (fA0 q0 ps), ptr (fCur1 n curE), ptr (fMsgE fp)]
     Lin := fun l ↦ fL1 H (fA0 q0 l.dropLast) (fCur1 n curE) (fMsgE fp)
     Out := fun l rets L ↦
       rets = [challengeOf H.Q, powLane H.Q] ++
           ofK (addressOfIndex (q1 (fA0 q0 l.dropLast) (fMsgE fp) (l.getLastD 0))) ::
             [ptr (fCur1 n curE + (2 ^ residualVars n + 1))] ∧
         L = [(q1 (fA0 q0 l.dropLast) (fMsgE fp) (l.getLastD 0), cellsList H.Q)] },
   { f := (finalKidNames n).getD 2 0, taken := true
     args := fun ps ↦ [challengeOf H.Q, ptr (fA1 q0 q1 fp ps), ptr (fQE fp),
       ptr sqE * gen ^ winTabAt, gen ^ levelSqueezes n (levelCount n - 1)]
     Lin := fun l ↦ fL2 cert H n loop (fA1 q0 q1 fp l.dropLast) (fQE fp) sqE (l.getLastD 0)
     Out := fun l rets L ↦
       rets = [lpLast LeanVM.Guest.Deployed.fs cert
           (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
           (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
           (levelCapDepth n (levelCount n - 1)) (l.getLastD 0)
           (ptr (fA1 q0 q1 fp l.dropLast))] ∧
         L = lpRuns LeanVM.Guest.Deployed.fs cert
           (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
           (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
           (levelCapDepth n (levelCount n - 1)) H.Q H.word (l.getLastD 0) },
   { f := (finalKidNames n).getD 3 0, taken := true
     args := fun _ ↦ [ptr (fMsgE fp), ptr (fHsE fp)]
     Lin := fun _ ↦ fL3 H n (fMsgE fp) (fHsE fp)
     Out := fun _ ↦ Returns [0] },
   { f := (finalKidNames n).getD 4 0, taken := true
     args := fun _ ↦ [ptr (fQE fp), ptr ptE, ptr sqE * gen ^ winTabAt] ++
       treeShapeArgs n (levelCount n - 1)
     Lin := fun l ↦ fL4 cert H n loop sqE ptE (fQE fp) (l.getD 2 0)
     Out := fun _ ↦ Returns (digestOdd H.root) },
   { f := (finalKidNames n).getD 5 0, taken := true
     args := fun _ ↦ [ptr (fQE fp), ptr (fHsE fp), gen ^ levelQueries n (levelCount n - 1)]
     Lin := fun _ ↦ fL5 H n (fQE fp) (fHsE fp)
     Out := fun _ ↦ Returns [0] },
   { f := (finalKidNames n).getD 6 0, taken := true
     args := fun ps ↦ [ptr (fA5 q0 q1 i5 fp ps), ptr (fCur2 n curE), H.claim1,
       ptr (ptE + pcsFold)]
     Lin := fun l ↦ fL6 H n (fA5 q0 q1 i5 fp l.dropLast) (fCur2 n curE) (ptE + pcsFold)
     Out := fun l rets L ↦
       rets = [] ++ ofK (addressOfIndex (q6 (fA5 q0 q1 i5 fp l.dropLast) (l.getLastD 0))) ::
           [H.claimF] ∧
         L = [(q6 (fA5 q0 q1 i5 fp l.dropLast) (l.getLastD 0), cellsList H.S2)] },
   { f := (finalKidNames n).getD 7 0, taken := true
     args := fun _ ↦ [ptr (fMsgE fp), ptr (ptE + pcsFold)]
     Lin := fun _ ↦ fL7 H (fMsgE fp) (ptE + pcsFold)
     Out := fun _ ↦ Returns [multilinearEval H.fold H.tail] }]

/-- A callee placed at callee `j`'s entry, within callee `j`'s words. -/
theorem finalKid_at {openings : List LeanPcs.Opening} {n j : ℕ} (hj : j < 8) {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {v : ℕ}
    (hv : ((finalKidShps n).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (h : PlacedAt cert ((finalKidNames n).getD j 0) Lin args Out ((finalKidShps n).getD j (.skip 0))
      ((finalKidPops n openings).getD j [])) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD j 0)
      (fun _ ↦ Lin) args (fun _ ↦ Out) (FinalKidT openings n) v := by
  obtain ⟨v', hv', hc⟩ := finalKid_of_placedAt hj h
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact hc

/-- A callee placed at callee `j`'s entry that returns a pointer to a run it wrote, within callee
`j`'s words: the run's address a function of its frame pointer. -/
theorem finalKid_runAt {openings : List LeanPcs.Opening} {n j : ℕ} (hj : j < 8) {Lin : Layout}
    {args : List E} {S : KeccakState} {pre post : List E} {v : ℕ}
    (hv : ((finalKidShps n).getD j (.skip 0)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (h : PlacedAt cert ((finalKidNames n).getD j 0) Lin args (RunOut S pre post)
      ((finalKidShps n).getD j (.skip 0)) ((finalKidPops n openings).getD j [])) :
    ∃ q : ℕ → ℕ, CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
      ((finalKidNames n).getD j 0) (fun _ ↦ Lin) args
      (fun fp rets L ↦ rets = pre ++ ofK (addressOfIndex (q fp)) :: post ∧
        L = [(q fp, cellsList S)]) (FinalKidT openings n) v := by
  obtain ⟨v', q, hv', hc⟩ := finalKid_run hj h
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact ⟨q, hc⟩

/-! ## The honest valuation, as the composition reads it -/

/-- **The honest valuation**: the body holds at it, with its values and the inlined grind's. -/
theorem final_sigma {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest) (hok : H.Ok n)
    {rd : Reader} (hlow : LowDef 16 rd) {lvE lsE ptE sqE fsE curE : ℕ} {Lin : Layout}
    (hLin : MemL rd Lin) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hlv : (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1,
      (rootScalars H.root).2]) ∈ Lin)
    (hlsq : (lsE + lsQ, [gen ^ levelQueries n (levelCount n - 1)]) ∈ Lin)
    (hls : (lsE + lsSqz, [gen ^ (levelSqueezes n (levelCount n - 1) - 2),
      gen ^ levelFoldGrind n (levelCount n - 1), gen ^ levelPair n (levelCount n - 1),
      gen ^ (levelCapDepth n (levelCount n - 1) - pcsCapMin),
      gen ^ (levelWindows n (levelCount n - 1) - 1)]) ∈ Lin)
    (fmsg hs queries p1 p2 p3 p4 : E) :
    ∃ σ : Val,
      (osParams 5).map σ =
        [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)] ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ finalBody False
        (fun r ↦ r = [H.claimF, multilinearEval H.fold H.tail]) ∧
      FinalValAt σ (finalW H n lvE lsE ptE sqE fsE curE fmsg hs queries p1 p2 p3 p4) ∧
      ∀ k, 2 ≤ k → k < gcLen queryGrind →
        σ (.n (44 + k - 2)) = gcVals rd queryGrind (powLane H.Q) (ptr sqE * gen ^ winTabAt) k := by
  obtain ⟨hargs, hh⟩ := final_body_holds h16 h32 H hok hlow hLin hsq hlv hlsq hls fmsg hs
    queries p1 p2 p3 p4
  exact ⟨_, hargs, hh, finalVal_at rd _, finalVal_gcVals⟩

/-! ## The node -/

/-- **`pcs_final` is complete at the frame pointer by its node at its honest valuation**: for
`2^n` words on the accepted final level `H`, on the caller's words, within the words `v` of
`finalShp`, it returns the closing claim and the polynomial at the closing challenges; its tree is
the node at a valuation whose dispatches are in range, at the level's selectors, its path's events
exact and its callees' trees of `FinalKidT`. -/
theorem final_hnode (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest)
    (hok : H.Ok n)
    (htree : FinalTreeKid cert H n) {v : ℕ}
    (hvS : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v)
    (lvE lsE ptE sqE fsE curE : ℕ) (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hlv : (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1,
      (rootScalars H.root).2]) ∈ Lin)
    (hfs : (fsE, cellsList H.S) ∈ Lin)
    (hlsq : (lsE + lsQ, [gen ^ levelQueries n (levelCount n - 1)]) ∈ Lin)
    (hls : (lsE + lsSqz, [gen ^ (levelSqueezes n (levelCount n - 1) - 2),
      gen ^ levelFoldGrind n (levelCount n - 1), gen ^ levelPair n (levelCount n - 1),
      gen ^ (levelCapDepth n (levelCount n - 1) - pcsCapMin),
      gen ^ (levelWindows n (levelCount n - 1) - 1)]) ∈ Lin)
    (hcur : (curE, foldWords (levelFoldGrind n (levelCount n - 1)) H.rounds ++
      (H.fold ++ [H.nn] ++ foldWords 0 H.crounds)) ∈ Lin)
    (hpt : (ptE, H.alphas ++ H.tail) ∈ Lin) :
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 fn_idx% «pcs_final»
      (fun _ ↦ Lin)
      [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)]
      (fun _ rets _ ↦ rets = [H.claimF, multilinearEval H.fold H.tail])
      (fun rd t ↦ ∃ σ ks bufs, t = .node fn_idx% «pcs_final» σ bufs ks ∧
        (∀ s ∈ finalFlat, DispOk σ s) ∧ (∀ e ∈ finalFlat.flatMap (flEvs σ), e.Exact rd σ) ∧
        FinalSel n σ ∧
        KidsT (flatCalls finalFlat σ) (List.replicate 8 (FinalKidT H.openings n rd)) ks) v := by
  -- the level's numbers
  obtain ⟨hi, hQsq, hper, hSq2⟩ := final_numbers h16 h32
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  obtain ⟨-, hQlt, -, hGlt, hPlt, -⟩ := levelTables h16 h32 hi
  have hyi : residualVars n - 1 < pcsYrCap := by
    have : pcsYrCap = 5 := rfl
    omega
  -- the shape's words
  obtain ⟨vs, hvl, hvk, hv⟩ := finalShp_eval hvS
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hvl
  have hv0 := hvk 0 (by omega)
  have hv1 := hvk 1 (by omega)
  have hv2 := hvk 2 (by omega)
  have hv3 := hvk 3 (by omega)
  have hv4 := hvk 4 (by omega)
  have hv5 := hvk 5 (by omega)
  have hv6 := hvk 6 (by omega)
  have hv7 := hvk 7 (by omega)
  -- the callees
  obtain ⟨q0, hq0⟩ := finalKid_runAt (j := 0) (by omega) hv0
    (finalKid0 hR h16 h32 hok (Lin := fL0 H n fsE curE ptE sqE) m0 m1 m2 m3)
  have h1 : ∀ a0 fmsgE : ℕ, ∃ q : ℕ → ℕ,
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD 1 0)
        (fun _ ↦ fL1 H a0 (fCur1 n curE) fmsgE) [ptr a0, ptr (fCur1 n curE), ptr fmsgE]
        (fun fp rets L ↦ rets = [challengeOf H.Q, powLane H.Q] ++
            ofK (addressOfIndex (q fp)) :: [ptr (fCur1 n curE + (2 ^ residualVars n + 1))] ∧
          L = [(q fp, cellsList H.Q)]) (FinalKidT H.openings n) v1 :=
    fun a0 fmsgE ↦ finalKid_runAt (j := 1) (by omega) hv1 (finalKid1 hR h16 h32 hok m0 m1 m2)
  choose q1 hq1 using h1
  obtain ⟨loop, hk2⟩ := finalKid2 hR h16 h32 H hv2
  have h5 : ∀ (p : ℕ) (t0 : E), ∃ i,
      lpLast LeanVM.Guest.Deployed.fs cert
          (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
          (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
          (levelCapDepth n (levelCount n - 1)) p t0 = ofK (addressOfIndex i) ∧
        (i, cellsList (H.S5 (levelSqueezes n (levelCount n - 1)))) ∈
          lpRuns LeanVM.Guest.Deployed.fs cert
            (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
            (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
            (levelCapDepth n (levelCount n - 1)) H.Q H.word p := fun p t0 ↦ by
    obtain ⟨i, e, hm⟩ := Arm.lpLast_run (fs := LeanVM.Guest.Deployed.fs)
      (cert := cert)
      (name := pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) (loop := loop)
      (d := levelDepth n (levelCount n - 1)) (cd := levelCapDepth n (levelCount n - 1))
      (S0 := H.Q) (w := H.word) (p := p) (t0 := t0) hSq2
    rw [Arm.sqStateD_eq] at hm
    exact ⟨i, e, hm⟩
  choose i5 h5a h5b using h5
  have h6 : ∀ a5 : ℕ, ∃ q : ℕ → ℕ,
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 ((finalKidNames n).getD 6 0)
        (fun _ ↦ fL6 H n a5 (fCur2 n curE) (ptE + pcsFold))
        [ptr a5, ptr (fCur2 n curE), H.claim1, ptr (ptE + pcsFold)]
        (fun fp rets L ↦ rets = [] ++ ofK (addressOfIndex (q fp)) :: [H.claimF] ∧
          L = [(q fp, cellsList H.S2)]) (FinalKidT H.openings n) v6 :=
    fun a5 ↦ finalKid_runAt (j := 6) (by omega) hv6 (finalKid6 hR h16 h32 hok m0 m1 m2)
  choose q6 hq6 using h6
  have hfoldle : H.fold.length ≤ 2 ^ pcsYrCap := by
    rw [hok.fold]
    exact Nat.pow_le_pow_right (by norm_num) (by have : pcsYrCap = 5 := rfl; omega)
  have hhsle : (finalHsW H n).length ≤ 2 ^ pcsYrCap := by
    simp only [finalHsW, List.length_map, List.length_range]
    exact Nat.pow_le_pow_right (by norm_num) (by have : pcsYrCap = 5 := rfl; omega)
  -- the composition
  obtain ⟨fn, hfind, hps, hbody⟩ := pcs_final_body
  refine CompleteAtFBT.mono_bound (CompleteAtFBT.monoN
    (completeAt_flatGRBK (fs := LeanVM.Guest.Deployed.fs) (cert := cert) hfind
      final_not_loop 16 (fun _ ↦ Lin)
      [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)]
      (show fn.body = finalFlat ⧺ [.ret [.n 116, .n 117]] from hbody) finalFlat_cflat
      finalFlat_noLoadIte [2 ^ pcsYrCap, 2 ^ pcsYrCap, 4 * guest_const% LIG_POS_CAP]
      (fun _ fps ↦ [H.fold, finalHsW H n, fBufW cert H n loop (fps.getD 2 0)])
      (fun _ fps ↦ .cons hfoldle (.cons hhsle
        (.cons (fBuf_fit (cert := cert) h16 h32 hok loop _).2.2.2.2.2.1 .nil)))
      (fun _ _ ↦ []) (fun _ _ ↦ []) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
      (fun _ _ ↦ List.Pairwise.nil) (fun _ _ ↦ [H.claimF, multilinearEval H.fold H.tail])
      (fun _ rets _ ↦ rets = [H.claimF, multilinearEval H.fold H.tail]) (fun _ _ ↦ rfl)
      (fun fp ↦ finalKidsG cert H n loop q0 q1 i5 q6 ptE sqE fsE curE fp)
      [v0, v1, v2, v3, v4, v5, v6, v7] (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7)
      (FinalKidT H.openings n) (fun _ _ σ ↦ FinalSel n σ)
      (fun fp ↦ ⟨fun _ ps ↦ ?_, fun _ ps ↦ ?_, fun _ ps ↦ ?_, fun _ ps ↦ ?_, fun _ ps ↦ ?_,
        fun _ ps ↦ ?_, fun _ ps ↦ ?_, fun _ ps ↦ ?_, trivial⟩)
      (fun fp ↦ ?_) ?_)
    (fun rd t rets _ _ ⟨σ, ks, fp, ht, hdo, hex, hQ, hK⟩ ↦ ⟨σ, ks, _, ht, hdo, hex, hQ, hK⟩)) ?_
  · -- the fold rounds
    simp only [getLastD_concat']
    exact hq0
  · -- the message
    simp only [getLastD_concat', List.dropLast_concat]
    exact hq1 (fA0 q0 ps) (fMsgE fp)
  · -- the positions
    simp only [getLastD_concat', List.dropLast_concat]
    exact hk2 (fA1 q0 q1 fp ps) (fQE fp) sqE _ (fun _ ↦ m0) (fun _ ↦ m1) (fun _ ↦ m2)
      (fun _ ↦ m3)
  · -- the scaled copy
    exact finalKid_at (j := 3) (by omega) hv3 (finalKid3 h16 h32 hok m0 m1)
  · -- the tree
    exact fun p ↦ finalKid_at (j := 4) (by omega) hv4
      (finalKid4 htree (Lin := fL4 cert H n loop sqE ptE (fQE fp) ((ps ++ [p]).getD 2 0))
        (winsE := finalWinsE cert n loop ((ps ++ [p]).getD 2 0))
        (List.mem_append_left _ m0) (List.mem_append_left _ m1) (List.mem_append_left _ m2)
        (List.mem_append_left _ m3) (List.mem_append_left _ m4) (List.mem_append_left _ m5)
        (fun s hs ↦ List.mem_append_right _
          (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩))) p
  · -- the queries' checks
    exact finalKid_at (j := 5) (by omega) hv5 (finalKid5 h16 h32 hok m0 m1 m2)
  · -- the closing rounds
    simp only [getLastD_concat', List.dropLast_concat]
    exact hq6 (fA5 q0 q1 i5 fp ps)
  · -- the polynomial's evaluation
    exact finalKid_at (j := 7) (by omega) hv7 (finalKid7 h16 h32 hok m0 m1)
  · -- the callees' words
    simp only [finalKidsG, kidsGBound, List.headD_cons, List.tail_cons, ↓reduceIte]
    omega
  · -- the honest valuation
    intro fp fps outs hlf _ ho rd hlow _ hB hLin hto
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, rfl⟩ := list8 (hlf.trans rfl)
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, rfl⟩ := list8 ((fOutsOk_length ho).trans rfl)
    obtain ⟨ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7, -⟩ :
        (true = true → o0.1 = [] ++ ofK (addressOfIndex (q0 p0)) ::
            [ptr (fCur1 n curE), H.claim1] ∧ o0.2 = [(q0 p0, cellsList H.S1)]) ∧
        (true = true → o1.1 = [challengeOf H.Q, powLane H.Q] ++
            ofK (addressOfIndex (q1 (q0 p0) (fMsgE fp) p1)) ::
              [ptr (fCur1 n curE + (2 ^ residualVars n + 1))] ∧
          o1.2 = [(q1 (q0 p0) (fMsgE fp) p1, cellsList H.Q)]) ∧
        (true = true → o2.1 = [lpLast LeanVM.Guest.Deployed.fs cert
            (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
            (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
            (levelCapDepth n (levelCount n - 1)) p2 (ptr (q1 (q0 p0) (fMsgE fp) p1))] ∧
          o2.2 = lpRuns LeanVM.Guest.Deployed.fs cert
            (pcsPositionsArms.getD (levelPair n (levelCount n - 1)) 0) loop
            (levelSqueezes n (levelCount n - 1)) (levelDepth n (levelCount n - 1))
            (levelCapDepth n (levelCount n - 1)) H.Q H.word p2) ∧
        (true = true → o3.1 = [0] ∧ o3.2 = []) ∧
        (true = true → o4.1 = digestOdd H.root ∧ o4.2 = []) ∧
        (true = true → o5.1 = [0] ∧ o5.2 = []) ∧
        (true = true → o6.1 = [] ++ ofK (addressOfIndex
            (q6 (i5 p2 (ptr (q1 (q0 p0) (fMsgE fp) p1))) p6)) :: [H.claimF] ∧
          o6.2 = [(q6 (i5 p2 (ptr (q1 (q0 p0) (fMsgE fp) p1))) p6, cellsList H.S2)]) ∧
        (true = true → o7.1 = [multilinearEval H.fold H.tail] ∧ o7.2 = []) ∧ True := ho
    -- the memory behind the buffers and the returned runs
    have hB' : MemL rd (fBufL cert H n loop fp p2) := hB
    have hto' : MemL rd (o0.2 ++ (o1.2 ++ (o2.2 ++ (o3.2 ++ (o4.2 ++ (o5.2 ++ (o6.2 ++
        (o7.2 ++ [])))))))) := hto
    obtain ⟨hm0, hto'⟩ := Main.memL_append.mp hto'
    obtain ⟨hm1, hto'⟩ := Main.memL_append.mp hto'
    obtain ⟨hm2, -⟩ := Main.memL_append.mp hto'
    rw [(ho0 rfl).2] at hm0
    rw [(ho1 rfl).2] at hm1
    rw [(ho2 rfl).2] at hm2
    -- each callee's words, inside the caller's, the buffers and a returned run
    have S0 := fL0_sub (n := n) (H := H) (B := fBufL cert H n loop fp p2) (C := ([] : Layout)) hfs
      hcur hpt hsq
    have S1 := fL1_sub (B := fBufL cert H n loop fp p2) (C := [(q0 p0, cellsList H.S1)]) hok hcur
      (a0 := q0 p0) (fmsgE := fMsgE fp) m0 m0
    have S2 := fL2_sub (cert := cert) (C := [(q1 (q0 p0) (fMsgE fp) p1, cellsList H.Q)]) h16 h32 hok loop fp p2
      hsq (a1 := q1 (q0 p0) (fMsgE fp) p1) m0
    have S3 := fL3_sub (cert := cert) (n := n) (H := H) (Lin := Lin) (C := ([] : Layout)) loop fp p2
    have S4 := fL4_sub (cert := cert) h16 h32 hok loop fp p2 hsq hpt
    have S5 := fL5_sub (cert := cert) (Lin := Lin) (C := ([] : Layout)) h16 h32 hok loop fp p2
    have S6 := fL6_sub (B := fBufL cert H n loop fp p2) hok hcur hpt
      (h5b p2 (ptr (q1 (q0 p0) (fMsgE fp) p1)))
    have S7 := fL7_sub (cert := cert) (C := ([] : Layout)) hok hpt loop fp p2
    refine ⟨?_, ?_, ?_⟩
    · -- the callees' words are held
      intro q hq
      simp only [finalKidsG, atAllG, Kid.lins, List.flatMap_cons, List.flatMap_nil,
        List.mem_append, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
      · exact memL_of_subs S0 hLin hB' fMemL_nil q hq
      · exact memL_of_subs S1 hLin hB' hm0 q hq
      · exact memL_of_subs S2 hLin hB' hm1 q hq
      · exact memL_of_subs S3 hLin hB' fMemL_nil q hq
      · exact memL_of_subs S4 hLin hB' hm2 q hq
      · exact memL_of_subs S5 hLin hB' fMemL_nil q hq
      · exact memL_of_subs S6 hLin hB' hm2 q hq
      · exact memL_of_subs S7 hLin hB' fMemL_nil q hq
    · -- the callees read the caller's words, the buffers and earlier returned runs
      refine ⟨fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ i hi ↦ ?_,
        fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, trivial⟩
      · rcases region_of_subs S0 hi with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact (fRegionL_nil h).elim
      · rcases region_of_subs S1 hi with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr ⟨rfl, by rw [(ho0 rfl).2]; exact h⟩)
      · rcases region_of_subs S2 hi with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr ⟨rfl, by rw [(ho1 rfl).2]; exact h⟩)
      · rcases region_of_subs S3 hi with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact (fRegionL_nil h).elim
      · rcases region_of_subs S4 hi with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, by rw [(ho2 rfl).2]; exact h⟩))
      · rcases region_of_subs S5 hi with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact (fRegionL_nil h).elim
      · rcases region_of_subs S6 hi with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨rfl, by rw [(ho2 rfl).2]; exact h⟩))))
      · rcases region_of_subs S7 hi with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact (fRegionL_nil h).elim
    · -- the valuation
      obtain ⟨σ, hargs, hh, hV, hG⟩ := final_sigma h16 h32 H hok hlow hLin hsq hlv hlsq hls
        (ptr (fMsgE fp)) (ptr (fHsE fp)) (ptr (fQE fp)) (ptr (q0 p0))
        (ptr (q1 (q0 p0) (fMsgE fp) p1)) (ptr (i5 p2 (ptr (q1 (q0 p0) (fMsgE fp) p1))))
        (ptr (q6 (i5 p2 (ptr (q1 (q0 p0) (fMsgE fp) p1))) p6))
      have e8 : σ (.n 8) = gen ^ levelFoldGrind n (levelCount n - 1) := hV.n8
      have e4 : σ (.n 4) = gen ^ (residualVars n - 1) := hV.n4
      have e10 : σ (.n 10) = gen ^ levelPair n (levelCount n - 1) := hV.n10
      have h8 : logG (σ (.n 8)) = levelFoldGrind n (levelCount n - 1) := by
        rw [e8]
        exact logG_gen_pow (lt_of_lt_of_le hGlt (by decide))
      have h4 : logG (σ (.n 4)) = residualVars n - 1 := by
        rw [e4]
        exact logG_gen_pow (lt_of_lt_of_le hyi (by decide))
      have h10 : logG (σ (.n 10)) = levelPair n (levelCount n - 1) := by
        rw [e10]
        exact logG_gen_pow (lt_of_lt_of_le hPlt (by decide))
      have hdo : ∀ s ∈ finalFlat, DispOk σ s := fun s hs ↦ dispOk_of_dispIn (fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨_, hGlt, lt_of_lt_of_le hGlt (by decide), e8⟩
        · exact ⟨_, hyi, lt_of_lt_of_le hyi (by decide), e4⟩
        · exact ⟨_, hPlt, lt_of_lt_of_le hPlt (by decide), e10⟩)
        (List.all_eq_true.mp finalFlat_disp s hs)
      have e94 : σ (.n 94) = gen ^ levelSqueezes n (levelCount n - 1) := by
        rw [hV.n94]
        show gen ^ (levelSqueezes n (levelCount n - 1) - 2 + 2) = _
        rw [Nat.sub_add_cancel hSq2]
      have e110 : σ (.n 110) = ptr (ptE + pcsFold) := hV.n110.trans (ptr_add _ _).symm
      have e114 : σ (.n 114) = ptr (ptE + pcsFold) := hV.n114.trans (ptr_add _ _).symm
      refine ⟨σ, by rw [hps]; exact hargs, hdo, by rw [hbody]; exact hh, ?_, ?_, ?_, ?_, ?_, ?_,
        final_exact hdo hh fun k h2 hk ↦ by rw [hV.n41, hV.n3]; exact hG k h2 hk,
        ⟨h8, h4, h10⟩⟩
      · rw [finalFlat_allocs]
        rfl
      · rw [finalFlat_allocs]
        show [σ (.n 13), σ (.n 14), σ (.n 15)] = _
        rw [hV.n13, hV.n14, hV.n15]
        rfl
      · rw [finalFlat_addrs]
        exact fun q hq ↦ absurd hq List.not_mem_nil
      · rintro i ⟨q, hq, -⟩
        exact absurd hq List.not_mem_nil
      · -- the frames are the callees'
        rw [finalFlat_callsAt, h8, h4, h10]
        refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl,
          fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl,
          fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, trivial⟩
        · simp only [List.map_cons, List.map_nil, hV.n5, hV.n6, hV.n7, hV.n2, hV.n3, hV.n36]
          rfl
        · rw [(ho0 rfl).1]
          simp only [List.map_cons, List.map_nil, hV.n37, hV.n38, hV.n39]
          rfl
        · simp only [List.map_cons, List.map_nil, hV.n37, hV.n38, hV.n13]
          rfl
        · rw [(ho1 rfl).1]
          simp only [List.map_cons, List.map_nil, hV.n40, hV.n41, hV.n42, hV.n43]
          rfl
        · simp only [List.map_cons, List.map_nil, hV.n40, hV.n42, hV.n15, hV.n3, e94]
          rfl
        · rw [(ho2 rfl).1, h5a]
          simp only [List.map_cons, List.map_nil, hV.n95]
          rfl
        · simp only [List.map_cons, List.map_nil, hV.n13, hV.n14]
          rfl
        · rw [(ho3 rfl).1]
          simp only [List.map_cons, List.map_nil, hV.n96]
        · simp only [List.map_cons, List.map_nil, hV.n15, hV.n2, hV.n3, hV.n11, hV.n97,
            hV.n12]
          rfl
        · rw [(ho4 rfl).1]
          simp only [List.map_cons, List.map_nil, hV.n98, hV.n99, hV.n100]
          rfl
        · simp only [List.map_cons, List.map_nil, hV.n15, hV.n14, hV.n11]
          rfl
        · rw [(ho5 rfl).1]
          simp only [List.map_cons, List.map_nil, hV.n108]
        · simp only [List.map_cons, List.map_nil, hV.n95, hV.n43, hV.n39, e110]
          rfl
        · rw [(ho6 rfl).1]
          simp only [List.map_cons, List.map_nil, hV.n111, hV.n112]
          rfl
        · simp only [List.map_cons, List.map_nil, hV.n13, e114]
          rfl
        · rw [(ho7 rfl).1]
          simp only [List.map_cons, List.map_nil, hV.n115]
          rfl
      · -- the loads
        intro q hq
        obtain ⟨j, e, hr⟩ := final_loadsAt hlv rfl hlsq rfl hls rfl hsq hV.n0 hV.n1 hG
          (List.all_eq_true.mp finalFlat_loads q hq)
        exact ⟨j, e, Or.inl hr⟩
  · -- the words
    rw [hv]
    simp only [List.sum_cons, List.sum_nil]
    omega

/-- **`pcs_final` is complete, placed**, for `2^n` words on the accepted final level `H`, from its
tree's placed statement, where `v` is the words of `finalShp`. -/
theorem pcs_final_placed_of_tree (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    {H : FinalHonest}
    (hok : H.Ok n) (htree : FinalTreeKid cert H n) {v : ℕ}
    (hv : (finalShp n (levelCount n - 1)).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    PcsFinalPlaced cert H n :=
  pcs_final_placed_of_node H (finalKidNames_nodup h16 h32) hv
    fun lvE lsE ptE sqE fsE curE Lin hsq hlv hfs hlsq hls hcur hpt ↦
      final_hnode hR h16 h32 H hok htree hv lvE lsE ptE sqE fsE curE Lin hsq hlv hfs hlsq hls hcur
        hpt

end
end LeanVM.Guest.B1.Pcs
