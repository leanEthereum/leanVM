/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.OqMLink

  The marks counted along a level's paths: the facts `OqM`'s steps rest on.
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
import LeanVM.Guest.CoreMode.Fn.opening_queries.Sub
import LeanVM.Guest.CoreMode.Fn.opening_queries.Count
import LeanVM.Guest.B1.Opening.QueriesMainW
import LeanVM.Guest.B1.Whir.LqMarks
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Opening.QueriesSound
public import LeanVM.Guest.B1.Opening.QueriesFlatC
public import LeanVM.Guest.B1.Whir.LrpSound
public import LeanVM.Guest.B1.Whir.HelperTables
import LeanVM.Guest.B1.Place.LqProof
import LeanVM.Guest.B1.Whir.Sound
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Whir.LqSound
import LeanVM.Guest.B1.Opening.Level
import LeanVM.Guest.Value.Bits
import Clean.Air.Verifier

/-!
# The marks along a level's paths

* `cnt_succ`, `chain_count`: the marked queries at or below a position grow by one at each path of a chain of
  strictly increasing positions;
* `rec_at`, `iter0_rec`, `iter1_rec`, `first_rec`: the record an iteration's last path (or `opening_first`'s) opens
  holds its position, its windows' pointer read (the walk's load, the record's first cell read by the iteration or its
  rows' call);
* `link_paths`: paths at the first indices of a link cell carry `LinkBefore` past them;
* `queries_marksAt`, `lq_marksAt`: at `level_queries`' frame, `opening_queries`' counts and at most its paths' count
  of marked queries, no two at one position (`opened_of_mark`);
* `first_called`: at level 0, `opening_queries` calls `opening_first` only on its odd branch.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.CoreMode (Mk posOf marked MarkUniq oqC mem_marked)

public section

variable {rd : Reader} {Q : E} {n : ℕ}

/-! ## Counting along a chain -/

/-- **A marked query above `a`** adds one to the marked queries at or below its position. -/
theorem cnt_succ {a j : ℕ} (hj : j < n) (hm : Mk rd Q j) (ha : a < posOf rd Q j) :
    ((marked rd Q n).filter fun j' ↦ posOf rd Q j' ≤ a).card + 1 ≤
      ((marked rd Q n).filter fun j' ↦ posOf rd Q j' ≤ posOf rd Q j).card := by
  have hnot : j ∉ (marked rd Q n).filter fun j' ↦ posOf rd Q j' ≤ a := fun h ↦
    absurd (Finset.mem_filter.mp h).2 (by omega)
  rw [← Finset.card_insert_of_notMem hnot]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_filter.mpr ⟨mem_marked.mpr ⟨hj, hm⟩, le_rfl⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h1, by omega⟩

/-- A marked query counts itself among those at or below its position. -/
theorem one_le_cnt {j : ℕ} (hj : j < n) (hm : Mk rd Q j) :
    1 ≤ ((marked rd Q n).filter fun j' ↦ posOf rd Q j' ≤ posOf rd Q j).card :=
  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨mem_marked.mpr ⟨hj, hm⟩, le_rfl⟩⟩

/-- **Along a chain**: marked queries `sl m` at the strictly increasing positions `(W m).1`, `k + 1` marked at or
below the first: `k + m + 1` at or below the `m`-th. -/
theorem chain_count {D k : ℕ} {W : ℕ → QW} {sl : ℕ → ℕ}
    (hsl : ∀ m < D, sl m < n ∧ Mk rd Q (sl m) ∧ posOf rd Q (sl m) = (W m).1)
    (hlt : ∀ m m', m < m' → m' < D → (W m).1 < (W m').1)
    (h0 : 0 < D → k + 1 ≤ ((marked rd Q n).filter fun j ↦ posOf rd Q j ≤ (W 0).1).card) :
    ∀ m < D, k + m + 1 ≤ ((marked rd Q n).filter fun j ↦ posOf rd Q j ≤ (W m).1).card := by
  intro m
  induction m with
  | zero => exact fun h ↦ by simpa using h0 h
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2, h3⟩ := hsl (m + 1) hm
    have hs := cnt_succ h1 h2 (a := (W m).1) (by rw [h3]; exact hlt m (m + 1) (by omega) hm)
    rw [h3] at hs
    have := ih (by omega)
    omega

/-! ## The record a path opens -/

/-- **A record read at its first cell and its windows' pointer** holds its position, which fits the level. -/
theorem rec_at {pd cd sl : ℕ} {R x bp : E} (hrecs : QueryRecsOk rd Q n (pd + cd) cd) (hd : pd + cd ≤ 64)
    (hR : R = Q * gen ^ sl) (hsl : sl < n) (hx : LoadHolds rd R 0 x) (hbp : LoadHolds rd R qWins bp) :
    recPos rd R < 2 ^ (pd + cd) ∧ LoadHolds rd Q sl (eOfNat (recPos rd R)) ∧
      ∃ bp, LoadHolds rd Q (qWins + sl) bp := by
  subst hR
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at hx
  rw [loadHolds_mul_gen_pow, Nat.add_comm] at hbp
  obtain ⟨q, hq, rfl, -⟩ := hrecs sl hsl x bp hx hbp
  have hq64 : q < 2 ^ 64 := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hd)
  rw [recPos_of_load hq64 ((loadHolds_mul_gen_pow _ _ _ _ _).mpr (by rw [Nat.add_zero]; exact hx))]
  exact ⟨hq, hx, bp, hbp⟩

variable {κ : ℕ} {L : MemoryImage κ} {σ : Val}

/-- **A deeper iteration's record** (cell `16`) holds its position, its windows' pointer read. -/
theorem iter0_rec (hκ : κ ≤ 32) (hrd : rd.read = L.read) {s : Oq} {pd cd : ℕ} (hd : pd + cd ≤ 64) (hn1 : 1 ≤ n)
    (hn : n < 2 ^ 32)
    (hA : BlockOk rd σ (oqLoop0A s)) (hnl : σ (.n oqNLast) = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (σ (.n oqQueries)) n (pd + cd) cd) :
    ∃ sl < n, LoadHolds rd (σ (.n oqQueries)) sl (eOfNat (recPos rd (σ (.n 16)))) ∧
      ∃ bp, LoadHolds rd (σ (.n oqQueries)) (qWins + sl) bp := by
  obtain ⟨sl, hsl, hq16, -⟩ := oqSlot_sound hκ hrd hn1 hn (fun a ha ↦ hA.atom (oqLoop0A_mem_slot ha)) hnl
  have hx0 : LoadHolds rd (σ (.n 16)) 0 (σ (.n (oqX0 s))) :=
    hA.atom (a := .load (.n (oqX0 s)) (.n 16) 0) (by unfold oqLoop0A; simp)
  have hw : LoadHolds rd (σ (.n 16)) qWins (σ (.n (oqWp s (oqA0 s)))) :=
    hA.atom (oqLoop0A_mem_walk oqWalkT_mem_wins)
  obtain ⟨-, h1, h2⟩ := rec_at (R := σ (.n 16)) hrecs hd hq16 hsl hx0 hw
  exact ⟨sl, hsl, h1, h2⟩

/-- **A level-0 iteration's second record** (cell `24`) holds its position, its windows' pointer read. -/
theorem iter1_rec {P : Program} (hκ : κ ≤ 32) (hrd : rd.read = L.read) (hf : rd.free = false)
    (hrows : rd.rows ≤ 2 ^ 30) {s : Oq} {pd cd : ℕ} (hd : pd + cd ≤ 64) (hn1 : 1 ≤ n)
    (hn : n < 2 ^ 32) {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V) {row rows : List FnId}
    (hL0 : L0All P row rows) (hA : BlockOkC C rd σ (oqLoop1A s rows)) (hnl : σ (.n oqNLast) = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (σ (.n oqQueries)) n (pd + cd) cd) :
    ∃ sl < n, LoadHolds rd (σ (.n oqQueries)) sl (eOfNat (recPos rd (σ (.n 24)))) ∧
      ∃ bp, LoadHolds rd (σ (.n oqQueries)) (qWins + sl) bp := by
  obtain ⟨sl, hsl, hq, -⟩ := oqSlot_sound hκ hrd hn1 hn (k := 19) (fun a ha ↦ hA.atom (by
    unfold oqLoop1A; simp only [List.mem_append]; tauto)) hnl
  have hd' := hA.dispatch (x := .n oqZeros) (fs := rows) (args := [.n oqCoefs, .n 17, .n 24])
    (rets := [.n 26, .n 27, .n 28, .n 29]) (by unfold oqLoop1A; simp)
  obtain ⟨hz32, -, hcall⟩ := l0_dispatch hL0.rows_len hd'
  obtain ⟨-, -, x1, -, -, -, hx1, -, -, -⟩ :=
    l0Rows_call hU (lt_of_lt_of_le hz32 (by decide)) hf hrows (hL0.fns _ hz32) hcall
  have hWb : BlockOk rd σ (oqWalkT s (.n 24) (.n 11) (.n oqAa) (.n 20) (.n oqTabs) (.n oqCap)
      (.n oqFlags) false 1 28 (oqBd s oqAa + 4) (oqAb s) false) :=
    (hA.mono fun a ha ↦ by unfold oqLoop1A; simp only [List.mem_append]; tauto).blockOk
      (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  obtain ⟨-, h1, h2⟩ := rec_at (R := σ (.n 24)) hrecs hd hq hsl hx1 (hWb.atom oqWalkT_mem_wins)
  exact ⟨sl, hsl, h1, h2⟩

/-- **`opening_first`'s record** (cell `13` of its frame) holds its position, its windows' pointer read. -/
theorem first_rec {P : Program} (hκ : κ ≤ 32) (hrd : rd.read = L.read) (hf : rd.free = false)
    (hrows : rd.rows ≤ 2 ^ 30) {s : Oq} {pd cd : ℕ} (hd : pd + cd ≤ 64) (hn1 : 1 ≤ n)
    (hn : n < 2 ^ 32) {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V) {row rows : List FnId}
    (hL0 : L0All P row rows) {first : FnId} {ff : Fn} (hff : P.find? first = some ff)
    (hpf : ff.params = oqFirstParams) (hbf : ff.body = oqFirstT s row)
    {cap flags coefs queries links tabs nLast zeros : E}
    (hc : C first [cap, flags, coefs, queries, links, tabs, nLast, zeros] []) (hnl : nLast = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd queries n (pd + cd) cd) :
    ∃ sl < n, LoadHolds rd queries sl
        (eOfNat (recPos rd (V first [cap, flags, coefs, queries, links, tabs, nLast, zeros] [] (.n 13)))) ∧
      ∃ bp, LoadHolds rd queries (qWins + sl) bp := by
  obtain ⟨fn, hfn, hp, hh⟩ := hU _ _ _ hc
  rw [hff] at hfn
  cases hfn
  set τ := V first [cap, flags, coefs, queries, links, tabs, nLast, zeros] [] with hτ
  rw [hpf] at hp
  simp only [oqFirstParams, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons.injEq, and_true] at hp
  obtain ⟨-, -, -, p3, -, -, p6, -⟩ := hp
  rw [hbf, oqFirstT_eq, holdsList_append, holdsList_flatC (oqFirstA_flatC s row)] at hh
  obtain ⟨hA, -⟩ := hh
  obtain ⟨sl, hsl, hq, -⟩ := oqSlot_sound hκ hrd hn1 hn (k := 8) (fun a ha ↦ hA.atom (by
    unfold oqFirstA; simp only [List.mem_append]; tauto)) (by rw [p6]; exact hnl)
  have hdi := hA.dispatch (x := .n oqFZeros) (fs := row) (args := [.n oqFCoefs, .n 13])
    (rets := [.n 15, .n 16]) (by unfold oqFirstA; simp)
  obtain ⟨hz32, -, hcall⟩ := l0_dispatch hL0.row_len hdi
  obtain ⟨x, -, hx, -, -⟩ :=
    l0Row_call hU (lt_of_lt_of_le hz32 (by decide)) hf hrows (hL0.fns _ hz32) hcall
  have hW : BlockOk rd τ (oqWalkT s (.n 13) (.n oqFLinks) (oqPv s oqAf) (.n 9) (.n oqFTabs)
      (.n oqFCap) (.n oqFFlags) true 0 15 (oqBd s oqAf + 4) oqAf true) :=
    (hA.mono fun a ha ↦ by unfold oqFirstA; simp only [List.mem_append]; tauto).blockOk
      (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  rw [p3] at hq
  obtain ⟨-, h1, h2⟩ := rec_at (R := τ (.n 13)) hrecs hd hq hsl hx (hW.atom oqWalkT_mem_wins)
  exact ⟨sl, hsl, h1, h2⟩

/-! ## The link cell past a chain of paths -/

/-- **Paths at the first `D` indices of `lk` carry the link cell past them**: with `k` paths before `lk`'s run,
`k + D` are before `lk·g^D`'s, the last path's, whose record `sl` holds its position, its windows' pointer read. -/
theorem link_paths {sh : OqShape} {cd : ℕ} {capL flagsL zeros lk : E}
    (hrecs : QueryRecsOk rd Q n (sh.pd + cd) cd) (hd : sh.pd + cd ≤ 64) {D k : ℕ} (hD : 0 < D) {W : ℕ → QW}
    (hall : ∀ m < D, ∃ (rounds : List FoldRound) (slot : ℕ),
      PathAt sh cd n rd capL flagsL Q zeros lk rounds m slot (W m))
    (hL : LinkBefore rd sh.pd Q lk n k) {sl : ℕ} (hsl : sl < n) (hrec : LoadHolds rd Q sl (eOfNat (W (D - 1)).1))
    (hbp : ∃ bp, LoadHolds rd Q (qWins + sl) bp) :
    LinkBefore rd sh.pd Q (lk * gen ^ D) n (k + D) := by
  obtain ⟨sl', hsl', hlt, hlow⟩ := paths_chain hd (b := 0) (D := D) (W := W)
    (fun m hm ↦ by rw [Nat.zero_add]; exact hall m hm)
  intro v hv
  rw [loadHolds_mul_gen_pow, Nat.add_zero] at hv
  obtain ⟨rounds, slot, ho, prev, p, -, hp, hrun, -, -⟩ := hall (D - 1) (by omega)
  rw [show D - 1 + 1 = D by omega] at hp
  obtain rfl := loadHolds_unique hv hp
  refine .inr ⟨cd, W (D - 1), sl, hd, ho.2.1, hrun, hsl, hrec, hbp, ?_⟩
  have hcnt := chain_count (k := k) hsl' hlt (fun _ ↦ ?_) (D - 1) (by omega)
  · rw [show k + (D - 1) + 1 = k + D by omega] at hcnt
    exact hcnt
  · -- the run before the first path
    obtain ⟨-, -, -, prev0, -, hprev0, -⟩ := hall 0 hD
    obtain ⟨h1, h2, h3⟩ := hsl' 0 hD
    rcases hL prev0 hprev0 with ⟨-, rfl⟩ | ⟨cd', w0, s', hd', hb', hrun', hs', hrec', hbp', hk⟩
    · rw [← h3]
      exact one_le_cnt h1 h2
    · have hq64 : w0.1 < 2 ^ 64 := lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by norm_num) hd')
      obtain ⟨bp', hbp'⟩ := hbp'
      have hb : w0.1 < 2 ^ (sh.pd + cd) := pos_lt_of_recs hrecs hd hs' hbp' hq64 hrec'
      have hlt0 := hlow hD prev0 hprev0 w0 hb ((runHolds_cd hb' hb).mp hrun')
      have hs := cnt_succ h1 h2 (a := w0.1) (by rw [h3]; exact hlt0)
      rw [h3] at hs
      omega

/-! ## `opening_queries`' marks at `level_queries`' frame -/

/-- **The marks under `opening_queries`' and `level_repeats`' meanings**: `queries_marks`, with every marked query
an opened slot: at most the paths' count of them, no two at one position. -/
theorem queries_marksAt {sh : OqShape} {cd N odd : ℕ} {ws : List QW}
    {capL flagsL coefs queries tabs nG oddG nLast zeros repG : E} {rets : List E}
    (hm : MeaningOpeningQueries sh cd n N odd rd ws
      [capL, flagsL, coefs, queries, tabs, nG, oddG, nLast, zeros] rets)
    (hd : sh.pd + cd ≤ 64) (hno : n < ordG) (hall : gen ^ n = repG * gen ^ ws.length)
    (hrep : Whir.MeaningLevelRepeats n rd [queries, repG, gen ^ (n - 1)] []) :
    ws.length ≤ n ∧ (marked rd queries n).card ≤ ws.length ∧ MarkUniq rd queries n := by
  obtain ⟨-, -, -, -, -, -, rounds, slots, -, -, -, hopen, htie⟩ := hm
  have hlt : ∀ j j', j < j' → j' < ws.length → (ws.getD j default).1 < (ws.getD j' default).1 := by
    intro j j' hjj
    induction j', hjj using Nat.le_induction with
    | base => exact fun h ↦ lt_of_tied (htie j h)
    | succ m _ ih => exact fun h ↦ lt_trans (ih (by omega)) (lt_of_tied (htie m h))
  have h64 : ∀ j < ws.length, (ws.getD j default).1 < 2 ^ 64 := fun j hj ↦
    lt_of_lt_of_le (hopen j hj).2.1 (Nat.pow_le_pow_right (by norm_num) hd)
  have hslot : ∀ j < ws.length, slots.getD j 0 < n ∧ LoadHolds rd queries (qMark + slots.getD j 0) 1 :=
    fun j hj ↦ ⟨(hopen j hj).1, (hopen j hj).2.2.2.1⟩
  have hpos : ∀ k < ws.length, posOf rd queries (slots.getD k 0) = (ws.getD k default).1 := fun k hk ↦
    recPos_of_load (h64 k hk) ((loadHolds_mul_gen_pow _ _ _ _ _).mpr
      (by rw [Nat.add_zero]; exact (hopen k hk).2.2.1))
  have hinj : ∀ j < ws.length, ∀ j' < ws.length, slots.getD j 0 = slots.getD j' 0 → j = j' := by
    intro j hj j' hj' h
    have e : (ws.getD j default).1 = (ws.getD j' default).1 := by rw [← hpos j hj, ← hpos j' hj', h]
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact absurd e (Nat.ne_of_lt (hlt j j' hl hj'))
    · rfl
    · exact absurd e.symm (Nat.ne_of_lt (hlt j' j hl hj))
  have hle : ws.length ≤ n := slots_le (o := fun j ↦ slots.getD j 0) (fun j hj ↦ (hslot j hj).1) hinj
  have hrg : repG = gen ^ (n - ws.length) := by
    refine mul_right_cancel₀ (gen_pow_ne_zero ws.length) ?_
    rw [← hall, ← pow_add, Nat.sub_add_cancel hle]
  have hR : n - ws.length < ordG := lt_of_le_of_lt (Nat.sub_le _ _) hno
  have hop := opened_of_mark (slot := fun j ↦ slots.getD j 0) hR hslot hinj (hrep rfl _ hR hrg) (by omega)
  refine ⟨hle, ?_, fun j hj j' hj' hm hm' he ↦ ?_⟩
  · classical
    calc (marked rd queries n).card ≤ ((Finset.range ws.length).image fun k ↦ slots.getD k 0).card :=
          Finset.card_le_card fun j hj ↦ by
            obtain ⟨hjn, hmk⟩ := mem_marked.mp hj
            obtain ⟨k, hk, rfl⟩ := hop j hjn hmk
            exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      _ ≤ ws.length := Finset.card_image_le.trans (by simp)
  · obtain ⟨k, hk, rfl⟩ := hop j hj hm
    obtain ⟨k', hk', rfl⟩ := hop j' hj' hm'
    rw [hpos k hk, hpos k' hk'] at he
    rcases lt_trichotomy k k' with h | rfl | h
    · exact absurd he (Nat.ne_of_lt (hlt k k' h hk'))
    · rfl
    · exact absurd he.symm (Nat.ne_of_lt (hlt k' k h hk))

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.CoreMode (marked MarkUniq)

public section

/-- **`opening_queries`' counts and the level's marks at `level_queries`' frame** (`lq_marks`): where the body of an
entry of `lqTable` holds at `σ`, over decoded records and the split tables, `n_iters_g = g^N`, at level 0
`odd_g = g^odd`, and the level of `q` queries has at most `oqCount odd base N ≤ q` marked, no two at one position. -/
theorem lq_marksAt {κ : ℕ} (hκ : κ ≤ 32) (hw : winTabBits ≤ κ) (L : MemoryImage κ) {rd : Reader}
    (hrd : rd.read = L.read) (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {C : CallRel}
    (hle : CallRel.Le C (coreProgram.Rel rd))
    {e : FnId × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (he : e ∈ lqTable) {fn : Fn} (hfn : coreProgram.find? e.1 = some fn) {σ : Val} {rets : List E}
    (hh : Stmt.HoldsList C rd σ fn.body False (fun rs ↦ rs = rets))
    (hrec : QueryRecsOk rd (σ (.n 3)) e.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1)
    (hst : SplitTabs rd (σ (.n 5))) :
    ∃ N odd, N < ordG ∧ σ (.n lqItersG) = gen ^ N ∧ odd ≤ e.2.2.1 ∧
      (e.2.2.1 = 1 → σ (.n (lqOddG e.2.2.1)) = gen ^ odd) ∧ oqCount odd e.2.2.1 N ≤ e.2.1 ∧
      (marked rd (σ (.n 3)) e.2.1).card ≤ oqCount odd e.2.2.1 N ∧ MarkUniq rd (σ (.n 3)) e.2.1 := by
  obtain ⟨hent, hbase, -, -, hcd8, -, hdig, hq1, -, -, -⟩ := lqTable_facts e he
  obtain ⟨hpd, hcd2, hd64, hq11⟩ := lq_shape e he
  have hFn := lqTable_ok e he
  obtain ⟨name, q, base, folds, leaf, d, cd, mu, nhs, hbits, fin⟩ := e
  dsimp only at hent hbase hcd8 hdig hq1 hpd hcd2 hd64 hq11 hFn hfn hrec ⊢
  obtain ⟨fn', hf', hps, hb⟩ := id hFn
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hf')
  have hqu : q < u128Bound := lt_of_le_of_lt hq11 (by decide)
  have hh' : Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (fun rs ↦ rs = rets) :=
    holdsList_mono hle fn.body id (fun _ h ↦ h) hh
  -- the body, unfolded at a frame map naming `σ`
  obtain ⟨V, hU, hV⟩ := frameMap_at hfn rfl hh'
  have hc : coreProgram.Rel rd name (fn.params.map σ) rets := (rel_iff_sem hfn _ _).mpr ⟨σ, rfl, hh'⟩
  have hun := lq_unfold hU hFn hqu
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (show cd + 1 ≤ 9 by omega)) (by decide)) hdig hc
  simp only [hV] at hun
  obtain ⟨ha, -, -, -, hl, hdist, -, hoq, hall, hrepC, -, -⟩ := hun
  rw [← ha 3 (by decide)] at hrepC
  rw [← ha 1 (by decide), ← ha 3 (by decide), ← ha 5 (by decide), ← ha 4 (by decide)] at hoq
  -- the callees' meanings
  have hcal := callees_of hκ hw L hrd hf hrows (fun _ _ _ h ↦ h) (C := coreProgram.Rel rd) (σ := σ)
  have hshape : oqShapeOf (oqName base folds leaf (d - cd)) = oqShapeK (oqKey base folds leaf (d - cd)) :=
    oqShapeOf_oqName ..
  obtain ⟨N, odd, hm⟩ := hcal.oq _ (oq_mem_of_entry hent) V hU cd q hcd2 hcd8 hq1
    (lt_of_le_of_lt hq11 (by decide)) _ hoq hl (by rw [hshape, hpd]; exact hrec) hst
  set ws := oqsOf (oqShapeOf (oqName base folds leaf (d - cd))).oq odd level0RowFns level0RowsFns
    (oqFirstOf (oqName base folds leaf (d - cd))) (oqLoopOf (oqName base folds leaf (d - cd))) N rd
    (V (oqName base folds leaf (d - cd)) [σ (.n (lqCapL base)), σ (.n (lqFlagsL base)), σ (.n 1), σ (.n 3),
      σ (.n 5), σ (.n lqItersG), σ (.n (lqOddG base)), σ (.n (lqLast base)), σ (.n 4)] []) V with hws
  have hrep := hcal.lrp q hq1 hq11 _ _ hrepC
  obtain ⟨-, hnG, hNo, hoddG, hodd, hwl, -⟩ := id hm
  have hsb : (oqShapeOf (oqName base folds leaf (d - cd))).base = base := hbase
  rw [hsb] at hoddG hwl hodd
  -- the distinct positions' count is the opened paths'
  have hD : σ (.n (lqDistinct base)) = gen ^ ws.length := by
    rw [hdist, hwl, hnG]
    unfold oqCount
    split_ifs with h1
    · rw [hoddG h1, ← pow_add, ← pow_add]
      congr 1
      omega
    · rfl
  rw [hD] at hall
  obtain ⟨hwle, hcard, hU'⟩ := EndExec.queries_marksAt hm (by rw [hshape, hpd]; exact hd64)
    (lt_of_le_of_lt hq11 (by decide)) hall hrep
  rw [hwl] at hwle hcard
  exact ⟨N, odd, hNo, hnG, hodd, hoddG, hwle, hcard, hU'⟩

end

end LeanVM.Guest.B1.Whir

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1

public section

/-! ## `opening_first`'s call -/

/-- A call of a block's path is a call of one of its statements' paths. -/
theorem calls_walk {σ : Val} : ∀ {ss : List Stmt} {c : Call}, c ∈ calls (walk σ ss).evs →
    ∃ s ∈ ss, c ∈ calls (walk1 σ s).evs
  | [], c, h => by simp [walk, Out.evs, calls] at h
  | s :: ss, c, h => by
    rw [walk] at h
    rcases Out.calls_seq h with h | h
    · exact ⟨s, List.mem_cons_self, h⟩
    · obtain ⟨t, ht, h'⟩ := calls_walk h
      exact ⟨t, List.mem_cons_of_mem _ ht, h'⟩

/-- **At level 0 `opening_queries` calls `opening_first` on its odd branch only**: the branch's value
`odd_g + 1` (cell `17`) is not `0`. -/
theorem first_called {σ : Val} {s : Oq} (hb : s.base = 1) {first loop : FnId} (hne : first ≠ loop)
    {es : List Ev} {vs : List V} (hw : walk σ (oqMainT s first loop) = .ret es vs) {c : Call} (hc : c ∈ calls es)
    (hcf : c.f = first) : σ (.n 17) ≠ 0 := by
  intro h17
  have hc' : c ∈ calls (walk σ (oqMainT s first loop)).evs := by rw [hw]; exact hc
  obtain ⟨t, ht, h⟩ := calls_walk hc'
  simp only [oqMainT, oqMainA, hb, ↓reduceIte, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  repeat' (rcases ht with rfl | ht)
  all_goals simp [walk1, walk, h17, Out.pre, Out.evs, calls, Ev.call?] at h
  split_ifs at h <;> simp at h <;> subst h <;> exact hne hcf.symm

end

end LeanVM.Guest.EndExec
