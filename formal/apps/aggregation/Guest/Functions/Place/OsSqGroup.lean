/-
  Guest.Functions.Place.OsSqGroup

  A level's query positions placed: the first squeeze's `decode_query_windows`, then the
  squeeze loop, as one group of callees whose window runs depend on where it is placed.
-/

module

public import Guest.Functions.Place.SqAt
public import Guest.Memory.PlacedIn
public import Guest.Functions.Place.SqAtE
import Guest.Functions.Place.OsKids
import Guest.Value.Bits

/-!
# Callees in sequence, per level a placed group

`OsLvKP`: a level's frames, the calls before the group, the group, the calls after it.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- A level's frames: the calls before the group, the group, the calls after it. -/
structure OsLvKP where
  A : List Call
  P : List Call
  B : List Call

/-- A level's frames in order. -/
def OsLvKP.calls (k : OsLvKP) : List Call := k.A ++ (k.P ++ k.B)

end
end LeanVM.Guest.Functions
/-!
# A level's decoders, placed

A level of `open_stacked` decodes its first squeeze's word by a direct `decode_query_windows`
call, then the other `n - 1` by the squeeze loop entered at `g` (`Whir.sqLoopBody`). Placed at
`b`: decoder `0` at `b`, the loop at `b + fs D`, its iteration `t`'s decoder at `sqDecAt`
(`sqDecPos`). The group claims the decoders' `wins` runs (`sqGroupRuns`) and reads the caller's
words `Lk` and the window pointers into those runs (`sqW`: the level's records' pointers, `qWins`
past their positions, `sqWinPtrs`).

`os_sq_groupE`: on every memory holding `Lk` with the window table, the capacity chain in the
squeeze run's rows `1 .. n - 1` and the decoded positions, the two calls are placed from any `b`
in `fs D + sqTot` words, by trees popping nothing whose every node satisfies a node predicate the exact
iterations at their second cells and the decoders' exact trees satisfy (`os_sq_loopE`, the decoders'
`QwDecodeAtDE`), the decoders loading from a region `Rd` within `Lk` holding their words.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Transcript
open Common

@[expose] public section

/-! ## Pointers -/

theorem ofK_addr_shift (a o j p : ℕ) :
    ofK (Common.Parameters.addressOfIndex a) * gen ^ o * (gen ^ j) ^ p =
      ofK (Common.Parameters.addressOfIndex (a + o + j * p)) := by
  rw [← pow_mul, ofK_addr_mul_gen_pow, ofK_addr_mul_gen_pow]

theorem loadHolds_ofK_iff {rd : Reader} {a k b k' : ℕ} {v : E} (h : a + k = b + k') :
    LoadHolds rd (ofK (Common.Parameters.addressOfIndex a)) k v ↔
      LoadHolds rd (ofK (Common.Parameters.addressOfIndex b)) k' v := by
  unfold LoadHolds
  rw [Main.addr_ofK, Main.addr_ofK, h]
  simp [ofK_isInK]

theorem limb_ofK_addr (a t : ℕ) :
    (ofK (Common.Parameters.addressOfIndex a)).limb 0 * Common.Parameters.addressOfIndex t =
      Common.Parameters.addressOfIndex (a + t) := Main.addr_ofK a t

/-- A run's word, loaded. -/
theorem memL_run_load {rd : Reader} {e : ℕ} {ws : List E} (h : MemL rd [(e, ws)]) {k : ℕ}
    (hk : k < ws.length) : LoadHolds rd (ofK (Common.Parameters.addressOfIndex e)) k ws[k] :=
  h _ (List.mem_singleton_self _) k hk

/-! ## The group's layouts -/

/-- Decoder `s`'s frame, the group at `b`: the first squeeze's at `b`, the loop's iteration
`s - 1`'s after it. -/
def sqDecPos (fs : FnId → ℕ) (lv : OsLv) (L : FnId) (n b s : ℕ) : ℕ :=
  if s = 0 then b else sqDecAt fs lv L (n - 1) (b + fs (sqDecName lv)) (s - 1)

/-- The positions a squeeze decodes. -/
abbrev sqPer (lv : OsLv) : ℕ := 128 / lv.depth

/-- The runs the loop of `n - 1` iterations at `fp` claims: its output runs from `S0`, its decoders'
`wins` runs, decoder `t` decoding `w (1 + t)`. -/
def sqLoopRuns (fs : FnId → ℕ) (cert : FnId → V → ℕ) (lv : OsLv) (L : FnId) (n fp : ℕ) (S0 : KeccakState)
    (w : ℕ → E) : Layout :=
  sqStRuns fs cert L fp S0 (n - 1) 0 ++ sqRuns fs cert lv L (n - 1) fp (fun t ↦ w (1 + t)) 0

/-- The group's claimed runs: the first decoder's `wins` run, then the loop's (`sqLoopRuns`), decoder `s`
decoding `w s`. -/
def sqGroupRuns (fs : FnId → ℕ) (cert : FnId → V → ℕ) (lv : OsLv) (L : FnId) (n b : ℕ) (S0 : KeccakState)
    (w : ℕ → E) : Layout :=
  qwRunL cert (sqDecName lv) b lv.depth lv.capDepth (w 0) ++
    sqLoopRuns fs cert lv L n (b + fs (sqDecName lv)) S0 w

/-- The window pointers the group at `b` stores, position `k` of squeeze `k / per`. -/
def sqWinPtrs (fs : FnId → ℕ) (cert : FnId → V → ℕ) (lv : OsLv) (L : FnId) (n b : ℕ) :
    List E :=
  (List.range (n * sqPer lv)).map fun k ↦
    qwPtrAt cert (sqDecName lv) (sqDecPos fs lv L n b (k / sqPer lv)) lv.depth lv.capDepth
      (k % sqPer lv)

/-- The level's records' window pointers (the queries' cells at `g^eq`), the group at `b`. -/
def sqW (fs : FnId → ℕ) (cert : FnId → V → ℕ) (lv : OsLv) (L : FnId) (n eq b : ℕ) :
    Layout :=
  [(eq + lv.posOff + qWins, sqWinPtrs fs cert lv L n b)]

theorem sqWinPtrs_get {fs : FnId → ℕ} {cert : FnId → V → ℕ} {lv : OsLv} {L : FnId}
    {n b j i : ℕ} (hj : j < n) (hi : i < sqPer lv) :
    ∃ h : j * sqPer lv + i < (sqWinPtrs fs cert lv L n b).length,
      (sqWinPtrs fs cert lv L n b)[j * sqPer lv + i] =
        qwPtrAt cert (sqDecName lv) (sqDecPos fs lv L n b j) lv.depth lv.capDepth i := by
  have hp : 0 < sqPer lv := by omega
  have hlt : j * sqPer lv + i < n * sqPer lv := by
    have : (j + 1) * sqPer lv ≤ n * sqPer lv := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  refine ⟨by simpa [sqWinPtrs] using hlt, ?_⟩
  simp only [sqWinPtrs, List.getElem_map, List.getElem_range]
  rw [show (j * sqPer lv + i) / sqPer lv = j by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add],
    show (j * sqPer lv + i) % sqPer lv = i by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]]

/-- The window pointers' load, the group at `b`. -/
theorem sqW_load {fs : FnId → ℕ} {cert : FnId → V → ℕ} {lv : OsLv} {L : FnId}
    {n eq b : ℕ} {rd : Reader} (h : MemL rd (sqW fs cert lv L n eq b)) {j i : ℕ} (hj : j < n)
    (hi : i < sqPer lv) :
    LoadHolds rd (ofK (Common.Parameters.addressOfIndex eq) * gen ^ lv.posOff * (gen ^ j) ^ sqPer lv)
      (qWins + i)
      (qwPtrAt cert (sqDecName lv) (sqDecPos fs lv L n b j) lv.depth lv.capDepth i) := by
  obtain ⟨hk, he⟩ := sqWinPtrs_get (fs := fs) (cert := cert) (L := L) (b := b) hj hi
  have := memL_run_load h hk
  rw [he] at this
  rw [ofK_addr_shift]
  exact (loadHolds_ofK_iff (by omega)).mp this

theorem sqW_region {fs : FnId → ℕ} {cert : FnId → V → ℕ} {lv : OsLv} {L : FnId}
    {n eq b j i : ℕ} (hj : j < n) (hi : i < sqPer lv) :
    RegionL (sqW fs cert lv L n eq b) (eq + lv.posOff + j * sqPer lv + (qWins + i)) := by
  obtain ⟨hk, -⟩ := sqWinPtrs_get (fs := fs) (cert := cert) (L := L) (b := b) hj hi
  exact ⟨_, List.mem_singleton_self _, by omega, by simp only; omega⟩

/-! ## The group, placed -/

/-- **The loop of a level's decoders, placed at `fp`**: entered when `2 ≤ n` by a tree popping nothing whose every
node satisfies `Q rd`, skipped (its frame) when `n = 1`. -/
theorem os_sq_loopE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {lv : OsLv} {L : FnId}
    {fn : Fn} (hfind : coreProgram.find? L = some fn) (hp : fn.params = osParams 5)
    (hb : fn.body = sqLoopBody lv L) (hlp : coreProgram.loop L = true) (hit : SqIterC lv)
    (Q : Reader → FnId → Val → Prop)
    (hdec : QwDecodeAtDE fs cert κ lv.depth lv.capDepth (sqDecName lv))
    (hfit : cert L (.n 17) + 13 ≤ fs L)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n < ordG) {w : ℕ → E} (S0 : KeccakState) (p0 : E)
    (hw : ∀ t < n - 1, w (1 + t) = challengeOf (sqStates S0 (t + 1)))
    {sqz queries tabs : E} {Lin : Layout} (fp : ℕ)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin → PtrAt rd p0 S0 ∧ ∀ t < n - 1,
      LoadHolds rd (sqz * gen ^ (1 + t)) 0 (sqPtr fs cert L fp p0 t) ∧
        LoadHolds rd (sqz * gen ^ (1 + t)) 1 (sqPtr fs cert L fp p0 (t + 1)))
    (hdmem : ∀ rd, LowDef κ rd → MemL rd Lin → WinTabs rd tabs ∧ ∀ t < n - 1, ∀ i < sqPer lv,
      LoadHolds rd (queries * (gen ^ (1 + t)) ^ sqPer lv) i
          (eOfNat (qwPosOf lv.depth (w (1 + t)) i)) ∧
        LoadHolds rd (queries * (gen ^ (1 + t)) ^ sqPer lv) (qWins + i)
          (qwPtrAt cert (sqDecName lv) (sqDecAt fs lv L (n - 1) fp t) lv.depth lv.capDepth i))
    (hrow : ∀ j, 1 ≤ j → j < n → ∀ t < 2, ∃ i,
      (sqz * gen ^ j).limb 0 * Common.Parameters.addressOfIndex t =
        Common.Parameters.addressOfIndex i ∧ RegionL Lin i)
    (hrow0 : ∀ o, 8 ≤ o → o < 13 → ∃ i, p0.limb 0 * Common.Parameters.addressOfIndex o =
        Common.Parameters.addressOfIndex i ∧ RegionL Lin i)
    {Rd : ℕ → Prop} (hreg : ∀ t < n - 1, QwRegs lv.depth [w (1 + t),
        queries * (gen ^ (1 + t)) ^ sqPer lv, tabs] Rd) (hRd : ∀ i, Rd i → RegionL Lin i)
    (hQ : ∀ rd t (σ : Val), t < n - 1 →
      SqIterF lv (gen ^ (1 + t)) (gen ^ n) sqz queries tabs (sqPtr fs cert L fp p0 t)
        (sqPtr fs cert L fp p0 (t + 1)) (sqStates S0 t) σ →
      ExactAt coreProgram rd L σ → Q rd L σ)
    (hQd : ∀ rd (t : Tree) args rets, t.name = sqDecName lv → t.Valid coreProgram rd args rets →
      t.PlacedIn coreProgram fs cert Rd → t.Every (ExactAt coreProgram rd) → t.Every (Q rd))
    (σ : Val) (c2 : Call) (h2f : c2.f = L) (h2t : c2.taken = decide (gen + gen ^ n ≠ 0))
    (h2a : c2.args.map σ = [gen, gen ^ n, sqz, queries, tabs]) (h2r : c2.rets = []) :
    ∃ L1 : Layout,
      Within (sqLoopRuns fs cert lv L n fp S0 w ++ L1) fp (sqTot fs lv L (n - 1) 0) ∧
      DisjL (sqLoopRuns fs cert lv L n fp S0 w ++ L1) ∧
      ∀ rd, LowDef κ rd →
        MemL rd (sqLoopRuns fs cert lv L n fp S0 w ++ L1 ++ Lin) →
        if c2.taken then RelAtInPE coreProgram fs cert rd (Q rd) (RegionL Lin)
          (RegionL (sqLoopRuns fs cert lv L n fp S0 w)) fp
          (sqTot fs lv L (n - 1) 0) c2.f (c2.args.map σ) (c2.rets.map σ) []
        else sqTot fs lv L (n - 1) 0 = fs (Memory.tailKey c2.f) := by
  by_cases h2 : 2 ≤ n
  · have hne : gen + gen ^ n ≠ 0 := by
      intro he
      have h0 := (gen_pow_add_eq_zero_iff 0).mp (by rw [pow_zero, one_mul]; exact he)
      have := gen_pow_inj (by have := hn; unfold ordG at this; omega) (by omega) h0
      omega
    obtain ⟨L1, hW1, hD1, hrel1⟩ := sqLoop_relAtInE fs cert κ hfind hp hb hlp hit Q hdec hfit
      (e := 1) (n := n) (by omega) hn (sqz := sqz) (queries := queries) (tabs := tabs) S0 p0
      (fun t ↦ w (1 + t)) hw (Lin := Lin) fp hQ hRd hQd hmem
      (fun rd hl hm ↦ ⟨(hdmem rd hl hm).1, fun t ht i hi ↦ (hdmem rd hl hm).2 t ht i hi⟩)
      hrow hrow0 (fun t ht ↦ hreg t ht)
    refine ⟨L1, hW1, hD1, fun rd hl hm ↦ ?_⟩
    rw [h2t, decide_eq_true hne]
    simp only [↓reduceIte, h2f, h2a, h2r, List.map_nil]
    have := hrel1 rd hl hm
    rwa [pow_one] at this
  · obtain rfl : n = 1 := by omega
    have h0 : gen + gen = 0 := by
      have := (gen_pow_add_eq_zero_iff (N := gen ^ 1) 0).mpr rfl
      rwa [pow_zero, one_mul, pow_one] at this
    refine ⟨[], fun q hq ↦ by simp [sqLoopRuns, sqStRuns, sqRuns] at hq,
      by simp [sqLoopRuns, sqStRuns, sqRuns, DisjL], fun rd _ _ ↦ ?_⟩
    rw [h2t]
    simp [h0, sqTot, h2f]

/-- **A level's decoders, placed at `b`**, in `fs D + sqTot` words, by trees popping nothing whose every node
satisfies `Q rd`. -/
theorem os_sq_groupE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) {lv : OsLv} {L : FnId}
    {fn : Fn} (hfind : coreProgram.find? L = some fn) (hp : fn.params = osParams 5)
    (hb : fn.body = sqLoopBody lv L) (hlp : coreProgram.loop L = true) (hit : SqIterC lv)
    (Q : Reader → FnId → Val → Prop)
    (hdec : QwDecodeAtDE fs cert κ lv.depth lv.capDepth (sqDecName lv))
    (hfit : cert L (.n 17) + 13 ≤ fs L)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n < ordG) {w : ℕ → E} (S0 : KeccakState) (p0 : E)
    (hw : ∀ t < n - 1, w (1 + t) = challengeOf (sqStates S0 (t + 1)))
    {sqz tabs : E} {eq : ℕ} {Lk : Layout} (b : ℕ)
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lk → WinTabs rd tabs ∧
      (PtrAt rd p0 S0 ∧ ∀ t < n - 1,
        LoadHolds rd (sqz * gen ^ (1 + t)) 0 (sqPtr fs cert L (b + fs (sqDecName lv)) p0 t) ∧
          LoadHolds rd (sqz * gen ^ (1 + t)) 1 (sqPtr fs cert L (b + fs (sqDecName lv)) p0 (t + 1))) ∧
      ∀ j < n, ∀ i < sqPer lv,
        LoadHolds rd (ofK (Common.Parameters.addressOfIndex eq) * gen ^ lv.posOff * (gen ^ j) ^ sqPer lv) i
          (eOfNat (qwPosOf lv.depth (w j) i)))
    (hrow : ∀ j, 1 ≤ j → j < n → ∀ t < 2, ∃ i,
      (sqz * gen ^ j).limb 0 * Common.Parameters.addressOfIndex t =
        Common.Parameters.addressOfIndex i ∧ RegionL Lk i)
    (hrow0 : ∀ o, 8 ≤ o → o < 13 → ∃ i, p0.limb 0 * Common.Parameters.addressOfIndex o =
        Common.Parameters.addressOfIndex i ∧ RegionL Lk i)
    {Rd : ℕ → Prop} (hRd : ∀ i, Rd i → RegionL Lk i)
    (hrp : ∀ j < n, ∀ t < sqPer lv, Rd (eq + lv.posOff + j * sqPer lv + t))
    (hrw : ∀ j < n, ∀ t < sqPer lv, Rd (eq + lv.posOff + j * sqPer lv + (qWins + t)))
    (hrt : ∀ t < 256, ∃ i, tabs.limb 0 * Common.Parameters.addressOfIndex t =
      Common.Parameters.addressOfIndex i ∧ Rd i)
    (hQ : ∀ rd t (σ : Val), t < n - 1 → SqIterF lv (gen ^ (1 + t)) (gen ^ n) sqz
        (ofK (Common.Parameters.addressOfIndex eq) * gen ^ lv.posOff) tabs
        (sqPtr fs cert L (b + fs (sqDecName lv)) p0 t) (sqPtr fs cert L (b + fs (sqDecName lv)) p0 (t + 1))
        (sqStates S0 t) σ →
      ExactAt coreProgram rd L σ → Q rd L σ)
    (hQd : ∀ rd (t : Tree) args rets, t.name = sqDecName lv → t.Valid coreProgram rd args rets →
      t.PlacedIn coreProgram fs cert Rd → t.Every (ExactAt coreProgram rd) → t.Every (Q rd))
    (σ : Val) (c1 c2 : Call) (h1f : c1.f = sqDecName lv) (h1t : c1.taken = true)
    (h1a : c1.args.map σ = [w 0, ofK (Common.Parameters.addressOfIndex eq) * gen ^ lv.posOff, tabs])
    (h1r : c1.rets = [])
    (h2f : c2.f = L) (h2t : c2.taken = decide (gen + gen ^ n ≠ 0))
    (h2a : c2.args.map σ = [gen, gen ^ n, sqz,
      ofK (Common.Parameters.addressOfIndex eq) * gen ^ lv.posOff, tabs]) (h2r : c2.rets = []) :
    ∃ Lown : Layout,
      Within (sqGroupRuns fs cert lv L n b S0 w ++ Lown) b
        (fs (sqDecName lv) + sqTot fs lv L (n - 1) 0) ∧
      DisjL (sqGroupRuns fs cert lv L n b S0 w ++ Lown) ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd →
        MemL rd (sqGroupRuns fs cert lv L n b S0 w ++ Lown) →
        MemL rd (Lk ++ sqW fs cert lv L n eq b) →
        (∀ i, RegionL (Lk ++ sqW fs cert lv L n eq b) i → R i ∨ Dacc i) →
        KidsFromInPE coreProgram fs cert rd σ (Q rd) R Dacc [c1, c2] [[], []] b
          (fs (sqDecName lv) + sqTot fs lv L (n - 1) 0)
          (RegionL (sqGroupRuns fs cert lv L n b S0 w)) := by
  set D := sqDecName lv with hD
  set Lin := Lk ++ sqW fs cert lv L n eq b with hLin
  set queries := ofK (Common.Parameters.addressOfIndex eq) * gen ^ lv.posOff with hqs
  have hLk : ∀ rd, MemL rd Lin → MemL rd Lk := fun rd h ↦ (Main.memL_append.mp h).1
  have hLW : ∀ rd, MemL rd Lin → MemL rd (sqW fs cert lv L n eq b) := fun rd h ↦
    (Main.memL_append.mp h).2
  have hRk : ∀ i, RegionL Lk i → RegionL Lin i := fun i ⟨q, hq, h1, h2⟩ ↦
    ⟨q, List.mem_append_left _ hq, h1, h2⟩
  have hreg : ∀ j < n, QwRegs lv.depth [w j, queries * (gen ^ j) ^ sqPer lv, tabs] Rd := by
    intro j hj p hp t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨eq + lv.posOff + j * sqPer lv + t, ?_, hrp j hj t ht⟩
      simp only [List.getD_cons_succ, List.getD_cons_zero, hqs, ofK_addr_shift, limb_ofK_addr,
        Nat.zero_add]
    · refine ⟨eq + lv.posOff + j * sqPer lv + (qWins + t), ?_, hrw j hj t ht⟩
      simp only [List.getD_cons_succ, List.getD_cons_zero, hqs, ofK_addr_shift, limb_ofK_addr]
    · obtain ⟨i, hi, hR⟩ := hrt t ht
      exact ⟨i, by simpa using hi, hR⟩
  have hRdL : ∀ i, Rd i → RegionL Lin i := fun i hi ↦ hRk i (hRd i hi)
  -- decoder `0`
  have hreg0 := hreg 0 hn1
  simp only [pow_zero, one_pow, mul_one] at hreg0
  obtain ⟨L0, hW0, hD0, hrel0⟩ := hdec (w 0) queries tabs
    Lin Rd b hreg0 fun rd hl hm ↦ by
      obtain ⟨hT, -, hpos⟩ := hmem rd hl (hLk rd hm)
      refine ⟨hT, fun j hj ↦ ⟨?_, ?_⟩⟩
      · have := hpos 0 hn1 j hj
        simpa using this
      · have := sqW_load (hLW rd hm) (b := b) hn1 hj
        simp only [pow_zero, one_pow, mul_one] at this
        simpa [sqDecPos] using this
  -- the loop
  obtain ⟨L1, hW1, hD1, hrel1⟩ := os_sq_loopE fs cert κ hfind hp hb hlp hit Q hdec hfit hn1 hn S0 p0 hw
    (sqz := sqz) (queries := queries) (tabs := tabs) (Lin := Lin) (b + fs D)
    (fun rd hl hm ↦ (hmem rd hl (hLk rd hm)).2.1)
    (fun rd hl hm ↦ ⟨(hmem rd hl (hLk rd hm)).1, fun t ht i hi ↦
      ⟨(hmem rd hl (hLk rd hm)).2.2 (1 + t) (by omega) i hi, by
        have := sqW_load (hLW rd hm) (b := b) (j := 1 + t) (by omega) hi
        simpa [sqDecPos, show 1 + t ≠ 0 by omega] using this⟩⟩)
    (fun j hj1 hj t ht ↦ by
      obtain ⟨i, hi, hR⟩ := hrow j hj1 hj t ht
      exact ⟨i, hi, hRk i hR⟩)
    (fun o h1 h2 ↦ let ⟨i, hi, hR⟩ := hrow0 o h1 h2; ⟨i, hi, hRk i hR⟩)
    (fun t ht ↦ hreg (1 + t) (by omega)) hRdL hQ hQd σ c2 h2f h2t h2a h2r
  set runs := sqLoopRuns fs cert lv L n (b + fs D) S0 w with hruns
  set run0 := qwRunL cert D b lv.depth lv.capDepth (w 0) with hrun0
  have hruns0 : c2.taken = false → runs = [] := fun ht ↦ by
    rw [h2t] at ht
    have he : gen + gen ^ n = 0 := by simpa using ht
    have h0 := (gen_pow_add_eq_zero_iff 0).mp (by rw [pow_zero, one_mul]; exact he)
    have := gen_pow_inj (by have := hn; unfold ordG at this; omega) (by omega) h0
    rw [hruns, sqLoopRuns, show n - 1 = 0 by omega]
    simp [sqStRuns, sqRuns]
  have hS : sqGroupRuns fs cert lv L n b S0 w = run0 ++ runs := rfl
  rw [hS]
  have hmid : (runs ++ (L0 ++ L1)).Perm (L0 ++ (runs ++ L1)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right L1
  have hperm : ((run0 ++ runs) ++ (L0 ++ L1)).Perm ((run0 ++ L0) ++ (runs ++ L1)) := by
    rw [List.append_assoc, List.append_assoc]
    exact hmid.append_left run0
  have hDj : DisjL ((run0 ++ L0) ++ (runs ++ L1)) := disj_append hD0 hD1 hW0 hW1 le_rfl
  refine ⟨L0 ++ L1, fun q hq ↦ ?_, hDj.perm hperm.symm fun h ↦ Or.symm h,
    fun rd R Dacc hl hm hmin hR ↦ ?_⟩
  · rcases List.mem_append.mp ((hperm.mem_iff).mp hq) with hq | hq
    · have := hW0 q hq; omega
    · have := hW1 q hq; omega
  have hm' : MemL rd ((run0 ++ L0) ++ (runs ++ L1)) := fun q hq ↦ hm q ((hperm.mem_iff).mpr hq)
  obtain ⟨hm0, hm1⟩ := Main.memL_append.mp hm'
  refine ⟨fs D, sqTot fs lv L (n - 1) 0, Rd, RegionL run0, rfl, fun i hi ↦ hR i (hRdL i hi), ?_, ?_⟩
  · rw [h1t]
    simp only [↓reduceIte]
    rw [h1f, h1a, h1r, List.map_nil]
    exact RelAtInPE.qmonoIn (hrel0 rd hl (Main.memL_append.mpr ⟨hm0, hmin⟩))
      fun t hn hv hP hE => hQd rd t _ _ hn hv hP hE
  refine ⟨sqTot fs lv L (n - 1) 0, 0, RegionL Lin, RegionL runs, rfl,
    fun i hi ↦ (hR i hi).imp_right Or.inl, ?_, rfl, fun i hi ↦ ?_⟩
  · have h := hrel1 rd hl (Main.memL_append.mpr ⟨hm1, hmin⟩)
    cases ht : c2.taken
    · rw [ht] at h
      exact ⟨h, rfl⟩
    · rw [ht] at h
      exact h
  rcases os_regionL_append hi with hi | hi
  · exact Or.inl (Or.inr ⟨h1t, hi⟩)
  · cases ht : c2.taken
    · rw [hruns0 ht] at hi
      obtain ⟨q, hq, -⟩ := hi
      simp at hq
    · exact Or.inr ⟨rfl, hi⟩

end
end LeanVM.Guest.Functions
