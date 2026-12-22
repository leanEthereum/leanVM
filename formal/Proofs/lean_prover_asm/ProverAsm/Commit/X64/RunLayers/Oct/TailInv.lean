module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailCuts
public import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public import ProverAsm.Commit.X64.RunLayers.TailLoad

/-!
# The radix-8 closure: a group's last lanes, their facts

Group `i`, lane `c` next, `r = n - c < 8` lanes left (`TailG`): the loop's facts, the group's rows,
and the tail's ghosts read for `r` (`Reads (tA s r)`). The half-rows the tail loads, as the input's
words (`LanesG` from ghost `200`, lanes below `n`); the frame's buffer at region offset `40` holding
half-row `k`'s lanes below `n` after its `memcpy` (`BufK`).

- `PW`: `r ≥ 4`, the rows' first halves at lane `c` (`ChunkG`, with a source `SrcG`);
- `PL s k`: after the `memcpy` of half-row `k`: `r < 4` (`k` even) or `r > 4` (`k` odd), half-rows
  `0 … k - 1` loaded (`halfL k`).

The measure: the tail's cuts at positions `16n + p` (`μT p`), above the inner loop's.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **The tail's facts**: group `i`, lane `c` next with `n - c < 8` lanes left, its ghosts read. -/
def TailG (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) (i c : Nat) : Prop :=
  PS S a m0 g d ∧ i < a.e ∧ c ≤ a.n ∧ a.n < c + 8 ∧ LaneG a g s i c ∧ Reads (tA s (a.n - c)) c g

/-- **Before the first whole load** (`cW`): `r ≥ 4`, the rows' first halves at lane `c`. -/
def PW (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c + 4 ≤ a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c) ∧
    a.shape.Rows m0.dmem d.dmem i c

/-- **The buffer holds half-row `k`**: its lanes below `n`, the input's. -/
def BufK (a : OctArgs) (m0 d : MachineData) (i c k : Nat) : Prop :=
  ∀ t < 4, c + 4 * (k % 2) + t < a.n →
    kAt d.dmem (fBase 1384 m0 + BitVec.ofNat 64 (40 + 8 * t)) =
      a.shape.val m0.dmem i (c + 4 * (k % 2) + t) 0 (k / 2)

/-- **After the `memcpy` of half-row `k`**: `r < 4` (`k` even) or `r > 4` (`k` odd, the rows' first
halves at lane `c`), half-rows `0 … k - 1` loaded, half-row `k` in the buffer. -/
def PL (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ (k % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
    (k % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c)) ∧
    a.shape.Rows m0.dmem d.dmem i c ∧ LanesG a.shape m0.dmem i c a.n 200 g (halfL k) ∧
    BufK a m0 d i c k

end

/-- **The measure at a cut of the tail**, position `16n + p`. -/
def μT (p : Nat) (a : OctArgs) (g : Nat → BitVec 64) : Nat := μ a g (16 * a.n + p)

/-- **From the tail's head** (`μLane 15`) on to a cut of the tail. -/
theorem μT_lt {a : OctArgs} {g g' : Nat → BitVec 64} {c p : Nat} (h57 : g' 57 = g 57)
    (h76 : g 76 = BitVec.ofNat 64 c) (hn : a.n < 2 ^ 64) (hc : c ≤ a.n) (hp : 16 ≤ p)
    (hp' : p < 500) : μT p a g' < μLane 15 a g := by
  unfold μT μLane
  rw [h76, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact μ_same h57 (by omega) (by unfold Wo; omega)

/-- **On in the tail.** -/
theorem μT_same {a : OctArgs} {g g' : Nat → BitVec 64} {p p' : Nat} (h57 : g' 57 = g 57)
    (hp : p < p') (hp' : p' < 500) : μT p' a g' < μT p a g := by
  unfold μT
  exact μ_same h57 (by omega) (by unfold Wo; omega)

/-- The ghosts the tail reads. -/
def tD : List Nat := [47, 59, 76, 110, 111, 113, 114, 115, 116]

theorem tA_dom {s : Bool} {r j : Nat} {x : Aff} (h : tA s r j = some x) : j ∈ tD := by
  unfold tA tB at h
  split at h <;> first | (simp [tD]; done) | (split at h <;> first | (simp [tD]; done) | cases h)

/-- The ghosts known nonzero are. -/
theorem nzOf_ok [Kraken.Labels] {E : Env} {s : Bool} (hnz : s = true → E.vars 59 ≠ 0) :
    ∀ j ∈ nzOf s, E.vars j ≠ 0 := fun j hj => by
  cases s with
  | false => simp [nzOf] at hj
  | true =>
    simp only [nzOf, ↓reduceIte, List.mem_singleton] at hj
    subst hj
    exact hnz rfl

/-- **The tail's head's readings**: `n = c + r`, lane `c`, and without a source its row `0`. -/
theorem reads_tB {s : Bool} {c r : Nat} {g : Nat → BitVec 64} (hr : r < 8)
    (h47 : g 47 = BitVec.ofNat 64 (c + r)) (h76 : g 76 = BitVec.ofNat 64 c)
    (h59 : s = false → g 59 = 0) : Reads (tB s r) c g := by
  intro j x h
  unfold tB at h
  split at h
  · cases h
    exact ⟨by simp only; omega, by simpa [Aff.val] using h47⟩
  · cases h
    exact ⟨by simp only; omega, by simpa [Aff.val] using h76⟩
  · cases s with
    | true => cases h
    | false =>
      cases h
      exact ⟨by simp only; omega, by simpa [Aff.val] using h59 rfl⟩
  · cases h

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- **A lane's room**: `c + 2 ^ 32` fits, `c` a lane of a row. -/
theorem tail_c32 (h : OctPre S a m0) {i c : Nat} (hi : i < a.e) (hc : c ≤ a.n) :
    c + 2 ^ 32 ≤ 2 ^ 64 := by
  obtain ⟨hbe, hb, hl, -⟩ := nums h
  have : a.n ≤ a.e * a.n := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- **The tail's facts under an edge that keeps the ghosts below `200`** but `94 … 116`, where it
sets the chunks' and the tail's: the readings `A'` its words make. -/
theorem TailG.of_edge {s : Bool} {E : Env} {g : Nat → BitVec 64} {d d' : MachineData}
    (hE : E.vars = g) {i c : Nat} (hP : PS S a m0 g d) (hi : i < a.e) (hc : c ≤ a.n)
    (hnc : a.n < c + 8) (hL : LaneG a g s i c) {A : Nat → Option Aff} (hv : Reads A c g)
    (hnz : s = true → g 59 ≠ 0) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, 94 ≤ q.1 ∧ (q.1 < 117 ∨ 200 ≤ q.1))
    (hrd : readsOk A (tA s (a.n - c)) (nzOf s) σ tD = true) (hc32 : c + 2 ^ 32 ≤ 2 ^ 64)
    (hb : OctBase S a m0 d') : TailG S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j < 94, gOf σ E j = g j := fun j hj =>
    (gOf_not_mem fun q hq he => by have := hk q hq; omega).trans (congrFun hE j)
  refine ⟨hP.of_low (fun j hj => hkeep j (by omega)) hb, hi, hc, hnc, hL.of_low hkeep,
    reads_gOf (fun _ _ h => tA_dom h) hrd (hE ▸ hv) (nzOf_ok (hE ▸ hnz)) hc32⟩

/-- **The tail's facts under an edge that sets only the chunks' ghosts and the lanes'** (from
`94` to `109`, and from `200`). -/
theorem TailG.keep {s : Bool} {E : Env} {g : Nat → BitVec 64} {d d' : MachineData}
    (hE : E.vars = g) {i c : Nat} (ht : TailG S a m0 s g d i c) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, 94 ≤ q.1 ∧ (q.1 < 110 ∨ 200 ≤ q.1)) (hb : OctBase S a m0 d') :
    TailG S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j, (j < 94 ∨ (110 ≤ j ∧ j < 200)) → gOf σ E j = g j := fun j hj =>
    (gOf_not_mem fun q hq he => by have := hk q hq; omega).trans (congrFun hE j)
  obtain ⟨hP, hi, hc, hnc, hL, hv⟩ := ht
  refine ⟨hP.of_low (fun j hj => hkeep j (by omega)) hb, hi, hc, hnc,
    hL.of_low fun j hj => hkeep j (by omega), fun j x hx => ?_⟩
  have hj := tA_dom hx
  simp only [tD, List.mem_cons, List.not_mem_nil, or_false] at hj
  rw [hkeep j (by omega)]
  exact hv j x hx

omit [Host] in
/-- Keys from `200` on are the chunks' or the lanes'. -/
theorem keys200 {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 200 ≤ q.1) :
    ∀ q ∈ σ, 94 ≤ q.1 ∧ (q.1 < 110 ∨ 200 ≤ q.1) := fun q hq => by
  have := hk q hq
  omega

/-- **The source's row `0` known nonzero.** -/
theorem LaneG.nz (h : OctPre S a m0) {s : Bool} {g : Nat → BitVec 64} {i c : Nat}
    (hL : LaneG a g s i c) (hi : i < a.e) (hn : 0 < a.n) : s = true → g 59 ≠ 0 := fun hs => by
  subst hs
  obtain ⟨p, len, hs, h59⟩ := hL.src_some
  rw [h59]
  exact srow_ne h hs (by simpa using hi) (by simp) (by simpa using hn)


/-! ## The rows' first halves at lane `c` as regions -/

omit [Host] in
/-- The rows' first halves' regions: the block's `14 + j`, the source's `22 + j`. -/
theorem tlX_blk (s : Bool) : ∀ j < 8, (tlX s)[j]? = some (94 + j, 32) := fun j hj => by
  cases s <;> simp [tlX, blkH, srcH, List.getElem?_append_left, hj]

omit [Host] in
theorem tlX_src : ∀ j < 8, (tlX true)[8 + j]? = some (102 + j, 32) := fun j hj => by
  simp [tlX, blkH, srcH, List.getElem?_append_right, List.getElem?_range hj]

omit [Host] in
theorem tlX_hi (s : Bool) {j : Nat} {p : Nat × Nat} (hj : 8 ≤ j) (h : (tlX s)[j]? = some p) :
    s = true ∧ j < 16 ∧ p = (102 + (j - 8), 32) := by
  cases s
  · have hl : (tlX false).length = 8 := rfl
    rw [List.getElem?_eq_none (by rw [hl]; omega)] at h
    cases h
  · simp only [tlX, blkH, srcH, ↓reduceIte, List.getElem?_append_right
      (show (List.map _ (List.range 8)).length ≤ j by simp; omega), List.length_map,
      List.length_range, List.getElem?_map] at h
    rcases Nat.lt_or_ge (j - 8) 8 with h8 | h8
    · rw [List.getElem?_range h8] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨rfl, by omega, h.symm⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h

/-- **The rows' first halves at lane `c` as a cut's new regions**: the block's born and writable,
the source's read-only. -/
theorem fresh_half (h : OctPre S a m0) (hS : 1600 ≤ S) {B : Cut2} {s : Bool} {g : Nat → BitVec 64}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) (hBrs : B.rs = rs14 ++ tlX s)
    (hR : B.regions g = R14 a m0 ++ (tlX s).map fun p => (g p.1, p.2))
    (hborn : B.born = (List.range 8).map (14 + ·)) (hro : B.ro = tlRo s) {i c : Nat}
    (hi : i < a.e) (hc : c + 4 ≤ a.n) (hch : ChunkG a g i c) (hsrc : s = true → SrcG a g i c) :
    Fresh2 m0 d (OutB S a m0) B g 14 := by
  refine fresh_chunks h hS R14_ok hk hR (nR := 14) rfl
    (by rw [hro]; cases s <;> decide) (w := 4) hi hc (by decide) fun r b n hr hb => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [regions_hi (B := B.toCut) hBrs (m := 14) rfl] at hb
  rcases Nat.lt_or_ge j 8 with hj | hj
  · rw [tlX_blk s j hj] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨rfl, .inl ⟨j, by simpa using hj, rfl, ?_, ?_, hch j hj⟩⟩
    · rw [hborn]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    · rw [hro]
      interval_cases j <;> cases s <;> decide
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨rfl, hj16, rfl⟩ := tlX_hi s hj hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨p, len, hs, hsr⟩ := hsrc rfl
    refine ⟨rfl, .inr ⟨j - 8, by simp; omega, by simp; omega, ?_, ?_, p, len, hs, hsr _ (by omega)⟩⟩
    · rw [hborn]
      simp only [List.mem_map, List.mem_range, not_exists, not_and]
      omega
    · rw [hro]
      simp only [tlRo, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨j - 8, by omega, by omega⟩

/-- **The rows' first halves' aliases** at a cut with their regions. -/
theorem al_half {B : Cut2} {s s' : Bool} {g : Nat → BitVec 64} {d : MachineData}
    (hBrs : B.rs = rs14 ++ tlX s) {i c : Nat} (hL : LaneG a g s' i c) (hch : ChunkG a g i c)
    (hsrc : s = true → SrcG a g i c) :
    ∀ q ∈ tlAl s, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, hrow, h76, hs⟩ := hL
  have h0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hbase : ∀ j x, (tlX s)[j]? = some (x, 32) → (B.envAt k g d).base (14 + j) = g x :=
    fun j x hx => by
      apply Env.base_eq (n := 32)
      show (B.regions g)[14 + j]? = _
      rw [regions_hi (B := B.toCut) hBrs (m := 14) rfl, hx]
      rfl
  have hrow' : ∀ x : BitVec 64, ∀ j, g j = x → (a8 j).eval (B.envAt k g d) = x + BitVec.ofNat 64 (8 * c) :=
    fun x j hj => a8_eval hj h76
  have hblk : ∀ q ∈ blkAl, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [blkAl, List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    rw [hbase j _ (tlX_blk s j hj), h0, BitVec.add_zero, hch j hj]
    exact hrow' _ _ (hrow j hj)
  intro q hq
  cases s with
  | false => exact hblk q (by simpa [tlAl] using hq)
  | true =>
    simp only [tlAl, ↓reduceIte, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hblk q hq
    obtain ⟨p, len, hsp, hsr⟩ := hsrc rfl
    rw [hsp] at hs
    obtain ⟨-, h59, -, hsrj⟩ := hs
    have hbs : ∀ j < 8, (B.envAt k g d).base (22 + j) = g (102 + j) := fun j hj => by
      rw [show 22 + j = 14 + (8 + j) by omega]
      exact hbase (8 + j) _ (tlX_src j hj)
    simp only [srcAlT, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | ⟨j, hj, rfl⟩
    · rw [hbs 0 (by decide), h0, BitVec.add_zero, hsr 0 (by decide)]
      exact hrow' _ _ h59
    · dsimp only
      rw [show 23 + j = 22 + (j + 1) by omega, hbs (j + 1) (by omega), h0, BitVec.add_zero,
        hsr (j + 1) (by omega)]
      exact hrow' _ _ (hsrj j hj).1

/-- **A leaf into a cut with the rows' first halves at lane `c`** (`R14`'s regions, then
`tlX s`'s: with `s` the source's too) from one with `R14`'s first; the group's rows with a source or
without (`s'`). -/
theorem to_half (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : OctBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 14 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    {s : Bool} (hBrs : B.rs = rs14 ++ tlX s) (hBbd : B.bounds = bnds)
    (hBal : B.aliases = cellAl ++ tlAl s) (hBborn : B.born = (List.range 8).map (14 + ·))
    (hBro : B.ro = tlRo s) (hlow : ∀ j < 30, gOf σ (A.envAt k g st.data) j = g j) {s' : Bool}
    {i c : Nat} (hi : i < a.e) (hc : c + 4 ≤ a.n) (hL : LaneG a (gOf σ (A.envAt k g st.data)) s' i c)
    (hch : ChunkG a (gOf σ (A.envAt k g st.data)) i c)
    (hsg : s = true → SrcG a (gOf σ (A.envAt k g st.data)) i c)
    (hQ : OctBase S a m0 st'.data → Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' :=
  to_lp h hS hA hb hG hm hpc hok hlim hcov hBrs hBbd hBal hlow fun hb' hR' =>
    ⟨fresh_half h hS (hA.kept.trans (hm.kept_ro hA.wf)) hBrs hR' hBborn hBro hi hc hch hsg,
      al_half hBrs hL hch hsg, hQ hb'⟩


/-! ## A call of `memcpy` into the buffer -/

/-- Row `j`'s ghost: the source's rows with a source, the block's without. -/
def rowV (s : Bool) (j : Nat) : Nat := if s then (if j = 0 then 59 else 78 + j) else 60 + j

omit [Host] in
/-- Row `j`'s ghost is the row the closure reads. -/
theorem rowV_eq {g : Nat → BitVec 64} {s : Bool} {i c : Nat} (hL : LaneG a g s i c) {j : Nat}
    (hj : j < 8) : g (rowV s j) = inRow a.shape a.src j i := by
  obtain ⟨-, hrow, -, hs⟩ := hL
  unfold rowV inRow
  cases s with
  | false =>
    revert hs
    cases a.src with
    | none => exact fun _ => hrow j hj
    | some q => exact fun hs => absurd hs.1 (by decide)
  | true =>
    revert hs
    cases a.src with
    | none => exact fun hs => absurd hs.1 (by decide)
    | some q =>
      obtain ⟨p, len⟩ := q
      rintro ⟨-, h59, -, hsr⟩
      rcases j with _ | j
      · exact h59
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, show 78 + (j + 1) = 79 + j by omega]
        exact (hsr j (by omega)).1

/-- **A cut with `R14`'s regions after a call**: its new regions, aliases and bounds. -/
theorem b14_facts (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2} {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g2 : Nat → BitVec 64} {st : MachineState} {d2 : MachineData}
    (hA : At2 k m0 48 Out' H' A P g st) (hBrs : B.rs = rs14) (hBal : B.aliases = cellAl)
    (hBbd : B.bounds = bnds) (hlow : ∀ j < 30, g2 j = g j) (hG : G11 a m0 g)
    (hb2 : OctBase S a m0 d2) :
    Fresh2 m0 d2 (OutB S a m0) B g2 14 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 +
        BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g2 d2)).toNat < q.2) := by
  have hR2 : B.regions g2 = R14 a m0 := su_R h (B := B.toCut) hBrs hA.fixed hG hlow
  exact ⟨fresh2_none (by rw [hBrs]; decide),
    by rw [hBal]; exact cellAl_ok h (X := []) (by rw [hR2, List.append_nil]) hb2.2,
    by rw [hBbd]; exact bnds_ok h hS (base_of hR2 4) (base_of hR2 3)⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
