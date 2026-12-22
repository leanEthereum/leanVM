module

public import ProverAsm.Commit.X64.RunLayers.Quad.TailKit
public import ProverAsm.Commit.X64.RunLayers.TailLoad

/-!
# The radix-4 closure: a group's last lanes, their facts

Group `i`, lane `c` next, `r = n - c < 8` lanes left (`TailG`): the loop's facts, the group's rows,
and the tail's ghosts read for `r` (`Reads (tA s r)`). The half-rows the tail loads, as the input's
words (`LanesG` from ghost `120`, lanes below `n`); the frame's buffer at region offset `40` holding
half-row `k`'s lanes below `n` after its `memcpy` (`BufK`).

- `P269`: `r ≥ 4`, the rows' first halves at lane `c` (`ChunkG`, with a source `SrcG`);
- `PL s k`: after the `memcpy` of half-row `k`: `r < 4` (`k` even) or `r > 4` (`k` odd), half-rows
  `0 … k - 1` loaded (`halfL k`).

The measure: the tail's cuts at positions `4n + p` (`μT p`), above the inner loop's.

A leaf's call of `memcpy` into the buffer, from the input's words: `RunLayers/TailLoad`'s `ld_call`.
`tail_193`, `tail_1431`: a group's end, its lanes done: the next group's head or the return.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure3 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Host]

/-- **The tail's facts**: group `i`, lane `c` next with `n - c < 8` lanes left, its ghosts read. -/
def TailG (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) (i c : Nat) : Prop :=
  QL S a m0 g d ∧ i < a.q ∧ c ≤ a.n ∧ a.n < c + 8 ∧ LaneG a g s i c ∧ Reads (tA s (a.n - c)) c g

/-- The tail's ghosts read for its count. -/
theorem TailG.reads {S : Nat} {a : QuadArgs} {m0 : MachineData} {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) : Reads (tA s (a.n - c)) c g := ht.2.2.2.2.2

/-- **Before the first whole load** (`c269`, `c476`): `r ≥ 4`, the rows' first halves at lane `c`. -/
def P269 (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c + 4 ≤ a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c) ∧
    a.shape.Rows m0.dmem d.dmem i c

/-- **The buffer holds half-row `k`**: its lanes below `n`, the input's. -/
def BufK (a : QuadArgs) (m0 d : MachineData) (i c k : Nat) : Prop :=
  ∀ t < 4, c + 4 * (k % 2) + t < a.n →
    kAt d.dmem (fBase 680 m0 + BitVec.ofNat 64 (40 + 8 * t)) =
      a.shape.val m0.dmem i (c + 4 * (k % 2) + t) 0 (k / 2)

/-- **After the `memcpy` of half-row `k`**: `r < 4` (`k` even) or `r > 4` (`k` odd, the rows' first
halves at lane `c`), half-rows `0 … k - 1` loaded, half-row `k` in the buffer. -/
def PL (S : Nat) (a : QuadArgs) (m0 : MachineData) (s : Bool) (k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ (k % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
    (k % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c)) ∧
    a.shape.Rows m0.dmem d.dmem i c ∧ LanesG a.shape m0.dmem i c a.n 120 g (halfL k) ∧
    BufK a m0 d i c k

end

/-- **The measure at a cut of the tail**, position `4n + p`. -/
def μT (p : Nat) (a : QuadArgs) (g : Nat → BitVec 64) : Nat := grpM a g (4 * a.n + p)

/-- **From the tail's head** (`μLane 5`) on to a cut of the tail. -/
theorem μT_lt {a : QuadArgs} {g g' : Nat → BitVec 64} {c p : Nat} (h41 : g' 41 = g 41)
    (h58 : g 58 = BitVec.ofNat 64 c) (hn : a.n < 2 ^ 64) (hc : c ≤ a.n) (hp : 6 ≤ p)
    (hp' : p < 120) : μT p a g' < μLane 5 a g := by
  unfold μT μLane
  rw [h58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact grpM_same h41 (by omega) (by unfold Wq; omega)

/-- **On in the tail.** -/
theorem μT_same {a : QuadArgs} {g g' : Nat → BitVec 64} {p p' : Nat} (h41 : g' 41 = g 41)
    (hp : p < p') (hp' : p' < 120) : μT p' a g' < μT p a g := by
  unfold μT
  exact grpM_same h41 (by omega) (by unfold Wq; omega)

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- **A lane's room**: `c + 2 ^ 32` fits, `c` a lane of a row. -/
theorem tail_c32 (h : QuadPre S a m0) {i c : Nat} (hi : i < a.q) (hc : c ≤ a.n) :
    c + 2 ^ 32 ≤ 2 ^ 64 := by
  have hnw := blk_nw h
  have hbe := (nums h).1
  have : a.n ≤ a.q * a.n := Nat.le_mul_of_pos_left _ (by omega)
  simp only [QuadArgs.blk, QuadArgs.be] at hnw hbe ⊢
  omega

/-! ## A call of `memcpy` into the buffer -/

/-- **A cut with `R13`'s regions after a call**: its new regions, aliases and bounds. -/
theorem b13_facts (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2} {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g2 : Nat → BitVec 64} {st : MachineState} {d2 : MachineData}
    (hA : At2 k m0 48 Out' H' A P g st) (hBrs : B.rs = rs13) (hBal : B.aliases = cellAl)
    (hBbd : B.bounds = bnds) (hlow : ∀ j < 29, g2 j = g j) (hG : G11 a m0 g)
    (hb2 : QuadBase S a m0 d2) :
    Fresh2 m0 d2 (OutB S a m0) B g2 13 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 +
        BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g2 d2)).toNat < q.2) := by
  have hG2 := G11_of hG hlow
  have hR2 : B.regions g2 = R13 a m0 := rs13_R (B := B.toCut) hBrs
    ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG2
  exact ⟨fresh2_none (by rw [hBrs]; decide),
    by rw [hBal]; exact cellAl_ok h (X := []) (by rw [hR2, List.append_nil]) hb2.2,
    by rw [hBbd]; exact bnds_ok h hS (base_of hR2 4) (base_of hR2 3)⟩

/-! ## The loads -/

/-- **The tail's facts under an edge that sets only the lanes' ghosts** (from `120`). -/
theorem TailG.keep {s : Bool} {E : Env} {g : Nat → BitVec 64} {d d' : MachineData}
    (hE : E.vars = g) {i c : Nat} (ht : TailG S a m0 s g d i c) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, 120 ≤ q.1) (hb : QuadBase S a m0 d') : TailG S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j < 120, gOf σ E j = g j := fun j hj => (gOf_below hj hk).trans (congrFun hE j)
  obtain ⟨hq, hi, hc, hnc, hL, hv⟩ := ht
  refine ⟨hq.of_low hb (fun j hj => hkeep j (by omega)) (hkeep 55 (by omega)) (hkeep 56 (by omega)),
    hi, hc, hnc, hL.of_eq fun j hj => hkeep j (by omega), fun j x hx => ?_⟩
  have hj := tA_dom hx
  simp only [tD, List.mem_cons, List.not_mem_nil, or_false] at hj
  rw [hkeep j (by omega)]
  exact hv j x hx

/-- The chunks' ghosts under an edge that sets only ghosts from `120`. -/
theorem ChunkG.keep {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hch : ChunkG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 120 ≤ q.1) :
    ChunkG a (gOf σ E) i c := fun r hr =>
  ((gOf_below (by omega) hk).trans (congrFun hE _)).trans (hch r hr)

theorem SrcG.keep {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hs : SrcG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 120 ≤ q.1) :
    SrcG a (gOf σ E) i c := by
  obtain ⟨p, len, hs, hr⟩ := hs
  exact ⟨p, len, hs, fun r hr' => ((gOf_below (by omega) hk).trans (congrFun hE _)).trans (hr r hr')⟩

/-! ## The rows' first halves at lane `c` as regions -/

omit [Host] in
/-- The rows' first halves at lane `c`: the block's (regions `13` to `16`), with a source also the
source's (`17` to `20`). -/
def ldX (s : Bool) : List (Nat × Nat) :=
  [(64, 32), (65, 32), (66, 32), (67, 32)] ++ if s then [(68, 32), (69, 32), (70, 32), (71, 32)] else []

/-- Their aliases. -/
def ldY (s : Bool) : List (Sym × Nat × Int) :=
  [(a8 42, 13, 0), (a8 43, 14, 0), (a8 44, 15, 0), (a8 45, 16, 0)] ++
    if s then [(a8 46, 17, 0), (a8 61, 18, 0), (a8 62, 19, 0), (a8 63, 20, 0)] else []

omit [Host] in
theorem ldRs_eq (s : Bool) : ldRs s = rs13 ++ ldX s := by cases s <;> rfl

omit [Host] in
theorem ldAl_eq (s : Bool) : ldAl s = cellAl ++ ldY s := by cases s <;> rfl

omit [Host] in
theorem blkRs_eq : blkRs = rs13 ++ ldX false := rfl

omit [Host] in
theorem blkAl_eq : blkAl = cellAl ++ ldY false := rfl

/-- **The rows' first halves at lane `c` as a cut's new regions**: the block's born and writable,
the source's read-only. -/
theorem fresh_ld (h : QuadPre S a m0) (hS : 800 ≤ S) {B : Cut2} {s : Bool} {g : Nat → BitVec 64}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) (hBrs : B.rs = rs13 ++ ldX s)
    (hR : B.regions g = R13 a m0 ++ (ldX s).map fun p => (g p.1, p.2))
    (hro13 : ∀ r < 13, r ≠ 0 → r ≠ 4 → r ∈ B.ro) (hborn : B.born = [13, 14, 15, 16])
    (hro : B.ro = roB ++ (if s then [17, 18, 19, 20] else [])) {i c : Nat} (hi : i < a.q)
    (hc : c + 4 ≤ a.n) (hch : ChunkG a g i c) (hsrc : s = true → SrcG a g i c) :
    Fresh2 m0 d (OutB S a m0) B g 13 := by
  refine fresh_chunks h hS R13_ok hk hR (nR := 13) rfl hro13 hi hc (by decide) fun r b n hr hb => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [regions_hi (B := B.toCut) hBrs (m := 13) rfl] at hb
  rw [hborn, hro]
  cases s with
  | false =>
    rcases j with _ | _ | _ | _ | j <;> simp [ldX] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    exacts [⟨rfl, .inl ⟨0, by simp, rfl, by decide, by decide, hch 0 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨1, by simp, rfl, by decide, by decide, hch 1 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨2, by simp, rfl, by decide, by decide, hch 2 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨3, by simp, rfl, by decide, by decide, hch 3 (by decide)⟩⟩]
  | true =>
    obtain ⟨p, len, hs, hsr⟩ := hsrc rfl
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [ldX] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    exacts [⟨rfl, .inl ⟨0, by simp, rfl, by decide, by decide, hch 0 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨1, by simp, rfl, by decide, by decide, hch 1 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨2, by simp, rfl, by decide, by decide, hch 2 (by decide)⟩⟩,
      ⟨rfl, .inl ⟨3, by simp, rfl, by decide, by decide, hch 3 (by decide)⟩⟩,
      ⟨rfl, .inr ⟨0, by simp, rfl, by decide, by decide, p, len, hs, hsr 0 (by decide)⟩⟩,
      ⟨rfl, .inr ⟨1, by simp, rfl, by decide, by decide, p, len, hs, hsr 1 (by decide)⟩⟩,
      ⟨rfl, .inr ⟨2, by simp, rfl, by decide, by decide, p, len, hs, hsr 2 (by decide)⟩⟩,
      ⟨rfl, .inr ⟨3, by simp, rfl, by decide, by decide, p, len, hs, hsr 3 (by decide)⟩⟩]

/-- **The rows' first halves' aliases**: each region's base is its row's word at lane `c`. -/
theorem al_ld {B : Cut2} {s s' : Bool} {g : Nat → BitVec 64} {d : MachineData}
    {i c : Nat} (hBrs : B.rs = rs13 ++ ldX s) (hL : LaneG a g s' i c) (hs' : s = true → s' = true)
    (hch : ChunkG a g i c) (hsrc : s = true → SrcG a g i c) :
    ∀ q ∈ ldY s, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hbase : ∀ j x, (ldX s)[j]? = some (x, 32) → (B.envAt k g d).base (13 + j) = g x :=
    fun j x hx => Env.base_eq (n := 32) (by
      show (B.regions g)[13 + j]? = _
      rw [regions_hi (B := B.toCut) hBrs (m := 13) rfl, hx]
      rfl)
  obtain ⟨-, h42, h43, h44, h45, h58, -⟩ := id hL
  have hblk : ∀ j < 4, ∀ x, g (42 + j) = x → x + BitVec.ofNat 64 (8 * c) = g (64 + j) →
      (a8 (42 + j)).eval (B.envAt k g d) = g (64 + j) := fun j _ x hx he =>
    (a8_eval (c := c) rfl h58).trans ((congrArg (· + _) hx).trans he)
  intro q hq
  cases s with
  | false =>
    simp only [ldY, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> rw [h0, BitVec.add_zero]
    · exact (hblk 0 (by decide) _ h42 (hch 0 (by decide)).symm).trans (hbase 0 64 rfl).symm
    · exact (hblk 1 (by decide) _ h43 (hch 1 (by decide)).symm).trans (hbase 1 65 rfl).symm
    · exact (hblk 2 (by decide) _ h44 (hch 2 (by decide)).symm).trans (hbase 2 66 rfl).symm
    · exact (hblk 3 (by decide) _ h45 (hch 3 (by decide)).symm).trans (hbase 3 67 rfl).symm
  | true =>
    obtain rfl := hs' rfl
    obtain ⟨p, len, hs, h46, -, h61, h62, h63, -⟩ := hL.src_true
    obtain ⟨p', len', hs', hsr⟩ := hsrc rfl
    rw [hs] at hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
    simp only [ldY, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      rw [h0, BitVec.add_zero]
    · exact (hblk 0 (by decide) _ h42 (hch 0 (by decide)).symm).trans (hbase 0 64 rfl).symm
    · exact (hblk 1 (by decide) _ h43 (hch 1 (by decide)).symm).trans (hbase 1 65 rfl).symm
    · exact (hblk 2 (by decide) _ h44 (hch 2 (by decide)).symm).trans (hbase 2 66 rfl).symm
    · exact (hblk 3 (by decide) _ h45 (hch 3 (by decide)).symm).trans (hbase 3 67 rfl).symm
    · exact ((a8_eval rfl h58).trans ((congrArg (· + _) h46).trans (hsr 0 (by decide)).symm)).trans
        (hbase 4 68 rfl).symm
    · exact ((a8_eval rfl h58).trans ((congrArg (· + _) h61).trans (hsr 1 (by decide)).symm)).trans
        (hbase 5 69 rfl).symm
    · exact ((a8_eval rfl h58).trans ((congrArg (· + _) h62).trans (hsr 2 (by decide)).symm)).trans
        (hbase 6 70 rfl).symm
    · exact ((a8_eval rfl h58).trans ((congrArg (· + _) h63).trans (hsr 3 (by decide)).symm)).trans
        (hbase 7 71 rfl).symm

/-! ## A group's end -/

omit [Host] in
/-- What `σEnd` sets. -/
theorem svEnd : sv σEnd 41 = .bin .add .W64 (.var 41) (.lit 1) ∧ sv σEnd 46 = .var 47 ∧
    ∀ j < 4, sv σEnd (42 + j) = .bin .add .W64 nS8 (.var (42 + j)) := by
  decide

omit [Host] in
theorem σEnd_lo : ∀ q ∈ σEnd, 41 ≤ q.1 := by decide

/-- **A group's end, at the next group's head**: its lanes done, `i + 1 < q`. -/
theorem tail_193 (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hq : QL S a m0 g st.data) {s : Bool}
    {i c : Nat} (hL : LaneG a g s i c) (hi : i + 1 < a.q)
    (hR4 : (A.envAt k g st.data).regions[4]? = some (fBase 680 m0, 680)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + c193.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σEnd A c193 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (c193.envAt k (gOf σEnd (A.envAt k g st.data)) st'.data) c193.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hsw : s = true → ∀ j < 3, ∀ u < 8,
      findWrite 4 (592 + 8 * j + u) (Sy.mem ++ Sy.known) = some (.var (72 + j), u))
    (hrows : a.shape.Rows m0.dmem st'.data.dmem i a.n) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c193 (P193 S a m0) g' st' ∧
      g' 41 = BitVec.ofNat 64 (i + 1) := by
  obtain ⟨⟨hb0, hG⟩, -, -, h56, -⟩ := id hq
  obtain ⟨h41, h42, h43, h44, h45, -, hsrc⟩ := hL
  let E := A.envAt k g st.data
  have e56 : E.vars 56 = BitVec.ofNat 64 a.n := h56
  have hlow : ∀ j < 41, gOf σEnd E j = g j := fun j hj => gOf_below hj σEnd_lo
  have g41 : gOf σEnd E 41 = BitVec.ofNat 64 (i + 1) := by
    show (sv σEnd 41).eval E = _
    rw [svEnd.1]
    show BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 1) = _
    rw [add64, h41, ← BitVec.ofNat_add]
  have hrow : ∀ j < 4, g (42 + j) = a.shape.row j i := fun j hj => by
    interval_cases j
    exacts [h42, h43, h44, h45]
  have hnext : ∀ j < 4, gOf σEnd E (42 + j) = a.shape.row j (i + 1) := fun j hj => by
    have he : gOf σEnd E (42 + j) =
        BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars 56) (BitVec.ofNat 64 8)) (g (42 + j)) := by
      show (sv σEnd (42 + j)).eval E = _
      rw [svEnd.2.2 j hj]
      rfl
    rw [he, add64, mul64, e56, hrow j hj, ← BitVec.ofNat_mul, BitVec.add_comm, Nat.mul_comm,
      ← QuadArgs.shape_n, Shape.row_succ]
  have g46 : gOf σEnd E 46 = g 47 := by
    show (sv σEnd 46).eval E = _
    rw [svEnd.2.1]
    rfl
  have hgrp : ∀ d' : MachineData, d' = st'.data → GrpG a m0 (gOf σEnd E) d' (i + 1) := by
    rintro d' rfl
    refine ⟨g41, hnext 0 (by omega), hnext 1 (by omega), hnext 2 (by omega), hnext 3 (by omega), ?_⟩
    revert hsrc
    cases hs : a.src with
    | none => exact fun ⟨_, _, h47⟩ => g46.trans h47
    | some q =>
      obtain ⟨p, len⟩ := q
      rintro ⟨rfl, -, h47, -, -, -, h72, h73, h74, -, -⟩
      refine ⟨g46.trans h47, fun t h1 h4 => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      rw [show 584 + 8 * (j + 1) = 592 + 8 * j by omega,
        word_known hm hR4 (o := 592 + 8 * j) (by omega) (hsw rfl j (by omega))]
      have hj3 : j < 3 := by omega
      have : (Sym.var (72 + j)).eval E = a.shape.srow p (j + 1) (i + 1) := by
        show g (72 + j) = _
        interval_cases j
        exacts [h72, h73, h74]
      rw [this]
  exact Lone.At2.split (to_lp0 h hS hA hb0 hG hm hpc hok hlim hcov rfl rfl rfl
    (fun j hj => hlow j (by omega)) (Q := fun g' d => P193 S a m0 g' d ∧ g' 41 = BitVec.ofNat 64 (i + 1))
    fun hb' _ => ⟨⟨hq.of_low hb' (fun j hj => hlow j (by omega)) (gOf_not_mem (by decide))
      (gOf_not_mem (by decide)), i + 1, hi, hgrp _ rfl, hrows.next⟩, g41⟩)

/-- **A group's end, at the return**: its lanes done, every group done. -/
theorem tail_1431 (h : QuadPre S a m0) (hS : 800 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hq : QL S a m0 g st.data) {i : Nat}
    (hi : i + 1 = a.q) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + c1431.i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 [] A c1431 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (c1431.envAt k (gOf [] (A.envAt k g st.data)) st'.data) c1431.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hrows : a.shape.Rows m0.dmem st'.data.dmem i a.n) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c1431 (P1431 S a m0) g' st' := by
  obtain ⟨⟨hb0, hG⟩, -⟩ := hq
  exact to_lp0 h hS hA hb0 hG hm hpc hok hlim hcov rfl rfl rfl (fun _ _ => rfl) fun hb' hG' =>
    ⟨⟨hb', hG'⟩, by have := hrows.next; rwa [hi] at this⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
