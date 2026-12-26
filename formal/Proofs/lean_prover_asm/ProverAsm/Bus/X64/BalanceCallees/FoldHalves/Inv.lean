module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Count
public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
public import ProverAsm.Bus.X64.Coarsen.Vec

/-!
# `from_iter<F192>`: the cuts' facts

The block `malloc` hands out, the first `i` outputs in it (`BlkInv`); the facts after `malloc` (`PPm`), with the
block in hand (`PRc`), at the loop's head (`PHd`, pair `i` next: `24 i` in RCX, `n - i` in RDX) and before the
reduction (`PRq`: `lo`'s limbs and the product's unreduced coefficients). Here also: the new regions at the edges
(`fresh_rc`, `fresh_hd`), the loop's aliases (`loop_aliases`), the block across a leaf (`BlkInv.frame`,
`BlkInv.snoc`), and the loads of the inputs (`it_load`, `esAt_kept`, `load_limb_at`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off)
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length esBytes_length esAt_limb bytes_of_usizeAt load_of_bytes)

set_option Elab.async false

@[expose] public section

/-- Pair `i`'s first scalar. -/
abbrev loOf (v : List E) (i : Nat) : E := v.getD (2 * i) 0

/-- Pair `i`'s second scalar. -/
abbrev hiOf (v : List E) (i : Nat) : E := v.getD (2 * i + 1) 0

section
variable [Kraken.Labels]

/-- **The block** at `p`, `24 n` bytes, holding the first `i` outputs: the runtime at some `σ` that handed it out
during the call and keeps it live with the entry's blocks. -/
def BlkInv (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (v : List E) (r : E) (p : BitVec 64) (i : Nat)
    (d : MachineData) : Prop :=
  ∃ σ, RtAt rt σ0 m0 σ d ∧ σ.live = (p, 24 * nOf v) :: σ0.live ∧ NewBlk σ0 m0 σ d p (24 * nOf v) ∧
    p ≠ 0 ∧ p.toNat % 8 = 0 ∧ EsAt d.dmem p ((outOf v r).take i)

/-- After `malloc(24 n)`: the pairs (ghost 20), `n` (22), the block (25) null with the live blocks as they were, or
handed out. -/
def PPm (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (v : List E) (ptr : BitVec 64) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 20 = ptr ∧ (g 22).toNat = nOf v ∧ 0 < nOf v ∧
    ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ ((g 25 = 0 ∧ σ1.live = σ0.live) ∨
      (g 25 ≠ 0 ∧ σ1.live = (g 25, 24 * nOf v) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 25) (24 * nOf v) ∧
        (g 25).toNat % 8 = 0))

/-- The block in hand, `r`'s address (ghost 21). -/
def PRc (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (v : List E) (r : E) (ptr rp : BitVec 64) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 20 = ptr ∧ (g 22).toNat = nOf v ∧ 0 < nOf v ∧ g 21 = rp ∧
    BlkInv rt σ0 m0 v r (g 25) 0 d

/-- **In the loop**, pair `i` next: `r`'s limbs (30, 31, 34), `24 i` (27), `n - i` (28), the pair's address (40),
the output's (41), the first `i` outputs in the block. -/
def PLoop (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (v : List E) (r : E) (ptr : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) (i : Nat) : Prop :=
  d.df = false ∧ g 20 = ptr ∧ (g 22).toNat = nOf v ∧ g 30 = lw0 r ∧ g 31 = lw1 r ∧ g 34 = lw2 r ∧
    i < nOf v ∧ g 27 = BitVec.ofNat 64 (24 * i) ∧ (g 28).toNat = nOf v - i ∧
    g 40 = ptr + BitVec.ofNat 64 (48 * i) ∧ g 41 = g 25 + BitVec.ofNat 64 (24 * i) ∧
    BlkInv rt σ0 m0 v r (g 25) i d

/-- At the loop's head. -/
def PHd (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (v : List E) (r : E) (ptr : BitVec 64) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => ∃ i, PLoop rt σ0 m0 v r ptr g d i

/-- Before the reduction: `lo`'s limbs (50, 51, 52), the coefficients of `r · (lo + hi)` unreduced (60 to 65). -/
def PRq (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (v : List E) (r : E) (ptr : BitVec 64) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => ∃ i, PLoop rt σ0 m0 v r ptr g d i ∧
    g 50 = lw0 (loOf v i) ∧ g 51 = lw1 (loOf v i) ∧ g 52 = lw2 (loOf v i) ∧
    red (g 60) (g 61) = lw0 (r * (loOf v i + hiOf v i)) ∧ red (g 62) (g 63) = lw1 (r * (loOf v i + hiOf v i)) ∧
    red (g 64) (g 65) = lw2 (r * (loOf v i + hiOf v i))

end

/-- Where a run of `from_iter` ends: the return with `FoldHalvesPost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (v : List E) (r : E) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FoldHalvesPost rt S σ0 v r m0 st.data) ∨ AtStop st

/-! ## Words -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply, low, ext]
theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply, low, ext]
theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply, low, ext]
theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply, low, ext]

/-- A word a leaf wrote whole. -/
theorem wordIn_find {S : SState} {r o : Nat} {w : Sym} (h : wordIn S r o = some w) :
    ∀ t < 8, findWrite r (o + t) S.mem = some (w, t) := by
  unfold wordIn at h
  split at h
  · split at h
    · rename_i hall
      cases h
      intro t ht
      exact beq_iff_eq.mp (List.all_eq_true.mp hall t (List.mem_range.mpr ht))
    · cases h
  · cases h

/-- An output's three words, from `outOk`. -/
theorem outOk_words {S : SState} (h : outOk S = true) :
    wordIn S 6 0 = some (w01 (.var 50) (.var 60) (.var 61) (shufLaneSym tabV mask01 0)) ∧
      wordIn S 6 8 = some (w01 (.var 51) (.var 62) (.var 63) (shufLaneSym tabV mask01 1)) ∧
      wordIn S 6 16 = some (w2 (.var 52) (.var 64) (.var 65) (shufLaneSym tabV mask2 0)) := by
  simp only [outOk, outW, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- The `Vec`'s words, from `resOk`. -/
theorem resOk_words {S : SState} {c p l : Sym} (h : resOk S c p l = true) :
    wordIn S 1 0 = some c ∧ wordIn S 1 8 = some p ∧ wordIn S 1 16 = some l := by
  simp only [resOk, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Bytes `24 i` on of the first `24 (i + 1)`. -/
theorem slot_toNat {p : BitVec 64} {n i j : Nat} (hnw : NoWrap p n) (hj : 24 * i + j < n) :
    (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j).toNat = p.toNat + (24 * i + j) := by
  unfold NoWrap at hnw
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]

/-! ## Loads -/

theorem getD_of_lt {l : List E} {n : Nat} (h : n < l.length) : l.getD n 0 = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- **A scalar's limb, at offset `o + 8 j` of a region.** -/
theorem load_limb_at [Kraken.Labels] {env : Env} {r o : Nat} {a : BitVec 64} {x : E}
    (hb : env.base r + BitVec.ofNat 64 o = a) (hx : EsAt env.mem0 a [x]) (j : Fin 3) :
    env.load r (o + 8 * j.val) 8 = (x.limb j).lane.toBitVec := by
  rw [← ProverAsm.Bus.X64.LayoutTables.ofNat_toNat]
  refine load_of_bytes fun i hi => ?_
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb]
  exact bytes_of_usizeAt (esAt_limb hx j) i hi

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {v : List E} {r : E} {ptr rp : BitVec 64}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **Scalars the function only reads**, as at the entry. -/
theorem esAt_kept (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hd : DirtyOk c = true) {a : BitVec 64} {xs : List E}
    (h : EsAt m0.dmem a xs) (hm : ∀ j < 24 * xs.length, Mine σ0 S m0 (a + BitVec.ofNat 64 j)) :
    EsAt st.data.dmem a xs :=
  ⟨h.1, fun j hj => by
    rw [mine_kept hpre hS hA hd (hm j (by rw [esBytes_length] at hj; exact hj))]
    exact h.2 j hj⟩

/-- **The iterator's word at `o`**, as a walk loads it from region 2. -/
theorem it_load (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) (hd : DirtyOk c = true)
    {o x : Nat} (ho : o + 8 ≤ 24) (hu : UsizeAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 o) x) :
    (c.envAt k g st.data).load 2 o 8 = BitVec.ofNat 64 x := by
  have hb := region_get (k := k) (g := g) (d := st.data) hc (i := 2) (by decide)
  simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some] at hb
  have h4 : g 4 = reg m0 .rsi := (base0 hA hc).2.2.1
  refine ProverAsm.Bus.X64.Coarsen.load_usize hb ⟨hu.1, fun i hi => ?_⟩
  show st.data.dmem.get? _ = _
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [h4, ← hu.2 i hi, BitVec.add_assoc, ← BitVec.ofNat_add,
    mine_kept hpre hS hA hd (it_mine hpre (i := o + i) (by omega))]

/-- **`r`'s limbs**, from region `5` at `r`'s address. -/
theorem r_load (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hd : DirtyOk c = true)
    (hb : (c.envAt k g st.data).base 5 = rp) (j : Fin 3) :
    (c.envAt k g st.data).load 5 (8 * j.val) 8 = (r.limb j).lane.toBitVec := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, -⟩ := pre_parts hpre
  have := load_limb_at (o := 0) (by rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    (esAt_kept hpre hS hA hd hr fun j hj => rp_mine hpre (by simpa using hj)) j
  rwa [Nat.zero_add] at this

/-- **Pair `i`'s scalars**, from region `5` at its address. -/
theorem pair_load (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hd : DirtyOk c = true) {i : Nat} (hi : i < nOf v)
    (hb : (c.envAt k g st.data).base 5 = ptr + BitVec.ofNat 64 (48 * i)) (j : Fin 3) :
    (c.envAt k g st.data).load 5 (0 + 8 * j.val) 8 = ((loOf v i).limb j).lane.toBitVec ∧
      (c.envAt k g st.data).load 5 (24 + 8 * j.val) 8 = ((hiOf v i).limb j).lane.toBitVec := by
  obtain ⟨-, -, -, -, -, -, -, hL, -, hv, -⟩ := pre_parts hpre
  have h1 : 2 * i + 1 < v.length := by unfold nOf at hi; omega
  have hlo := esAt_get hv (i := 2 * i) (by omega)
  have hhi := esAt_get hv (i := 2 * i + 1) h1
  rw [← getD_of_lt (by omega)] at hlo
  rw [← getD_of_lt h1] at hhi
  have hnw := hv.1
  unfold NoWrap at hnw
  have hm : ∀ q, q < v.length → ∀ j < 24, Mine σ0 S m0 (ptr + BitVec.ofNat 64 (24 * q) + BitVec.ofNat 64 j) :=
    fun q hq j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact v_mine hpre (by
        have : 24 * q + j < 24 * (q + 1) := by omega
        exact Nat.lt_of_lt_of_le this (by
          have := Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hq); exact this))
  refine ⟨load_limb_at (by rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    show 48 * i = 24 * (2 * i) by ring])
      (esAt_kept hpre hS hA hd hlo fun j hj => hm _ (by omega) j (by simpa using hj)) j,
    load_limb_at (by rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add, show 48 * i + 24 = 24 * (2 * i + 1) by ring])
      (esAt_kept hpre hS hA hd hhi fun j hj => hm _ h1 j (by simpa using hj)) j⟩

/-! ## The regions every cut has -/

/-- A frame byte. -/
theorem frame_frm (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {i : Nat} (hi : i < 56) :
    Frm m0 (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold Frm
  rw [toNat_add_ofNat _ _ (by omega), hlo]
  omega

/-- **A region every cut has**: the frame, or bytes the function only reads. -/
theorem rs0_kind (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    {g' : Nat → BitVec 64} (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g' 5 = reg m0 .rdi)
    (h4 : g' 4 = reg m0 .rsi) (h18 : g' 18 = gotAddr "malloc") (h19 : g' 19 = tabAddr)
    {j : Nat} (hj : j < 5) {b : BitVec 64} {n : Nat} (h : (rs0.map fun p => (g' p.1, p.2))[j]? = some (b, n)) :
    (j = 0 ∧ ∀ i < n, Frm m0 (b + BitVec.ofNat 64 i)) ∨ (0 < j ∧ ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i)) := by
  match j, hj with
  | 0, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, fun i hi => by rw [h17]; exact frame_frm hpre hS hi⟩
  | 1, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨by decide, fun i hi => by rw [h5]; exact res_mine hpre hi⟩
  | 2, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨by decide, fun i hi => by rw [h4]; exact it_mine hpre hi⟩
  | 3, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨by decide, fun i hi => by rw [h18]; exact got_mine hpre hi⟩
  | 4, _ =>
    simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨by decide, fun i hi => by rw [h19]; exact tab_mine hpre hi⟩

omit [Host] in
/-- Bytes the function only reads and a block's share no byte. -/
theorem apart_mine_blk {b b' : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i)) (h' : ∀ i < n', Blk σ0 m0 (b' + BitVec.ofNat 64 i)) :
    Apart b n b' n' :=
  apart_of_kinds hn hn' h h' fun _ hm hb => hm.not_blk hb

/-- A frame's bytes and a block's share no byte. -/
theorem apart_frm_blk (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {b b' : BitVec 64} {n n' : Nat}
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ i < n, Frm m0 (b + BitVec.ofNat 64 i))
    (h' : ∀ i < n', Blk σ0 m0 (b' + BitVec.ofNat 64 i)) : Apart b n b' n' :=
  apart_of_kinds hn hn' h h' fun _ hf hb => hb.not_frm hpre hS hf

/-- A frame's bytes and bytes the function only reads share no byte. -/
theorem apart_frm_mine (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {b b' : BitVec 64} {n n' : Nat}
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ i < n, Frm m0 (b + BitVec.ofNat 64 i))
    (h' : ∀ i < n', Mine σ0 S m0 (b' + BitVec.ofNat 64 i)) : Apart b n b' n' :=
  apart_of_kinds hn hn' h h' fun _ hf hm => hm.not_frm hpre hS hf

omit [Host] in
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢; omega

omit [Host] in
theorem region_pos {l : List (Nat × Nat)} {g' : Nat → BitVec 64} {j : Nat} {b : BitVec 64} {n : Nat}
    (hl : l.all (fun p => decide (0 < p.2)) = true) (h : (l.map fun p => (g' p.1, p.2))[j]? = some (b, n)) :
    0 < n := by
  rw [List.getElem?_map] at h
  cases hq : l[j]? with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact of_decide_eq_true (List.all_eq_true.mp hl q (List.mem_of_getElem? hq))

/-- **`r`'s region at the edge to `rc`.** -/
theorem fresh_rc (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {d : MachineData}
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {g' : Nat → BitVec 64} (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48)
    (h5 : g' 5 = reg m0 .rdi) (h21 : g' 21 = rp) : Fresh2 m0 d (Ou σ0 S m0) rc g' 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hall, hpw⟩⟩ := pre_parts hpre
  have hrdi := List.pairwise_cons.mp hpw
  have hap : Apart (reg m0 .rdi) 24 rp 24 := hrdi.1 (rp, 24) (by simp)
  intro j hj b n hb
  have hb' : (rc.regions g')[j]? = some (b, n) := hb
  rw [Cut.regions_get] at hb'
  have hj5 : j = 5 := by
    have := regions_lt (B := rc.toCut) hb
    simp [rc, rs0] at this; omega
  subst hj5
  simp [rc, rs0] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [h21]
  have hmine : ∀ i < 24, Mine σ0 S m0 (rp + BitVec.ofNat 64 i) := fun i hi => rp_mine hpre hi
  refine ⟨fun i hi => hk.getRt (hmine i hi).2.1 (hmine i hi).1, (hall (rp, 24) (by simp)).1.1, fun j2 b2 n2 hne hb2 hro => ?_,
    fun _ i hi => (hmine i hi).not_out hpre, fun h => by simp [rc] at h⟩
  have hb2' : (rc.regions g')[j2]? = some (b2, n2) := hb2
  rw [Cut.regions_get] at hb2'
  have hlt : j2 < 6 := by have := regions_lt (B := rc.toCut) hb2; simpa [rc, rs0] using this
  have hro' : j2 ∉ [2, 3, 4, 5] := by
    rcases hro with h | h
    · exact absurd (by simp [rc] : 5 ∈ rc.ro) h
    · exact h
  have hn2 : j2 < 5 := by simp at hro'; omega
  have hb5 : (rs0.map fun p => (g' p.1, p.2))[j2]? = some (b2, n2) := by
    rw [← hb2', List.getElem?_map]
    show _ = Option.map _ ((rs0 ++ [(21, 24)])[j2]?)
    rw [List.getElem?_append_left (by simp [rs0]; omega)]
  rcases (show j2 = 0 ∨ j2 = 1 by simp at hro'; omega) with rfl | rfl
  · simp only [rs0, List.map_cons, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb5
    obtain ⟨rfl, rfl⟩ := hb5
    rw [h17]
    exact apart_symm (apart_frm_mine hpre hS (by decide) (by decide) (fun i hi => frame_frm hpre hS hi) hmine)
  · simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb5
    obtain ⟨rfl, rfl⟩ := hb5
    rw [h5]
    exact apart_symm hap

end

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
