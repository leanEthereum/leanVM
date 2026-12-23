module

public import ProverAsm.Bus.X64.Balance.Steps.Scan
public import ProverAsm.Contract.Bus.BalanceCallees

/-!
# `prove_balance`'s shapes: none chunked

At the tasks' first `next` (2280) the tasks iterator at `1392(%rsp)` (ghost 33) runs over the shapes of the blocks'
`(kappa, rows)` (`shapesOf`, the model's `shapes`) and some groups, their buffers in blocks of `L` (`Q2280`).

When the scan (1584) finds no chunked block, the code goes straight there with the shapes and groups empty: the
iterator's buffers dangling (`8`), its index and length `0`, no front and no back iterator (`e1584_2280`, the
writes `emptyItW`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.BalanceCallees (TasksIt TasksItAt)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq)

@[expose] public section

/-- The shapes of the blocks' `(kappa, rows)`: the chunked ones', sorted and deduplicated (the model's `shapes`). -/
def shapesOf (ks : List (Nat × Nat)) : List (Nat × Nat) :=
  Model.Bus.Leaves.dedupAdj ((ks.filter fun x ↦ Model.Bus.Leaves.chunked ≤ x.1).mergeSort
    fun a b ↦ decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

/-- **At the tasks' first `next`** (2280): the blocks' `(kappa, rows)` at `p` in a block of `L`; the tasks iterator at
`g 33` over their shapes (each `kappa` below 64) and some groups, the shapes' and groups' buffers in blocks of `L`
unless empty. -/
def Q2280 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ p ks groups it, KRAt d.dmem p ks ∧ InL L p (88 * ks.length) ∧ TasksItAt d.dmem (g 33) (shapesOf ks) groups it ∧
    (∀ sh ∈ shapesOf ks, sh.1 < 64) ∧ (shapesOf ks = [] ∨ InL L it.sp (16 * (shapesOf ks).length)) ∧
    (groups = [] ∨ InL L it.gp (24 * groups.length))

/-- The shapes of blocks none chunked. -/
theorem shapesOf_nil {ks : List (Nat × Nat)} (h : ∀ j < ks.length, (ks.getD j (0, 0)).1 < 4) : shapesOf ks = [] := by
  have hf : (ks.filter fun x ↦ Model.Bus.Leaves.chunked ≤ x.1) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := h j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    simp only [decide_eq_true_eq]
    exact Nat.not_le.mpr this
  rw [shapesOf, hf, List.mergeSort_nil]
  rfl

/-- No bytes left: the scan past the last block. -/
theorem left_zero {n i P : Nat} (hi : i ≤ n) (hnw : P + 88 * n ≤ 2 ^ 64) (h : 88 * (n - i) % 2 ^ 64 = 0) : i = n := by
  have hle : 88 * (n - i) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.le_trans (Nat.le_add_left _ _) hnw)
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at h
    clear hnw hle hlt
    omega
  · have h88 : 2 ^ 64 % 88 = 0 := heq ▸ Nat.mul_mod_right 88 (n - i)
    exact absurd h88 (by decide)

/-- The writes `w` that are the newest of `ws` on each of their bytes. -/
def Newest (ws : List Write) (w : Write) : Bool :=
  (List.range w.n).all fun t => decide (findWrite w.r (w.off + t) ws = some (w.v, t))

/-- **The empty tasks iterator's writes** at `1392(%rsp)` (region 0 at 1400): the shapes' and groups' buffers `8`,
the index, the length and the count `0`, no front (`96`) and no back (`144`) iterator. -/
def emptyItW : List Write :=
  [⟨0, 1400, 8, .lit 8⟩, ⟨0, 1416, 8, .lit 8⟩, ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1440, 8, .lit 0⟩, ⟨0, 1448, 8, .lit 0⟩,
    ⟨0, 1496, 1, .lit 2⟩, ⟨0, 1544, 1, .lit 2⟩]

section
variable [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} {b : BitVec 64} {N : Nat}

/-- A `usize` of region `r` the leaf's newest write gives. -/
theorem usize_w (hm : Match env Sy d) {r : Nat} (hb : env.regions[r]? = some (b, N)) {o : Nat} (ho : o + 8 ≤ N)
    {v : Sym} (hw : Newest Sy.mem ⟨r, o, 8, v⟩ = true) : UsizeAt d.dmem (b + BitVec.ofNat 64 o) (v.eval env).toNat :=
  usizeAt_of_bytes (word_at hm hb ho fun t ht => by
    simpa using List.all_eq_true.mp hw t (List.mem_range.mpr ht))

/-- A byte of region `r` the leaf's newest write gives. -/
theorem byte_w (hm : Match env Sy d) {r : Nat} (hb : env.regions[r]? = some (b, N)) {o : Nat} (ho : o + 1 ≤ N)
    {v : Nat} (hv : v < 256) (hw : Newest Sy.mem ⟨r, o, 1, .lit v⟩ = true) :
    BytesAt d.dmem (b + BitVec.ofNat 64 o) [UInt8.ofNat v] := by
  have := hm.bytesAt_write hb ho fun t ht => by simpa using List.all_eq_true.mp hw t (List.mem_range.mpr ht)
  convert this using 1
  simp only [List.range_one, List.map_cons, List.map_nil, Sym.eval, byteOf_ofNat (show v < 2 ^ 64 by omega),
    Nat.pow_zero, Nat.div_one]

/-- **The empty tasks iterator** at region 0's `1400`, from its writes. -/
theorem empty_it (hm : Match env Sy d) (hb : env.regions[0]? = some (b, N)) (hN : 1545 ≤ N)
    (hw : emptyItW.all (Newest Sy.mem) = true) :
    TasksItAt d.dmem (b + BitVec.ofNat 64 1400) [] [] ⟨BitVec.ofNat 64 8, BitVec.ofNat 64 8, 0, none⟩ := by
  have hw' := List.all_eq_true.mp hw
  have e : ∀ o, off (b + BitVec.ofNat 64 1400) o = b + BitVec.ofNat 64 (1400 + o) := fun o => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨usize_w hm hb (by omega) (hw' ⟨0, 1400, 8, .lit 8⟩ (by simp [emptyItW])), ?_, ?_, ?_, ?_, Nat.le_refl _, ?_, ?_,
    by decide, rfl, by unfold NoWrap; decide, by unfold NoWrap; decide, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rw [e]; exact usize_w hm hb (by omega) (hw' ⟨0, 1416, 8, .lit 8⟩ (by simp [emptyItW]))
  · rw [e]; exact usize_w hm hb (by omega) (hw' ⟨0, 1432, 8, .lit 0⟩ (by simp [emptyItW]))
  · rw [e]; exact usize_w hm hb (by omega) (hw' ⟨0, 1440, 8, .lit 0⟩ (by simp [emptyItW]))
  · rw [e]; exact usize_w hm hb (by omega) (hw' ⟨0, 1448, 8, .lit 0⟩ (by simp [emptyItW]))
  · rw [e]; exact byte_w hm hb (by omega) (by decide) (hw' ⟨0, 1496, 1, .lit 2⟩ (by simp [emptyItW]))
  · rw [e]; exact byte_w hm hb (by omega) (by decide) (hw' ⟨0, 1544, 1, .lit 2⟩ (by simp [emptyItW]))

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **No chunked block** (1584 to 2280): no bytes left, the shapes and the groups empty. -/
theorem e1584_2280 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1584 (BaseB rt S σ0 m0 a c1584 Q1584) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {ws : List Write}
    (hok : leafOk c1584 (.edge c2280 7 (some σl) (some ws)) lf = true) (h33 : sv σl 33 = .ptr 0 1400)
    (hws : emptyItW.all (Newest ws) = true) (h0 : ws.all (·.r == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1584.envAt k g st.data) k st') (hz : g 31 = 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2280 (BaseB rt S σ0 m0 a c2280 Q2280)
      (gOf (sigmaOf c1584 c2280 lf.S) (c1584.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrs : c2280.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (bx := []) (List.append_nil _).symm
    hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨p, ks, i, hsc, -, -, h31, -⟩ := hq
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [hm]; simpa using h0)
  obtain ⟨⟨hnw, hkr⟩, hL, hi, hs⟩ := hsc.keep hk
  unfold NoWrap at hnw
  have hlen : i = ks.length := by
    have h0' : (BitVec.ofNat 64 (88 * (ks.length - i))).toNat = 0 := by rw [← h31, hz]; rfl
    rw [BitVec.toNat_ofNat] at h0'
    exact left_zero hi hnw h0'
  subst hlen
  have hb0 := region0 hA (c := c1584) (by rw [show c1584.rs = rsF from rfl, rsF_eq]; rfl) (d := st.data)
  have hg33 : gOf (sigmaOf c1584 c2280 lf.S) (c1584.envAt k g st.data) 33 =
      (rspOf m0 - BitVec.ofNat 64 fsz) + BitVec.ofNat 64 1400 := by
    rw [hσ]
    show (sv σl 33).eval _ = _
    rw [h33]
    show (c1584.envAt k g st.data).base 0 + BitVec.ofInt 64 1400 = _
    rw [Env.base_eq hb0]
    rfl
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), p, ks, [], ⟨BitVec.ofNat 64 8, BitVec.ofNat 64 8, 0, none⟩, ⟨hnw, hkr⟩, hL, ?_, ?_, .inl ?_, .inl rfl⟩
  · rw [hg33, shapesOf_nil hs]
    exact empty_it hl.1 hb0 (by decide) (by rw [hm]; exact hws)
  · rw [shapesOf_nil hs]; intro _ h; cases h
  · exact shapesOf_nil hs

/-- **From the scan's head** (`c1584`): no bytes left, the tasks' first `next` with no shapes; else block `i` read. -/
theorem step_c1584 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1584 (BaseB rt S σ0 m0 a c1584 Q1584) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2280 (BaseB rt S σ0 m0 a c2280 Q2280) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1587 (BaseB rt S σ0 m0 a c1587 Q1587) g st) st := by
  have hw := w1584_ok
  rw [w1584] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1584 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1584_2280 h hS hA h1 rfl (by decide) (by decide) hl ?_)⟩,
     fun st' hl => .done _ ⟨_, .inr (e1584_1587 h hS hA h2 hl ?_ (by unfold limOf; rw [leafOk_edge_ws h2]; rfl))⟩,
     trivial⟩
  · have hc := hl.2.1.1
    simp only [SBool.eval, Sym.eval, cmp_eq, LayoutOf.DyingNext.and_self, beq_iff_eq] at hc
    exact hc
  · have hc := hl.2.1.1
    simp only [SBool.eval, Sym.eval, cmp_eq, LayoutOf.DyingNext.and_self, beq_eq_false_iff_ne] at hc
    exact hc

end

end

end ProverAsm.Bus.X64.Balance.Steps
