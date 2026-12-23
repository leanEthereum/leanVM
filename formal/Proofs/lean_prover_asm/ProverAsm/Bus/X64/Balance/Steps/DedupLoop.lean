module

public import ProverAsm.Bus.X64.Balance.Steps.Dedup

/-!
# `prove_balance`'s shapes: the dedup's loops

The dedup's steps: from the sorted pairs (1708) to the first comparison; the first phase's next pair (1714); the
second phase's comparison of pair `i` with the last kept (1739), its copy to the slot after when new, and its next
pair (1732). Each ends at the shapes (1654) past the last pair.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq sub_eq mul_eq envAt_vars)
open Model.Bus.Leaves (dedupAdj)

@[expose] public section

/-! ## Words -/

/-- `addq $-1` of a positive count. -/
theorem m1_add {m : Nat} (h : 1 ≤ m) :
    BitVec.ofNat 64 18446744073709551615 + BitVec.ofNat 64 m = BitVec.ofNat 64 (m - 1) := by
  rw [show m = m - 1 + 1 by omega, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (m - 1)), ← BitVec.add_assoc,
    show BitVec.ofNat 64 18446744073709551615 + BitVec.ofNat 64 1 = 0#64 from rfl, BitVec.zero_add,
    Nat.add_sub_cancel]

/-- `subq $1` of a positive count. -/
theorem sub1 {m : Nat} (h : 1 ≤ m) : BitVec.ofNat 64 m - BitVec.ofNat 64 1 = BitVec.ofNat 64 (m - 1) := by
  rw [show m = m - 1 + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

/-- `16 + x - 32`, the slot before `x - 16`. -/
theorem back16 (x : BitVec 64) :
    BitVec.ofNat 64 16 + (x + BitVec.ofNat 64 16) - BitVec.ofNat 64 32 = x := by
  rw [BitVec.add_comm (BitVec.ofNat 64 16), BitVec.add_assoc,
    show BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = BitVec.ofNat 64 32 from rfl, BitVec.add_sub_cancel]

section
variable [Kraken.Labels] {env : Env}

/-- The dedup's comparison of two pairs, word by word. -/
theorem c_pair (x y x' y' : Sym) :
    SBool.eval env (.and (.cmp .eq .W64 (.bin .and .W64 (.bin .xor .W64 x y) (.bin .xor .W64 x y)) (.lit 0))
      (.and (.cmp .eq .W64 (.bin .and .W64 (.bin .xor .W64 x' y') (.bin .xor .W64 x' y')) (.lit 0)) (.lit true))) =
      ((x.eval env == y.eval env) && (x'.eval env == y'.eval env)) := by
  show (SBool.eval env (.cmp .eq .W64 (.bin .and .W64 (.bin .xor .W64 x y) (.bin .xor .W64 x y)) (.lit 0)) &&
    (SBool.eval env (.cmp .eq .W64 (.bin .and .W64 (.bin .xor .W64 x' y') (.bin .xor .W64 x' y')) (.lit 0)) &&
      true)) = _
  rw [c_xz, c_xz, Bool.and_true]

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-! ## The first phase -/

/-- **The next pair** (1714 to 1720): pairs left. -/
theorem e1714_1720 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1714 (BaseB rt S σ0 m0 a c1714 Q1714) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write}
    (hok : leafOk c1714 (.edge c1720 7 (some σl) (some wl)) lf = true)
    (s103 : sv σl 103 = .bin .sub .W64 (.bin .add .W64 (.lit 16) (.var 31)) (.lit 32)) (s31 : sv σl 31 = .var 32)
    (s32 : sv σl 32 = .bin .add .W64 (.lit 18446744073709551615) (.var 34)) (s1014 : sv σl 1014 = .var 33)
    (s1080 : sv σl 1080 = .var 1080) (s1084 : sv σl 1084 = .var 1084) (s1082 : sv σl 1082 = .var 1082)
    (s1083 : sv σl 1083 = .var 1083) (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1714.envAt k g st.data) k st') (hmore : g 34 ≠ 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1720 (BaseB rt S σ0 m0 a c1720 Q1720)
      (gOf (sigmaOf c1714 c1720 lf.S) (c1714.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1714.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1714.labels = labsF := rfl
  have hrs : c1720.rs = rsF ++ [(103, 32)] := rfl
  have hpos : c1720.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1720.rs.length - 7)).all c1720.born.contains = true := by decide
  have hbd : c1720.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have gv := gOf_sv hσ (c1714.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, i, zs, hctx, h2, hi, hd, hzl, hpr, h31, h32, h33, h34⟩ := hq
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  have hin : i < ys.length := by
    rcases Nat.lt_or_ge i ys.length with h' | h'
    · exact h'
    · exact absurd (by rw [h34, show ys.length - i = 0 by omega]; rfl) hmore
  have hlen : (zs ++ ys.drop i).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have g1084 : gOf (sigmaOf c1714 c1720 lf.S) (c1714.envAt k g st.data) 1084 = g 1084 := by rw [gv, s1084]; rfl
  have hnwB : NoWrap (g 1084) (16 * cap) := (hs'.2.2.1.2 _ (hctx.1 ▸ List.mem_cons_self)).2.1.2.1
  unfold NoWrap at hnwB
  have g103 : gOf (sigmaOf c1714 c1720 lf.S) (c1714.envAt k g st.data) 103 = off (g 1084) (16 * (i - 1)) := by
    rw [gv, s103]
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 31)) (BitVec.ofNat 64 32) = _
    rw [add_eq, sub_eq, h31, show 16 * i = 16 * (i - 1) + 16 by omega, off_split, back16]
  refine ⟨fun r b n h7 hb => ?_, fun r r2 b n b2 n2 h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, cap, ys, i, zs,
    hctx.keep g1084 (by rw [gv, s1082]; rfl) (by rw [gv, s1083]; rfl)
      (by rw [gv, s1080]; rfl) (hctx.l0 hk), by omega, hin, hd, hzl,
    by rw [g1084]; exact hctx.pairs hk hlen hpr, by rw [g103, g1084], by rw [gv, s1014]; exact h33,
    by rw [gv, s31]; exact h32, ?_⟩
  · obtain rfl := only7 rfl h7 hb
    rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, hctx.1 ▸ List.mem_cons_self, by dsimp only; rw [g103, off_toNat (by omega)]; omega,
      by dsimp only; rw [g103, off_toNat (by omega)]; omega⟩
  · rw [gv, s32]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (g 34) = _
    rw [add_eq, h34, m1_add (by omega)]
    congr 1
    omega

/-- **No pairs left, none a duplicate** (1714 to 1654): the shapes are all the pairs. -/
theorem e1714_1654 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1714 (BaseB rt S σ0 m0 a c1714 Q1714) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write}
    (hok : leafOk c1714 (.edge c1654 7 (some σl) (some wl)) lf = true)
    (s31 : sv σl 31 = r24 (.var 32)) (s1014 : sv σl 1014 = .var 32)
    (s1023 : sv σl 1023 = .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 32) (.lit 4)))
    (s1080 : sv σl 1080 = .var 1080) (s1084 : sv σl 1084 = .var 1084) (s1082 : sv σl 1082 = .var 1082)
    (s1083 : sv σl 1083 = .var 1083) (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1714.envAt k g st.data) k st') (hend : g 34 = 0)
    (hb : (g 32).toNat ≤ 384307168202282325) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654)
      (gOf (sigmaOf c1714 c1654 lf.S) (c1714.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1714.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1714.labels = labsF := rfl
  have hrs : c1654.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1654.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1654.rs.length - 7)).all c1654.born.contains = true := by decide
  have hbd : c1654.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have gv := gOf_sv hσ (c1714.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, i, zs, hctx, h2, hi, hd, hzl, hpr, h31, h32, h33, h34⟩ := hq
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  have hin : i = ys.length := by
    rw [hend] at h34
    have := (ofNat_eq_zero (n := ys.length - i) (by omega)).mp h34.symm
    omega
  subst hin
  have hlen : (zs ++ ys.drop ys.length).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have g1084 : gOf (sigmaOf c1714 c1654 lf.S) (c1714.envAt k g st.data) 1084 = g 1084 := by rw [gv, s1084]; rfl
  rw [h32, toNat_ofNat_lt (by omega)] at hb
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    q1654_of (hctx.keep g1084 (by rw [gv, s1082]; rfl) (by rw [gv, s1083]; rfl)
      (by rw [gv, s1080]; rfl) (hctx.l0 hk)) hd.last (by omega) (by omega)
      (by rw [g1084]; exact hctx.pairs hk hlen hpr) (by rw [gv, s1014, hzl]; exact h32) ?_ ?_⟩
  · rw [gv, s31, hzl]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 32) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
    rw [h32, r24_ofNat hb]
  · rw [gv, s1023, g1084, hzl]
    show BinOp.apply .add .W64 (g 1084) (BinOp.apply .shl .W64 (g 32) (BitVec.ofNat 64 4)) = _
    rw [h32]
    exact slot_eq (by omega)

/-- **Pair `i - 1` kept** (`c1714`): the next pair, or the dedup's end; the other leaves cannot happen but the
capacity overflow's stop. -/
theorem step_c1714 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1714 (BaseB rt S σ0 m0 a c1714 Q1714) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1720 (BaseB rt S σ0 m0 a c1720 Q1720) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654) g st) st := by
  have hw := w1714_ok
  rw [w1714] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, -, -, -, h5, h6⟩ := hw
  have h5' := h5
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h5'
  obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
  have hn : (g 32).toNat ≠ 0 := by
    obtain ⟨L0, p, ks, cap, ys, i, zs, hctx, -, -, -, -, -, -, h32, -⟩ := hq
    have := hctx.2.2.1
    have := hctx.2.2.2.1
    have := hctx.2.2.2.2.1
    rw [h32, toNat_ofNat_lt (by omega)]
    omega
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1714
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, .inr (e1714_1654 h hS hA h1 rfl rfl rfl rfl rfl rfl rfl
        (by unfold limOf; rw [leafOk_edge_ws h1]; rfl) hl (c_dec_t hl.2.1.2.2.1) (c_le_t hl.2.1.2.1))⟩),
     fun st' hl => (hn (by rw [show g 32 = _ from c_eq_t hl.2.1.1]; rfl)).elim,
     fun st' hl => (c_r24_f hl.2.1.2.2.1 hn (c_le_t hl.2.1.2.2.2.1)).elim,
     fun st' hl => (c_r24_f hl.2.1.2.2.1 hn (c_le_t hl.2.1.2.2.2.1)).elim,
     fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h5'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, .inl (e1714_1720 h hS hA h6 rfl rfl rfl rfl rfl rfl rfl rfl
        (by unfold limOf; rw [leafOk_edge_ws h6]; rfl) hl (c_dec_f hl.2.1.1))⟩), trivial⟩

/-- **From the pairs sorted** (`c1708`): pair 1 against pair 0. -/
theorem step_c1708 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1708 (BaseB rt S σ0 m0 a c1708 QSorted) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1720 (BaseB rt S σ0 m0 a c1720 Q1720) g st) st := by
  have hw := w1708_ok
  rw [w1708] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1708 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1708_1720 h hS hA h1 rfl rfl rfl rfl rfl rfl rfl rfl
      (by unfold limOf; rw [leafOk_edge_ws h1]; rfl) hl⟩, trivial⟩

/-! ## The second phase -/

/-- Pair `i` and the last kept at `c1739`: regions 7 and 8. -/
theorem loads1739 {g : Nat → BitVec 64} {d : MachineData} {ys zs : List (Nat × Nat)} {i w : Nat}
    (hp : PairsAt d.dmem (g 1084) (zs ++ ys.drop w)) (hzl : zs.length = w) (h1 : 1 ≤ w) (hwi : w < i)
    (hi : i < ys.length) (h104 : g 104 = off (g 1084) (16 * i)) (h105 : g 105 = off (g 1084) (16 * (w - 1)))
    (hd : DInv ys i zs) :
    (c1739.envAt k g d).load 7 0 8 = BitVec.ofNat 64 (ys.getD i (0, 0)).1 ∧
      (c1739.envAt k g d).load 7 8 8 = BitVec.ofNat 64 (ys.getD i (0, 0)).2 ∧
      (c1739.envAt k g d).load 8 0 8 = BitVec.ofNat 64 (ys.getD (i - 1) (0, 0)).1 ∧
      (c1739.envAt k g d).load 8 8 8 = BitVec.ofNat 64 (ys.getD (i - 1) (0, 0)).2 := by
  obtain ⟨r7, r8, -⟩ := regions1739 g
  have hlen : (zs ++ ys.drop w).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have e7 : (zs ++ ys.drop w).getD (i + 0) (0, 0) = ys.getD i (0, 0) := buf_hi hzl (by omega)
  have e8 : (zs ++ ys.drop w).getD (w - 1 + 0) (0, 0) = ys.getD (i - 1) (0, 0) := by
    rw [Nat.add_zero, buf_lo (by omega), ← hd.2.2, hzl]
  obtain ⟨l0, l8⟩ := pair_load (env := c1739.envAt k g d) (r := 7) (t := 0) (o := 0) (o8 := 8) hp
    (by rw [Env.base_eq r7]; exact h104) (by omega) rfl rfl
  obtain ⟨m0', m8⟩ := pair_load (env := c1739.envAt k g d) (r := 8) (t := 0) (o := 0) (o8 := 8) hp
    (by rw [Env.base_eq r8]; exact h105) (by omega) rfl rfl
  rw [e7] at l0 l8
  rw [e8] at m0' m8
  exact ⟨l0, l8, m0', m8⟩

/-- Pair `i` a duplicate of the last kept (1739 to 1732). -/
theorem e1739_1732_dup (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1739 (BaseB rt S σ0 m0 a c1739 Q1739) g st)
    {lf : Leaf} (hok : leafOk c1739 (.edge c1732 7 (some [(31, .ptr 7 0), (32, .var 31)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1739.envAt k g st.data) k st')
    (he1 : (c1739.envAt k g st.data).load 8 0 8 = (c1739.envAt k g st.data).load 7 0 8)
    (he2 : (c1739.envAt k g st.data).load 8 8 8 = (c1739.envAt k g st.data).load 7 8 8) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1732 (BaseB rt S σ0 m0 a c1732 Q1732)
      (gOf (sigmaOf c1739 c1732 lf.S) (c1739.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1739.rs = rsF ++ [(104, 16), (105, 32)] := rfl
  have hlabA : c1739.labels = labsF := rfl
  have hrs : c1732.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1732.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1732.rs.length - 7)).all c1732.born.contains = true := by decide
  have hbd : c1732.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [hm]; rfl)
  have gv := gOf_sv hσ (c1739.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, i, w, zs, hctx, h1, hwi, hi, hd, hzl, hpr, h104, h105, h41, h31, h1014⟩ := hq
  obtain ⟨l0, l8, m0', m8⟩ := loads1739 (k := k) (d := st.data) hpr hzl h1 hwi hi h104 h105 hd
  have hlt := hctx.2.2.2.2.2.2.2.1
  have hlen : (zs ++ ys.drop w).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have heq : ys.getD (i - 1) (0, 0) = ys.getD i (0, 0) := by
    rw [m0', l0] at he1
    rw [m8, l8] at he2
    exact pair_eq (hlt (i - 1) (by omega)) (hlt i hi) he1 he2
  have gs : ∀ j, j ≠ 31 → j ≠ 32 → gOf (sigmaOf c1739 c1732 lf.S) (c1739.envAt k g st.data) j = g j :=
    fun j h31' h32' => by
      have e1 : (j == 31) = false := by simpa using h31'
      have e2 : (j == 32) = false := by simpa using h32'
      rw [hσ]
      simp only [gOf, sv, List.lookup, e1, e2, Option.getD_none]
      rfl
  have g1084 := gs 1084 (by decide) (by decide)
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, cap, ys, i, w, zs,
    hctx.keep g1084 (by rw [hσ]; rfl) (by rw [hσ]; rfl)
      (gs 1080 (by decide) (by decide)) (hctx.l0 hk), h1, by omega, hi, hd.dup (by omega) hi heq, hzl,
    by rw [g1084]; exact hctx.pairs hk hlen hpr, ?_, ?_, by rw [gs 1014 (by decide) (by decide)]; exact h1014⟩
  · rw [g1084, hσ]
    show (c1739.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (regions1739 g).1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h104]
  · rw [hσ]
    exact h31

/-- **Pair `i` new** (1739 to 1732): copied to the slot after the last kept. -/
theorem e1739_1732_new (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1739 (BaseB rt S σ0 m0 a c1739 Q1739) g st)
    {lf : Leaf} (hok : leafOk c1739 (.edge c1732 7 (some [(31, .ptr 7 0), (32, .var 31),
      (1014, .bin .add .W64 (.var 1014) (.lit 1))]) (some [⟨0, 120, 8, .bin .add .W64 (.var 1014) (.lit 1)⟩,
      ⟨8, 24, 8, .load 7 8 8⟩, ⟨8, 16, 8, .load 7 0 8⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1739.envAt k g st.data) k st')
    (hne : ¬((c1739.envAt k g st.data).load 8 0 8 = (c1739.envAt k g st.data).load 7 0 8 ∧
      (c1739.envAt k g st.data).load 8 8 8 = (c1739.envAt k g st.data).load 7 8 8)) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1732 (BaseB rt S σ0 m0 a c1732 Q1732)
      (gOf (sigmaOf c1739 c1732 lf.S) (c1739.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1739.rs = rsF ++ [(104, 16), (105, 32)] := rfl
  have hlabA : c1739.labels = labsF := rfl
  have hrs : c1732.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1732.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1732.rs.length - 7)).all c1732.born.contains = true := by decide
  have hbd : c1732.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have gv := gOf_sv hσ (c1739.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, i, w, zs, hctx, h1, hwi, hi, hd, hzl, hpr, h104, h105, h41, h31, h1014⟩ := hq
  obtain ⟨l0, l8, m0', m8⟩ := loads1739 (k := k) (d := st.data) hpr hzl h1 hwi hi h104 h105 hd
  have hlt := hctx.2.2.2.2.2.2.2.1
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  have hL := hctx.1
  have hlen : (zs ++ ys.drop w).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have hne' : ys.getD (i - 1) (0, 0) ≠ ys.getD i (0, 0) := fun he => hne (by rw [m0', l0, m8, l8, he]; exact ⟨rfl, rfl⟩)
  have hB := hs'.2.2.1
  rw [hL] at hB
  have hnwB : NoWrap (g 1084) (16 * cap) := (hB.2 _ List.mem_cons_self).2.1.2.1
  unfold NoWrap at hnwB
  have t105 : (g 105).toNat = (g 1084).toNat + 16 * (w - 1) := by rw [h105]; exact off_toNat (by omega)
  -- the bytes the copy keeps: all but the slot `w`
  have hk : ∀ q, InBlk L q → ¬((g 1084).toNat + 16 * w ≤ q.toNat ∧ q.toNat < (g 1084).toNat + 16 * w + 16) →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hout =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr hr0 b sz hb => by
      simp only [limOf, hm, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact absurd rfl hr0
      · rw [(regions1739 g).2.1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only
        rw [t105]
        omega
      · rw [(regions1739 g).2.1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only
        rw [t105]
        omega
  have hk0 : ∀ q, InBlk L0 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    refine hk q (hL ▸ InBlk.cons hq _) ?_
    have := not_head hB hq
    dsimp only at this
    omega
  -- the slot written
  have hb8 : (c1739.envAt k g st.data).regions[8]? = some (g 105, 32) := (regions1739 g).2.1
  have u1 := usize_w hl.1 hb8 (o := 16) (by decide) (v := .load 7 0 8) (by rw [hm]; decide)
  have u2 := usize_w hl.1 hb8 (o := 24) (by decide) (v := .load 7 8 8) (by rw [hm]; decide)
  have e1 : (Sym.load 7 0 8).eval (c1739.envAt k g st.data) = BitVec.ofNat 64 (ys.getD i (0, 0)).1 := l0
  have e2 : (Sym.load 7 8 8).eval (c1739.envAt k g st.data) = BitVec.ofNat 64 (ys.getD i (0, 0)).2 := l8
  rw [e1, toNat_ofNat_lt (hlt i hi).1, h105, off_add_ofNat, show 16 * (w - 1) + 16 = 16 * w by omega] at u1
  rw [e2, toNat_ofNat_lt (hlt i hi).2, h105, off_add_ofNat, show 16 * (w - 1) + 24 = 16 * w + 8 by omega] at u2
  have hpr' : PairsAt st'.data.dmem (g 1084) ((zs ++ ys.drop w).set w (ys.getD i (0, 0))) :=
    hpr.set (by omega) (fun o ho hout => hk _ (InL.byte ⟨_, hL ▸ List.mem_cons_self, Nat.le_refl _,
        by dsimp only; rw [hlen] at ho; omega⟩ hpr.1 ho)
      (by rw [toNat_add_ofNat _ _ (by rw [hlen] at ho; omega)]; omega)) u1 u2
  rw [buf_set hzl (by omega)] at hpr'
  have g1084 : gOf (sigmaOf c1739 c1732 lf.S) (c1739.envAt k g st.data) 1084 = g 1084 := by rw [hσ]; rfl
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, cap, ys, i, w + 1, zs ++ [ys.getD i (0, 0)],
    hctx.keep g1084 (by rw [hσ]; rfl) (by rw [hσ]; rfl)
      (by rw [hσ]; rfl) hk0, by omega, by omega, hi, hd.new (by omega) hi hne',
    by rw [List.length_append, hzl]; rfl, by rw [g1084]; exact hpr', ?_, by rw [hσ]; exact h31, ?_⟩
  · rw [g1084, hσ]
    show (c1739.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (regions1739 g).1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h104]
  · rw [hσ]
    show BinOp.apply .add .W64 (g 1014) (BitVec.ofNat 64 1) = _
    rw [add_eq, h1014, ← BitVec.ofNat_add]

/-- **Pair `i` against the last kept** (`c1739`): the next pair, a duplicate or copied. -/
theorem step_c1739 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1739 (BaseB rt S σ0 m0 a c1739 Q1739) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1732 (BaseB rt S σ0 m0 a c1732 Q1732) g st) st := by
  have hw := w1739_ok
  rw [w1739] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1739 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1739_1732_dup h hS hA h1 hl ?_ ?_⟩,
     fun st' hl => .done _ ⟨_, e1739_1732_new h hS hA h2 hl ?_⟩, trivial⟩
  · have hc := hl.2.1.1
    dsimp only at hc
    rw [c_pair] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1
  · have hc := hl.2.1.1
    dsimp only at hc
    rw [c_pair] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.2
  · have hc := hl.2.1.1
    dsimp only at hc
    rw [c_pair] at hc
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hc
    exact fun ⟨e1, e2⟩ => hc.elim (· e1) (· e2)

/-- **More pairs** (1732 to 1739): pair `i + 1` against the last kept. -/
theorem e1732_1739 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1732 (BaseB rt S σ0 m0 a c1732 Q1732) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write}
    (hok : leafOk c1732 (.edge c1739 7 (some σl) (some wl)) lf = true)
    (s104 : sv σl 104 = .bin .add .W64 (.lit 16) (.var 31)) (s41 : sv σl 41 = .bin .shl .W64 (.var 1014) (.lit 4))
    (s31 : sv σl 31 = .bin .sub .W64 (.var 32) (.lit 1))
    (s105 : sv σl 105 = .bin .sub .W64 (.bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4))) (.lit 16))
    (s1014 : sv σl 1014 = .var 1014) (s1080 : sv σl 1080 = .var 1080) (s1084 : sv σl 1084 = .var 1084) (s1082 : sv σl 1082 = .var 1082)
    (s1083 : sv σl 1083 = .var 1083)
    (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1732.envAt k g st.data) k st') (hmore : g 32 ≠ BitVec.ofNat 64 1) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1739 (BaseB rt S σ0 m0 a c1739 Q1739)
      (gOf (sigmaOf c1732 c1739 lf.S) (c1732.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1732.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1732.labels = labsF := rfl
  have hrs : c1739.rs = rsF ++ [(104, 16), (105, 32)] := rfl
  have hpos : c1739.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1739.rs.length - 7)).all c1739.born.contains = true := by decide
  have hbd : c1739.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have gv := gOf_sv hσ (c1732.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, i, w, zs, hctx, h1, hwi, hi, hd, hzl, hpr, h31, h32, h1014⟩ := hq
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  have hin : i + 1 < ys.length := by
    have : ys.length - i ≠ 1 := fun he => hmore (by rw [h32, he])
    omega
  have hlen : (zs ++ ys.drop w).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have g1084 : gOf (sigmaOf c1732 c1739 lf.S) (c1732.envAt k g st.data) 1084 = g 1084 := by rw [gv, s1084]; rfl
  have hnwB : NoWrap (g 1084) (16 * cap) := (hs'.2.2.1.2 _ (hctx.1 ▸ List.mem_cons_self)).2.1.2.1
  have hnw' := hnwB
  unfold NoWrap at hnw'
  have g41 : gOf (sigmaOf c1732 c1739 lf.S) (c1732.envAt k g st.data) 41 = BitVec.ofNat 64 (16 * w) := by
    rw [gv, s41]
    show BinOp.apply .shl .W64 (g 1014) (BitVec.ofNat 64 4) = _
    rw [h1014, shl4_ofNat (by omega)]
  have g104 : gOf (sigmaOf c1732 c1739 lf.S) (c1732.envAt k g st.data) 104 = off (g 1084) (16 * (i + 1)) := by
    rw [gv, s104]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 31) = _
    rw [add_eq, h31, BitVec.add_comm, off_add_ofNat]
    rfl
  have g105 : gOf (sigmaOf c1732 c1739 lf.S) (c1732.envAt k g st.data) 105 = off (g 1084) (16 * (w - 1)) := by
    rw [gv, s105]
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 1084) (BinOp.apply .shl .W64 (g 1014) (BitVec.ofNat 64 4)))
      (BitVec.ofNat 64 16) = _
    rw [h1014, shl4_ofNat (by omega), add_eq, sub_eq, off_prev _ h1]
  have g31 : gOf (sigmaOf c1732 c1739 lf.S) (c1732.envAt k g st.data) 31 =
      BitVec.ofNat 64 (ys.length - (i + 1)) := by
    rw [gv, s31]
    show BinOp.apply .sub .W64 (g 32) (BitVec.ofNat 64 1) = _
    rw [sub_eq, h32, sub1 (by omega)]
    congr 1
  obtain ⟨t1, t2, t3, t4⟩ := to1739 (k := k) (σ := σ) (hctx.keep g1084 (by rw [gv, s1082]; rfl) (by rw [gv, s1083]; rfl)
      (by rw [gv, s1080]; rfl) (hctx.l0 hk))
    (by rw [g1084]; exact hnwB) h1 (by omega) hin hd hzl (by rw [g1084]; exact hctx.pairs hk hlen hpr)
    (by rw [g1084]; exact g104) (by rw [g1084]; exact g105) g41 g31 (by rw [gv, s1014]; exact h1014)
  exact ⟨t1, t2, t3, (fun _ hq => by cases hq), t4⟩

/-- **The last pair done** (1732 to 1654): the shapes are the kept pairs. -/
theorem e1732_1654 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1732 (BaseB rt S σ0 m0 a c1732 Q1732) g st)
    {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write}
    (hok : leafOk c1732 (.edge c1654 7 (some σl) (some wl)) lf = true)
    (s31 : sv σl 31 = r24 (.var 1014))
    (s1023 : sv σl 1023 = .bin .add .W64 (.var 1084) (.bin .shl .W64 (.var 1014) (.lit 4)))
    (s1014 : sv σl 1014 = .var 1014) (s1080 : sv σl 1080 = .var 1080) (s1084 : sv σl 1084 = .var 1084) (s1082 : sv σl 1082 = .var 1082)
    (s1083 : sv σl 1083 = .var 1083)
    (h0 : (limOf lf.S).all (·.1 == 0) = true)
    {st' : MachineState} (hl : lf.Holds (c1732.envAt k g st.data) k st') (hend : g 32 = BitVec.ofNat 64 1)
    (hb : (g 1014).toNat ≤ 384307168202282325) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654)
      (gOf (sigmaOf c1732 c1654 lf.S) (c1732.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1732.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1732.labels = labsF := rfl
  have hrs : c1654.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1654.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1654.rs.length - 7)).all c1654.born.contains = true := by decide
  have hbd : c1654.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim h0
  have gv := gOf_sv hσ (c1732.envAt k g st.data)
  obtain ⟨L0, p, ks, cap, ys, i, w, zs, hctx, h1, hwi, hi, hd, hzl, hpr, h31, h32, h1014⟩ := hq
  have hc := hctx.2.2.1
  have h63 := hctx.2.2.2.1
  have hin : i + 1 = ys.length := by
    rw [hend] at h32
    have := (ofNat_eq_one (n := ys.length - i) (by omega)).mp h32.symm
    omega
  rw [hin] at hd
  have hlen : (zs ++ ys.drop w).length = ys.length := by rw [List.length_append, List.length_drop]; omega
  have g1084 : gOf (sigmaOf c1732 c1654 lf.S) (c1732.envAt k g st.data) 1084 = g 1084 := by rw [gv, s1084]; rfl
  rw [h1014, toNat_ofNat_lt (by omega)] at hb
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    q1654_of (hctx.keep g1084 (by rw [gv, s1082]; rfl) (by rw [gv, s1083]; rfl)
      (by rw [gv, s1080]; rfl) (hctx.l0 hk)) hd.last (by omega) (by omega)
      (by rw [g1084]; exact hctx.pairs hk hlen hpr) (by rw [gv, s1014, hzl]; exact h1014) ?_ ?_⟩
  · rw [gv, s31, hzl]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 1014) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 1014) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
    rw [h1014, r24_ofNat hb]
  · rw [gv, s1023, g1084, hzl]
    show BinOp.apply .add .W64 (g 1084) (BinOp.apply .shl .W64 (g 1014) (BitVec.ofNat 64 4)) = _
    rw [h1014]
    exact slot_eq (by omega)

/-- **Pair `i` done** (`c1732`): the next pair, or the dedup's end; the other leaves cannot happen but the capacity
overflow's stop. -/
theorem step_c1732 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1732 (BaseB rt S σ0 m0 a c1732 Q1732) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1739 (BaseB rt S σ0 m0 a c1739 Q1739) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1654 (BaseB rt S σ0 m0 a c1654 Q1654) g st) st := by
  have hw := w1732_ok
  rw [w1732] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, -, -, -, h5, h6⟩ := hw
  have h5' := h5
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h5'
  obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
  have hj : (g 1014).toNat ≠ 0 := by
    obtain ⟨L0, p, ks, cap, ys, i, w, zs, hctx, hw1, hwi, hi, -, -, -, -, -, h1014⟩ := hq
    have := hctx.2.2.1
    have := hctx.2.2.2.1
    rw [h1014, toNat_ofNat_lt (by omega)]
    omega
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1732
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, .inr (e1732_1654 h hS hA h1 rfl rfl rfl rfl rfl rfl rfl
        (by unfold limOf; rw [leafOk_edge_ws h1]; rfl) hl (c_sub1_t hl.2.1.2.2.1) (c_le_t hl.2.1.2.1))⟩),
     fun st' hl => (hj (by rw [show g 1014 = _ from c_eq_t hl.2.1.1]; rfl)).elim,
     fun st' hl => (c_r24_f hl.2.1.2.2.1 hj (c_le_t hl.2.1.2.2.2.1)).elim,
     fun st' hl => (c_r24_f hl.2.1.2.2.1 hj (c_le_t hl.2.1.2.2.2.1)).elim,
     fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h5'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, .inl (e1732_1739 h hS hA h6 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by unfold limOf; rw [leafOk_edge_ws h6]; rfl) hl (c_sub1_f hl.2.1.1))⟩), trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
