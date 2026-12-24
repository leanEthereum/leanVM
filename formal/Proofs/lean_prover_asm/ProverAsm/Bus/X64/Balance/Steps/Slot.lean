module

public import ProverAsm.Bus.X64.Balance.Steps.Push

/-!
# `prove_balance`'s shapes: block `i`'s pair

From block `i` read (1608): back to the pushes' head (1605) when it is not chunked; else to its slot (1625) when the
buffer has room, or to `do_reserve_and_handle` (1620) when it is full. After the call (1621) the slot (1625); from the
slot, with the pair stored, back to the head (1605).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq)

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- Block `i`'s `kappa` and `rows` at `c1608`, region 7 at it. -/
theorem kr1608 {g : Nat → BitVec 64} {d : MachineData} {L L0 : List (BitVec 64 × Nat)} {b : BitVec 64} {cap : Nat}
    {p : BitVec 64} {ks : List (Nat × Nat)} {i : Nat} (hV : ShapesV L L0 d.dmem b cap p ks i) (hi : i < ks.length)
    (h100 : g 100 = off p (88 * i)) :
    (c1608.envAt k g d).load 7 40 8 = BitVec.ofNat 64 (ks.getD i (0, 0)).1 ∧
      (c1608.envAt k g d).load 7 48 8 = BitVec.ofNat 64 (ks.getD i (0, 0)).2 :=
  kr_load (env := c1608.envAt k g d) hV.2.1.scan hi (by rw [Env.base_eq (region7 rfl g)]; exact h100)

/-- Block `i` not chunked (1608 to 1605): the next block. -/
theorem e1608_1605 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1608 (BaseB rt S σ0 m0 a c1608 Q1608) g st)
    {lf : Leaf} (hok : leafOk c1608 (.edge c1605 7 (some [(33, .ptr 7 88), (34, .var 33), (35, .var 34)])
      (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1608.envAt k g st.data) k st')
    (hc : ((c1608.envAt k g st.data).load 7 40 8).toNat < 4) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605)
      (gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1608.rs = rsF ++ [(100, 88)] := rfl
  have hlabA : c1608.labels = labsF := rfl
  have hrs : c1605.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1605.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1605.rs.length - 7)).all c1605.born.contains = true := by decide
  have hbd : c1605.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, cap, hV, hi, h31, h1034, h32, h100, h33, h34r, hbg⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  obtain ⟨hkap, -⟩ := kr1608 hV hi h100
  have hk4 := (hV.2.1.1.2 i hi).1.1
  rw [hkap, toNat_ofNat_lt hk4] at hc
  have hy : chunk (ks.take (i + 1)) = chunk (ks.take i) := by
    rw [chunk_take_succ hi]
    simp only [show ¬4 ≤ (ks.getD i (0, 0)).1 by omega, ↓reduceIte, List.append_nil]
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, i + 1, cap, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩
  · rw [show gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data) 1035 = g 1035 by rw [hσ]; rfl]
    exact (hV.keep hk).next hi hy
  · rw [show gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data) 1035 = g 1035 by rw [hσ]; rfl,
      show gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data) 31 = g 31 by rw [hσ]; rfl]
    exact h31
  · rw [show gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data) 1034 = g 1034 by rw [hσ]; rfl]; exact h1034
  · rw [show gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data) 32 = g 32 by rw [hσ]; rfl, hy]; exact h32
  · rw [show gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data) 33 =
      (c1608.envAt k g st.data).base 7 + BitVec.ofInt 64 88 by rw [hσ]; rfl, Env.base_eq (region7 rfl g), h100]
    exact off_add88 p i
  · rw [show gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data) 34 = g 33 by rw [hσ]; rfl]; exact h33
  · rw [show gOf (sigmaOf c1608 c1605 lf.S) (c1608.envAt k g st.data) 35 = g 34 by rw [hσ]; rfl, hy]; exact h34r


omit [Host] in
/-- `c1625`'s alias: region 7 at RAX plus RCX. -/
theorem alias1625 : c1625.aliases = [(Sym.bin .add .W64 (.var 40) (.var 41), 7, 0)] := rfl

/-- **`c1625`'s region and alias** under ghosts `g'`: the slot `buf + 16 len` in the buffer, a block of `L`. -/
theorem slot1625 {g' : Nat → BitVec 64} {d : MachineData} {L L0 : List (BitVec 64 × Nat)} {buf : BitVec 64}
    {cap n : Nat} (hL : L = (buf, 16 * cap) :: L0) (hnw : NoWrap buf (16 * cap)) (hn : n < cap)
    (h102 : g' 102 = off buf (16 * n)) (h40 : g' 102 = BinOp.apply .add .W64 (g' 40) (g' 41)) :
    (∀ r b m, 7 ≤ r → (c1625.regions g')[r]? = some (b, m) →
        ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + m ≤ x.1.toNat + x.2) ∧
      (∀ r r2 b m b2 m2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → (c1625.regions g')[r]? = some (b, m) →
        (c1625.regions g')[r2]? = some (b2, m2) → (r ∉ c1625.ro ∨ r2 ∉ c1625.ro) → Apart b m b2 m2) ∧
      ∀ q ∈ c1625.aliases, q.1.eval (c1625.envAt k g' d) = (c1625.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  unfold NoWrap at hnw
  refine ⟨fun r b m h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
    absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne, fun q hq => ?_⟩
  · obtain rfl := only7 rfl h7 hb
    rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨_, hL ▸ List.mem_cons_self, ?_, ?_⟩ <;> rw [h102, off_toNat (by omega)] <;> dsimp only <;> omega
  · rw [alias1625, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 40) (g' 41) = (c1625.envAt k g' d).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq (region7 rfl g'), ← h40]
    exact (BitVec.add_zero _).symm

/-- Block `i` chunked, the buffer with room (1608 to 1625): its slot. -/
theorem e1608_1625 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1608 (BaseB rt S σ0 m0 a c1608 Q1608) g st)
    {lf : Leaf} (hok : leafOk c1608 (.edge c1625 7 (some [(40, .var 31), (31, .var 32),
      (41, .bin .shl .W64 (.var 32) (.lit 4)), (32, .load 7 40 8), (33, .ptr 7 88), (34, .var 33), (35, .var 34),
      (36, .load 7 48 8), (102, .bin .add .W64 (.var 31) (.bin .shl .W64 (.var 32) (.lit 4)))]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1608.envAt k g st.data) k st') (hne : g 32 ≠ g 1034)
    (hc : ¬((c1608.envAt k g st.data).load 7 40 8).toNat < 4) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1625 (BaseB rt S σ0 m0 a c1625 Q1625)
      (gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1608.rs = rsF ++ [(100, 88)] := rfl
  have hlabA : c1608.labels = labsF := rfl
  have hrs : c1625.rs = rsF ++ [(102, 16)] := rfl
  have hpos : c1625.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1625.rs.length - 7)).all c1625.born.contains = true := by decide
  have hbd : c1625.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, cap, hV, hi, h31, h1034, h32, h100, h33, h34r, hbg⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  obtain ⟨hkap, hrow⟩ := kr1608 hV hi h100
  obtain ⟨hk4, hr4⟩ := hV.2.1.1.2 i hi
  rw [hkap, toNat_ofNat_lt hk4.1] at hc
  have hV' := hV.keep hk
  obtain ⟨hL, -, -, hle, h63, -⟩ := hV
  have hlt : (chunk (ks.take i)).length < cap := by
    refine Nat.lt_of_le_of_ne hle fun he => hne ?_
    rw [h32, h1034, he]
  have hnw : NoWrap (g 1035) (16 * cap) := (hs'.2.2.1.2 _ (hL ▸ List.mem_cons_self)).2.1.2.1
  have g1035 : gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 1035 = g 1035 := by rw [hσ]; rfl
  have g31 : gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 31 = g 32 := by rw [hσ]; rfl
  have g40 : gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 40 = g 31 := by rw [hσ]; rfl
  have g41 : gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 41 =
      BinOp.apply .shl .W64 (g 32) (BitVec.ofNat 64 4) := by rw [hσ]; rfl
  have g102 : gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 102 =
      BinOp.apply .add .W64 (g 31) (BinOp.apply .shl .W64 (g 32) (BitVec.ofNat 64 4)) := by rw [hσ]; rfl
  have h16 : 16 * (chunk (ks.take i)).length < 2 ^ 64 := by omega
  have hslot : gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 102 =
      off (g 1035) (16 * (chunk (ks.take i)).length) := by
    rw [g102, h31, h32]; exact slot_eq h16
  obtain ⟨hblk, hap, hal⟩ := slot1625 (d := st'.data) hL hnw hlt hslot
    (by rw [g102, g40, g41])
  refine ⟨hblk, hap, hal, (fun _ hq => by cases hq), ⟨L0, p, ks, i, cap, by rw [g1035]; exact hV', hi, by omega, hlt,
    by rw [show gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 1034 = g 1034 by rw [hσ]; rfl]; exact h1034,
    g31.trans h32, by rw [hσ]; exact hkap, by rw [hσ]; exact hrow, ?_,
    by rw [show gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 34 = g 33 by rw [hσ]; rfl]; exact h33,
    by rw [show gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 35 = g 34 by rw [hσ]; rfl]; exact h34r,
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩,
    by rw [g40, g1035]; exact h31, by rw [hslot, g1035, g31, h32, toNat_ofNat_lt (by omega)]⟩
  rw [show gOf (sigmaOf c1608 c1625 lf.S) (c1608.envAt k g st.data) 33 =
    (c1608.envAt k g st.data).base 7 + BitVec.ofInt 64 88 by rw [hσ]; rfl, Env.base_eq (region7 rfl g), h100]
  exact off_add88 p i


/-- Block `i` chunked, the buffer full (1608 to 1620): `do_reserve_and_handle(&vec.buf, len, 1)`. -/
theorem e1608_1620 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1608 (BaseB rt S σ0 m0 a c1608 Q1608) g st)
    {lf : Leaf} (hok : leafOk c1608 (.edge c1620 7 (some [(31, .var 32), (32, .lit 8), (33, .lit 1), (34, .var 32),
      (35, .ptr 0 280), (36, .load 7 40 8), (37, .lit 16), (38, .ptr 7 88), (39, .var 33), (40, .var 34),
      (41, .load 7 48 8)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1608.envAt k g st.data) k st') (heq : g 32 = g 1034)
    (hc : ¬((c1608.envAt k g st.data).load 7 40 8).toNat < 4) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1620 (BaseB rt S σ0 m0 a c1620 Q1620)
      (gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1608.rs = rsF ++ [(100, 88)] := rfl
  have hlabA : c1608.labels = labsF := rfl
  have hrs : c1620.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1620.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1620.rs.length - 7)).all c1620.born.contains = true := by decide
  have hbd : c1620.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, cap, hV, hi, h31, h1034, h32, h100, h33, h34r, hbg⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  obtain ⟨hkap, hrow⟩ := kr1608 hV hi h100
  obtain ⟨hk4, -⟩ := hV.2.1.1.2 i hi
  rw [hkap, toNat_ofNat_lt hk4.1] at hc
  have hcap : cap = (chunk (ks.take i)).length := by
    have hle := hV.2.2.2.1
    have h63 := hV.2.2.2.2.1
    have := congrArg BitVec.toNat (h32.symm.trans (heq.trans h1034))
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
    exact this.symm
  subst hcap
  have hb0 : (c1608.envAt k g st.data).regions[0]? = some (g 17, fsz + 72) := rfl
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, i,
    by rw [show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 1035 = g 1035 by rw [hσ]; rfl]
       exact hV.keep hk,
    hi, by omega,
    by rw [show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 1034 = g 1034 by rw [hσ]; rfl]; exact h1034,
    by rw [show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 31 = g 32 by rw [hσ]; rfl]; exact h32,
    by rw [show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 34 = g 32 by rw [hσ]; rfl]; exact h32,
    by rw [hσ]; rfl, by rw [hσ]; rfl, by rw [hσ]; rfl, ?_, by rw [hσ]; exact hkap, by rw [hσ]; exact hrow, ?_,
    by rw [show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 39 = g 33 by rw [hσ]; rfl]; exact h33,
    by rw [show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 40 = g 34 by rw [hσ]; rfl]; exact h34r,
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩
  · rw [show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 35 =
      (c1608.envAt k g st.data).base 0 + BitVec.ofInt 64 280 by rw [hσ]; rfl, Env.base_eq hb0,
      show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 17 = g 17 by rw [hσ]; rfl]
    rfl
  · rw [show gOf (sigmaOf c1608 c1620 lf.S) (c1608.envAt k g st.data) 38 =
      (c1608.envAt k g st.data).base 7 + BitVec.ofInt 64 88 by rw [hσ]; rfl, Env.base_eq (region7 rfl g), h100]
    exact off_add88 p i

/-- After `do_reserve_and_handle` (1621 to 1625): the slot. -/
theorem e1621_1625 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1621 (BaseB rt S σ0 m0 a c1621 Q1621) g st)
    {lf : Leaf} (hok : leafOk c1621 (.edge c1625 7 (some [(40, .var 1035), (41, .bin .shl .W64 (.var 31) (.lit 4)),
      (102, .bin .add .W64 (.var 1035) (.bin .shl .W64 (.var 31) (.lit 4)))]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1621.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1625 (BaseB rt S σ0 m0 a c1625 Q1625)
      (gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1621.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1621.labels = labsF := rfl
  have hrs : c1625.rs = rsF ++ [(102, 16)] := rfl
  have hpos : c1625.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1625.rs.length - 7)).all c1625.born.contains = true := by decide
  have hbd : c1625.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, cap, hV, hi, hk4, hlt, h1034, h31, h32, h36, h33, h34, h35r, hbg⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  have hL := hV.1
  have h63 := hV.2.2.2.2.1
  have hnw : NoWrap (g 1035) (16 * cap) := (hs'.2.2.1.2 _ (hL ▸ List.mem_cons_self)).2.1.2.1
  have g1035 : gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 1035 = g 1035 := by rw [hσ]; rfl
  have g31 : gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 31 = g 31 := by rw [hσ]; rfl
  have g40 : gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 40 = g 1035 := by rw [hσ]; rfl
  have g41 : gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 41 =
      BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 4) := by rw [hσ]; rfl
  have g102 : gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 102 =
      BinOp.apply .add .W64 (g 1035) (BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 4)) := by rw [hσ]; rfl
  have h16 : 16 * (chunk (ks.take i)).length < 2 ^ 64 := by omega
  have hslot : gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 102 =
      off (g 1035) (16 * (chunk (ks.take i)).length) := by
    rw [g102, h31]; exact slot_eq h16
  obtain ⟨hblk, hap, hal⟩ := slot1625 (d := st'.data) hL hnw hlt hslot (by rw [g102, g40, g41])
  refine ⟨hblk, hap, hal, (fun _ hq => by cases hq), ⟨L0, p, ks, i, cap, by rw [g1035]; exact hV.keep hk, hi, hk4,
    hlt, by rw [show gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 1034 = g 1034 by rw [hσ]; rfl]; exact h1034,
    g31.trans h31, by rw [show gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 32 = g 32 by rw [hσ]; rfl]; exact h32,
    by rw [show gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 36 = g 36 by rw [hσ]; rfl]; exact h36,
    by rw [show gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 33 = g 33 by rw [hσ]; rfl]; exact h33,
    by rw [show gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 34 = g 34 by rw [hσ]; rfl]; exact h34,
    by rw [show gOf (sigmaOf c1621 c1625 lf.S) (c1621.envAt k g st.data) 35 = g 35 by rw [hσ]; rfl]; exact h35r,
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩,
    by rw [g40, g1035], by rw [hslot, g1035, g31, h31, toNat_ofNat_lt (by omega)]⟩

/-- **Block `i`'s pair stored** (1625 to 1605): the length one more, the next block. -/
theorem e1625_1605 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1625 (BaseB rt S σ0 m0 a c1625 Q1625) g st)
    {lf : Leaf} (hok : leafOk c1625 (.edge c1605 7 (some [(31, .var 40), (32, .bin .add .W64 (.var 31) (.lit 1)),
      (35, .bin .add .W64 (.var 35) (.lit 1))]) (some [⟨0, 296, 8, .bin .add .W64 (.var 31) (.lit 1)⟩, ⟨7, 8, 8,
      .var 36⟩, ⟨7, 0, 8, .var 32⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1625.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605)
      (gOf (sigmaOf c1625 c1605 lf.S) (c1625.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1625.rs = rsF ++ [(102, 16)] := rfl
  have hlabA : c1625.labels = labsF := rfl
  have hrs : c1605.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1605.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1605.rs.length - 7)).all c1605.born.contains = true := by decide
  have hbd : c1605.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨⟨L0, p, ks, i, cap, hV, hi, hk4, hlt, h1034, h31, h32, h36, h33, h34, h35r, hbg⟩, h40, h102⟩ := hq
  obtain ⟨hL, ⟨hkr, hin, -⟩, -, -, h63, hpr⟩ := hV
  have hB := hs'.2.2.1
  rw [hL] at hB
  have hnw : NoWrap (g 1035) (16 * cap) := (hB.2 _ List.mem_cons_self).2.1.2.1
  unfold NoWrap at hnw
  have hn := toNat_ofNat_lt (n := (chunk (ks.take i)).length) (by omega)
  rw [h31, hn] at h102
  have h102n : (g 102).toNat = (g 1035).toNat + 16 * (chunk (ks.take i)).length := by
    rw [h102]; exact off_toNat (by omega)
  have hb7 : (c1625.envAt k g st.data).regions[7]? = some (g 102, 16) := region7 rfl g
  -- the bytes before the slot are kept
  have hk : ∀ q, InBlk L q → ¬((g 102).toNat ≤ q.toNat ∧ q.toNat < (g 102).toNat + 16) →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hlt' =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr hr0 b sz hb => by
      simp only [limOf, hm, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact absurd rfl hr0
      · rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only
        omega
      · rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only
        omega
  have hk0 : ∀ q, InBlk L0 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    refine hk q (hL ▸ InBlk.cons hq _) ?_
    have := not_head hB hq
    dsimp only at this
    omega
  have hsc := Scan.keep (i := 0) ⟨hkr, hin, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hk0
  have hpr' := hpr.keep fun o ho => hk _ (by
    rw [hL]
    exact ⟨(g 1035, 16 * cap), List.mem_cons_self, by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩) (by rw [toNat_add_ofNat _ _ (by omega), h102n]; omega)
  have hy : chunk (ks.take (i + 1)) = chunk (ks.take i) ++ [ks.getD i (0, 0)] := by
    rw [chunk_take_succ hi]
    simp only [hk4, ↓reduceIte]
  obtain ⟨hkap, hrow⟩ := hkr.2 i hi
  have u1 := usize_w hl.1 hb7 (o := 0) (by decide) (v := .var 32) (by rw [hm]; decide)
  have u2 := usize_w hl.1 hb7 (o := 8) (by decide) (v := .var 36) (by rw [hm]; decide)
  have e32 : (Sym.var 32).eval (c1625.envAt k g st.data) = g 32 := rfl
  have e36 : (Sym.var 36).eval (c1625.envAt k g st.data) = g 36 := rfl
  rw [e32, h32, toNat_ofNat_lt hkap.1, h102, off_add_ofNat] at u1
  rw [e36, h36, toNat_ofNat_lt hrow.1, h102, off_add_ofNat] at u2
  have g1035 : gOf (sigmaOf c1625 c1605 lf.S) (c1625.envAt k g st.data) 1035 = g 1035 := by rw [hσ]; rfl
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, i + 1, cap,
    ⟨by rw [g1035]; exact hL, ⟨hsc.1, hin, hi⟩, by rw [hy, List.length_append, List.length_singleton]; omega,
      by rw [hy, List.length_append, List.length_singleton]; omega, h63, ?_⟩,
    by rw [g1035, show gOf (sigmaOf c1625 c1605 lf.S) (c1625.envAt k g st.data) 31 = g 40 by rw [hσ]; rfl]; exact h40,
    by rw [show gOf (sigmaOf c1625 c1605 lf.S) (c1625.envAt k g st.data) 1034 = g 1034 by rw [hσ]; rfl]; exact h1034,
    ?_, by rw [show gOf (sigmaOf c1625 c1605 lf.S) (c1625.envAt k g st.data) 33 = g 33 by rw [hσ]; rfl]; exact h33,
    by rw [show gOf (sigmaOf c1625 c1605 lf.S) (c1625.envAt k g st.data) 34 = g 34 by rw [hσ]; rfl]; exact h34, ?_,
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩
  · rw [g1035, hy]
    refine hpr'.snoc (by unfold NoWrap; omega) ?_ ?_
    · simpa using u1
    · exact u2
  · rw [show gOf (sigmaOf c1625 c1605 lf.S) (c1625.envAt k g st.data) 32 =
      BinOp.apply .add .W64 (g 31) (BitVec.ofNat 64 1) by rw [hσ]; rfl, add_eq, h31, hy, List.length_append,
      List.length_singleton, BitVec.ofNat_add]
  · rw [show gOf (sigmaOf c1625 c1605 lf.S) (c1625.envAt k g st.data) 35 =
      BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) by rw [hσ]; rfl, add_eq, hy, List.length_append,
      List.length_singleton, BitVec.ofNat_add, ← h35r]
    ac_rfl


/-- **From the shapes' block** (`c1598`): the pushes' head. -/
theorem step_c1598 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1598 (BaseB rt S σ0 m0 a c1598 Q1598) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605) g st) st := by
  have hw := w1598_ok
  rw [w1598] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1598 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1598_1605 h hS hA h1 hl⟩, trivial⟩

/-- **From block `i` read** (`c1608`): the pushes' head, the slot, or `do_reserve_and_handle`. -/
theorem step_c1608 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1608 (BaseB rt S σ0 m0 a c1608 Q1608) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1625 (BaseB rt S σ0 m0 a c1625 Q1625) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1620 (BaseB rt S σ0 m0 a c1620 Q1620) g st) st := by
  have hw := w1608_ok
  rw [w1608] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3⟩ := hw
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1608 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1608_1605 h hS hA h1 hl ?_)⟩,
     fun st' hl => .done _ ⟨_, .inr (.inl (e1608_1625 h hS hA h2 hl ?_ ?_))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (e1608_1620 h hS hA h3 hl ?_ ?_))⟩, trivial⟩
  · have hc := hl.2.1.1
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_true_eq] at hc
    exact hc
  · have hc := hl.2.1.1
    simp only [SBool.eval, Sym.eval, cmp_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    exact hc
  · have hc := hl.2.1.2.1
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_false_iff_not] at hc
    exact hc
  · have hc := hl.2.1.1
    simp only [SBool.eval, Sym.eval, cmp_eq, Bool.not_eq_false', beq_iff_eq] at hc
    exact hc
  · have hc := hl.2.1.2.1
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_false_iff_not] at hc
    exact hc

/-- **After `do_reserve_and_handle`** (`c1621`): the slot. -/
theorem step_c1621 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1621 (BaseB rt S σ0 m0 a c1621 Q1621) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1625 (BaseB rt S σ0 m0 a c1625 Q1625) g st) st := by
  have hw := w1621_ok
  rw [w1621] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1621 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1621_1625 h hS hA h1 hl⟩, trivial⟩

/-- **From the slot** (`c1625`): the pushes' head. -/
theorem step_c1625 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1625 (BaseB rt S σ0 m0 a c1625 Q1625) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605) g st) st := by
  have hw := w1625_ok
  rw [w1625] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1625 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1625_1605 h hS hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
