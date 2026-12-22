module

public import ProverAsm.Bus.X64.LeafLayout.Kit

/-!
# `leaf::layout`: a step of a copy loop

`copy_leaf`: a leaf of a copy loop stores the next `K` kappas, read from the blocks (region 4, from `o` bytes into
block `j`), to the buffer's words `j` to `j + K - 1` (region 5), and nothing else: the buffer and the runtime's
state are kept (`BufAt`) and the buffer holds `K` kappas more (`Copied`). The vector loops' `vmovsd`/`vmovlhps` pairs
are already in the leaf's words: each stored word is a load of a `kappa`.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine DirtyOk)

set_option Elab.async false

@[expose] public section

/-! ## The loops' arithmetic -/

/-- The low `k` bits of a word, by `and` of its low 32. -/
theorem andLow (x : BitVec 64) {k : Nat} (hk : k ≤ 32) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 (2 ^ k - 1))).toNat = x.toNat % 2 ^ k := by
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  have h1 : (2 ^ k - 1) % 2 ^ 64 % 2 ^ 32 = 2 ^ k - 1 := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hm := Nat.mod_lt x.toNat (Nat.two_pow_pos k)
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (a := x.toNat % 2 ^ 32) (by omega),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk), Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)

/-- **A copy loop's remainder** (`and $(m - 1)`, then `cmovne` over `m`): `remOf m n`, `n` in RBX (ghost 3). -/
theorem remSym [Kraken.Labels] {env : Env} {k a b : Nat} (hk : k ≤ 32) (ha : a = 2 ^ k - 1) (hb : b = 2 ^ k) :
    (Sym.ite (SBool.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 3)) (.lit a)) (.lit 0)).not
      (.bin .and .W32 (.un .trunc .W32 (.var 3)) (.lit a)) (.lit b)).eval env =
      BitVec.ofNat 64 (remOf b (env.vars 3).toNat) := by
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  have hm := Nat.mod_lt (env.vars 3).toNat (Nat.two_pow_pos k)
  have hA : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 3)) (BitVec.ofNat 64 a) =
      BitVec.ofNat 64 ((env.vars 3).toNat % 2 ^ k) :=
    BitVec.eq_of_toNat_eq (by
      rw [ha, andLow _ hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (env.vars 3).toNat % 2 ^ k) (by omega)])
  show (if !(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 3)) (BitVec.ofNat 64 a))
    (BitVec.ofNat 64 0)) then BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 3)) (BitVec.ofNat 64 a)
    else BitVec.ofNat 64 b) = _
  rw [hA]
  have hc : CmpOp.apply .eq .W32 (BitVec.ofNat 64 ((env.vars 3).toNat % 2 ^ k)) (BitVec.ofNat 64 0) =
      decide ((env.vars 3).toNat % 2 ^ k = 0) := by
    simp only [CmpOp.apply, low, Width.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := (env.vars 3).toNat % 2 ^ k) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hc, hb, remOf]
  by_cases h : (env.vars 3).toNat % 2 ^ k = 0 <;> simp [h]

/-- `x + 8 y` of the buffer's word `j`. -/
theorem dst_eval {x y : BitVec 64} {j : Nat} (hy : y.toNat = j) (hj : 8 * j < 2 ^ 64) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 y (BitVec.ofNat 64 8)) = x + BitVec.ofNat 64 (8 * j) := by
  rw [ProverAsm.Bus.X64.LayoutOf.StackOffsets.add64, ProverAsm.Bus.X64.LayoutOf.StackOffsets.mul8]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [ProverAsm.Bus.X64.LayoutOf.StackOffsets.mul8_toNat (by omega), hy, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hj]

/-- A sum of two words that does not wrap. -/
theorem add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (BinOp.apply .add .W64 x y).toNat = x.toNat + y.toNat := by
  rw [ProverAsm.Bus.X64.LayoutOf.StackOffsets.add64, BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- A difference of two words that does not wrap. -/
theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat := by
  have : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply, low, ext]
  rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]

/-- `ult` of two words. -/
theorem ult_iff (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

/-- `eq` of two words. -/
theorem eq_iff (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-- `x ≤ 4` of a word below `2^32`, by the low 32 bits (`cmpl $4; jbe`). -/
theorem le4_32 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (CmpOp.apply .ult .W32 x (BitVec.ofNat 64 4) || CmpOp.apply .eq .W32 x (BitVec.ofNat 64 4)) =
      decide (x.toNat ≤ 4) := by
  have e1 : (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
  have e2 : CmpOp.apply .ult .W32 x (BitVec.ofNat 64 4) = decide (x.toNat < 4) := by
    show decide ((x.setWidth 32).toNat < ((BitVec.ofNat 64 4).setWidth 32).toNat) = _
    rw [e1]; rfl
  have e3 : CmpOp.apply .eq .W32 x (BitVec.ofNat 64 4) = decide (x.toNat = 4) := by
    show (x.setWidth 32 == (BitVec.ofNat 64 4).setWidth 32) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, e1]; rfl
  rw [e2, e3, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

/-- **Block `e`'s address** (`lea (x, x, 4)`, `lea (r, ·, 8)`): `40 e` bytes from `r`. -/
theorem blk_eval {r x : BitVec 64} {e : Nat} (hx : x.toNat = e) :
    BinOp.apply .add .W64 r (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) =
      r + BitVec.ofNat 64 (40 * e) := by
  have : x = BitVec.ofNat 64 e := by rw [← hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  subst this
  have h40 : BitVec.ofNat 64 (40 * e) = (8#64 + 4#64 * 8#64) * BitVec.ofNat 64 e := by
    rw [BitVec.ofNat_mul, show (8#64 + 4#64 * 8#64 : BitVec 64) = BitVec.ofNat 64 40 from by decide]
  rw [ProverAsm.Bus.X64.LayoutOf.StackOffsets.add64, mul64, ProverAsm.Bus.X64.LayoutOf.StackOffsets.add64, mul64,
    h40]
  ring

/-- `a` bytes further from `x + b`. -/
theorem add_lit (x : BitVec 64) (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (x + BitVec.ofNat 64 b) = x + BitVec.ofNat 64 (b + a) := by
  rw [ProverAsm.Bus.X64.LayoutOf.StackOffsets.add64, BitVec.ofNat_add]
  ac_rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState}

/-- **A block's `kappa` at a cut**: as at the entry. -/
theorem kappa_at (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk c = true) {i : Nat} (hi : i < bs.length) :
    UsizeAt st.data.dmem (reg m0 .rsi + BitVec.ofNat 64 (40 * i + 24)) bs[i].kappa :=
  ProverAsm.Bus.X64.UsizeAt.of_eq ((pre_parts hpre).2.2.1.2.2 i hi) fun t ht => by
    rw [addr_add]
    exact mine_kept (pre_rt hpre) hS hA hc (blocks_mine hpre (by omega))

/-- **A copy leaf**: region 4 the blocks from `o` bytes into block `j`, region 5 the buffer's words from `j`, `K` of
them; the leaf stores the `K` blocks' `kappa`s there and writes nothing else. -/
theorem copy_leaf (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : DirtyOk c = true) {j K L o : Nat}
    (hjK : j + K ≤ bs.length) (ho : o ≤ 24)
    (h4 : (c.envAt k g st.data).regions[4]? = some (reg m0 .rsi + BitVec.ofNat 64 (40 * j + o), L))
    (h5 : (c.envAt k g st.data).regions[5]? = some (g 21 + BitVec.ofNat 64 (8 * j), 8 * K))
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(5, 0, 8 * K)] = true)
    (hwr : ∀ t < K, ∀ u < 8, findWrite 5 (8 * t + u) Sy.mem = some (.load 4 (40 * t + 24 - o) 8, u))
    {σ : RtState} (hbuf : BufAt rt σ0 m0 bs.length σ g st.data) (hC : Copied st.data.dmem (g 21) bs j) :
    BufAt rt σ0 m0 bs.length σ g st'.data ∧ Copied st'.data.dmem (g 21) bs (j + K) := by
  have hk64 := (pre_parts hpre).2.2.2.2.1
  obtain ⟨hra, hlive, hnb, h21⟩ := hbuf
  have hnwb := hnb.2.1
  unfold NoWrap at hnwb
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  -- a written byte is one of the buffer's words `j` to `j + K - 1`
  have hin : ∀ a, InLim (c.envAt k g st.data) [(5, 0, 8 * K)] a →
      ∃ i < 8 * K, a = g 21 + BitVec.ofNat 64 (8 * j + i) := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    rw [h5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw5 := hA.wf.noWrap 5 _ _ h5
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 21 + BitVec.ofNat 64 (8 * j)) (a := a) (n := 8 * K)
      (by simpa using h1) (by simpa using h2)
    exact ⟨i, hi, addr_add _ _ _⟩
  refine ⟨⟨hra.frame hso hk (fun a ha ho => ?_) (fun l hl i hi ha => ?_), hlive, hnb.kept hk, h21⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hin a ha
    exact (hnb.2.2 (8 * j + i) (by omega)).2 ho
  · obtain ⟨t, ht, he⟩ := hin _ ha
    refine hra.2.1.2.2.1 _ (by rw [hlive]; exact List.mem_cons_self ..) l hl i hi ?_
    rw [he]
    exact ProverAsm.Commit.X64.inRange_add _ (by omega)
  · intro i hi hij
    by_cases hlt : i < j
    · refine ProverAsm.Bus.X64.UsizeAt.of_eq (hC i hi hlt) fun t ht => hso _ fun ha => ?_
      obtain ⟨u, hu, he⟩ := hin _ ha
      rw [addr_add] at he
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    · have ht : i - j < K := by omega
      have hval : (Sym.load 4 (40 * (i - j) + 24 - o) 8).eval (c.envAt k g st.data) =
          BitVec.ofNat 64 bs[i].kappa := by
        show (c.envAt k g st.data).load 4 _ 8 = _
        refine Coarsen.load_usize h4 ?_
        show UsizeAt st.data.dmem _ _
        rw [addr_add, show 40 * j + o + (40 * (i - j) + 24 - o) = 40 * i + 24 by omega]
        exact kappa_at hpre hS hA hc hi
      have hwd := Coarsen.usize_leaf (off := 8 * (i - j)) hm h5 (by omega) (hwr _ ht)
      rw [addr_add, show 8 * j + 8 * (i - j) = 8 * i by omega, hval, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hk64 _ (List.getElem_mem hi); omega)] at hwd
      exact hwd

/-- **A loop cut's aliases**: RDX or RCX (ghost 26) `d` bytes into region 4, the words to store (region 5) at the
buffer's word ghost 24. -/
theorem loop_aliases {B : Cut2} {d : Int} {L W : Nat} (hal : B.aliases = [(.var 26, 4, d), (dstS, 5, 0)])
    (h4 : B.rs[4]? = some (22, L)) (h5 : B.rs[5]? = some (23, W)) {g' : Nat → BitVec 64} {d' : MachineData}
    (e26 : g' 26 = g' 22 + BitVec.ofInt 64 d)
    (e23 : g' 23 = BinOp.apply .add .W64 (g' 21) (BinOp.apply .mul .W64 (g' 24) (BitVec.ofNat 64 8))) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d') = (B.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  rw [hal]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [Env.base_eq (env := B.envAt k g' d') (b := g' 22) (n := L)
      (by show (B.regions g')[4]? = _; rw [Cut.regions_get, h4]; rfl)]
    exact e26
  · rw [Env.base_eq (env := B.envAt k g' d') (b := g' 23) (n := W)
      (by show (B.regions g')[5]? = _; rw [Cut.regions_get, h5]; rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e23]
    rfl

end

end

end ProverAsm.Bus.X64.LeafLayout
