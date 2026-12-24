module

public import ProverX64V3Clmul.Mle.FoldLadder.Contract
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverX64V3Clmul.Pool.GPowers.Task

/-!
# What `fold_ladder`'s proof reads off its walks, its words and its model (x86-64)

- Vector registers by the walks' lanes (`lane_of_laneIs`, `xmm_of_lanes`, `xmm_kept`).
- The model: `fold_ladder`'s pass after `i` pairs (`partPass`), one step more per pair
  (`partPass_succ`); `interp` as the site computes it (`interp_site`).
- The table in memory (`BufAt`), after a store of one entry (`BufAt.store`); an element's words
  where memory agrees (`EAt.of_agree`).
- `R10` and `R11` (`evenDown_toNat`), `len >> 1`, the coordinate's operands.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt get_xmm)
open ProverAsm.FieldE (F192 pair)

@[expose] public section

/-- The table `c`'s first `len` entries, from `b`, 24 bytes each. -/
def BufAt (d : DataMem) (b : BitVec 64) (len : Nat) (c : ProverAsm.Mle.Buf E) : Prop :=
  ∀ x < len, EAt d (b + BitVec.ofNat 64 (24 * x)) (c x)

/-- `fold_ladder`'s pass for the coordinate `p` after its first `i` pairs. -/
def partPass (p : E) (c : ProverAsm.Mle.Buf E) (i : Nat) : ProverAsm.Mle.Buf E :=
  fun x ↦ if x < i then ProverAsm.Mle.interp (c (2 * x)) (c (2 * x + 1)) p else c x

/-- The coordinate's operands of `x86_64::karatsuba`: `[p₀, p₁]`, `[p₂, p₀ ⊕ p₁]`, `[p₀ ⊕ p₂, p₁ ⊕ p₂]`. -/
def Coord (z : RegZmms) (p : F192) : Prop :=
  z.get (AvxReg.xmm .mm1) = pair p.c0 p.c1 ∧ z.get (AvxReg.xmm .mm2) = pair p.c2 (p.c1 ^^^ p.c0) ∧
    z.get (AvxReg.xmm .mm3) = pair (p.c2 ^^^ p.c0) (p.c2 ^^^ p.c1)

end

public section

/-! ## Vector registers -/

theorem lane_of_laneIs [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : RegMm} {j : Nat} {v : Sym} (h : laneIs S r j v = true) (hj : j < 8) :
    lane64 (m.zmms.get512 r) j = v.eval env := by
  unfold laneIs at h
  split at h
  · rename_i ls hls
    rw [hm.vregs r ls hls j (by change 64 * j < 512; omega), eq_of_beq h]
  · cases h

theorem xmm_of_lanes [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : RegMm} {v0 v1 : Sym} (h0 : laneIs S r 0 v0 = true) (h1 : laneIs S r 1 v1 = true) :
    m.zmms.get (AvxReg.xmm r) = pair (v0.eval env) (v1.eval env) := by
  rw [get_xmm, lane_of_laneIs hm h0 (by decide), lane_of_laneIs hm h1 (by decide)]

/-- A vector register whose two low lanes a walk keeps is as it was. -/
theorem xmm_kept [Kraken.Labels] {env : Env} {S : SState} {m m' : MachineData} (hm : Match env S m')
    {rs : List RegMm} (h : lanesKept S rs = true) {r : RegMm} (hr : r ∈ rs)
    (hz : env.zmms r = m.zmms.get512 r) :
    m'.zmms.get (AvxReg.xmm r) = m.zmms.get (AvxReg.xmm r) := by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true] at this
  rw [xmm_of_lanes hm this.1 this.2, get_xmm m.zmms r]
  simp only [Sym.eval, hz]

/-! ## The model -/

theorem partPass_zero (p : E) (c : ProverAsm.Mle.Buf E) : partPass p c 0 = c := by
  funext x
  simp [partPass]

theorem partPass_eq (p : E) (c : ProverAsm.Mle.Buf E) (h : Nat) :
    partPass p c h = ProverAsm.Mle.ladderPass p h c := by
  rw [ProverAsm.Mle.ladderPass, ProverAsm.Mle.ladderPass_partial]
  rfl

/-- **One pair more**: entry `i` becomes the pair's interpolation, which reads entries `2i` and
`2i + 1`, not yet written. -/
theorem partPass_succ (p : E) (c : ProverAsm.Mle.Buf E) (i : Nat) :
    Function.update (partPass p c i) i (ProverAsm.Mle.interp (partPass p c i (2 * i))
      (partPass p c i (2 * i + 1)) p) = partPass p c (i + 1) := by
  have h1 : partPass p c i (2 * i) = c (2 * i) := by simp [partPass]; omega
  have h2 : partPass p c i (2 * i + 1) = c (2 * i + 1) := by simp [partPass]; omega
  rw [h1, h2]
  funext x
  simp only [Function.update_apply, partPass]
  split_ifs <;> first | omega | rfl | (subst_vars; rfl)

theorem foldLadder_cons (c : ProverAsm.Mle.Buf E) (L : Nat) (p : E) (ps : List E) :
    ProverAsm.Mle.foldLadder c L (p :: ps) =
      ProverAsm.Mle.foldLadder (ProverAsm.Mle.ladderPass p (L / 2) c) (L / 2) ps := rfl

theorem ladderPass_zero (p : E) (c : ProverAsm.Mle.Buf E) : ProverAsm.Mle.ladderPass p 0 c = c := rfl

/-- `lo + p · (lo + hi)` is `interp lo hi p`. -/
theorem interp_site (lo hi p : E) : lo + p * (lo + hi) = ProverAsm.Mle.interp lo hi p := by
  rw [ProverAsm.Mle.interp, ProverAsm.Mle.mulE_eq]

/-- The sum's limbs as the site's operands hold them. -/
theorem toE_sum (lo hi : F192) :
    F192.toE ⟨lo.c0 ^^^ hi.c0, lo.c1 ^^^ hi.c1, hi.c2 ^^^ lo.c2⟩ = lo.toE + hi.toE := by
  simp only [F192.toE, ProverAsm.FieldE.kOf_xor]
  refine E.ext_c ?_ ?_ ?_ <;> simp only [E.add_def]
  exact add_comm _ _

/-! ## Words -/

/-- An element's words where memory agrees on its 24 bytes. -/
theorem EAt.of_agree {d d' : DataMem} {a : BitVec 64} {e : E} (h : EAt d a e)
    (hs : ∀ j < 24, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) :
    EAt d' a e := by
  refine ⟨WordAt.of_agree h.1 fun j hj ↦ hs j (by omega), WordAt.of_agree h.2.1 fun j hj ↦ ?_,
    WordAt.of_agree h.2.2 fun j hj ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact hs _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    exact hs _ (by omega)

/-- **The table after a store of entry `i`**: entry `i` the stored element, the others as they were,
memory the same outside entry `i`'s 24 bytes. -/
theorem BufAt.store {d d' : DataMem} {b : BitVec 64} {len : Nat} {c : ProverAsm.Mle.Buf E} {i : Nat}
    {e : E} (hnw : b.toNat + 24 * len ≤ 2 ^ 64) (hi : i < len) (hb : BufAt d b len c)
    (hnew : EAt d' (b + BitVec.ofNat 64 (24 * i)) e)
    (hs : ∀ a, ¬ InRange (b + BitVec.ofNat 64 (24 * i)) 24 a → d'.get? a = d.get? a) :
    BufAt d' b len (Function.update c i e) := by
  intro x hx
  by_cases hxi : x = i
  · subst hxi
    rw [Function.update_self]
    exact hnew
  · rw [Function.update_of_ne hxi]
    refine EAt.of_agree (hb x hx) fun j hj ↦ hs _ ?_
    have hbi : (b + BitVec.ofNat 64 (24 * i)).toNat = b.toNat + 24 * i :=
      Sym.toNat_add_ofNat _ _ (by omega)
    rw [Runtime.inRange_iff (by omega), hbi, addr_add, Sym.toNat_add_ofNat _ _ (by omega)]
    omega

/-- An element's limbs at byte `o` of region `q`, as the environment's loads read them. -/
theorem EAt.loadsAt [Kraken.Labels] {env : Env} {q o : Nat} {e : E}
    (h : EAt env.mem0 (env.base q + BitVec.ofNat 64 o) e) :
    env.load q o 8 = (ProverAsm.Mle.F192.ofE e).c0 ∧ env.load q (o + 8) 8 = (ProverAsm.Mle.F192.ofE e).c1 ∧
      env.load q (o + 16) 8 = (ProverAsm.Mle.F192.ofE e).c2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [EqEval.load_of_wordAt' h.1, EqEval.ofNat_toNat_eq]
  · rw [EqEval.load_of_wordAt' (by rw [← addr_add]; exact h.2.1), EqEval.ofNat_toNat_eq]
  · rw [EqEval.load_of_wordAt' (by rw [← addr_add]; exact h.2.2), EqEval.ofNat_toNat_eq]

/-- **Three stores of a block as an element's words**: the block's writes to region `r` (24 bytes
at `b`) give its limb `j` as `v j`. -/
theorem eAt_of_writes [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, 24)) {v : Nat → Sym}
    (hf : ∀ j < 3, ∀ t < 8, findWrite r (8 * j + t) S.mem = some (v j, t)) :
    EAt m.dmem b (F192.toE ⟨(v 0).eval env, (v 1).eval env, (v 2).eval env⟩) := by
  have hword : ∀ j < 3, WordAt m.dmem (b + BitVec.ofNat 64 (8 * j)) 8 ((v j).eval env).toNat :=
    fun j hj ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun t ht ↦ by
      simp only [List.length_map, List.length_range] at ht
      rw [addr_add, hm.mem r b 24 hb _ (by omega), memByte, hf j hj t ht]
      simp [ProverX64V3Clmul.Pool.GPowers.symByteOf_eq]
  simp only [EAt, EqEval.ofE_toE]
  exact ⟨by simpa using hword 0 (by decide), by simpa using hword 1 (by decide),
    by simpa using hword 2 (by decide)⟩

/-! ## Addresses -/

/-- A sub-range of a range apart from another is apart from it. -/
theorem apart_sub {a b b' : BitVec 64} {n m m' : Nat} (h : Apart a n b m) (h1 : b.toNat ≤ b'.toNat)
    (h2 : b'.toNat + m' ≤ b.toNat + m) : Apart a n b' m' := by
  unfold Apart at *
  omega

theorem apart_shrink {a b : BitVec 64} {n n' m : Nat} (h : Apart a n b m) (hn : n' ≤ n) :
    Apart a n' b m := by
  unfold Apart at *
  omega

/-- Byte `j` of a range is in none of the bytes of a range apart from it. -/
theorem notIn_of_apart {a b : BitVec 64} {na nb j : Nat} (ha : NoWrap a na) (hb : NoWrap b nb)
    (hap : Apart a na b nb) (hj : j < na) : ¬ InRange b nb (a + BitVec.ofNat 64 j) :=
  KeccakGkr.not_inRange_of_apart' ha hb hap (KeccakGkr.DropSkipBlock.inRange_of_add ha hj)

/-- A byte of a sub-range is a byte of the range. -/
theorem inRange_of_sub {b a : BitVec 64} {o m N : Nat} (hnw : b.toNat + N ≤ 2 ^ 64) (hle : o + m ≤ N)
    (hm : 0 < m) (h : InRange (b + BitVec.ofNat 64 o) m a) : InRange b N a := by
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  rw [Runtime.inRange_iff (by omega), hb] at h
  rw [Runtime.inRange_iff hnw]
  omega

/-- **A byte off a block's only written region** is not written: every write in region `r`, of
`sz` bytes at `b`, within it. -/
theorem not_written [Kraken.Labels] {env : Env} {S : SState} {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hnw : b.toNat + sz ≤ 2 ^ 64)
    (hw : ∀ w ∈ S.mem, w.r = r ∧ w.off + w.n ≤ sz) {a : BitVec 64} (ha : ¬ InRange b sz a) :
    ¬ Written env S a := by
  rintro ⟨w, hwm, b', sz', hb', h1, h2⟩
  obtain ⟨hr, hn⟩ := hw w hwm
  rw [hr, hb] at hb'
  cases hb'
  rw [Runtime.inRange_iff hnw] at ha
  omega

/-! ## Registers -/

/-- `x & !1`, the evens below `x`. -/
theorem evenDown_toNat (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551614).toNat = 2 * (x.toNat / 2) := by
  have e : x &&& BitVec.ofNat 64 18446744073709551614 = (x >>> 1) <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [show BitVec.ofNat 64 18446744073709551614 = BitVec.allOnes 64 <<< 1 by decide]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_ushiftRight]
    by_cases h0 : i < 1
    · simp [h0]
    · simp only [h0, decide_false, Bool.not_false, Bool.true_and, hi, decide_true]
      rw [show 1 + (i - 1) = i by omega]
      simp [show i - 1 < 64 by omega]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (by rw [Nat.pow_one]; exact Nat.div_mul_le_self _ _)
      x.isLt)]
  rw [Nat.pow_one, Nat.mul_comm]

/-- `x >> 1`. -/
theorem shr_one (L : Nat) (h : L < 2 ^ 64) :
    BitVec.ofNat 64 L >>> (1 : Nat) = BitVec.ofNat 64 (L / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) h)]

end

end ProverX64V3Clmul.Mle.FoldLadder
