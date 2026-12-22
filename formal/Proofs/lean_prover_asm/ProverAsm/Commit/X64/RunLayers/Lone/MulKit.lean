module

public import ProverAsm.Commit.X64.RunLayers.Lone.AddKit
public import ProverAsm.Field.F192Lanes

/-!
# The lone-layer closure: what the mul loop's steps share

The mul loop (twiddle `t` nonzero, in ghost `29`) takes four lanes at a time: the bottom row's
words `v` (region `14`) and the top row's `u` (region `13`). Its leaves write `u + t · v` to the top
row (`mulTopS`) and that plus `v` to the bottom row (`mulBotS`): the executor's lanes of the loop's
`vpclmulqdq`, `vpunpck{l,h}qdq`, `vpsrlq`, `vpshufb` (`shufLaneSym`), `vpaddq`, `vpsllq` and
`vpxor`s.

- `eval_mulTopS`: the top row's word is `K`'s product plus `u` (`lane_mul_tail`, `lane_spill`,
  `vecOk_shuffleBytesSym`);
- `mul_leaf`: a leaf's two chunks, word by word, in `K`;
- `Rows.bfly_step`, `Rows.mchunk`: the butterfly of `m` lanes from lane `c`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open LeanVM.Parameters ProverAsm.Field.Lanes

set_option Elab.async false

@[expose] public section

/-! ## The leaves' words -/

/-- The high word of the carry-less product of a word `v` and the twiddle in ghost `tw`. -/
def hiQ (tw : Nat) (v : Sym) : Sym := .bin .clmulhi .W64 v (.var tw)

/-- The low word of the carry-less product of a word `v` and the twiddle in ghost `tw`. -/
def loQ (tw : Nat) (v : Sym) : Sym := .bin .clmul .W64 v (.var tw)

/-- `hi · (x + 1)`, as the code computes it (`vpaddq`, `vpxor`). -/
def foldQ (tw : Nat) (v : Sym) : Sym := mkBin .xor .W64 (mkBin .add .W64 (hiQ tw v) (hiQ tw v)) (hiQ tw v)

/-- The shuffle's mask for the four words `vs`: their high words' top nibbles (`vpsrlq` by 60). -/
def nibQ (tw : Nat) (vs : Nat → Sym) : List Sym :=
  mkLanes 4 fun j => mkBin .shr .W64 (hiQ tw (vs j)) (.lit 60)

/-- `hiQ`, `loQ`, `foldQ`, `nibQ` with the lone-layer closure's twiddle, ghost `29`. -/
abbrev hiV (v : Sym) : Sym := hiQ 29 v
abbrev loV (v : Sym) : Sym := loQ 29 v
abbrev foldV (v : Sym) : Sym := foldQ 29 v
abbrev nibV (vs : Nat → Sym) : List Sym := nibQ 29 vs

/-- The bottom row's words in a four-lane leaf (region `14`). -/
def v14 (t : Nat) : Sym := .load 14 (8 * t) 8

/-- The bottom row's tail's words in the frame's buffer at offset `72` (region `4`). -/
def v72 (t : Nat) : Sym := .load 4 (72 + 8 * t) 8

/-- **The top row's word `t`** after a four-lane leaf: `lo ^ u ^ (spill ^ fold << 3) ^ fold`. -/
def mulTopS (t : Nat) : Sym :=
  mkBin .xor .W64 (mkBin .xor .W64 (loV (v14 t)) (.load 13 (8 * t) 8))
    (mkBin .xor .W64 (mkBin .xor .W64 (shufLaneSym tabL (nibV v14) t)
      (mkBin .shl .W64 (foldV (v14 t)) (.lit 3))) (foldV (v14 t)))

/-- **The bottom row's word `t`** after a leaf: the top row's plus the bottom row's. -/
def mulBotS (t : Nat) : Sym := mkBin .xor .W64 (mulTopS t) (.load 14 (8 * t) 8)

/-- **The top row's tail's word `t`** after the tail's product (`c180`), the top row's word in ghost
`56 + t`: `lo ^ u ^ spill ^ fold << 3 ^ fold`. -/
def tailTopS (t : Nat) : Sym :=
  mkBin .xor .W64 (mkBin .xor .W64 (mkBin .xor .W64 (mkBin .xor .W64 (loV (v72 t)) (.var (56 + t)))
    (shufLaneSym tabL (nibV v72) t)) (mkBin .shl .W64 (foldV (v72 t)) (.lit 3))) (foldV (v72 t))

theorem add_self64 (x : BitVec 64) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_two]

theorem clmul64 (x y : BitVec 64) : BinOp.apply .clmul .W64 x y = pl x y := by
  simp [BinOp.apply, pl]

theorem clmulhi64 (x y : BitVec 64) : BinOp.apply .clmulhi .W64 x y = ph x y := by
  simp [BinOp.apply, ph]

/-- A lane's top nibble, below 16. -/
theorem shr60_lt (x : BitVec 64) : (x >>> 60).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (by norm_num))

section
variable [Kraken.Labels] {E : Env}

theorem eval_nib {tw : Nat} {vs : Nat → Sym} {j : Nat} (hj : j < 4) :
    (vlaneAt (nibQ tw vs) j).eval E = ph ((vs j).eval E) (E.vars tw) >>> 60 := by
  simp only [nibQ, vlaneAt_mkLanes, hj, ↓reduceIte, eval_mkBin]
  rw [show (Sym.lit 60).eval E = BitVec.ofNat 64 60 from rfl, shr64 _ 60 (by decide),
    show (hiQ tw (vs j)).eval E = BinOp.apply .clmulhi .W64 ((vs j).eval E) (E.vars tw) from rfl,
    clmulhi64]

/-- **The shuffle's lane `t`** is `spill` of the high word's top nibble. -/
theorem eval_shuf {tw : Nat} {vs : Nat → Sym} {t : Nat} (ht : t < 4) :
    (shufLaneSym tabL (nibQ tw vs) t).eval E = spill (ph ((vs t).eval E) (E.vars tw) >>> 60) := by
  have hX := vecOk_ofInt (env := E) (k := 256) (by decide) tabL
  have hM := vecOk_ofInt (env := E) (k := 256) (by decide) (nibQ tw vs)
  have hS := vecOk_shuffleBytesSym (w := .W256) hX hM
  have h1 := hS t (by show 64 * t < 256; omega)
  simp only [vlaneAt_mkLanes, show t < vlanes .W256 from ht, ↓reduceIte] at h1
  have hx : ∀ j < 4, lane64 (BitVec.ofInt 256 (lanesNat E tabL : Int)) j =
      BitVec.ofNat 64 (tabN4.getD j 0) := fun j hj => by
    rw [hX j (by omega)]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hm : lane64 (BitVec.ofInt 256 (lanesNat E (nibQ tw vs) : Int)) t =
      ph ((vs t).eval E) (E.vars tw) >>> 60 := by
    rw [hM t (by omega), eval_nib ht]
  rw [← h1, lane_spill hx ht (by rw [hm]; exact shr60_lt _), hm]

/-- The code's reduction of a word `v` times the twiddle, `lo ^ spill ^ fold << 3 ^ fold`. -/
theorem eval_red {tw : Nat} {vs : Nat → Sym} {t : Nat} (ht : t < 4) :
    (loQ tw (vs t)).eval E ^^^ (shufLaneSym tabL (nibQ tw vs) t).eval E ^^^
        ((foldQ tw (vs t)).eval E <<< 3) ^^^ (foldQ tw (vs t)).eval E =
      (K.ofLane (UInt64.ofBitVec ((vs t).eval E)) *
        K.ofLane (UInt64.ofBitVec (E.vars tw))).lane.toBitVec := by
  rw [← lane_mul_tail, eval_shuf ht]
  simp only [foldQ, hiQ, loQ, eval_mkBin, Sym.eval, xor64, add64, clmul64, clmulhi64,
    add_self64, tailLow, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

/-- **The top row's word `t` after a leaf**: the twiddle times the bottom row's word, plus the top
row's. -/
theorem eval_mulTopS {t : Nat} (ht : t < 4) :
    (mulTopS t).eval E = (K.ofLane (UInt64.ofBitVec (E.load 14 (8 * t) 8)) *
      K.ofLane (UInt64.ofBitVec (E.vars 29))).lane.toBitVec ^^^ E.load 13 (8 * t) 8 := by
  have hr := eval_red (E := E) (tw := 29) (vs := v14) ht
  rw [show (v14 t).eval E = E.load 14 (8 * t) 8 from rfl] at hr
  rw [← hr]
  simp only [mulTopS, eval_mkBin, xor64]
  rw [show (Sym.lit 3).eval E = BitVec.ofNat 64 3 from rfl, shl64 _ 3 (by decide)]
  show _ = _ ^^^ (Sym.load 13 (8 * t) 8).eval E
  ac_rfl

/-- **The top row's tail's word `t` after the tail's product**: the twiddle times the bottom row's
word in the buffer, plus the top row's word (ghost `56 + t`). -/
theorem eval_tailTopS {t : Nat} (ht : t < 4) :
    (tailTopS t).eval E = (K.ofLane (UInt64.ofBitVec (E.load 4 (72 + 8 * t) 8)) *
      K.ofLane (UInt64.ofBitVec (E.vars 29))).lane.toBitVec ^^^ E.vars (56 + t) := by
  have hr := eval_red (E := E) (tw := 29) (vs := v72) ht
  rw [show (v72 t).eval E = E.load 4 (72 + 8 * t) 8 from rfl] at hr
  rw [← hr]
  simp only [tailTopS, eval_mkBin, xor64]
  rw [show (Sym.lit 3).eval E = BitVec.ofNat 64 3 from rfl, shl64 _ 3 (by decide)]
  show _ = _ ^^^ (Sym.var (56 + t)).eval E
  ac_rfl

theorem eval_mulBotS (t : Nat) :
    (mulBotS t).eval E = (mulTopS t).eval E ^^^ E.load 14 (8 * t) 8 := by
  simp only [mulBotS, eval_mkBin]
  rw [xor64]
  rfl

end

/-! ## A leaf's two chunks -/

/-- A word whose bytes a leaf writes as a value's. -/
theorem word_write [Kraken.Labels] {env : Env} {Sy : SState} {d' : MachineData}
    (hm : Match env Sy d') {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n))
    {o : Nat} (hn : o + 8 ≤ n) {s : Sym} (hw : ∀ u < 8, findWrite r (o + u) Sy.mem = some (s, u)) :
    wordOf d'.dmem (b + BitVec.ofNat 64 o) 8 = (s.eval env).toNat := by
  have hby := hm.bytesAt_write hr (o := o) (n := 8) hn hw
  exact wordOf_byteOf fun u hu => by
    have := hby u (by simp; omega)
    simp only [List.getElem_map, List.getElem_range] at this
    exact this

/-- A word of memory as `K`, from its load. -/
theorem kAt_load [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : env.regions[r]? = some (b, n)) (o : Nat) :
    K.ofLane (UInt64.ofBitVec (env.load r o 8)) = kAt env.mem0 (b + BitVec.ofNat 64 o) := by
  rw [load_eq, Env.base_eq hr]
  rfl

/-- **A mul leaf's chunks**, word `t`: the top row's `u + t · v`, the bottom row's that plus `v`,
with `u`, `v` the words before and `t` the twiddle (ghost `29`). -/
theorem mul_leaf [Kraken.Labels] {env : Env} {Sy : SState} {d' : MachineData}
    (hm : Match env Sy d') {b13 b14 : BitVec 64} {n13 n14 : Nat}
    (h13 : env.regions[13]? = some (b13, n13)) (h14 : env.regions[14]? = some (b14, n14))
    (hn13 : 32 ≤ n13) (hn14 : 32 ≤ n14)
    (htop : ∀ t < 4, ∀ u < 8, findWrite 13 (8 * t + u) Sy.mem = some (mulTopS t, u))
    (hbot : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) Sy.mem = some (mulBotS t, u)) {t : Nat}
    (ht : t < 4) :
    kAt d'.dmem (b13 + BitVec.ofNat 64 (8 * t)) = kAt env.mem0 (b13 + BitVec.ofNat 64 (8 * t)) +
        K.ofLane (UInt64.ofBitVec (env.vars 29)) * kAt env.mem0 (b14 + BitVec.ofNat 64 (8 * t)) ∧
      kAt d'.dmem (b14 + BitVec.ofNat 64 (8 * t)) = kAt d'.dmem (b13 + BitVec.ofNat 64 (8 * t)) +
        kAt env.mem0 (b14 + BitVec.ofNat 64 (8 * t)) := by
  have wt := word_write hm h13 (o := 8 * t) (by omega) (htop t ht)
  have wb := word_write hm h14 (o := 8 * t) (by omega) (hbot t ht)
  have kv := kAt_load (env := env) h14 (8 * t)
  have ku := kAt_load (env := env) h13 (8 * t)
  have et : kAt d'.dmem (b13 + BitVec.ofNat 64 (8 * t)) = K.ofBitVec ((mulTopS t).eval env) := by
    unfold kAt
    rw [wt]
    exact K.ext (by simp [K.toBitVec_ofLane])
  refine ⟨?_, ?_⟩
  · rw [et, eval_mulTopS ht, ← kv, ← ku, mul_comm]
    exact K.ext (BitVec.xor_comm _ _)
  · have eb : kAt d'.dmem (b14 + BitVec.ofNat 64 (8 * t)) = K.ofBitVec ((mulBotS t).eval env) := by
      unfold kAt
      rw [wb]
      exact K.ext (by simp [K.toBitVec_ofLane])
    rw [eb, et, eval_mulBotS, ← kv]
    rfl

/-! ## The mul loop's step on the block -/

/-- **The butterfly of `m` lanes**: with the top row's words `c … c + m - 1` of row pair `j` now
`u + t · v` and the bottom row's that plus `v`, the rest of the block as it was, `c + m` lanes are
done. -/
theorem Rows.bfly_step {a : LoneArgs} {d0 d d' : DataMem} {j c m : Nat} (h : Rows a d0 d j c)
    (hj : j < a.half)
    (htop : ∀ l, c ≤ l → l < c + m →
      blkAt a d' j l = blkAt a d j l + a.tw * blkAt a d (a.half + j) l)
    (hbot : ∀ l, c ≤ l → l < c + m →
      blkAt a d' (a.half + j) l = blkAt a d' j l + blkAt a d (a.half + j) l)
    (hrest : ∀ r < 2 * a.half, ∀ l < a.n, ¬((r = j ∨ r = a.half + j) ∧ c ≤ l ∧ l < c + m) →
      blkAt a d' r l = blkAt a d r l) :
    Rows a d0 d' j (c + m) := by
  intro r hr l hl
  by_cases hin : r = j ∧ c ≤ l ∧ l < c + m
  · obtain ⟨rfl, h1, h2⟩ := hin
    have hnd : ¬Done r c r l := by unfold Done; omega
    obtain ⟨hu, hv⟩ := (h r hr l hl).2 hnd
    have e1 : blkAt a d' r l = (bfly a.tw (inAt a d0 r l) (inAt a d0 (a.half + r) l)).1 := by
      rw [htop l h1 h2, hu, hv, bfly_fst]
    refine ⟨fun _ => ⟨e1, ?_⟩, fun hd => absurd (.inr ⟨rfl, h2⟩) hd⟩
    rw [hbot l h1 h2, e1, hv, bfly_snd, bfly_fst]
  · have htp : blkAt a d' r l = blkAt a d r l :=
      hrest r (by omega) l hl fun ⟨h1, h2⟩ => hin ⟨by omega, h2⟩
    have hbt : blkAt a d' (a.half + r) l = blkAt a d (a.half + r) l :=
      hrest (a.half + r) (by omega) l hl fun ⟨h1, h2⟩ => hin ⟨by omega, h2⟩
    have hd : Done j (c + m) r l ↔ Done j c r l := by
      unfold Done
      constructor
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
    rw [htp, hbt, hd]
    exact h r hr l hl

/-- **The mul loop's step on four lanes**: a leaf that writes `mulTopS` to row pair `j`'s top row
from lane `c` (region `13`) and `mulBotS` to its bottom row's (region `14`), writing nothing else of the
block, is `c + 4` lanes done. -/
theorem Rows.mchunk [Kraken.Labels] {a : LoneArgs} {d0 : DataMem} {env : Env} {Sy : SState}
    {d' : MachineData} (hm : Match env Sy d') (hwf : env.WFRo) {j c n13 n14 : Nat}
    (h : Rows a d0 env.mem0 j c) (htw : K.ofLane (UInt64.ofBitVec (env.vars 29)) = a.tw)
    (hj : j < a.half) (hcm : c + 4 ≤ a.n)
    (hnw : a.blk.toNat + 8 * a.be ≤ 2 ^ 64) (hbe : a.be = 2 * (a.n * a.half))
    (h13 : env.regions[13]? = some (a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)), n13))
    (h14 : env.regions[14]? = some (a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)), n14))
    (hn13 : 32 ≤ n13) (hn14 : 32 ≤ n14)
    (htop : ∀ t < 4, ∀ u < 8, findWrite 13 (8 * t + u) Sy.mem = some (mulTopS t, u))
    (hbot : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) Sy.mem = some (mulBotS t, u))
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin Sy lim = true)
    (hl : ∀ x, InLim env lim x → InLim env [(13, 0, 32), (14, 0, 32)] x ∨
      ¬InRange a.blk (8 * a.be) x) :
    Rows a d0 d'.dmem j (c + 4) := by
  have hrow := Nat.mul_le_mul_right a.n (show a.half + j + 1 ≤ 2 * a.half by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hrow
  have hjr := Nat.mul_le_mul_right a.n (show j + 1 ≤ 2 * a.half by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hjr
  have e : ∀ q l, c ≤ l → a.blk + BitVec.ofNat 64 (8 * (q * a.n + l)) =
      a.blk + BitVec.ofNat 64 (8 * (q * a.n + c)) + BitVec.ofNat 64 (8 * (l - c)) := fun q l hl => by
    rw [addr_add]; congr 2; omega
  have hml := fun l (h1 : c ≤ l) (h2 : l < c + 4) =>
    mul_leaf hm h13 h14 hn13 hn14 htop hbot (t := l - c) (by omega)
  refine Rows.bfly_step h hj (fun l h1 h2 => ?_) (fun l h1 h2 => ?_) (fun r hr l hl' hn => ?_)
  · unfold blkAt
    rw [e j l h1, e (a.half + j) l h1, (hml l h1 h2).1, htw]
  · unfold blkAt
    rw [e j l h1, e (a.half + j) l h1, (hml l h1 h2).2]
  · have hrl := Nat.mul_le_mul_right a.n (show r + 1 ≤ 2 * a.half by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hrl
    unfold blkAt kAt
    congr 2
    refine wordOf_congr fun i hi => hm.sameOutside_within hwf hlim _ fun hx => ?_
    have ex1 : (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))).toNat =
        a.blk.toNat + 8 * (r * a.n + l) := toNat_add_ofNat _ _ (by omega)
    have ex : (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l)) + BitVec.ofNat 64 i).toNat =
        a.blk.toNat + 8 * (r * a.n + l) + i := by
      rw [toNat_add_ofNat _ _ (by omega), ex1]
    rcases hl _ hx with hx | hx
    · obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [h13] at hb
        cases hb
        dsimp only at hlo hhi
        have eb : (a.blk + BitVec.ofNat 64 (8 * (j * a.n + c))).toNat =
            a.blk.toNat + 8 * (j * a.n + c) := toNat_add_ofNat _ _ (by omega)
        have hx' := word_apart (q := j) hl' hcm (fun ⟨h1, h2⟩ => hn ⟨.inl h1, h2⟩)
        rw [eb, ex] at hlo hhi
        omega
      · rw [h14] at hb
        cases hb
        dsimp only at hlo hhi
        have eb : (a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c))).toNat =
            a.blk.toNat + 8 * ((a.half + j) * a.n + c) := toNat_add_ofNat _ _ (by omega)
        have hx' := word_apart (q := a.half + j) hl' hcm (fun ⟨h1, h2⟩ => hn ⟨.inr h1, h2⟩)
        rw [eb, ex] at hlo hhi
        omega
    · rw [inRange_iff hnw, ex] at hx
      exact hx ⟨by omega, by omega⟩

end

end ProverAsm.Commit.X64.RunLayers.Lone
