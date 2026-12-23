module

public import ProverX64V3Clmul.BitFold.Zero
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import ProverX64V3Clmul.BitFold.Cuts

/-!
# `BitFold::new`, x86v3clmul: the values of the subset-sum loop

The loop's step at entry `v` (ghost 40) writes every 8-byte slot of the stack table's first 256
entries as `slotSym k q`: word `q` of entry `k` is `newW q` when `v = k` and its old value otherwise.
`newW q` is the `xor` of word `q` of weight `tz v` (region 5) and of entry `v & (v - 1)`
(`tzIdx`, `lowIdx`).

- `toBytes_get`: byte `t` of an `E` word is byte `t % 8` of its limb `t / 8` (`eWord`);
- `load_of_bytes`: a load of eight bytes that hold a value's bytes is the value;
- `tz_eval`, `low_eval`: the loop's indices are the model's `trailingZeros` and `v ^^^ 2 ^ tz`;
- `stabEntry_succ`: one step of the loop is one more entry of the model's table.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open LeanVM.Parameters

@[expose] public section

/-- Limb `q` of an `E` word, as a 64-bit value. -/
def eWord (x : E) (q : Nat) : BitVec 64 := (limbOf x q).lane.toBitVec

/-- `24 tz(v)`, the offset of weight `tz v` in region 5. -/
def tzIdx : Sym := .bin .mul .W64 (x3 tzSym) (.lit 8)

/-- `24 (v & (v - 1))`, the offset of entry `v & (v - 1)` past the stack table's start. -/
def lowIdx : Sym := .bin .mul .W64 (x3 lowSym) (.lit 8)

/-- Word `q` of entry `v`: word `q` of weight `tz v` `xor` word `q` of entry `v & (v - 1)`. -/
def newW (q : Nat) : Sym := .bin .xor .W64 (.loadx 5 (8 * q) tzIdx 8) (.loadx 0 (184 + 8 * q) lowIdx 8)

/-- Slot `q` of entry `k` after a step of the loop. -/
def slotSym (k q : Nat) : Sym :=
  .ite (.cmp .eq .W64 (.var 40) (.lit k)) (newW q) (.load 0 (184 + 24 * k + 8 * q) 8)

/-- The value of `tzIdx` at `v`. -/
def tzVal (v : BitVec 64) : BitVec 64 :=
  BinOp.apply .mul .W64 (BinOp.apply .add .W64 (UnOp.apply .ctz .W64 v)
    (BinOp.apply .mul .W64 (UnOp.apply .ctz .W64 v) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)

/-- The value of `lowIdx` at `v`. -/
def lowVal (v : BitVec 64) : BitVec 64 :=
  let l := BinOp.apply .and .W64 v (BinOp.apply .sub .W64 v (BitVec.ofNat 64 1))
  BinOp.apply .mul .W64 (BinOp.apply .add .W64 l (BinOp.apply .mul .W64 l (BitVec.ofNat 64 2)))
    (BitVec.ofNat 64 8)

/-- The value of `x3 tzSym`. -/
def tz3Val (v : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (UnOp.apply .ctz .W64 v)
    (BinOp.apply .mul .W64 (UnOp.apply .ctz .W64 v) (BitVec.ofNat 64 2))

/-- The value of `x3 lowSym`. -/
def low3Val (v : BitVec 64) : BitVec 64 :=
  let l := BinOp.apply .and .W64 v (BinOp.apply .sub .W64 v (BitVec.ofNat 64 1))
  BinOp.apply .add .W64 l (BinOp.apply .mul .W64 l (BitVec.ofNat 64 2))

end

public section

/-- The loop's indices at each entry `v` of `1` to `255`: the model's. -/
theorem idx_table : ∀ v < 256, v ≠ 0 →
    (tzVal (BitVec.ofNat 64 v)).toNat = 24 * trailingZeros v ∧
      (lowVal (BitVec.ofNat 64 v)).toNat = 24 * (v ^^^ 2 ^ trailingZeros v) ∧
      (tz3Val (BitVec.ofNat 64 v)).toNat < 22 ∧ (low3Val (BitVec.ofNat 64 v)).toNat < 763 ∧
      trailingZeros v < 8 ∧ v ^^^ 2 ^ trailingZeros v < v := by
  heavy_decide

theorem eval_tzIdx [Kraken.Labels] (env : Env) : tzIdx.eval env = tzVal (env.vars 40) := rfl

theorem eval_lowIdx [Kraken.Labels] (env : Env) : lowIdx.eval env = lowVal (env.vars 40) := rfl

theorem eval_tz3 [Kraken.Labels] (env : Env) : (x3 tzSym).eval env = tz3Val (env.vars 40) := rfl

theorem eval_low3 [Kraken.Labels] (env : Env) : (x3 lowSym).eval env = low3Val (env.vars 40) := rfl

/-- A word's bytes are its `byteOf`s. -/
theorem wordBytes_eq (w : UInt64) :
    LeanVM.Protocol.KeccakHash.wordBytes w = (List.range 8).map (Sym.byteOf w.toBitVec) := by
  apply List.ext_getElem (by simp [LeanVM.Protocol.KeccakHash.wordBytes])
  intro i h1 h2
  have hi : i < 8 := by simpa using h2
  simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range, Sym.byteOf]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, show 8 * i % 2 ^ 64 % 64 = 8 * i by omega]
  rfl

/-- An `E` word's bytes: byte `t` is byte `t % 8` of limb `t / 8`. -/
theorem toBytes_eq (x : E) :
    E.toBytes x = (List.range 24).map fun t ↦ Sym.byteOf (eWord x (t / 8)) (t % 8) := by
  simp only [E.toBytes, K.toBytes, wordBytes_eq, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, eWord, limbOf, E.limb]
  rfl

theorem toBytes_length (x : E) : (E.toBytes x).length = 24 := by
  simp [toBytes_eq]

theorem toBytes_get (x : E) {t : Nat} (ht : t < (E.toBytes x).length) :
    (E.toBytes x)[t] = Sym.byteOf (eWord x (t / 8)) (t % 8) := by
  simp only [toBytes_eq, List.getElem_map, List.getElem_range]

theorem eWord_add (x y : E) (q : Nat) : eWord (x + y) q = eWord x q ^^^ eWord y q := by
  rw [eWord, eWord, eWord, limbOf_add]
  rfl

theorem eWord_zero (q : Nat) : eWord 0 q = 0 := by
  match q with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- **A load of a value's bytes is the value.** -/
theorem load_of_bytes [Kraken.Labels] {env : Env} {r o : Nat} {x : BitVec 64}
    (h : ∀ i < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i)) :
    env.load r o 8 = x := by
  unfold Env.load
  have hl : (List.range 8).map (fun i ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) =
      (List.range 8).map fun i ↦ Sym.byteOf x (0 + i) :=
    List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi), Nat.zero_add]; rfl
  rw [hl, ofBytes_byteOf]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have := x.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, show 8 * 8 = 64 from rfl] at *
  rw [Nat.mod_eq_of_lt this]
  omega

/-- **One step of the subset-sum loop**: entry `v` becomes the subset sum of `v`, the others stay. -/
theorem stabEntry_succ (c : Call) (j : Nat) {v k : Nat} (hv0 : v ≠ 0) (hv : v < 256) (q : Nat) :
    eWord (stabEntry c j (v + 1) k) q =
      if v = k then eWord (wj c j (trailingZeros v)) q ^^^
        eWord (stabEntry c j v (v ^^^ 2 ^ trailingZeros v)) q
      else eWord (stabEntry c j v k) q := by
  obtain ⟨-, -, -, -, -, hlt⟩ := idx_table v hv hv0
  by_cases hk : v = k
  · subst hk
    simp only [ite_true, stabEntry, Nat.lt_succ_self, hlt]
    rw [subsetSum_clear _ hv0 hv, eWord_add, BitVec.xor_comm]
  · simp only [hk, ite_false, stabEntry]
    by_cases hkv : k < v
    · simp [hkv, show k < v + 1 by omega]
    · simp [hkv, show ¬k < v + 1 by omega]

/-- Byte `24 m + s` of the bytes of `E` words is byte `s` of word `m`. -/
theorem flatMap_toBytes_get : ∀ (l : List E) {m s : Nat}, m < l.length → s < 24 →
    (l.flatMap E.toBytes)[24 * m + s]? = (E.toBytes l[m]!)[s]?
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, m, s, hm, hs => by
    rw [List.flatMap_cons]
    rcases m with _ | m
    · rw [List.getElem?_append_left (by rw [toBytes_length]; omega)]
      simp
    · rw [List.getElem?_append_right (by rw [toBytes_length]; omega), toBytes_length,
        show 24 * (m + 1) + s - 24 = 24 * m + s by omega,
        flatMap_toBytes_get l (by simp at hm; omega) hs]
      simp

/-- Word `q` of `E` word `k` from its bytes. -/
theorem load_of_toBytes [Kraken.Labels] {env : Env} {r o : Nat} {x : E} {q : Nat} (hq : q < 3)
    (h : ∀ i < 24, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i)) = (E.toBytes x)[i]?) :
    env.load r (o + 8 * q) 8 = eWord x q := by
  refine load_of_bytes fun i hi => ?_
  rw [show o + 8 * q + i = o + (8 * q + i) by omega, h _ (by omega),
    List.getElem?_eq_getElem (by rw [toBytes_length]; omega), toBytes_get,
    show (8 * q + i) / 8 = q by omega, show (8 * q + i) % 8 = i by omega]

/-- **The chunk's weights in region 5**: word `q` of weight `t` of chunk `j`. -/
theorem weights_load [Kraken.Labels] {c : Call} {env : Env} {j : Nat} (hj : j < c.nc) (hrows : Rows c)
    (hwb : BytesAt c.m0.dmem c.w (c.ws.flatMap E.toBytes))
    (hb5 : env.base 5 = c.w + BitVec.ofNat 64 (192 * j))
    (hmem : ∀ i < 24 * c.len, env.mem0.get? (c.w + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.w + BitVec.ofNat 64 i)) :
    ∀ t < 8, ∀ q < 3, env.load 5 (24 * t + 8 * q) 8 = eWord (wj c j t) q := by
  intro t ht q hq
  have hl : (c.ws.flatMap E.toBytes).length = 24 * c.len := by
    rw [List.length_flatMap]
    simp only [toBytes_length, List.map_const', List.sum_replicate, smul_eq_mul, Call.len]
    omega
  have hjt : 8 * j + t < c.ws.length := by have := hrows.1; simp only [Call.len] at *; omega
  refine load_of_toBytes hq fun i hi => ?_
  rw [hb5, addr_add, hmem _ (by have := hrows.1; omega)]
  have := hwb (192 * j + (24 * t + i)) (by rw [hl]; have := hrows.1; omega)
  rw [this, ← List.getElem?_eq_getElem, show 192 * j + (24 * t + i) = 24 * (8 * j + t) + i by omega,
    flatMap_toBytes_get _ hjt hi]
  simp only [wj, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hjt,
    Option.getD_some, List.getElem!_eq_getElem?_getD]

/-- **A step of the subset-sum loop on the stack table**: a leaf whose writes are `slotSym` on the
first 256 entries and nothing on the last three takes the table from `v` to `v + 1`. -/
theorem stab_step [Kraken.Labels] {c : Call} {env : Env} {S : SState} {d : MachineData}
    (hm : Match env S d) (h0 : env.regions[0]? = some (c.base, 6568)) {j v : Nat}
    (h40 : env.vars 40 = BitVec.ofNat 64 v) (hv0 : v ≠ 0) (hv : v < 256)
    (hslot : ∀ k < 256, ∀ q < 3, ∀ i < 8,
      findWrite 0 (184 + 24 * k + 8 * q + i) S.mem = some (slotSym k q, i))
    (hnone : ∀ o < 72, findWrite 0 (6328 + o) S.mem = none)
    (hstab : ∀ k < 259, BytesAt env.mem0 (c.base + BitVec.ofNat 64 (184 + 24 * k))
      (E.toBytes (stabEntry c j v k)))
    (hw : ∀ t < 8, ∀ q < 3, env.load 5 (24 * t + 8 * q) 8 = eWord (wj c j t) q) :
    ∀ k < 259, BytesAt d.dmem (c.base + BitVec.ofNat 64 (184 + 24 * k))
      (E.toBytes (stabEntry c j (v + 1) k)) := by
  obtain ⟨htz, hlow, -, -, htz8, hlt⟩ := idx_table v hv hv0
  have hb0 : env.base 0 = c.base := Env.base_eq h0
  -- word `q` of entry `k` before the step
  have hword : ∀ k < 259, ∀ q < 3, env.load 0 (184 + 24 * k + 8 * q) 8 = eWord (stabEntry c j v k) q :=
    fun k hk q hq => load_of_toBytes hq fun i hi => by
      rw [hb0, ← addr_add]
      have := hstab k hk i (by rw [toBytes_length]; exact hi)
      rw [this, List.getElem?_eq_getElem]
  intro k hk i hi
  rw [toBytes_length] at hi
  rw [addr_add, hm.mem 0 c.base 6568 h0 _ (by omega)]
  unfold memByte
  by_cases hk256 : k < 256
  · rw [show 184 + 24 * k + i = 184 + 24 * k + 8 * (i / 8) + i % 8 by omega,
      hslot k hk256 (i / 8) (by omega) (i % 8) (by omega), toBytes_get]
    show some (Sym.byteOf ((slotSym k (i / 8)).eval env) (i % 8)) =
      some (Sym.byteOf (eWord (stabEntry c j (v + 1) k) (i / 8)) (i % 8))
    congr 2
    rw [stabEntry_succ c j hv0 hv]
    have hvk : (BitVec.ofNat 64 v == BitVec.ofNat 64 k) = decide (v = k) := by
      by_cases h : v = k
      · subst h; simp
      · simp only [h, decide_false, beq_eq_false_iff_ne]
        intro h'
        have := congrArg BitVec.toNat h'
        simp only [BitVec.toNat_ofNat] at this
        omega
    show (if (CmpOp.apply .eq .W64 (env.vars 40) (BitVec.ofNat 64 k)) = true then (newW (i / 8)).eval env
      else env.load 0 (184 + 24 * k + 8 * (i / 8)) 8) = _
    simp only [CmpOp.apply, low_W64, h40, hvk, decide_eq_true_eq]
    split_ifs with h
    · subst h
      show BinOp.apply .xor .W64 (env.load 5 (8 * (i / 8) + (tzIdx.eval env).toNat) 8)
        (env.load 0 (184 + 8 * (i / 8) + (lowIdx.eval env).toNat) 8) = _
      rw [eval_tzIdx, eval_lowIdx, h40, htz, hlow, show 8 * (i / 8) + 24 * trailingZeros v =
        24 * trailingZeros v + 8 * (i / 8) by omega, hw _ htz8 _ (by omega),
        show 184 + 8 * (i / 8) + 24 * (v ^^^ 2 ^ trailingZeros v) =
          184 + 24 * (v ^^^ 2 ^ trailingZeros v) + 8 * (i / 8) by omega,
        hword _ (by omega) _ (by omega)]
      simp [BinOp.apply]
    · exact hword k hk _ (by omega)
  · have hn := hnone (24 * k + i - 6144) (by omega)
    rw [show 6328 + (24 * k + i - 6144) = 184 + 24 * k + i by omega] at hn
    rw [hn]
    have := hstab k hk i (by rw [toBytes_length]; exact hi)
    rw [addr_add] at this
    rw [this]
    simp only [stabEntry, show ¬k < v by omega, show ¬k < v + 1 by omega, ite_false]

end

end ProverX64V3Clmul.BitFold
