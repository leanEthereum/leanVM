module

public import Elf.X64.Sym
public import ProverAsm.Mle.BitFoldColumns

/-!
# `fold_columns`' column step on symbolic lanes

One pass of the column loop of `fold_group` (`ProverAsm.Mle.columnStep`) as the executor computes it
from its inputs given as symbolic lanes: the column's 32 bytes `col`, the nibble mask `mask`, the
sixteen tables `tab t` (entry `t / 2`, half `t % 2`) and the eight accumulators `acc i`.
`stepTwin` builds the accumulators' lanes with the executor's own builders (`zipL`, `shiftLanes`,
`shufLanes`), in the code's order of operands, so that a run of the loop's body is compared with it
syntactically. `vecOk_stepTwin`: its lanes are those of `columnStep`'s accumulator, given the inputs'.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Mle

@[expose] public section

/-- A ymm write's lanes: the four lanes of `ls` (`SState.writeV`). -/
def v4 (ls : List Sym) : List Sym := mkLanes 4 (vlaneAt ls)

/-- `vpsrlw $4`'s lanes. -/
def srl4 (col : List Sym) : List Sym := (shiftLanes false .W16 4 4 col).getD []

/-- **Accumulator `i` after one column**, on symbolic lanes: the column's low nibbles (`col & mask`)
pick in table `2 i`, its high nibbles (`(col >> 4) & mask`) in table `2 i + 1`; the two images
added to the accumulator, `vpxor`'s operands in the code's order. -/
def stepTwin (mask col : List Sym) (tab acc : Nat → List Sym) (i : Nat) : List Sym :=
  let lo := v4 (zipL 4 (mkBin .and .W64) col mask)
  let hi := v4 (zipL 4 (mkBin .and .W64) (v4 (srl4 col)) mask)
  let s0 := v4 (shufLanes 4 (tab (2 * i)) lo)
  let s1 := v4 (shufLanes 4 (tab (2 * i + 1)) hi)
  if i = 0 then v4 (zipL 4 (mkBin .xor .W64) (v4 (zipL 4 (mkBin .xor .W64) (acc i) s0)) s1)
  else v4 (zipL 4 (mkBin .xor .W64) s1 (v4 (zipL 4 (mkBin .xor .W64) s0 (acc i))))

end

public section

variable [Kraken.Labels] {env : Env}

theorem vecOk_v4 {ls : List Sym} {x : BitVec 256} (h : VecOk env ls x) : VecOk env (v4 ls) x :=
  h.fit 4 rfl

theorem vecOk_shufLanes {la lm : List Sym} {x m : BitVec 256} (ha : VecOk env la x)
    (hm : VecOk env lm m) :
    VecOk env (shufLanes 4 la lm) (BitVec.shuffleBytes (w := .W256) x m) := by
  unfold shufLanes
  cases hl : litLanes (mkLanes 4 (vlaneAt lm)) with
  | some ms => exact vecOk_shuffleBytes (w := .W256) ha hm hl
  | none => exact vecOk_shuffleBytesSym (w := .W256) ha hm

theorem vecOk_srl4 {col : List Sym} {v : BitVec 256} (h : VecOk env col v) :
    VecOk env (srl4 col) (srli16 v) := by
  have hF : shiftLanes false .W16 (vlanes .W256) 4 col = some (srl4 col) := rfl
  have := vecOk_shiftLanes (w := .W256) hF h (by decide)
  have he : srli16 v = v.mapLanes Width.W16.toLaneWidth (shiftFn false .W16 4) (by decide) := by
    unfold srli16
    congr 1
  rw [he]
  exact this

/-- **The column step's lanes**: given the inputs' lanes, accumulator `i` after the step. -/
theorem vecOk_stepTwin {mask col : List Sym} {tab acc : Nat → List Sym} {v : BitVec 256}
    {i : Nat} {t0 t1 a : BitVec 256} (hm : VecOk env mask nibbleMask) (hc : VecOk env col v)
    (ht0 : VecOk env (tab (2 * i)) t0) (ht1 : VecOk env (tab (2 * i + 1)) t1)
    (ha : VecOk env (acc i) a) :
    VecOk env (stepTwin mask col tab acc i) (a ^^^
      (BitVec.shuffleBytes (w := .W256) t0 (v &&& nibbleMask) ^^^
        BitVec.shuffleBytes (w := .W256) t1 (srli16 v &&& nibbleMask))) := by
  have hlo : VecOk env (v4 (zipL 4 (mkBin .and .W64) col mask)) (v &&& nibbleMask) :=
    vecOk_v4 (vecOk_and 4 rfl hc hm)
  have hhi : VecOk env (v4 (zipL 4 (mkBin .and .W64) (v4 (srl4 col)) mask))
      (srli16 v &&& nibbleMask) :=
    vecOk_v4 (vecOk_and 4 rfl (vecOk_v4 (vecOk_srl4 hc)) hm)
  have hs0 := vecOk_v4 (vecOk_shufLanes ht0 hlo)
  have hs1 := vecOk_v4 (vecOk_shufLanes ht1 hhi)
  unfold stepTwin
  split_ifs
  · have := vecOk_v4 (vecOk_xor 4 rfl (vecOk_v4 (vecOk_xor 4 rfl ha hs0)) hs1)
    rwa [BitVec.xor_assoc] at this
  · have := vecOk_v4 (vecOk_xor 4 rfl hs1 (vecOk_v4 (vecOk_xor 4 rfl hs0 ha)))
    convert this using 1
    ac_rfl

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
