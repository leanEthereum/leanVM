module

public import ProverAsm.Model.Execute.Rel
import Mathlib.Tactic.FinCases

/-!
# The Rust's instructions decode to the statement's

A compiled program's instruction (`isa::Op`, the model's `Op`) is committed as the bytecode tuple
`encode` writes (`crates/isa/src/program.rs`): each offset `o` as the g-power `g^o` (`g_pow`), a
`SET`'s immediate as its word, a `DEREF`'s mode and a `KECCAK`'s flags as such. `Op.toIsa` is that
tuple as the statement's instruction (`LeanIsaInstruction`). The statement's executor reads the
offsets back by a bounded discrete logarithm below `2^28` (`Exec.decode`), so on offsets below
`2^28` (`Op.Fits`) it recovers them: `decode_toIsa`, the instruction related to the Rust's by
`OpRel`. `Ctx.of_ops` reads the tabulated program's instructions off a successful `Ctx.of`.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## The encoding -/

/-- `encode` (`crates/isa/src/program.rs`): the instruction with each offset `o` as `g^o`. -/
def Op.toIsa : Op → LeanIsaInstruction
  | .xor a b c => .xor (g ^ a) (g ^ b) (g ^ c)
  | .mul a b c => .mulNative (g ^ a) (g ^ b) (g ^ c)
  | .set o k => .setConstant (g ^ o) k
  | .deref o1 o2 o3 mode => .deref (g ^ o1) (g ^ o2) (g ^ o3) mode
  | .jump c d f => .jump (g ^ c) (g ^ d) (g ^ f)
  | .keccak m tail b8 cap out x flags =>
    .keccak (quad (g ^ m[0]) (g ^ m[1]) (g ^ m[2]) (g ^ m[3])) (g ^ tail) (g ^ b8) (g ^ cap)
      (g ^ out) (pair (g ^ x[0]) (g ^ x[1])) flags

/-- The offsets the statement reads back lie below `2^28`: the operands, and a `KECCAK`'s seventeen
read cells (`cellParts`) and its output's offset. -/
def Op.Fits : Op → Prop
  | .xor a b c | .mul a b c | .jump a b c => a < 2 ^ 28 ∧ b < 2 ^ 28 ∧ c < 2 ^ 28
  | .set o _ => o < 2 ^ 28
  | .deref o1 o2 o3 _ => o1 < 2 ^ 28 ∧ o2 < 2 ^ 28 ∧ o3 < 2 ^ 28
  | .keccak m tail b8 cap out x _ =>
    (∀ i : Fin 4, m[i] < 2 ^ 28) ∧ tail + 3 < 2 ^ 28 ∧ b8 < 2 ^ 28 ∧ cap + 3 < 2 ^ 28 ∧
      out < 2 ^ 28 ∧ x[0] + 1 < 2 ^ 28 ∧ x[1] + 1 < 2 ^ 28

/-! ## Decoding -/

/-- An offset below `2^28` reads back from its g-power. -/
theorem offOf_pow (hg : GInj) {o : Nat} (ho : o < 2 ^ 28) : Exec.offOf (g ^ o) = some o := by
  have hsome := boundedDlog_complete hg (nbits := 28) rfl ho
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hrx, hrb⟩ := boundedDlog_sound hr
  have hrb' : r < 2 ^ 28 := by
    have : (2 : Nat) ^ 17 * (0 + if 17 < 28 then 2 ^ (28 - 17) else 1) = 2 ^ 28 := by decide
    omega
  have := pow_inj hg (by omega) (by omega) hrx
  unfold Exec.offOf
  rw [hr, this]

/-- A `KECCAK`'s read cell `c`, as its offset and step (`cellParts`), is its statement offset
(`keccakInputCellOffset`) on g-powers. -/
theorem keccakInputCellOffset_pow (m : Vector Nat 4) (tail b8 cap out : Nat) (x : Vector Nat 2)
    (c : Fin 17) :
    keccakInputCellOffset (quad (g ^ m[0]) (g ^ m[1]) (g ^ m[2]) (g ^ m[3])) (g ^ tail) (g ^ b8)
        (g ^ cap) (pair (g ^ x[0]) (g ^ x[1])) c =
      g ^ (let (o, s) := cellParts (keccakOffsets m tail b8 cap out x) c.val; o + s) := by
  fin_cases c <;>
    simp [keccakInputCellOffset, quad, pair, cellParts, keccakCells, keccakOffsets, ← pow_add,
      ← pow_succ', Nat.add_comm]

/-- The read cell `c`'s offset is below `2^28` on an instruction that fits. -/
theorem cellParts_lt {m : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} (h : (Op.keccak m tail b8 cap out x flags).Fits) (c : Fin 17) :
    (let (o, s) := cellParts (keccakOffsets m tail b8 cap out x) c.val; o + s) < 2 ^ 28 := by
  obtain ⟨hm, ht, hb, hc, -, hx0, hx1⟩ := h
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
  fin_cases c <;> simp [cellParts, keccakCells, keccakOffsets] at * <;> omega

/-- `mapM` of a function that succeeds everywhere. -/
theorem List.mapM_option_eq_some {α β : Type} {f : α → Option β} {v : α → β}
    (h : ∀ a, f a = some (v a)) : ∀ l : List α, l.mapM f = some (l.map v)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, h a, List.mapM_option_eq_some h l]
    rfl

/-- **An instruction that fits decodes to one `OpRel` relates to it.** -/
theorem decode_toIsa (hg : GInj) {op : Op} (h : op.Fits) :
    ∃ op', Exec.decode op.toIsa = some op' ∧ OpRel op op' := by
  cases op with
  | xor a b c =>
    obtain ⟨ha, hb, hc⟩ := h
    exact ⟨_, by simp [Op.toIsa, Exec.decode, offOf_pow hg ha, offOf_pow hg hb, offOf_pow hg hc],
      .xor a b c⟩
  | mul a b c =>
    obtain ⟨ha, hb, hc⟩ := h
    exact ⟨_, by simp [Op.toIsa, Exec.decode, offOf_pow hg ha, offOf_pow hg hb, offOf_pow hg hc],
      .mul a b c⟩
  | set o k =>
    exact ⟨_, by simp [Op.toIsa, Exec.decode, offOf_pow hg (show o < 2 ^ 28 from h)], .set o k⟩
  | deref o1 o2 o3 mode =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨_, by simp [Op.toIsa, Exec.decode, offOf_pow hg h1, offOf_pow hg h2, offOf_pow hg h3],
      .deref o1 o2 o3 mode⟩
  | jump a b c =>
    obtain ⟨ha, hb, hc⟩ := h
    exact ⟨_, by simp [Op.toIsa, Exec.decode, offOf_pow hg ha, offOf_pow hg hb, offOf_pow hg hc],
      .jump a b c⟩
  | keccak m tail b8 cap out x flags =>
    let v : Fin 17 → Nat := fun c ↦
      let (o, s) := cellParts (keccakOffsets m tail b8 cap out x) c.val; o + s
    have hins := List.mapM_option_eq_some (v := v)
      (f := fun c ↦ Exec.offOf (keccakInputCellOffset (quad (g ^ m[0]) (g ^ m[1]) (g ^ m[2])
        (g ^ m[3])) (g ^ tail) (g ^ b8) (g ^ cap) (pair (g ^ x[0]) (g ^ x[1])) c))
      (fun c ↦ by
        rw [keccakInputCellOffset_pow m tail b8 cap out x c]
        exact offOf_pow hg (cellParts_lt h c)) (List.finRange 17)
    have hout : Exec.offOf (g ^ out) = some out := offOf_pow hg h.2.2.2.2.1
    refine ⟨.keccak ((List.finRange 17).map v).toArray out flags, ?_, .keccak _ _ _ _ _ _ _ _ ?_⟩
    · simp only [Op.toIsa, Exec.decode]
      rw [hins, hout]
      rfl
    · rw [List.toList_toArray]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [v]

/-! ## The tabulated program -/

/-- A successful `mapM` in `Except` succeeds at each element. -/
theorem List.mapM_except_getElem {ε α β : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
      ∃ hlen : r.length = l.length, ∀ i (hi : i < l.length), f l[i] = .ok (r[i]'(hlen ▸ hi))
  | [], r, h => by cases h; exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i rs hrs
        cases h
        obtain ⟨hlen, hall⟩ := List.mapM_except_getElem hrs
        refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
        cases i with
        | zero => exact hb
        | succ i => exact hall i (by simpa using hi)

/-- **The tabulated program's instruction `i` is the decoding of instruction `i`.** -/
theorem Ctx.of_ops {prog : LeanIsaProgram} {adv : Exec.Advice} {C : Exec.Ctx}
    (h : Exec.Ctx.of prog adv = .ok C) (i : Nat) (hi : i < C.ops.size) :
    ∃ hi' : i < 2 ^ prog.logSize, Exec.decode (prog.instructions ⟨i, hi'⟩) = some C.ops[i] := by
  unfold Exec.Ctx.of at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ops hops
    cases h
    obtain ⟨hlen, hall⟩ := List.mapM_except_getElem hops
    have hi' : i < 2 ^ prog.logSize := by
      simp only [List.size_toArray, hlen, List.length_finRange] at hi; exact hi
    refine ⟨hi', ?_⟩
    have := hall i (by simpa using hi')
    simp only [List.getElem_finRange, Fin.cast_mk] at this
    cases hd : Exec.decode (prog.instructions ⟨i, hi'⟩) with
    | none => rw [hd] at this; cases this
    | some op => rw [hd] at this; cases this; simp

end

end ProverAsm.Model.Execute
