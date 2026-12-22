module

public import NativeRustcArm.WotsLeaf.KeyMath
public import NativeRustcArm.WotsLeaf.SumDef

/-!
# A sum of nibbles

`sumNib v`: the nibbles `(region, offset, high)` the symbolic value `v` adds up, when `v` is a
tree of additions of nibbles of one-byte loads. Its value is the number they add up to
(`eval_sumNib`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher

@[expose] public section

/-- The environment's byte. -/
def envByte (env : Env) (r o : Nat) : UInt8 :=
  (env.mem0.get? (env.base r + BitVec.ofNat 64 o)).getD 0

/-- The value of a nibble. -/
def nibVal (env : Env) (n : Nib) : Nat :=
  if n.2.2 then (envByte env n.1 n.2.1).toNat / 16 else (envByte env n.1 n.2.1).toNat % 16

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem nib_pure : ∀ n < 256,
    UnOp.apply (.ubfm 4 63) .W64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n / 16) ∧
    UnOp.apply (.ubfm 4 31) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n / 16) ∧
    UnOp.apply (.shift .LSR 4) .W64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n / 16) ∧
    BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 15) = BitVec.ofNat 64 (n % 16) ∧
    BinOp.apply .and .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 15) = BitVec.ofNat 64 (n % 16) := by
  decide +kernel

omit [Kraken.Labels] in
theorem uxtb_small : ∀ s < 256,
    UnOp.apply (.extend ⟨.UXTB, .E0⟩) .W64 (BitVec.ofNat 64 s) = BitVec.ofNat 64 s := by
  decide +kernel

omit [Kraken.Labels] in
theorem add32_small (a b : Nat) (h : a + b < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, Sym.ext, low_W32, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have h1 : a % 2 ^ 64 % 2 ^ 32 = a % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
  have h2 : b % 2 ^ 64 % 2 ^ 32 = b % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
  rw [h1, h2, ← Nat.add_mod, Nat.mod_eq_of_lt (a := a + b) (by omega),
    Nat.mod_eq_of_lt (a := a + b) (by omega)]

omit [Kraken.Labels] in
theorem nibVal_le (env : Env) (n : Nib) : nibVal env n ≤ 15 := by
  unfold nibVal
  have := (envByte env n.1 n.2.1).toNat_lt
  split <;> omega

theorem eval_load1 (env : Env) (r o : Nat) :
    Sym.eval env (.load r o 1) = BitVec.ofNat 64 (envByte env r o).toNat := by
  show env.load r o 1 = _
  rw [env_load_eq]
  show BitVec.ofNat 64 (leNat [(env.mem0.get? (env.base r + BitVec.ofNat 64 o + BitVec.ofNat 64 0)).getD 0]) = _
  rw [leNat_one]
  simp [envByte]

theorem eval_sumNib (env : Env) : ∀ (v : Sym) (L : List Nib), sumNib v = some L →
    Sym.eval env v = BitVec.ofNat 64 ((L.map (nibVal env)).sum) ∧ L.length ≤ 1000
  | .bin op w a b, L, h => by
    unfold sumNib at h
    split at h
    · split at h
      · rename_i x y hx hy
        split at h
        · rename_i hc
          cases h
          obtain ⟨ha, -⟩ := eval_sumNib env a x hx
          obtain ⟨hb, -⟩ := eval_sumNib env b y hy
          refine ⟨?_, hc.2⟩
          have hle := sum_le_of_forall ((x ++ y).map (nibVal env)) 15 (by
            intro z hz
            obtain ⟨n, -, rfl⟩ := List.mem_map.mp hz
            exact nibVal_le env n)
          simp only [List.length_map] at hle
          have hl := hc.2
          show BinOp.apply .add w (Sym.eval env a) (Sym.eval env b) = _
          rw [ha, hb]
          rcases hc.1 with rfl | rfl
          · simp only [BinOp.apply, low_W64, ext_W64, List.map_append, List.sum_append,
              BitVec.ofNat_add]
          · rw [List.map_append, List.sum_append] at hle ⊢
            rw [add32_small _ _ (by simp only [List.length_append] at hle hl; omega)]
        · cases h
      · cases h
    · rename_i r o
      split at h
      · rename_i hw
        cases h
        refine ⟨?_, by simp⟩
        show BinOp.apply .and w (Sym.eval env (.load r o 1)) (BitVec.ofNat 64 15) = _
        rw [eval_load1]
        have := nib_pure (envByte env r o).toNat (envByte env r o).toNat_lt
        rcases hw with rfl | rfl
        · rw [this.2.2.2.1]; simp [nibVal]
        · rw [this.2.2.2.2]; simp [nibVal]
      · cases h
    · cases h
  | .un op w a, L, h => by
    unfold sumNib at h
    split at h
    · rename_i r o
      split at h
      · rename_i hw
        cases h
        refine ⟨?_, by simp⟩
        subst hw
        show UnOp.apply _ .W64 (Sym.eval env (.load r o 1)) = _
        rw [eval_load1, (nib_pure _ (envByte env r o).toNat_lt).1]; simp [nibVal]
      · cases h
    · rename_i r o
      split at h
      · rename_i hw
        cases h
        refine ⟨?_, by simp⟩
        subst hw
        show UnOp.apply _ .W32 (Sym.eval env (.load r o 1)) = _
        rw [eval_load1, (nib_pure _ (envByte env r o).toNat_lt).2.1]; simp [nibVal]
      · cases h
    · rename_i r o
      split at h
      · rename_i hw
        cases h
        refine ⟨?_, by simp⟩
        subst hw
        show UnOp.apply _ .W64 (Sym.eval env (.load r o 1)) = _
        rw [eval_load1, (nib_pure _ (envByte env r o).toNat_lt).2.2.1]; simp [nibVal]
      · cases h
    · split at h
      · rename_i l hl
        split at h
        · rename_i hc
          cases h
          obtain ⟨he, hlen⟩ := eval_sumNib env a L hl
          refine ⟨?_, by omega⟩
          obtain ⟨rfl, hc2⟩ := hc
          have hle := sum_le_of_forall (L.map (nibVal env)) 15 (by
            intro z hz
            obtain ⟨n, -, rfl⟩ := List.mem_map.mp hz
            exact nibVal_le env n)
          simp only [List.length_map] at hle
          show UnOp.apply _ .W64 (Sym.eval env a) = _
          rw [he]
          exact uxtb_small _ (by omega)
        · cases h
      · cases h
    · cases h
  | .lit _, _, h => by simp [sumNib] at h
  | .reg _, _, h => by simp [sumNib] at h
  | .sp, _, h => by simp [sumNib] at h
  | .var _, _, h => by simp [sumNib] at h
  | .ptr _ _, _, h => by simp [sumNib] at h
  | .label _, _, h => by simp [sumNib] at h
  | .load _ _ _, _, h => by simp [sumNib] at h
  | .loadx _ _ _ _, _, h => by simp [sumNib] at h
  | .ite _ _ _, _, h => by simp [sumNib] at h

end

end NativeRustcArm.WotsLeaf
