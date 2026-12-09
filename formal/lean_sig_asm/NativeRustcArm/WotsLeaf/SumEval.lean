module

public import NativeRustcArm.WotsLeaf.KeyMath
public import NativeRustcArm.WotsLeaf.SumDef

/-!
# A sum of bytes

`sumLoads v`: the bytes `(region, offset)` the symbolic value `v` adds up, when `v` is a tree of
64-bit additions of one-byte loads. Its value is the number the bytes add up to
(`eval_sumLoads`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher

@[expose] public section

/-- The environment's byte. -/
def envByte (env : Env) (r o : Nat) : UInt8 :=
  (env.mem0.get? (env.base r + BitVec.ofNat 64 o)).getD 0

end

public section

variable [Labels]

theorem eval_sumLoads (env : Env) : ∀ (v : Sym) (offs : List (Nat × Nat)), sumLoads v = some offs →
    Sym.eval env v = BitVec.ofNat 64 ((offs.map fun ro ↦ (envByte env ro.1 ro.2).toNat).sum)
  | .bin .add .W64 a b, offs, h => by
    simp only [sumLoads] at h
    split at h
    · rename_i x y hx hy
      cases h
      have ha := eval_sumLoads env a x hx
      have hb := eval_sumLoads env b y hy
      show BinOp.apply .add .W64 (Sym.eval env a) (Sym.eval env b) = _
      rw [ha, hb]
      simp only [BinOp.apply, low_W64, ext_W64, List.map_append, List.sum_append, BitVec.ofNat_add]
    · cases h
  | .load r o 1, offs, h => by
    simp only [sumLoads, Option.some.injEq] at h
    subst h
    show env.load r o 1 = _
    rw [env_load_eq]
    show BitVec.ofNat 64 (leNat [(env.mem0.get? (env.base r + BitVec.ofNat 64 o + BitVec.ofNat 64 0)).getD 0]) = _
    rw [leNat_one]
    simp [envByte]
  | .lit _, _, h => by simp [sumLoads] at h
  | .reg _, _, h => by simp [sumLoads] at h
  | .sp, _, h => by simp [sumLoads] at h
  | .var _, _, h => by simp [sumLoads] at h
  | .ptr _ _, _, h => by simp [sumLoads] at h
  | .label _, _, h => by simp [sumLoads] at h
  | .load _ _ 0, _, h => by simp [sumLoads] at h
  | .load _ _ (n + 2), _, h => by simp [sumLoads] at h
  | .loadx _ _ _ _, _, h => by simp [sumLoads] at h
  | .bin .add .W32 _ _, _, h => by simp [sumLoads] at h
  | .bin .sub _ _ _, _, h => by simp [sumLoads] at h
  | .un _ _ _, _, h => by simp [sumLoads] at h
  | .ite _ _ _, _, h => by simp [sumLoads] at h
  | .bin .and _ _ _, _, h => by simp [sumLoads] at h
  | .bin .orr _ _ _, _, h => by simp [sumLoads] at h
  | .bin .eor _ _ _, _, h => by simp [sumLoads] at h
  | .bin .bic _ _ _, _, h => by simp [sumLoads] at h
  | .bin .orn _ _ _, _, h => by simp [sumLoads] at h
  | .bin .eon _ _ _, _, h => by simp [sumLoads] at h
  | .bin .mul _ _ _, _, h => by simp [sumLoads] at h
  | .bin .umulh _ _ _, _, h => by simp [sumLoads] at h
  | .bin .lslv _ _ _, _, h => by simp [sumLoads] at h
  | .bin .lsrv _ _ _, _, h => by simp [sumLoads] at h
  | .bin .asrv _ _ _, _, h => by simp [sumLoads] at h
  | .bin .rorv _ _ _, _, h => by simp [sumLoads] at h
  | .bin (.bfm _ _) _ _ _, _, h => by simp [sumLoads] at h
  | .bin (.extr _) _ _ _, _, h => by simp [sumLoads] at h

end

end NativeRustcArm.WotsLeaf
