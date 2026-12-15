module

public import NativeRustcArm.XmssVerify.Chains.StepHead
public import NativeRustcArm.InlineTh.Model

/-!
# A chain's steps

A step leaves `th` of the step's address and the chain's value (`step`, by `th_short`); the steps
from position `pos` to 3 leave the chain's end, `chain` from `pos` (`steps`), at `b37`.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash NativeRustcArm.InlineTh

public section

/-- **`th` of a short input**: the first 20 bytes of `keccak_f` of the padded input XORed into
the zero state. -/
theorem th_short {pp a v : List UInt8} (h : (pp ++ a ++ v).length < 136) :
    th pp a v =
      (Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0)
        (Keccak.finalBlock (pp ++ a ++ v)))).take 20 := by
  rw [th, hashBytes_short h, List.take_take]
  rfl

theorem length_chain (pp : List UInt8) (e : UInt32) (i : Nat) :
    ∀ (s k : Nat) {v : List UInt8}, v.length = 20 → (chain pp e i s k v).length = 20
  | _, 0, _, hv => hv
  | s, k + 1, _, _ => length_chain pp e i (s + 1) k (length_th _ _ _)

/-- A chain's first step. -/
theorem chain_succ (pp : List UInt8) (e : UInt32) (i s k : Nat) (v : List UInt8) :
    chain pp e i s (k + 1) v =
      chain pp e i (s + 1) k (th pp (adrs 0 e i.toUInt32 s.toUInt32) v) := by
  unfold chain
  rw [List.range'_succ, List.foldl_cons]

theorem chain_zero (pp : List UInt8) (e : UInt32) (i s : Nat) (v : List UInt8) :
    chain pp e i s 0 v = v := rfl

variable [NativeRustcArm.Host] {r : Run}

/-- **A step**: the chain's value becomes `th` of the step's address and the value. -/
theorem step (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {pos i : Nat}
    (hpos : pos ≤ 2) {v : List UInt8} (hv : v.length = 20) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos r m pos i) (hi : i < 80)
    (h21 : Run.RegIs m .X21 (r.off 472)) (hval : BytesAt m.dmem (r.off 6088) v)
    (cont : ∀ m', Keep r x E m' → Pos r m' (pos + 1) i → Run.RegIs m' .X21 (r.off 472) →
      BytesAt m'.dmem (r.off 6088) (th r.pp (adrs 0 r.e i.toUInt32 pos.toUInt32) v) →
      Eventually (step1 NativeRustcArm.Host.exe) R
        ⟨m', if pos + 1 = 3 then r.pc b37Offset else r.pc b12Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b12Offset⟩ :=
  seg_b12 hp hc hpre hx hE hpos hv hK hP hi h21 hval fun m' h1 h2 h3 h4 ↦ cont m' h1 h2 h3 (by
    rw [th_short (by simp [length_pp, length_adrs, hv])]
    exact h4)

/-- **The steps from position `pos`**: `k + 1` steps to position 3 leave `chain` from `pos`; then
`b37`. -/
theorem steps (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {i : Nat} (hi : i < 80)
    {R : MachineState → Prop} :
    ∀ (k pos : Nat) {v : List UInt8} {m : MachineData}, pos + (k + 1) = 3 → v.length = 20 →
      Keep r x E m → Pos r m pos i → Run.RegIs m .X21 (r.off 472) →
      BytesAt m.dmem (r.off 6088) v →
      (∀ m', Keep r x E m' → Pos r m' 3 i → Run.RegIs m' .X21 (r.off 472) →
        BytesAt m'.dmem (r.off 6088) (chain r.pp r.e i pos (k + 1) v) →
        Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc b37Offset⟩) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b12Offset⟩
  | 0, pos, v, m, hk, hv, hK, hP, h21, hval, cont =>
    step hp hc hpre hx hE (by omega) hv hK hP hi h21 hval fun m' h1 h2 h3 h4 ↦ by
      simp only [show pos + 1 = 3 by omega, ↓reduceIte] at h2 ⊢
      exact cont m' h1 h2 h3 (by rw [chain_succ, chain_zero]; exact h4)
  | k + 1, pos, v, m, hk, hv, hK, hP, h21, hval, cont =>
    step hp hc hpre hx hE (by omega) hv hK hP hi h21 hval fun m' h1 h2 h3 h4 ↦ by
      simp only [show pos + 1 ≠ 3 by omega, ↓reduceIte]
      exact steps hp hc hpre hx hE hi k (pos + 1) (by omega) (length_th _ _ _) h1 h2 h3 h4
        fun m'' g1 g2 g3 g4 ↦ cont m'' g1 g2 g3 (by rw [chain_succ]; exact g4)

end

end NativeRustcArm.XmssVerifyProof.Chains
