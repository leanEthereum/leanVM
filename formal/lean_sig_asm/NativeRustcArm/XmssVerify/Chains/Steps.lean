module

public import NativeRustcArm.XmssVerify.Chains.StepHead
public import NativeRustcArm.InlineTh.Model

/-!
# A chain's steps

A step leaves `th` of the step's address and the chain's value with its index (`step`, by
`th_short`); the steps from position `pos` to 3 leave the chain's end, `chain` from `pos`
(`steps`), at `b43`.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash NativeRustcArm.InlineTh

public section

theorem length_hashBytes (a : List UInt8) : (Keccak.hashBytes a).length = 32 := by
  simp [Keccak.hashBytes, digestBytes, length_wordBytes]

theorem length_th (pp : List UInt8) (tw : Tweak) (v : List UInt8) : (th pp tw v).length = 16 := by
  rw [th, List.length_take, length_hashBytes]
  rfl

/-- **`th` of a short input**: the first 16 bytes of `keccak_f` of the padded input XORed into
the zero state. -/
theorem th_short {pp : List UInt8} {tw : Tweak} {v : List UInt8}
    (h : (pp ++ address tw ++ v).length < 136) :
    th pp tw v =
      (Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0)
        (Keccak.finalBlock (pp ++ address tw ++ v)))).take 16 := by
  rw [th, hashBytes_short h, List.take_take]
  rfl

theorem length_chain (pp : List UInt8) (e : UInt32) (i : Nat) :
    ∀ (s k : Nat) {v : List UInt8}, v.length = 16 → (chain pp e i s k v).length = 16
  | _, 0, _, hv => hv
  | s, k + 1, _, _ => length_chain pp e i (s + 1) k (length_th _ _ _)

/-- A chain's first step. -/
theorem chain_succ (pp : List UInt8) (e : UInt32) (i s k : Nat) (v : List UInt8) :
    chain pp e i s (k + 1) v =
      chain pp e i (s + 1) k (th pp ((tweak 1 0 e).withStep s) (v ++ u128Bytes i)) := by
  unfold chain
  rw [List.range'_succ, List.foldl_cons]

theorem chain_zero (pp : List UInt8) (e : UInt32) (i s : Nat) (v : List UInt8) :
    chain pp e i s 0 v = v := rfl

variable [NativeRustcArm.Host] {r : Run}

/-- **A step**: the chain's value becomes `th` of the step's address and the value with the
chain's index. -/
theorem step (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat}
    (hpos : pos ≤ 2) {v : List UInt8} (hv : v.length = 16) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hR : Regs m pos i) (h26 : Run.RegIs m .X26 (r.off 16))
    (hval : BytesAt m.dmem (r.off 3752) v)
    (cont : ∀ m', Keep r x E m' → Regs m' (pos + 1) i → Run.RegIs m' .X26 (r.off 16) →
      BytesAt m'.dmem (r.off 3752) (th r.pp ((tweak 1 0 r.e).withStep pos) (v ++ u128Bytes i)) →
      Eventually (step1 NativeRustcArm.Host.exe) R
        ⟨m', if pos + 1 = 3 then r.pc b43Offset else r.pc b17Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b17Offset⟩ :=
  seg_b17 hp hc hpre hx hE hpos hv hK hR h26 hval fun m' h1 h2 h3 h4 ↦ cont m' h1 h2 h3 (by
    rw [th_short (by simp [length_pp, length_address, hv, length_u128Bytes])]
    exact h4)

/-- **The steps from position `pos`**: `k + 1` steps to position 3 leave `chain` from `pos`; then
`b43`. -/
theorem steps (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i : Nat}
    {R : MachineState → Prop} :
    ∀ (k pos : Nat) {v : List UInt8} {m : MachineData}, pos + (k + 1) = 3 → v.length = 16 →
      Keep r x E m → Regs m pos i → Run.RegIs m .X26 (r.off 16) →
      BytesAt m.dmem (r.off 3752) v →
      (∀ m', Keep r x E m' → Regs m' 3 i → Run.RegIs m' .X26 (r.off 16) →
        BytesAt m'.dmem (r.off 3752) (chain r.pp r.e i pos (k + 1) v) →
        Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc b43Offset⟩) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b17Offset⟩
  | 0, pos, v, m, hk, hv, hK, hR, h26, hval, cont =>
    step hp hc hpre hx hE (by omega) hv hK hR h26 hval fun m' h1 h2 h3 h4 ↦ by
      simp only [show pos + 1 = 3 by omega, ↓reduceIte] at h2 ⊢
      exact cont m' h1 h2 h3 (by rw [chain_succ, chain_zero]; exact h4)
  | k + 1, pos, v, m, hk, hv, hK, hR, h26, hval, cont =>
    step hp hc hpre hx hE (by omega) hv hK hR h26 hval fun m' h1 h2 h3 h4 ↦ by
      simp only [show pos + 1 ≠ 3 by omega, ↓reduceIte]
      exact steps hp hc hpre hx hE k (pos + 1) (by omega) (length_th _ _ _) h1 h2 h3 h4
        fun m'' g1 g2 g3 g4 ↦ cont m'' g1 g2 g3 (by rw [chain_succ]; exact g4)

end

end NativeRustcArm.XmssVerifyProof.Chains
