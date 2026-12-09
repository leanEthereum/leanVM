module

public import NativeRustcX64.XmssVerify.Chains.StepHead

/-!
# A chain's steps on x86-64

A step leaves `th` of `P`, the step's address and the value (`step`, by `hashBytes_short`: the 58
hashed bytes fit one block); the steps from position `j` to 3 leave the chain's end, `chain` from
`j` (`steps`), at `b11`.
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

public section

theorem length_th (pp a p : List UInt8) : (th pp a p).length = 18 := by
  rw [th, List.length_take, length_hashBytes]
  rfl

theorem length_chain (pp : List UInt8) (e : UInt32) (i : Nat) :
    ∀ (s k : Nat) {v : List UInt8}, v.length = 18 → (chain pp e i s k v).length = 18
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

/-- **`th` of a short input** is the first 18 bytes of its padded block absorbed into the zero
state and permuted. -/
theorem th_short {pp a p : List UInt8} (h : (pp ++ a ++ p).length < 136) :
    th pp a p = (Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0)
      (Keccak.finalBlock (pp ++ a ++ p)))).take 18 := by
  rw [th, Keccak.hashBytes_short h, List.take_take]
  rfl

variable [Host] {r : Run}

/-- **A step**: the chain's value becomes `th` of the step's address and the value. -/
theorem step (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {i j : Nat} (hj : j ≤ 2)
    {v : List UInt8} (hv : v.length = 18) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (hR : Regs r m j) (hval : BytesAt m.dmem (r.off 112) v)
    (cont : ∀ m', Keep r x E i m' → Regs r m' (j + 1) →
      BytesAt m'.dmem (r.off 112) (th r.pp (adrs 0 r.e i.toUInt32 j.toUInt32) v) →
      Eventually (step1 Host.exe) R ⟨m', if j + 1 = 3 then r.pc b11Offset else r.pc b14Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b14Offset⟩ :=
  seg_b14 hp hc hpre hx hE hj hv hK hR hval fun m' h1 h2 h3 ↦ cont m' h1 h2 (by
    rw [th_short (by simp [length_pp, length_adrs, hv])]
    exact h3)

/-- **The steps from position `j`**: `k + 1` steps to position 3 leave `chain` from `j`; then
`b11`. -/
theorem steps (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {i : Nat}
    {R : MachineState → Prop} :
    ∀ (k j : Nat) {v : List UInt8} {m : MachineData}, j + (k + 1) = 3 → v.length = 18 →
      Keep r x E i m → Regs r m j → BytesAt m.dmem (r.off 112) v →
      (∀ m', Keep r x E i m' → Regs r m' 3 →
        BytesAt m'.dmem (r.off 112) (chain r.pp r.e i j (k + 1) v) →
        Eventually (step1 Host.exe) R ⟨m', r.pc b11Offset⟩) →
      Eventually (step1 Host.exe) R ⟨m, r.pc b14Offset⟩
  | 0, j, v, m, hk, hv, hK, hR, hval, cont =>
    step hp hc hpre hx hE (by omega) hv hK hR hval fun m' h1 h2 h3 ↦ by
      simp only [show j + 1 = 3 by omega, ↓reduceIte] at h2 ⊢
      exact cont m' h1 h2 (by rw [chain_succ, chain_zero]; exact h3)
  | k + 1, j, v, m, hk, hv, hK, hR, hval, cont =>
    step hp hc hpre hx hE (by omega) hv hK hR hval fun m' h1 h2 h3 ↦ by
      simp only [show j + 1 ≠ 3 by omega, ↓reduceIte]
      exact steps hp hc hpre hx hE k (j + 1) (by omega) (length_th _ _ _) h1 h2 h3
        fun m'' g1 g2 g3 ↦ cont m'' g1 g2 (by rw [chain_succ]; exact g3)

end

end NativeRustcX64.XmssVerifyProof.Chains
