module

public import NativeRustcX64.XmssVerify.Chains.StepHead
public import NativeRustcX64.InlineTh.Model

/-!
# A chain's steps on x86-64

A step leaves `th` of the step's address and the payload, the value and the chain index (`step`,
by `hashBytes_short`: the 64 hashed bytes fit one block); the steps from position `pos` to 3
leave the chain's end, `chain` from `pos` (`steps`), at `b16`.
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open NativeRustcX64.InlineTh LeanVM.Protocol.KeccakHash

public section

theorem length_hashBytes (a : List UInt8) : (Keccak.hashBytes a).length = 32 := by
  simp [Keccak.hashBytes, digestBytes, length_wordBytes]

theorem length_th (pp : List UInt8) (tw : Tweak) (p : List UInt8) : (th pp tw p).length = 16 := by
  rw [th, List.length_take, length_hashBytes]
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

/-- **`th` of a short input** is the first 16 bytes of its padded block absorbed and permuted. -/
theorem th_short {pp : List UInt8} {tw : Tweak} {p : List UInt8}
    (h : (pp ++ address tw ++ p).length < 136) :
    th pp tw p = (Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0)
      (Keccak.finalBlock (pp ++ address tw ++ p)))).take 16 := by
  rw [th, hashBytes_short h, List.take_take]
  rfl

variable [Host] {r : Run}

/-- **A step**: the chain's value becomes `th` of the step's address and the payload. -/
theorem step (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {v : List UInt8} (hv : v.length = 16) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (hR : Regs r m i pos)
    (hval : BytesAt m.dmem (r.off 64) v)
    (cont : ∀ m', Keep r x E i m' → Regs r m' i (pos + 1) →
      BytesAt m'.dmem (r.off 64) (th r.pp ((tweak 1 0 r.e).withStep pos) (v ++ u128Bytes i)) →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 3 then r.pc b16Offset else r.pc b19Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b19Offset⟩ :=
  seg_b19 hp hc hpre hx hE hpos hv hK hR hval fun m' h1 h2 h3 ↦ cont m' h1 h2 (by
    rw [th_short (by simp [length_pp, address_step, length_u32Bytes, hv, u128Bytes,
      NativeRustc.length_wordBytes])]
    exact h3)

/-- **The steps from position `pos`**: `k + 1` steps to position 3 leave `chain` from `pos`; then
`b16`. -/
theorem steps (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i : Nat}
    {R : MachineState → Prop} :
    ∀ (k pos : Nat) {v : List UInt8} {m : MachineData}, pos + (k + 1) = 3 → v.length = 16 →
      Keep r x E i m → Regs r m i pos → BytesAt m.dmem (r.off 64) v →
      (∀ m', Keep r x E i m' → Regs r m' i 3 →
        BytesAt m'.dmem (r.off 64) (chain r.pp r.e i pos (k + 1) v) →
        Eventually (step1 Host.exe) R ⟨m', r.pc b16Offset⟩) →
      Eventually (step1 Host.exe) R ⟨m, r.pc b19Offset⟩
  | 0, pos, v, m, hk, hv, hK, hR, hval, cont =>
    step hp hc hpre hx hE (by omega) hv hK hR hval fun m' h1 h2 h3 ↦ by
      simp only [show pos + 1 = 3 by omega, ↓reduceIte] at h2 ⊢
      exact cont m' h1 h2 (by rw [chain_succ, chain_zero]; exact h3)
  | k + 1, pos, v, m, hk, hv, hK, hR, hval, cont =>
    step hp hc hpre hx hE (by omega) hv hK hR hval fun m' h1 h2 h3 ↦ by
      simp only [show pos + 1 ≠ 3 by omega, ↓reduceIte]
      exact steps hp hc hpre hx hE k (pos + 1) (by omega) (length_th _ _ _) h1 h2 h3
        fun m'' g1 g2 g3 ↦ cont m'' g1 g2 (by rw [chain_succ]; exact g3)

end

end NativeRustcX64.XmssVerifyProof.Chains
