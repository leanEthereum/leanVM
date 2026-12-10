module

public import NativeRustcX64.WotsLeaf.ChainStepJ

/-!
# A chain's steps on x86-64

A step leaves `th` of the step's address and the chain's value (`step`, by `hashBytes_short`); the
steps from position `pos` to 15 leave the chain's end, `chain` from `pos` (`steps`), at `b5`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

@[expose] public section

theorem chain_succ (seed : List UInt8) (key : OtsKey) (i s k : Nat) (v : List UInt8) :
    chain seed key i s (k + 1) v =
      chain seed key i (s + 1) k (th seed (key.adrs 0 i.toUInt32 s.toUInt32) v) := by
  unfold chain
  rw [List.range'_succ, List.foldl_cons]

theorem chain_zero (seed : List UInt8) (key : OtsKey) (i s : Nat) (v : List UInt8) :
    chain seed key i s 0 v = v := rfl

theorem length_keyAdrs_c (key : OtsKey) (a b : UInt32) : (key.adrs 0 a b).length = 22 := by
  simp [OtsKey.adrs, adrs, length_be32_c, length_be64_c]

theorem length_th_c {seed adrs v : List UInt8} (hs : seed.length = 18) (ha : adrs.length = 22)
    (hv : v.length = 18) : (th seed adrs v).length = 18 := by
  have h : (seed ++ adrs ++ v).length < 136 := by simp [hs, ha, hv]
  rw [th, NativeRustcX64.InlineTh.hashBytes_short h, List.take_take]
  simp [length_keccakF]

theorem length_chain_c {seed : List UInt8} (hs : seed.length = 18) (key : OtsKey) (i : Nat) :
    ∀ (s k : Nat) {v : List UInt8}, v.length = 18 → (chain seed key i s k v).length = 18
  | _, 0, _, hv => hv
  | s, k + 1, _, hv => by
    rw [chain_succ]
    exact length_chain_c hs key i (s + 1) k (length_th_c hs (length_keyAdrs_c _ _ _) hv)

/-- The step's value: `th` of the address and the value. -/
theorem th_eq (seed A v : List UInt8) (h : (seed ++ A ++ v).length < 136) :
    (keccakF (xorBlock (List.replicate 200 0) (finalBlock (seed ++ A ++ v)))).take 18 =
      th seed A v := by
  rw [th, NativeRustcX64.InlineTh.hashBytes_short h, List.take_take]
  rfl

section
variable [Host] {r : Run}

/-- **A step**: the chain's value becomes `th` of the step's address and the value. -/
theorem step (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 36) {i : Nat} {E : List UInt8} (hE : E.length ≤ 648)
    {pos : Nat} (hpos : pos ≤ 14) {v : List UInt8} (hv : v.length = 18)
    {R : MachineState → Prop} {m : MachineData}
    (h : r.StepIn x i E v pos m)
    (cont : ∀ m', r.StepIn x i E (th r.seed (r.key.adrs 0 i.toUInt32 pos.toUInt32) v) (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b5Offset else r.pcAt b8Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b8Offset⟩ :=
  seg_b8 hp hc hpre hx hE hpos hv h.1 h.2.1 h.2.2.1 h.2.2.2.1 ⟨h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩
    fun m' h' ↦ cont m' (by
      rwa [th_eq _ _ _ (by rw [List.length_append, List.length_append, Run.length_seedR,
        Run.length_adrsOf, hv]; omega)] at h')

/-- **The steps from position `pos`**: `k + 1` steps to position 15 leave `chain` from `pos`; then
`b5`. -/
theorem steps (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 36) {i : Nat} {E : List UInt8} (hE : E.length ≤ 648)
    {R : MachineState → Prop} :
    ∀ (k pos : Nat) {v : List UInt8} {m : MachineData}, pos + (k + 1) = 15 → v.length = 18 →
      r.StepIn x i E v pos m →
      (∀ m', r.StepIn x i E (chain r.seed r.key i pos (k + 1) v) 15 m' →
        Eventually (step1 Host.exe) R ⟨m', r.pcAt b5Offset⟩) →
      Eventually (step1 Host.exe) R ⟨m, r.pcAt b8Offset⟩
  | 0, pos, v, m, hk, hv, h, cont =>
    step hp hc hpre hx hE (by omega) hv h fun m' h' ↦ by
      simp only [show pos + 1 = 15 by omega, ↓reduceIte]
      refine cont m' ?_
      rw [chain_succ, chain_zero]
      rwa [show pos + 1 = 15 by omega] at h'
  | k + 1, pos, v, m, hk, hv, h, cont =>
    step hp hc hpre hx hE (by omega) hv h fun m' h' ↦ by
      simp only [show pos + 1 ≠ 15 by omega, ↓reduceIte]
      exact steps hp hc hpre hx hE k (pos + 1) (by omega) (length_th_c (Run.length_seedR r) (length_keyAdrs_c _ _ _) hv) h'
        fun m'' g ↦ cont m'' (by rw [chain_succ]; exact g)

end

end

end NativeRustcX64.WotsLeafProof
