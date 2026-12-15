module

public import NativeRustcArm.XmssVerify.Basic

/-!
# `xmss_verify` from its regions

The regions' statements (`ParseSpec`, ..., `FoldSpec`) compose: from the entry the machine
inevitably returns `xmssVerifyBytes` of the raw input bytes and the leaf index (`run_correct`). Verification is
`false` without a codeword (`Run.verify_none`), else the fold of the chain ends' leaf up the path,
compared with the key's root (`Run.verify_some`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Xmss.XmssVerify

public section

namespace Run

variable (r : Run)

/-- `xmssVerifyBytes` is `verify` of the run's key, message and signature. -/
theorem xmssVerifyBytes_eq : xmssVerifyBytes r.pkB r.msgB r.sigB r.e = verify r.pk r.msgB r.sig := by
  unfold xmssVerifyBytes
  rfl

/-- `wots_leaf` of the run: the leaf of the chain ends of the digest's codeword, if any. -/
theorem wotsLeaf_eq_map :
    wotsLeaf r.pp r.pk.merkleRoot r.e r.msgB r.sig.randomizer r.sig.chainValues =
    (codeword r.digest).map fun x ↦ wotsLeafHash r.pp r.e (chainEnds r.pp r.e x r.sig.chainValues) := by
  unfold wotsLeaf
  rfl

/-- A digest that is not a codeword: verification is `false`. -/
theorem verify_none (h : codeword r.digest = none) : verify r.pk r.msgB r.sig = false := by
  unfold verify
  rw [show r.pk.publicParam = r.pp from rfl, show r.sig.leafIndex = r.e from rfl, wotsLeaf_eq_map, h]
  rfl

/-- A codeword `x`: verification compares the root of the chain ends' leaf with the key's. -/
theorem verify_some {x : List UInt8} (h : codeword r.digest = some x) : verify r.pk r.msgB r.sig =
    (root r.pp r.e r.sig.path (wotsLeafHash r.pp r.e (chainEnds r.pp r.e x r.sig.chainValues)) ==
      r.pk.merkleRoot) := by
  unfold verify
  rw [show r.pk.publicParam = r.pp from rfl, show r.sig.leafIndex = r.e from rfl, wotsLeaf_eq_map, h]
  rfl

end Run

variable [NativeRustcArm.Host]

/-- A region's conclusion at a state with its pc. -/
theorem at_pc {r : Run} {j : Nat} {P : MachineData → Prop} {Q : MachineState → Prop}
    (h : ∀ m, P m → Eventually (step1 NativeRustcArm.Host.exe) Q ⟨m, r.pc j⟩) :
    ∀ st : MachineState, st.pc = r.pc j ∧ P st.data → Eventually (step1 NativeRustcArm.Host.exe) Q st := by
  rintro ⟨m, pc⟩ ⟨hpc, hm⟩
  cases hpc
  exact h m hm

/-- **`xmss_verify` from its regions**: from the entry the machine inevitably returns
`xmssVerifyBytes` of the input buffers and the leaf index `r.e`. -/
theorem run_correct (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    (h1 : ParseSpec) (h2 : DigestSpec) (h3 : CodewordSpec) (h4 : ChainsSpec) (h5 : LeafSpec)
    (h6 : FoldSpec) :
    Eventually (step1 NativeRustcArm.Host.exe) (r.Done (xmssVerifyBytes r.pkB r.msgB r.sigB r.e)) ⟨r.m0, NativeRustcArm.Host.addrOf r.k⟩ := by
  have e1 := h1 r hp hc hpre r.m0 rfl
  rw [b0Offset, Nat.add_zero] at e1
  refine Eventually.bind e1 (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (h2 r hp hc hpre m hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (h3 r hp hc hpre m hm) fun st hst ↦ ?_
  rw [r.xmssVerifyBytes_eq]
  rcases hst with ⟨hnone, hdone⟩ | ⟨x, hx, hpc, hch⟩
  · rw [r.verify_none hnone]
    exact .done _ hdone
  rw [r.verify_some hx]
  refine Eventually.bind (at_pc (h4 x r hp hc hpre) st ⟨hpc, hch⟩) fun st' hst' ↦ ?_
  refine Eventually.bind (at_pc (h5 _ r hp hc hpre) st' hst') fun st'' hst'' ↦ ?_
  exact at_pc (fun m hm ↦ h6 _ r hp hc hpre m hm) st'' hst''

end

end NativeRustcArm.XmssVerifyProof
