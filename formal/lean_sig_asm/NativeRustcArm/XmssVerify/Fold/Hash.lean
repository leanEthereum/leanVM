module

public import NativeRustcArm.XmssVerify.Fold.Head

/-!
# The fold's node hash

From `b56`, hasher A zero at `2704` (`AtHash`): `update` with `P` and the node's address, the
clone into hasher B at `1616` (`memcpy`), `update` of B with the children, `finalize` of B into
`2704`: the node, `th` of the children at the node's address (`hash`, to `AtNode` at `b61`). Each
block between two calls only sets the call's arguments (`postCall`).
-/

namespace NativeRustcArm.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcArm.Sym LeanVM.Protocol.KeccakHash
open NativeRustcArm.Xmss.XmssVerify

public section

/-- **After the node's hash** at level `z`: the node `v` at `2704`. -/
@[expose] def AtNode (r : Run) (z : Nat) (v : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ Keep r z m ∧ BytesAt m.dmem (r.off 2704) v

/-- **The node, through the hasher**: the hash of `P`, the node's address and the children,
truncated. -/
theorem foldStep_hash (r : Run) (cur : List UInt8) (z : Nat) :
    foldStep r cur z = (hashBytes ([] ++ r.pp ++ nodeAddr r z ++ children r cur z)).take 16 := by
  rw [List.nil_append, foldStep, node, th, nodeAddr]

variable [NativeRustcArm.Host] {r : Run}

/-- **A block setting a call's arguments, then the call**: the block, run from `postS`, writes
nothing and keeps the callee-saved registers; the callee's contract from where it calls; then the
machine at `j'`. -/
theorem postCall (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt code j) (hj : j + ds.length = j') {S' : SState} {l : Label}
    (hx : exec ds postS = some (S', .call l)) (hsv : keeps postS S' = true) (hmem : S'.mem = [])
    {z : Nat} {m : MachineData} (hK : Keep r z m) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) P Q)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → Keep r z m₁ → m₁.dmem = m.dmem → P m₁ ∧
      ∀ m₂, Q m₁ m₂ → Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm0 : Match (r.env m) postS m :=
    r.match_frame hpre hK.1 ⟨known_ptr hK.2.2.2.2.2.2.2.2.2, known_ptr hK.1.2.1, trivial⟩
      trivial trivial trivial
  refine blk r hp hb (by rintro rfl; cases hx) hx hwf hm0 fun st hm hpc ↦ ?_
  have hd := hm.dmem_eq hwf hmem
  obtain ⟨hP, hc⟩ := h st.data hm (hK.of_same (hm0.saved hm hwf rfl hsv) hd) hd
  refine call_then hpc hspec hP fun st' hpc' hq ↦ ?_
  obtain ⟨m₂, pc⟩ := st'
  simp only at hpc'
  subst hpc'
  rw [hj]
  exact hc m₂ hq

/-- **The node's hash**: from `b56` at level `z` from the value `cur` to `b61`, the node at
`2704`. -/
theorem hash (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    (hcur : cur.length = 16) {m : MachineData} (h : AtHash r z cur m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b61Offset ∧ AtNode r z (foldStep r cur z) st.data)
      ⟨m, r.pc b56Offset⟩ := by
  obtain ⟨hz, hK, h0, hA, hC⟩ := h
  have hlc := length_children (r := r) hcur hz
  have hla := length_nodeAddr r z
  have hN : updateStack ≤ finalizeStack := by decide
  -- `update(A, P)`
  refine postCall hp hpre b56_in_code rfl run_b56 (by decide) rfl hK hc.2.2.1
    fun m₁ hm₁ hK₁ hd₁ ↦ ?_
  have r0 : Run.RegIs m₁ .X0 (r.off 2704) := regIs_ptr hm₁ rfl
  have r1 : Run.RegIs m₁ .X1 (r.off 32) := regIs_ptr hm₁ rfl
  have r2 : m₁.regs.X2.toNat = 16 := x2_eq hm₁ rfl (by decide)
  have hH0 : HasherHolds (bytesOf m₁.dmem (r.off 2704) 344) [] := by
    rw [hd₁, ← List.length_replicate (n := 344) (a := (0 : UInt8)), bytesOf_of_bytesAt h0]
    exact holds_new
  refine ⟨r.update_pre hpre hK₁.1 r0 r1 r2 (by decide) (by decide) (by decide) ⟨_, hH0⟩,
    fun m₂ hQ ↦ ?_⟩
  obtain ⟨hH, hout, hS⟩ := r.update_out r0 r1 r2 hQ
  have hH1 := hH _ hH0
  rw [pp_bytes hK₁.2.1] at hH1
  have hK₂ := hK₁.of_call hpre hS (by decide) (by decide) hN hout
  have hA₂ := r.bytesAt_of_call hpre hK₁.1 (by decide) hN hout (by omega) (by omega)
    (hd₁ ▸ hA)
  have hC₂ := r.bytesAt_of_call hpre hK₁.1 (by decide) hN hout (by omega) (by omega)
    (hd₁ ▸ hC)
  -- `update(A, address)`
  refine postCall hp hpre b57_in_code rfl run_b57 (by decide) rfl hK₂ hc.2.2.1
    fun m₃ hm₃ hK₃ hd₃ ↦ ?_
  have r0 : Run.RegIs m₃ .X0 (r.off 2704) := regIs_ptr hm₃ rfl
  have r1 : Run.RegIs m₃ .X1 (r.off 2640) := regIs_ptr hm₃ rfl
  have r2 : m₃.regs.X2.toNat = 16 := x2_eq hm₃ rfl (by decide)
  rw [← hd₃] at hH1 hA₂ hC₂
  refine ⟨r.update_pre hpre hK₃.1 r0 r1 r2 (by decide) (by decide) (by decide) ⟨_, hH1⟩,
    fun m₄ hQ ↦ ?_⟩
  obtain ⟨hH, hout, hS⟩ := r.update_out r0 r1 r2 hQ
  have hH2 := hH _ hH1
  rw [← hla, bytesOf_of_bytesAt hA₂] at hH2
  have hK₄ := hK₃.of_call hpre hS (by decide) (by decide) hN hout
  have hC₄ := r.bytesAt_of_call hpre hK₃.1 (by decide) hN hout (by omega) (by omega) hC₂
  -- the clone: `memcpy(B, A, 344)`
  refine postCall hp hpre b58_in_code rfl run_b58 (by decide) rfl hK₄ hc.1
    fun m₅ hm₅ hK₅ hd₅ ↦ ?_
  have r0 : Run.RegIs m₅ .X0 (r.off 1616) := regIs_ptr hm₅ rfl
  have r1 : Run.RegIs m₅ .X1 (r.off 2704) := regIs_ptr hm₅ rfl
  have r2 : m₅.regs.X2.toNat = 344 := x2_eq hm₅ rfl (by decide)
  rw [← hd₅] at hH2 hC₄
  refine ⟨r.memcpy_pre hpre hK₅.1 r0 r1 r2 (by decide) (by decide) (by decide), fun m₆ hQ ↦ ?_⟩
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  have hB' := bytesOf_of_bytesAt hB
  rw [Hasher.length_bytesOf] at hB'
  rw [← hB'] at hH2
  have hK₆ := hK₅.of_call hpre hS (by decide) (by decide) (by decide) hout
  have hC₆ := r.bytesAt_of_call hpre hK₅.1 (by decide) (by decide) hout (by omega) (by omega) hC₄
  -- `update(B, children)`
  refine postCall hp hpre b59_in_code rfl run_b59 (by decide) rfl hK₆ hc.2.2.1
    fun m₇ hm₇ hK₇ hd₇ ↦ ?_
  have r0 : Run.RegIs m₇ .X0 (r.off 1616) := regIs_ptr hm₇ rfl
  have r1 : Run.RegIs m₇ .X1 (r.off 3800) := regIs_ptr hm₇ rfl
  have r2 : m₇.regs.X2.toNat = 32 := x2_eq hm₇ rfl (by decide)
  rw [← hd₇] at hH2 hC₆
  refine ⟨r.update_pre hpre hK₇.1 r0 r1 r2 (by decide) (by decide) (by decide) ⟨_, hH2⟩,
    fun m₈ hQ ↦ ?_⟩
  obtain ⟨hH, hout, hS⟩ := r.update_out r0 r1 r2 hQ
  have hH3 := hH _ hH2
  rw [← hlc, bytesOf_of_bytesAt hC₆] at hH3
  have hK₈ := hK₇.of_call hpre hS (by decide) (by decide) hN hout
  -- `finalize(A, B)`
  refine postCall hp hpre b60_in_code rfl run_b60 (by decide) rfl hK₈ hc.2.2.2.1
    fun m₉ hm₉ hK₉ hd₉ ↦ ?_
  have r0 : Run.RegIs m₉ .X0 (r.off 2704) := regIs_ptr hm₉ rfl
  have r1 : Run.RegIs m₉ .X1 (r.off 1616) := regIs_ptr hm₉ rfl
  rw [← hd₉] at hH3
  refine ⟨r.finalize_pre hpre hK₉.1 r0 r1 (by decide) (by decide) (by decide) ⟨_, hH3⟩,
    fun m₁₀ hQ ↦ ?_⟩
  obtain ⟨hD, hout, hS⟩ := r.finalize_out r0 r1 hQ
  rw [finalize_eq hH3, ← hashBytes] at hD
  refine .done _ ⟨rfl, hz, hK₉.of_call hpre hS (by decide) (by decide) le_rfl hout, ?_⟩
  rw [foldStep_hash]
  rw [← List.take_append_drop 16 (hashBytes _)] at hD
  exact BytesAt.left hD

end

end NativeRustcArm.XmssVerifyProof.Fold
