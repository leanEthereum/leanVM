module

public import NativeRustcArm.WotsLeaf.ChainB3
public import NativeRustcArm.WotsLeaf.ChainStepSpec

/-!
# The chains' loops

`steps`: a chain's steps from `b6` to `b3` (by `StepSpec`); `chain_i`: chain `i` from `b4` to the
next chain; `chains_loop`: all 36; `chains_spec`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

theorem chain_succ (seed : List UInt8) (key : Sphincs.OtsKey) (i pos n : Nat) (v : List UInt8) :
    Sphincs.chain seed key i pos (n + 1) v =
      Sphincs.chain seed key i (pos + 1) n (Sphincs.th seed (key.adrs 0 i.toUInt32 pos.toUInt32) v) := by
  unfold Sphincs.chain
  rw [List.range'_succ, List.foldl_cons]

variable [Host] {k : Nat}

/-- **A chain's steps**: from `b6` at position `pos` to `b3` with the chain's end. -/
theorem steps (hstep : StepSpec) (hp : Placed code k) (hc : Callees) {m0 : MachineData} {i : Nat}
    (hpre : WotsLeafPre m0) (hi : i < 36) :
    ∀ (d : Nat) {m : MachineData} {pos : Nat} {v : List UInt8}, pos + d = 14 → CS m0 m i pos v →
      v.length = 18 →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + b3Offset) ∧
          CT m0 st.data i (Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i pos
            (15 - pos) v))
        ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  intro d
  induction d with
  | zero =>
    intro m pos v hpd hS hv
    have hpos : pos = 14 := by omega
    subst hpos
    refine Eventually.bind (hstep k hp hc hpre hi hS (by omega) hv) fun st h ↦ ?_
    rcases h with ⟨-, hpc, hT⟩ | ⟨h3, -, -⟩
    · refine .done _ ⟨hpc, ?_⟩
      have : Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i 14 (15 - 14) v =
          stepVal m0 i 14 v := by
        simp [Sphincs.chain, stepVal]
      rw [this]; exact hT
    · omega
  | succ d ih =>
    intro m pos v hpd hS hv
    refine Eventually.bind (hstep k hp hc hpre hi hS (by omega) hv) fun st h ↦ ?_
    rcases h with ⟨h3, -, -⟩ | ⟨-, hpc, hS'⟩
    · omega
    · have hv' : (stepVal m0 i pos v).length = 18 := length_th _ _ _
      obtain ⟨d', pc'⟩ := st
      simp only at hpc
      subst hpc
      have e : Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i pos (15 - pos) v =
          Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i (pos + 1)
            (15 - (pos + 1)) (stepVal m0 i pos v) := by
        rw [show 15 - pos = (15 - (pos + 1)) + 1 by omega, chain_succ]
        rfl
      rw [e]
      exact ih (by omega) hS' hv'

/-- **Chain `i`**: from `b6` to the next chain's head (`b6`) or, after chain 71, to `b37`. -/
theorem chain_i (hstep : StepSpec) (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {i : Nat}
    (hpre : WotsLeafPre m0) (hI : CI m0 m i) (hi : i < 36) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = (if i + 1 = 36 then Host.addrOf (k + b35Offset) else Host.addrOf (k + b4Offset)) ∧
        CI m0 st.data (i + 1))
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have hsv := digestsOfMem_getD m0 hi
  have hce : chainEnd m0 i = Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i
      (digit m0 i) (15 - digit m0 i) (sigVal m0 i) := by
    unfold chainEnd; rw [hsv]; rfl
  refine Eventually.bind (head4 hp hpre hI hi) fun st h ↦ ?_
  obtain ⟨d', pc'⟩ := st
  rcases h with ⟨h3, hpc, hT⟩ | ⟨h3, hpc, hH⟩
  · simp only at hpc
    subst hpc
    have : chainEnd m0 i = sigVal m0 i := by
      rw [hce, h3]; simp [Sphincs.chain]
    rw [← this] at hT
    exact step3 hp hpre hT hi
  · simp only at hpc
    subst hpc
    refine Eventually.bind (step5 hp hpre hH hi (length_sigVal m0 i)) fun st h ↦ ?_
    obtain ⟨d'', pc''⟩ := st
    obtain ⟨hpc, hS⟩ := h
    simp only at hpc
    subst hpc
    refine Eventually.bind (steps hstep hp hc hpre hi (14 - digit m0 i) (by omega) hS (length_sigVal m0 i))
      fun st h ↦ ?_
    obtain ⟨d3, pc3⟩ := st
    obtain ⟨hpc, hT⟩ := h
    simp only at hpc
    subst hpc
    rw [← hce] at hT
    exact step3 hp hpre hT hi

/-- **All chains**: from the head of chain `i` to `b37`. -/
theorem chains_loop (hstep : StepSpec) (hp : Placed code k) (hc : Callees) {m0 : MachineData}
    (hpre : WotsLeafPre m0) :
    ∀ (d : Nat) {m : MachineData} {i : Nat}, i + d = 36 → 1 ≤ d → CI m0 m i →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + b35Offset) ∧ CI m0 st.data 36)
        ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  intro d
  induction d with
  | zero => intro m i h h1; omega
  | succ d ih =>
    intro m i hid _ hI
    refine Eventually.bind (chain_i hstep hp hc hpre hI (by omega)) fun st h ↦ ?_
    obtain ⟨d', pc'⟩ := st
    obtain ⟨hpc, hI'⟩ := h
    simp only at hpc hI'
    by_cases h36 : i + 1 = 36
    · simp only [h36, ↓reduceIte] at hpc
      subst hpc
      rw [h36] at hI'
      exact .done _ ⟨rfl, hI'⟩
    · simp only [h36, ↓reduceIte] at hpc
      subst hpc
      exact ih (by omega) (by omega) hI'

/-- **The chains' region.** -/
theorem chains_spec (hstep : StepSpec) : ChainsSpec := by
  intro k m0 m hp hc hpre hR
  have hB : CB m0 m :=
    { sp := hR.sp, x21 := hR.x21, x22 := hR.x22, x26 := hR.x26, x27 := hR.x27, x28 := hR.x28,
      x29 := hR.x29, c80 := hR.c80, c88 := hR.c88, c136 := hR.c136, slots := hR.slots,
      c20 := hR.c20, c8 := hR.c8, c16 := hR.c16, c124 := hR.c124, c112 := hR.c112,
      c108 := hR.c108, digits := hR.digits, same := hR.same, kept := hR.kept }
  have hI : CI m0 m 0 :=
    { toCB := hB, x10 := hR.x10, x12 := hR.x12, x13 := hR.x13,
      ends := by intro i hi; simp [endsBefore] at hi }
  refine Eventually.bind (chains_loop hstep hp hc hpre 36 (by omega) (by omega) hI) fun st h ↦ ?_
  obtain ⟨hpc, hI36⟩ := h
  exact .done _ ⟨hpc, ⟨hI36.sp, hI36.x26, hI36.x28, hI36.c80, hI36.c136, hI36.slots, hI36.c20,
    hI36.c8, hI36.c16, hI36.digits, hI36.ends, hI36.same, hI36.kept⟩⟩

end

end NativeRustcArm.WotsLeaf
