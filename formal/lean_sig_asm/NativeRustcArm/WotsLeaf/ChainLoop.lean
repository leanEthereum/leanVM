module

public import NativeRustcArm.WotsLeaf.ChainB5
public import NativeRustcArm.WotsLeaf.ChainStepSpec

/-!
# The chains' loops

`steps`: a chain's steps from `b8` to `b5` (by `StepSpec`); `chain_i`: chain `i` from `b6` to the
next chain; `chains_loop`: all 72; `chains_spec`.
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

/-- **A chain's steps**: from `b8` at position `pos` to `b5` with the chain's end. -/
theorem steps (hstep : StepSpec) (hp : Placed code k) (hc : Callees) {m0 : MachineData} {i : Nat}
    (hpre : WotsLeafPre m0) (hi : i < 72) :
    ∀ (d : Nat) {m : MachineData} {pos : Nat} {v : List UInt8}, pos + d = 2 → CS m0 m i pos v →
      v.length = 18 →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + b5Offset) ∧
          CT m0 st.data i (Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i pos
            (3 - pos) v))
        ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  intro d
  induction d with
  | zero =>
    intro m pos v hpd hS hv
    have hpos : pos = 2 := by omega
    subst hpos
    refine Eventually.bind (hstep k hp hc hpre hi hS (by omega) hv) fun st h ↦ ?_
    rcases h with ⟨-, hpc, hT⟩ | ⟨h3, -, -⟩
    · refine .done _ ⟨hpc, ?_⟩
      have : Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i 2 (3 - 2) v =
          stepVal m0 i 2 v := by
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
      have e : Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i pos (3 - pos) v =
          Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i (pos + 1)
            (3 - (pos + 1)) (stepVal m0 i pos v) := by
        rw [show 3 - pos = (3 - (pos + 1)) + 1 by omega, chain_succ]
        rfl
      rw [e]
      exact ih (by omega) hS' hv'

/-- **Chain `i`**: from `b6` to the next chain's head (`b6`) or, after chain 71, to `b37`. -/
theorem chain_i (hstep : StepSpec) (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {i : Nat}
    (hpre : WotsLeafPre m0) (hI : CI m0 m i) (hi : i < 72) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = (if i + 1 = 72 then Host.addrOf (k + b37Offset) else Host.addrOf (k + b6Offset)) ∧
        CI m0 st.data (i + 1))
      ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  have hsv := digestsOfMem_getD m0 hi
  have hce : chainEnd m0 i = Sphincs.chain (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0)) i
      (digit m0 i) (3 - digit m0 i) (sigVal m0 i) := by
    unfold chainEnd; rw [hsv]; rfl
  refine Eventually.bind (head6 hp hpre hI hi) fun st h ↦ ?_
  obtain ⟨d', pc'⟩ := st
  rcases h with ⟨h3, hpc, hT⟩ | ⟨h3, hpc, hH⟩
  · simp only at hpc
    subst hpc
    have : chainEnd m0 i = sigVal m0 i := by
      rw [hce, h3]; simp [Sphincs.chain]
    rw [← this] at hT
    exact step5 hp hpre hT hi
  · simp only at hpc
    subst hpc
    refine Eventually.bind (step7 hp hpre hH hi (length_sigVal m0 i)) fun st h ↦ ?_
    obtain ⟨d'', pc''⟩ := st
    obtain ⟨hpc, hS⟩ := h
    simp only at hpc
    subst hpc
    refine Eventually.bind (steps hstep hp hc hpre hi (2 - digit m0 i) (by omega) hS (length_sigVal m0 i))
      fun st h ↦ ?_
    obtain ⟨d3, pc3⟩ := st
    obtain ⟨hpc, hT⟩ := h
    simp only at hpc
    subst hpc
    rw [← hce] at hT
    exact step5 hp hpre hT hi

/-- **All chains**: from the head of chain `i` to `b37`. -/
theorem chains_loop (hstep : StepSpec) (hp : Placed code k) (hc : Callees) {m0 : MachineData}
    (hpre : WotsLeafPre m0) :
    ∀ (d : Nat) {m : MachineData} {i : Nat}, i + d = 72 → 1 ≤ d → CI m0 m i →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + b37Offset) ∧ CI m0 st.data 72)
        ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  intro d
  induction d with
  | zero => intro m i h h1; omega
  | succ d ih =>
    intro m i hid _ hI
    refine Eventually.bind (chain_i hstep hp hc hpre hI (by omega)) fun st h ↦ ?_
    obtain ⟨d', pc'⟩ := st
    obtain ⟨hpc, hI'⟩ := h
    simp only at hpc hI'
    by_cases h72 : i + 1 = 72
    · simp only [h72, ↓reduceIte] at hpc
      subst hpc
      rw [h72] at hI'
      exact .done _ ⟨rfl, hI'⟩
    · simp only [h72, ↓reduceIte] at hpc
      subst hpc
      exact ih (by omega) (by omega) hI'

/-- **The chains' region.** -/
theorem chains_spec (hstep : StepSpec) : ChainsSpec := by
  intro k m0 m hp hc hpre hR
  have hB : CB m0 m :=
    { sp := hR.sp, x20 := hR.x20, x26 := hR.x26, x27 := hR.x27, x29 := hR.x29, x22 := hR.x22,
      c384 := hR.c384, c392 := hR.c392, slots := hR.slots, c28 := hR.c28, c16 := hR.c16,
      c12 := hR.c12, c416 := hR.c416, c408 := hR.c408, c400 := hR.c400, digits := hR.digits,
      same := hR.same, kept := hR.kept }
  have hI : CI m0 m 0 :=
    { toCB := hB, x7 := hR.x7, x8 := hR.x8, x10 := hR.x10, x12 := hR.x12,
      ends := by intro i hi; simp [endsBefore] at hi }
  refine Eventually.bind (chains_loop hstep hp hc hpre 72 (by omega) (by omega) hI) fun st h ↦ ?_
  obtain ⟨hpc, hI72⟩ := h
  exact .done _ ⟨hpc, ⟨hI72.sp, hI72.x20, hI72.x26, hI72.x29, hI72.c384, hI72.slots, hI72.c28,
    hI72.c16, hI72.c12, hI72.digits, hI72.ends, hI72.same, hI72.kept⟩⟩

end

end NativeRustcArm.WotsLeaf
