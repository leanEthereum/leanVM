module

public import NativeRustcVmX64.Program.Evaluate.Exit

/-!
# `evaluate`: the memory its loop keeps (x86-64)

The frame's cursor (`fC`, offset `40`) and `block_value`'s result (`fR`, offset `120`), kept by the
blocks that miss them (`missK`: `cur_keep`, `res_keep`) and by the callees below the frame
(`cur_callee`, `res_callee`); `low`'s weights (`LowAt`), kept likewise (`low_keep`). `Spec.pre`: a callee's contract with a fact about its entry state carried to its
postcondition.
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm.Program.Evaluate
open NativeRustcVmX64.Vm.ProgramEvaluate
open NativeRustcVm (wordOf ewOf ewsOf WordAt EWAt EWsAt)
open NativeRustcVm.Transcript (OptEWAt off)

@[expose] public section

/-- The frame's cursor slot. -/
abbrev fC (m0 : MachineData) : BitVec 64 := stackBelow m0 224 + BitVec.ofNat 64 40
/-- The frame's slot for `block_value`'s result. -/
abbrev fR (m0 : MachineData) : BitVec 64 := stackBelow m0 224 + BitVec.ofNat 64 120

/-- `low` holds the weights `xs`. -/
def LowAt (m0 m : MachineData) (xs : List EW) : Prop := EWsAt m.dmem (lA m0) xs

end

public section

variable {m0 : MachineData}

theorem Spec.pre [Host] {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec e P Q) (R : MachineData → Prop) :
    Spec e (fun m ↦ P m ∧ R m) (fun m m' ↦ R m ∧ Q m m') := fun m ⟨hp, hr⟩ ↦
  (h m hp).mono fun _ ⟨a, b, c⟩ ↦ ⟨a, b, hr, c⟩

theorem missK_spec {S : SState} (h : missK S = true) {w : Write} (hw : w ∈ S.mem) :
    w.r = 0 ∧ (w.off + w.n ≤ 40 ∨ 48 ≤ w.off) ∧ (w.off + w.n ≤ 72 ∨ 96 ≤ w.off) ∧
      (w.off + w.n ≤ 120 ∨ 176 ≤ w.off) := by
  have := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- A frame byte from `lo` to `hi` that the block's writes (`missK`) miss. -/
theorem frame_keep [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hb : env.regions[0]? = some (stackBelow m0 224, 232)) (hk : missK S = true) {j : Nat}
    (hj : (40 ≤ j ∧ j < 48) ∨ (72 ≤ j ∧ j < 96) ∨ (120 ≤ j ∧ j < 176)) :
    m.dmem.get? (stackBelow m0 224 + BitVec.ofNat 64 j) =
      env.mem0.get? (stackBelow m0 224 + BitVec.ofNat 64 j) := by
  rw [hm.mem 0 _ 232 hb j (by omega), memByte]
  cases hf : findWrite 0 j S.mem with
  | none => rfl
  | some vt =>
    obtain ⟨w, hw, -, h1, h2, -⟩ := findWrite_spec hf
    have := missK_spec hk hw
    omega

theorem cur_keep [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hb : env.regions[0]? = some (stackBelow m0 224, 232)) (hk : missK S = true) {w : UInt64}
    (h : WordAt env.mem0 (fC m0) w) : WordAt m.dmem (fC m0) w := fun i hi ↦ by
  rw [NativeRustcVm.length_wordBytes] at hi
  rw [NativeRustcVm.addr_add_add, frame_keep hm hb hk (by omega), ← NativeRustcVm.addr_add_add]
  exact h i (by rw [NativeRustcVm.length_wordBytes]; exact hi)

theorem res_keep [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hb : env.regions[0]? = some (stackBelow m0 224, 232)) (hk : missK S = true) {x : Option EW}
    (h : OptEWAt env.mem0 (fR m0) x) : OptEWAt m.dmem (fR m0) x := by
  have kb : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 32 →
      NativeRustcVm.BytesAt env.mem0 (fR m0 + BitVec.ofNat 64 o) bs →
      NativeRustcVm.BytesAt m.dmem (fR m0 + BitVec.ofNat 64 o) bs := fun hl hb' i hi ↦ by
    rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add,
      frame_keep hm hb hk (by omega), ← NativeRustcVm.addr_add_add, ← NativeRustcVm.addr_add_add]
    exact hb' i hi
  have k0 : ∀ {w : UInt64}, WordAt env.mem0 (fR m0) w → WordAt m.dmem (fR m0) w := fun hw ↦ by
    have := kb (o := 0) (bs := NativeRustcVm.wordBytes _)
      (by simp [NativeRustcVm.length_wordBytes]) (by rwa [NativeRustcVm.addr_add_zero])
    rwa [NativeRustcVm.addr_add_zero] at this
  cases x with
  | none => exact k0 h
  | some v =>
    exact ⟨k0 h.1, kb (o := 8) (bs := NativeRustcVm.ewBytes _)
      (by simp [NativeRustcVm.length_ewBytes]) h.2⟩

/-- `low` kept by a block whose writes are all in the frame. -/
theorem low_keep [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hb : env.regions[4]? = some (lA m0, nL)) (hk : missK S = true) {xs : List EW}
    (hl : 24 * xs.length ≤ nL) (h : EWsAt env.mem0 (lA m0) xs) : EWsAt m.dmem (lA m0) xs := by
  have hno : S.mem.all (fun w ↦ w.r != 4) = true :=
    List.all_eq_true.mpr fun w hw ↦ by simp [(missK_spec hk hw).1]
  have := region_keep hm hb hno (o := 0) (bs := xs.flatMap NativeRustcVm.ewBytes)
    (by simp [NativeRustcVm.length_ewBytes]; omega) (by rwa [NativeRustcVm.addr_add_zero])
  rwa [NativeRustcVm.addr_add_zero] at this

/-- A complete extension word within the frame's protected slots. -/
theorem ew_frame_keep [Kraken.Labels] {env : Env} {T : SState} {m : MachineData} {o : Nat}
    (hm : Match env T m) (hb : env.regions[0]? = some (stackBelow m0 224, 232))
    (hk : missK T = true) (hslot : 120 ≤ o ∧ o + 24 ≤ 176) {v : EW}
    (h : EWAt env.mem0 (stackBelow m0 224 + BitVec.ofNat 64 o) v) :
    EWAt m.dmem (stackBelow m0 224 + BitVec.ofNat 64 o) v := by
  intro i hi
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [NativeRustcVm.addr_add_add, frame_keep hm hb hk (by right; right; omega),
    ← NativeRustcVm.addr_add_add]
  exact h i (by rwa [NativeRustcVm.length_ewBytes])

/-- A callee below the frame keeps the frame's bytes above its call slot. -/
theorem frame_callee (h : P m0) {mc m' : MachineData} (hsp : rspOf mc = stackBelow m0 224)
    {S : Nat} (hS : 224 + S ≤ NE) {W : BitVec 64 → Prop}
    (hq : SameOutside mc.dmem m'.dmem (fun q ↦ InRange (stackBelow mc S) S q ∨ W q))
    {j : Nat} (hj : j < 232) (hW : ¬W (stackBelow m0 224 + BitVec.ofNat 64 j)) :
    m'.dmem.get? (stackBelow m0 224 + BitVec.ofNat 64 j) =
      mc.dmem.get? (stackBelow m0 224 + BitVec.ofNat 64 j) := by
  refine hq _ fun hin ↦ hin.elim (fun h1 ↦ ?_) hW
  exact (NativeRustcVmX64.Transcript.inRange_callee hsp h.st.2.1 h.st.1 hS h1).2
    (NativeRustcVm.inRange_add hj (by omega))

end

end NativeRustcVmX64.Program.Evaluate
