module

public import NativeRustcArm.SphincsVerify.Parse.Stage
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part1
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import NativeRustcArm.SphincsVerify.Parse.Stage

/-!
# The parse's layers: `b5` to `b17`

After the openings' loop the parse zeroes the paths' scratch (`b5`) and, for each of the first two
layers, copies its chain values and its counter from the raw signature to `112` and `56` (`40` for
layer 1), its path nodes to `6912` (`7012`), and moves the chain values through a chain of
`memcpy`s: to `12056` for layer 0, to `11256` for layer 1. It keeps no pointer word in the frame:
the addresses the later blocks store through are in callee-saved registers.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

variable (r : Run)

theorem B0_of_open [Kraken.Labels] {m : MachineData} (h : r.OpenMem 17 m.dmem) : Facts r m (B0 r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact Facts.cons r h1 (Facts.cons r h2 (Facts.cons r h3 (Facts.cons r h4 (Facts.nil r m))))

/-- The registers after the openings' loop. -/
def kn5 : List (XReg × Kind) :=
  [(.X19, .f 16056), (.X20, .s 0), (.X21, .f 112), (.X22, .s 3860), (.X23, .n 3960),
    (.X24, .f 7512)]

/-- The registers `b6` sets, which the next blocks keep. -/
def kn6 : List (XReg × Kind) :=
  [(.X19, .f 812), (.X20, .s 0), (.X21, .f 112), (.X22, .s 3860), (.X23, .n 3960),
    (.X24, .f 772), (.X25, .f 732), (.X26, .f 112), (.X28, .f 492)]

/-- The registers after `b10`. -/
def kn10 : List (XReg × Kind) :=
  [(.X19, .f 812), (.X20, .s 0), (.X21, .f 112), (.X22, .s 3860), (.X23, .f 15256),
    (.X24, .f 772), (.X25, .f 732), (.X26, .f 112), (.X28, .f 492)]

/-- The registers after `b12`. -/
def kn12 : List (XReg × Kind) :=
  [(.X19, .f 812), (.X20, .s 0), (.X21, .f 112), (.X22, .f 892), (.X23, .f 15256),
    (.X24, .f 772), (.X25, .f 732), (.X26, .f 112), (.X27, .f 852), (.X28, .f 492)]

/-- Layer 0 done: its chain values at `12056`, its path nodes, its counter, the base. -/
def LL0 (r : Run) : List Fact := ch0 r 12056 :: pa0 r :: ctr0 r :: B0 r

end

set_option Elab.async false

sym_block run_s5 := exec b5 (stageS kn5 [])
sym_block run_s6 := exec b6 (stageS kn5 [])
sym_block run_s7 := exec b7 (stageS kn6 [])
sym_block run_s8 := exec b8 (stageS kn6 [])
sym_block run_s9 := exec b9 (stageS kn6 [])
sym_block run_s10 := exec b10 (stageS kn6 [])
sym_block run_s11 := exec b11 (stageS kn10 [])
sym_block run_s12 := exec b12 (stageS kn10 [])
sym_block run_s13 := exec b13 (stageS kn12 [])
sym_block run_s14 := exec b14 (stageS kn12 [])
sym_block run_s15 := exec b15 (stageS kn12 [])
sym_block run_s16 := exec b16 (stageS kn12 [])
sym_block run_s17 := exec b17 (stageS kn12 [])

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b5`**: the paths' scratch `7012 .. 7512` zeroed. -/
theorem l5 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.AtOpen 17 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b6Offset ∧ PS r [] (B0 r) kn5 [] st.data) ⟨m, r.pc b5Offset⟩ := by
  obtain ⟨hF, hOM, h19, h20, h21, h22, h23, h24⟩ := h
  have hP : PS r [] (B0 r) kn5 [] m := by
    refine ⟨hF, Facts.nil r m, B0_of_open r hOM, ?_, fun _ h ↦ by simp at h⟩
    intro p hp
    simp only [kn5, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h19
    · show Run.RegIs m .X20 (r.sigPtr + BitVec.ofNat 64 0)
      rw [add_ofNat_zero]
      exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h24
  refine sset r hp hpre hc b5_in_code b5_next run_s5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 7012) (n := 500) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  obtain ⟨-, hSp, hL, hK, hC⟩ := hP
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  refine .done _ ⟨rfl, hF₂, Facts.nil r m₂, ?_, KR.after r hm₁ hS (by decide +kernel), fun _ h ↦ by simp at h⟩
  exact Facts.thru r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (by fdec [B0])
    (by fdec [B0]) (a := 7012) (n := 500) (by omega) (by fdec [B0]) hout hL

/-- **`b6`**: layer 0's counter and chain values from the raw signature to `56` and `112`, the
chain values moved to `16056`. -/
theorem l6 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (B0 r) kn5 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b7Offset ∧ PS r [] (ch0 r 16056 :: ctr0 r :: B0 r) kn6 [] st.data)
      ⟨m, r.pc b6Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b6_in_code b6_next run_s6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 16056) (b := 112) (n := 800) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
    (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hctr := sigCopy r hpre hF hm₁ (o := 56) (s := 3760) (n := 4) (by omega) (by omega) (by decide +kernel)
  have hch := sigCopy r hpre hF hm₁ (o := 112) (s := 3764) (n := 800) (by omega) (by omega)
    (by decide +kernel)
  have hB' : BytesAt m₂.dmem (r.off 16056) (slice r.sigBytes 3764 800) := by
    have hl : (slice r.sigBytes 3764 800).length = 800 := by simp [slice, r.hsig]
    rwa [bytesOf_eq hch hl] at hB
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (Ln := [ctr0 r])
    (by fdec []) (by fdec []) (a := 16056) (n := 800) (by omega) (by fdec []) hout
    (Facts.cons r hctr (Facts.nil r m₁)) hL
  exact .done _ ⟨rfl, hF₂, Facts.nil r m₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel),
    fun _ h ↦ by simp at h⟩

/-- **`b7`**: layer 0's path nodes from the raw signature to `6912`, the chain values moved to
`14456`. -/
theorem l7 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch0 r 16056 :: ctr0 r :: B0 r) kn6 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b8Offset ∧
        PS r [] (ch0 r 14456 :: pa0 r :: ctr0 r :: B0 r) kn6 [] st.data)
      ⟨m, r.pc b7Offset⟩ := by
  have hF := h.1
  refine shop r hp hpre hc b7_in_code b7_next run_s7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 14456) (b := 16056) (s := 3764) (n := 800) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by omega) (Ln := [pa0 r]) (kn' := kn6) h (by decide +kernel) (by decide +kernel)
    rfl rfl
    (fun m₁ hm₁ ↦ Facts.cons r (sigCopy r hpre hF hm₁ (o := 6912) (s := 4564) (n := 100)
      (by omega) (by omega) (by decide +kernel)) (Facts.nil r m₁)) (by fdec []) (by fdec []) (by decide +kernel)
    (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b8`**: layer 0's chain values moved from `14456` to `13656`. -/
theorem l8 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch0 r 14456 :: (pa0 r :: ctr0 r :: B0 r)) kn6 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b9Offset ∧ PS r [] (ch0 r 13656 :: (pa0 r :: ctr0 r :: B0 r)) kn6 [] st.data)
      ⟨m, r.pc b8Offset⟩ := by
  refine shop r hp hpre hc b8_in_code b8_next run_s8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 13656) (b := 14456) (s := 3764) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn6) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl (fun _ _ ↦ Facts.nil r _) (by fdec [])
    (by fdec []) (by decide +kernel) (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b9`**: layer 0's chain values moved from `13656` to `12856`. -/
theorem l9 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch0 r 13656 :: (pa0 r :: ctr0 r :: B0 r)) kn6 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b10Offset ∧ PS r [] (ch0 r 12856 :: (pa0 r :: ctr0 r :: B0 r)) kn6 [] st.data)
      ⟨m, r.pc b9Offset⟩ := by
  refine shop r hp hpre hc b9_in_code b9_next run_s9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 12856) (b := 13656) (s := 3764) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn6) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl (fun _ _ ↦ Facts.nil r _) (by fdec [])
    (by fdec []) (by decide +kernel) (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b10`**: layer 0's chain values moved from `12856` to `15256`. -/
theorem l10 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch0 r 12856 :: (pa0 r :: ctr0 r :: B0 r)) kn6 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b11Offset ∧ PS r [] (ch0 r 15256 :: (pa0 r :: ctr0 r :: B0 r)) kn10 [] st.data)
      ⟨m, r.pc b10Offset⟩ := by
  refine shop r hp hpre hc b10_in_code b10_next run_s10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 15256) (b := 12856) (s := 3764) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn10) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl (fun _ _ ↦ Facts.nil r _) (by fdec [])
    (by fdec []) (by decide +kernel) (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b11`**: layer 0's chain values moved from `15256` to `12056`. -/
theorem l11 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch0 r 15256 :: (pa0 r :: ctr0 r :: B0 r)) kn10 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b12Offset ∧ PS r [] (ch0 r 12056 :: (pa0 r :: ctr0 r :: B0 r)) kn10 [] st.data)
      ⟨m, r.pc b11Offset⟩ := by
  refine shop r hp hpre hc b11_in_code b11_next run_s11 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 12056) (b := 15256) (s := 3764) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn10) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl (fun _ _ ↦ Facts.nil r _) (by fdec [])
    (by fdec []) (by decide +kernel) (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b12`**: layer 1's counter and chain values from the raw signature to `40` and `112`, the
chain values moved to `16056`. -/
theorem l12 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (LL0 r) kn10 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b13Offset ∧ PS r [] (ch1 r 16056 :: ctr1 r :: LL0 r) kn12 [] st.data)
      ⟨m, r.pc b12Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b12_in_code b12_next run_s12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 16056) (b := 112) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hctr := sigCopy r hpre hF hm₁ (o := 40) (s := 4664) (n := 4) (by omega) (by omega)
    (by decide +kernel)
  have hch := sigCopy r hpre hF hm₁ (o := 112) (s := 4668) (n := 800) (by omega) (by omega)
    (by decide +kernel)
  have hB' : BytesAt m₂.dmem (r.off 16056) (slice r.sigBytes 4668 800) := by
    have hl : (slice r.sigBytes 4668 800).length = 800 := by simp [slice, r.hsig]
    rwa [bytesOf_eq hch hl] at hB
  have hSp₂ : Facts r m₂ (spillFacts r []) :=
    Facts.of_range r hpre rfl (a := 16056) (n := 800) (by omega)
      rfl hout (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (Ln := [ctr1 r])
    (by fdec [LL0]) (by fdec [LL0]) (a := 16056) (n := 800) (by omega) (by fdec [LL0]) hout
    (Facts.cons r hctr (Facts.nil r m₁)) hL
  exact .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel),
    fun _ h ↦ by simp at h⟩

/-- **`b13`**: layer 1's path nodes from the raw signature to `7012`, the chain values moved to
`14456`. -/
theorem l13 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch1 r 16056 :: ctr1 r :: LL0 r) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b14Offset ∧
        PS r [] (ch1 r 14456 :: pa1 r :: ctr1 r :: LL0 r) kn12 [] st.data)
      ⟨m, r.pc b13Offset⟩ := by
  have hF := h.1
  refine shop r hp hpre hc b13_in_code b13_next run_s13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 14456) (b := 16056) (s := 4668) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := [pa1 r]) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl
    (fun m₁ hm₁ ↦ Facts.cons r (sigCopy r hpre hF hm₁ (o := 7012) (s := 5468) (n := 100)
      (by omega) (by omega) (by decide +kernel)) (Facts.nil r m₁)) (by fdec [LL0]) (by fdec [LL0])
    (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b14`**: layer 1's chain values moved from `14456` to `13656`. -/
theorem l14 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch1 r 14456 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b15Offset ∧ PS r [] (ch1 r 13656 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] st.data)
      ⟨m, r.pc b14Offset⟩ := by
  refine shop r hp hpre hc b14_in_code b14_next run_s14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 13656) (b := 14456) (s := 4668) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl (fun _ _ ↦ Facts.nil r _) (by fdec [LL0])
    (by fdec [LL0]) (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b15`**: layer 1's chain values moved from `13656` to `12856`. -/
theorem l15 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch1 r 13656 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b16Offset ∧ PS r [] (ch1 r 12856 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] st.data)
      ⟨m, r.pc b15Offset⟩ := by
  refine shop r hp hpre hc b15_in_code b15_next run_s15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 12856) (b := 13656) (s := 4668) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl (fun _ _ ↦ Facts.nil r _) (by fdec [LL0])
    (by fdec [LL0]) (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b16`**: layer 1's chain values moved from `12856` to `15256`. -/
theorem l16 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch1 r 12856 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b17Offset ∧ PS r [] (ch1 r 15256 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] st.data)
      ⟨m, r.pc b16Offset⟩ := by
  refine shop r hp hpre hc b16_in_code b16_next run_s16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 15256) (b := 12856) (s := 4668) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl (fun _ _ ↦ Facts.nil r _) (by fdec [LL0])
    (by fdec [LL0]) (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b17`**: layer 1's chain values moved from `15256` to `11256`. -/
theorem l17 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r [] (ch1 r 15256 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b18Offset ∧ PS r [] (ch1 r 11256 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] st.data)
      ⟨m, r.pc b17Offset⟩ := by
  refine shop r hp hpre hc b17_in_code b17_next run_s17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 11256) (b := 15256) (s := 4668) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    rfl rfl (fun _ _ ↦ Facts.nil r _) (by fdec [LL0])
    (by fdec [LL0]) (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

end

end Parse

end NativeRustcArm.SphincsVerifyProof
