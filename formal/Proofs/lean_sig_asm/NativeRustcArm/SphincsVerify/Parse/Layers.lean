module

public import NativeRustcArm.SphincsVerify.Parse.Stage
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part1
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import NativeRustcArm.SphincsVerify.Parse.Stage

/-!
# The parse's layers: `b5` to `b26`

After the openings' loop the parse zeroes the paths' scratch (`b5`) and, for each layer, copies its
chain values from the raw signature to `13520` and moves them through a chain of `memcpy`s.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

variable (r : Run)

theorem B0_of_open [Labels] {m : MachineData} (h : r.OpenMem 16 m.dmem) : Facts r m (B0 r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact Facts.cons r h1 (Facts.cons r h2 (Facts.cons r h3 (Facts.cons r h4 (Facts.nil r m))))

/-- The registers after the openings' loop that the layers read. -/
def kn5 : List (XReg × Kind) :=
  [(.X19, .f 288), (.X20, .s 0), (.X23, .f 13520), (.X24, .f 9632), (.X25, .f 6464)]

/-- The pointer words `b5` spills. -/
def sd5 : List (Nat × Nat) :=
  [(184, 6446), (176, 6428), (168, 6410), (160, 6374), (152, 6356), (144, 6338), (136, 6302),
    (128, 6284), (120, 6266), (112, 6230), (104, 6212)]

/-- The pointer words `b6` spills. -/
def sd6 : List (Nat × Nat) :=
  [(240, 13772), (232, 13898), (224, 13970), (216, 14042), (208, 14114), (200, 14060), (40, 13844),
    (32, 13916), (24, 13988), (16, 14132), (8, 14078)]

/-- The registers `b6` sets. -/
def kn6 : List (XReg × Kind) :=
  [(.X19, .f 13790), (.X20, .s 0), (.X21, .f 12872), (.X22, .f 13826), (.X23, .f 13520),
    (.X24, .f 14150), (.X25, .f 6464), (.X26, .f 13862), (.X27, .f 13934), (.X28, .f 14006)]

/-- The registers after `b7`. -/
def kn7 : List (XReg × Kind) :=
  [(.X19, .f 13790), (.X20, .s 0), (.X21, .f 12872), (.X22, .f 13826), (.X23, .f 13520),
    (.X24, .f 14150), (.X25, .f 5960), (.X26, .f 13862), (.X27, .f 13934), (.X28, .f 14006)]


/-- The pointer words `b12` spills. -/
def sd12 : List (Nat × Nat) :=
  [(88, 13826), (80, 14150), (72, 13862), (64, 13934), (56, 14006), (48, 13790)]

/-- The registers after `b12`. -/
def kn12 : List (XReg × Kind) :=
  [(.X19, .f 14132), (.X20, .s 0), (.X21, .f 12872), (.X22, .f 13844), (.X23, .f 13520),
    (.X24, .f 14150), (.X25, .f 5960), (.X26, .f 13916), (.X27, .f 13988), (.X28, .f 14078)]

/-- Layer 0 done: its chain values at `9632`, its path nodes, its counter, the base. -/
def LL0 (r : Run) : List Fact := ch0 r 9632 :: pa0 r :: ctr0 r :: B0 r

end

set_option Elab.async false

sym_block run_s5 := exec b5 (stageS kn5 [])
sym_block run_s6 := exec b6 (stageS kn5 sd5)
sym_block run_s7 := exec b7 (stageS kn6 (sd6 ++ sd5))
sym_block run_s8 := exec b8 (stageS kn7 (sd6 ++ sd5))
sym_block run_s9 := exec b9 (stageS kn7 (sd6 ++ sd5))
sym_block run_s10 := exec b10 (stageS kn7 (sd6 ++ sd5))
sym_block run_s11 := exec b11 (stageS kn7 (sd6 ++ sd5))
sym_block run_s12 := exec b12 (stageS kn7 (sd6 ++ sd5))
sym_block run_s13 := exec b13 (stageS kn12 (sd12 ++ (sd6 ++ sd5)))
sym_block run_s14 := exec b14 (stageS kn12 (sd12 ++ (sd6 ++ sd5)))
sym_block run_s15 := exec b15 (stageS kn12 (sd12 ++ (sd6 ++ sd5)))
sym_block run_s16 := exec b16 (stageS kn12 (sd12 ++ (sd6 ++ sd5)))
sym_block run_s17 := exec b17 (stageS kn12 (sd12 ++ (sd6 ++ sd5)))

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b5`**: the paths' scratch zeroed, the pointer words spilled. -/
theorem l5 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.AtOpen 16 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b6Offset ∧ PS r sd5 (B0 r) kn5 [] st.data) ⟨m, r.pc b5Offset⟩ := by
  obtain ⟨hF, hOM, h19, h20, h21, h22, h23, h24, h25⟩ := h
  have hP : PS r [] (B0 r) kn5 [] m := by
    refine ⟨hF, Facts.nil r m, B0_of_open r hOM, ?_, fun _ h ↦ by simp at h⟩
    intro p hp
    simp only [kn5, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h19
    · show Run.RegIs m .X20 (r.sigPtr + BitVec.ofNat 64 0)
      rw [add_ofNat_zero]
      exact h20
    · exact h23
    · exact h24
    · exact h25
  refine sset r hp hpre hc b5_in_code b5_next run_s5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 6050) (n := 414) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  obtain ⟨-, hSp, hL, hK, hC⟩ := hP
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  refine .done _ ⟨rfl, hF₂, ?_, ?_, KR.after r hm₁ hS (by decide +kernel), fun _ h ↦ by simp at h⟩
  · exact Facts.of_range r hpre (by fdec [spillFacts, sd5]) (a := 6050) (n := 414) (by omega)
      (by fdec [spillFacts, sd5]) hout (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  · exact Facts.thru r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (by fdec [B0])
      (by fdec [B0]) (a := 6050) (n := 414) (by omega) (by fdec [B0]) hout hL



/-- **`b6`**: layer 0's counter and chain values from the raw signature, the pointer words spilled,
the chain values moved to `12872`. -/
theorem l6 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd5 (B0 r) kn5 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b7Offset ∧ PS r (sd6 ++ sd5) (ch0 r 12872 :: ctr0 r :: B0 r) kn6 [] st.data)
      ⟨m, r.pc b6Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b6_in_code b6_next run_s6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 12872) (b := 13520) (n := 648) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
    (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hctr := sigCopy r hpre hF hm₁ (o := 100) (s := 3186) (n := 4) (by omega) (by omega) (by decide +kernel)
  have hch := sigCopy r hpre hF hm₁ (o := 13520) (s := 3190) (n := 648) (by omega) (by omega)
    (by decide +kernel)
  have hB' : BytesAt m₂.dmem (r.off 12872) (slice r.sigBytes 3190 648) := by
    have hl : (slice r.sigBytes 3190 648).length = 648 := by simp [slice, r.hsig]
    rwa [bytesOf_eq hch hl] at hB
  have hSp₂ : Facts r m₂ (spillFacts r (sd6 ++ sd5)) :=
    Facts.of_range r hpre (by fdec [sd6, sd5]) (a := 12872) (n := 648) (by omega)
      (by fdec [sd6, sd5]) hout (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (Ln := [ctr0 r])
    (by fdec []) (by fdec []) (a := 12872) (n := 648) (by omega) (by fdec []) hout
    (Facts.cons r hctr (Facts.nil r m₁)) hL
  exact .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel),
    fun _ h ↦ by simp at h⟩

/-- **`b7`**: layer 0's path nodes from the raw signature, the chain values moved to `11576`. -/
theorem l7 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd6 ++ sd5) (ch0 r 12872 :: ctr0 r :: B0 r) kn6 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b8Offset ∧
        PS r (sd6 ++ sd5) (ch0 r 11576 :: pa0 r :: ctr0 r :: B0 r) kn7 [] st.data)
      ⟨m, r.pc b7Offset⟩ := by
  have hF := h.1
  refine shop r hp hpre hc b7_in_code b7_next run_s7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 11576) (b := 12872) (s := 3190) (n := 648) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by omega) (Ln := [pa0 r]) (kn' := kn7) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd6, sd5]) (by fdec [sd6, sd5])
    (fun m₁ hm₁ ↦ Facts.cons r (sigCopy r hpre hF hm₁ (o := 5960) (s := 3838) (n := 90)
      (by omega) (by omega) (by decide +kernel)) (Facts.nil r m₁)) (by fdec []) (by fdec []) (by decide +kernel)
    (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b8`**: layer 0's chain values moved from `11576` to `10928`. -/
theorem l8 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd6 ++ sd5) (ch0 r 11576 :: (pa0 r :: ctr0 r :: B0 r)) kn7 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b9Offset ∧ PS r (sd6 ++ sd5) (ch0 r 10928 :: (pa0 r :: ctr0 r :: B0 r)) kn7 [] st.data)
      ⟨m, r.pc b8Offset⟩ := by
  refine shop r hp hpre hc b8_in_code b8_next run_s8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 10928) (b := 11576) (s := 3190) (n := 648) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by omega) (Ln := []) (kn' := kn7) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd6, sd5]) (by fdec [sd6, sd5]) (fun _ _ ↦ Facts.nil r _) (by fdec [])
    (by fdec []) (by decide +kernel) (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b9`**: layer 0's chain values moved from `10928` to `10280`. -/
theorem l9 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd6 ++ sd5) (ch0 r 10928 :: (pa0 r :: ctr0 r :: B0 r)) kn7 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b10Offset ∧ PS r (sd6 ++ sd5) (ch0 r 10280 :: (pa0 r :: ctr0 r :: B0 r)) kn7 [] st.data)
      ⟨m, r.pc b9Offset⟩ := by
  refine shop r hp hpre hc b9_in_code b9_next run_s9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 10280) (b := 10928) (s := 3190) (n := 648) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by omega) (Ln := []) (kn' := kn7) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd6, sd5]) (by fdec [sd6, sd5]) (fun _ _ ↦ Facts.nil r _) (by fdec [])
    (by fdec []) (by decide +kernel) (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b10`**: layer 0's chain values moved from `10280` to `12224`. -/
theorem l10 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd6 ++ sd5) (ch0 r 10280 :: (pa0 r :: ctr0 r :: B0 r)) kn7 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b11Offset ∧ PS r (sd6 ++ sd5) (ch0 r 12224 :: (pa0 r :: ctr0 r :: B0 r)) kn7 [] st.data)
      ⟨m, r.pc b10Offset⟩ := by
  refine shop r hp hpre hc b10_in_code b10_next run_s10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 12224) (b := 10280) (s := 3190) (n := 648) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by omega) (Ln := []) (kn' := kn7) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd6, sd5]) (by fdec [sd6, sd5]) (fun _ _ ↦ Facts.nil r _) (by fdec [])
    (by fdec []) (by decide +kernel) (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b11`**: layer 0's chain values moved from `12224` to `9632`. -/
theorem l11 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd6 ++ sd5) (ch0 r 12224 :: (pa0 r :: ctr0 r :: B0 r)) kn7 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b12Offset ∧ PS r (sd6 ++ sd5) (ch0 r 9632 :: (pa0 r :: ctr0 r :: B0 r)) kn7 [] st.data)
      ⟨m, r.pc b11Offset⟩ := by
  refine shop r hp hpre hc b11_in_code b11_next run_s11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (a := 9632) (b := 12224) (s := 3190) (n := 648) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by omega) (Ln := []) (kn' := kn7) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd6, sd5]) (by fdec [sd6, sd5]) (fun _ _ ↦ Facts.nil r _) (by fdec [])
    (by fdec []) (by decide +kernel) (by fdec []) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b12`**: layer 1's counter and chain values from the raw signature, the pointer words
spilled, the chain values moved to `12872`. -/
theorem l12 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd6 ++ sd5) (LL0 r) kn7 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b13Offset ∧
        PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 12872 :: ctr1 r :: LL0 r) kn12 [] st.data)
      ⟨m, r.pc b12Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b12_in_code b12_next run_s12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 12872) (b := 13520) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hctr := sigCopy r hpre hF hm₁ (o := 96) (s := 3928) (n := 4) (by omega) (by omega)
    (by decide +kernel)
  have hch := sigCopy r hpre hF hm₁ (o := 13520) (s := 3932) (n := 648) (by omega) (by omega)
    (by decide +kernel)
  have hB' : BytesAt m₂.dmem (r.off 12872) (slice r.sigBytes 3932 648) := by
    have hl : (slice r.sigBytes 3932 648).length = 648 := by simp [slice, r.hsig]
    rwa [bytesOf_eq hch hl] at hB
  have hSp₂ : Facts r m₂ (spillFacts r (sd12 ++ (sd6 ++ sd5))) :=
    Facts.of_range r hpre (by fdec [sd12, sd6, sd5]) (a := 12872) (n := 648) (by omega)
      (by fdec [sd12, sd6, sd5]) hout
      (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (Ln := [ctr1 r])
    (by fdec [LL0]) (by fdec [LL0]) (a := 12872) (n := 648) (by omega) (by fdec [LL0]) hout
    (Facts.cons r hctr (Facts.nil r m₁)) hL
  exact .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel),
    fun _ h ↦ by simp at h⟩

/-- **`b13`**: layer 1's path nodes from the raw signature, the chain values moved to `11576`. -/
theorem l13 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 12872 :: ctr1 r :: LL0 r) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b14Offset ∧
        PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 11576 :: pa1 r :: ctr1 r :: LL0 r) kn12 [] st.data)
      ⟨m, r.pc b13Offset⟩ := by
  have hF := h.1
  refine shop r hp hpre hc b13_in_code b13_next run_s13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 11576) (b := 12872) (s := 3932) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := [pa1 r]) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd12, sd6, sd5]) (by fdec [sd12, sd6, sd5])
    (fun m₁ hm₁ ↦ Facts.cons r (sigCopy r hpre hF hm₁ (o := 6050) (s := 4580) (n := 90)
      (by omega) (by omega) (by decide +kernel)) (Facts.nil r m₁)) (by fdec [LL0]) (by fdec [LL0])
    (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b14`**: layer 1's chain values moved from `11576` to `10928`. -/
theorem l14 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 11576 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b15Offset ∧ PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 10928 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] st.data)
      ⟨m, r.pc b14Offset⟩ := by
  refine shop r hp hpre hc b14_in_code b14_next run_s14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 10928) (b := 11576) (s := 3932) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd12, sd6, sd5]) (by fdec [sd12, sd6, sd5]) (fun _ _ ↦ Facts.nil r _) (by fdec [LL0])
    (by fdec [LL0]) (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b15`**: layer 1's chain values moved from `10928` to `10280`. -/
theorem l15 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 10928 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b16Offset ∧ PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 10280 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] st.data)
      ⟨m, r.pc b15Offset⟩ := by
  refine shop r hp hpre hc b15_in_code b15_next run_s15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 10280) (b := 10928) (s := 3932) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd12, sd6, sd5]) (by fdec [sd12, sd6, sd5]) (fun _ _ ↦ Facts.nil r _) (by fdec [LL0])
    (by fdec [LL0]) (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b16`**: layer 1's chain values moved from `10280` to `12224`. -/
theorem l16 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 10280 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b17Offset ∧ PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 12224 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] st.data)
      ⟨m, r.pc b16Offset⟩ := by
  refine shop r hp hpre hc b16_in_code b16_next run_s16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 12224) (b := 10280) (s := 3932) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd12, sd6, sd5]) (by fdec [sd12, sd6, sd5]) (fun _ _ ↦ Facts.nil r _) (by fdec [LL0])
    (by fdec [LL0]) (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b17`**: layer 1's chain values moved from `12224` to `4612`. -/
theorem l17 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 12224 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b18Offset ∧ PS r (sd12 ++ (sd6 ++ sd5)) (ch1 r 4612 :: (pa1 r :: ctr1 r :: LL0 r)) kn12 [] st.data)
      ⟨m, r.pc b17Offset⟩ := by
  refine shop r hp hpre hc b17_in_code b17_next run_s17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 4612) (b := 12224) (s := 3932) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn12) (cr' := []) h (by decide +kernel) (by decide +kernel)
    (by fdec [sd12, sd6, sd5]) (by fdec [sd12, sd6, sd5]) (fun _ _ ↦ Facts.nil r _) (by fdec [LL0])
    (by fdec [LL0]) (by decide +kernel) (by fdec [LL0]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after r hm₁ hS (by decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

end

end Parse

end NativeRustcArm.SphincsVerifyProof
