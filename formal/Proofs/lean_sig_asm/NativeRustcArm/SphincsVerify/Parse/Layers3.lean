module

public import NativeRustcArm.SphincsVerify.Parse.Layers2
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part3
public meta import NativeRustcArm.SphincsVerify.Parse.Layers2

/-!
# The parse's last blocks: `b23` to `b26`

`b23` copies the randomizer and the openings into the signature's frame, `b24` moves layer 0 there,
`b25` the third layer with the first two counters (stored from X25 and X20), `b26` the paths and
the third counter (from X19).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- The three layers' paths in the signature's frame. -/
def paF (r : Run) : Fact :=
  ⟨3456, 504, ParseMem.pbytesB r.sigBytes, ParseMem.length_pbytesB r.hsig⟩

/-- The facts after `b22`. -/
def L22 (r : Run) : List Fact := ch2 r 12224 :: pa2 r :: LL1 r

/-- The facts after `b23`. -/
def L23 (r : Run) : List Fact := fors2 r :: rand2 r :: L22 r

/-- The facts without layer 0's chain values at `9632`. -/
def Lq24 (r : Run) : List Fact :=
  fors2 r :: rand2 r :: ch2 r 12224 :: pa2 r :: ch1 r 4612 :: pa1 r :: ctr1 r :: pa0 r ::
    ctr0 r :: B0 r

/-- The facts without layer 2's chain values at `12224`. -/
def Lq25 (r : Run) : List Fact :=
  ch0 r 3960 :: fors2 r :: rand2 r :: pa2 r :: ch1 r 4612 :: pa1 r :: ctr1 r :: pa0 r :: ctr0 r ::
    B0 r

end

set_option Elab.async false

sym_block run_s23 := exec b23 (stageS kn19 sdA)
sym_block run_s24 := exec b24 (stageS kn23 sdA)
sym_block run_s25 := exec b25 (stageS kn23 sdA)
sym_block run_s26 := exec b26 (stageS kn25 sdA)

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b23`**: the randomizer copied to `5916`, the openings to `288`. -/
theorem l23 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (L22 r) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b24Offset ∧ PS r sdA (L23 r) kn23 (cr23 r) st.data) ⟨m, r.pc b23Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b23_in_code b23_next run_s23 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 288) (b := 6464) (n := 3168) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hrand0 : BytesAt m.dmem (r.off 5936) r.sig.randomizer :=
    hL (rand0 r) (by simp [L22, LL1, LL0, B0])
  have hrand : BytesAt m₁.dmem (r.off 5916) r.sig.randomizer := by
    have := copy hm₁ (r := 0) (o := 5916) (r' := 0) (o' := 5936) (n := 18) (B := r.base)
      (sz := 14592) rfl (by omega) (by decide +kernel) (bs := r.sig.randomizer)
      r.length_randomizer hrand0
    exact this
  have hfors0 : BytesAt m.dmem (r.off 6464) (r.openPre 16) :=
    hL (fors0 r) (by simp [L22, LL1, LL0, B0])
  have hl : (r.openPre 16).length = 3168 := by rw [length_openPre r (by decide)]
  have hforsK : BytesAt m₁.dmem (r.off 6464) (r.openPre 16) :=
    r.bytesAt_keptG hpre hm₁ hwf (by omega) hfors0 (frameWrites_all0 (by decide +kernel))
      (by rw [hl]; decide +kernel)
  have hB' : BytesAt m₂.dmem (r.off 288) (r.openPre 16) := by
    rwa [bytesOf_eq hforsK hl] at hB
  have hSp₂ : Facts r m₂ (spillFacts r sdA) :=
    Facts.of_range r hpre (by fdec [sdA, sd12, sd6, sd5]) (a := 288) (n := 3168) (by omega)
      (by fdec [sdA, sd12, sd6, sd5]) hout
      (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (Ln := [rand2 r])
    (by fdec [L22, LL1, LL0]) (by fdec [L22, LL1, LL0]) (a := 288) (n := 3168) (by omega)
    (by fdec [L22, LL1, LL0]) hout (Facts.cons r hrand (Facts.nil r m₁)) hL
  refine .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel), ?_⟩
  exact CR.after' r hm₁ hS (by simp only [cr23, cr25, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil]; decide +kernel)
    (fun p hp ↦ hC p (by simp only [cr19]; exact List.mem_append_left _ hp))

/-- **`b24`**: layer 0's chain values moved to `3960`. -/
theorem l24 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (L23 r) kn23 (cr23 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b25Offset ∧ PS r sdA (ch0 r 3960 :: Lq24 r) kn23 (cr23 r) st.data)
      ⟨m, r.pc b24Offset⟩ := by
  have h' : PS r sdA (ch0 r 9632 :: Lq24 r) kn23 (cr23 r) m :=
    ⟨h.1, h.2.1, Facts.mono r (by
      intro f hf
      simp only [Lq24, List.mem_cons] at hf
      simp only [L23, L22, LL1, LL0, List.mem_cons]
      tauto) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  refine shop r hp hpre hc b24_in_code b24_next run_s24 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 3960) (b := 9632) (s := 3190) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn23) (cr' := cr23 r) h' (by decide +kernel) (by decide +kernel)
    (by fdec [sdA, sd12, sd6, sd5]) (by fdec [sdA, sd12, sd6, sd5]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [Lq24]) (by fdec [Lq24]) (by decide +kernel) (by fdec [Lq24]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr23, cr25, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]; decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b25`**: the first two counters stored from X25 and X20, layer 2's chain values moved to
`5264`. -/
theorem l25 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (ch0 r 3960 :: Lq24 r) kn23 (cr23 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b26Offset ∧
        PS r sdA (ch2 r 5264 :: (cf r 4608 3186 (by decide) :: cf r 5260 3928 (by decide) ::
          Lq25 r)) kn25 (cr25 r) st.data) ⟨m, r.pc b25Offset⟩ := by
  have h' : PS r sdA (ch2 r 12224 :: Lq25 r) kn23 (cr23 r) m :=
    ⟨h.1, h.2.1, Facts.mono r (by
      intro f hf
      simp only [Lq25, List.mem_cons] at hf
      simp only [Lq24, List.mem_cons]
      tauto) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hz25 := h.2.2.2.2 (.X25, (slice r.sigBytes 3186 4).reverse) (by simp [cr23, cr25])
  have hz20 := h.2.2.2.2 (.X20, (slice r.sigBytes 3928 4).reverse) (by simp [cr23, cr25])
  refine shop r hp hpre hc b25_in_code b25_next run_s25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 5264) (b := 12224) (s := 4674) (n := 648) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := [cf r 4608 3186 (by decide), cf r 5260 3928 (by decide)]) (kn' := kn25)
    (cr' := cr25 r) h' (by decide +kernel) (by decide +kernel)
    (by fdec [sdA, sd12, sd6, sd5]) (by fdec [sdA, sd12, sd6, sd5])
    (fun m₁ hm₁ ↦ Facts.cons r (cfOfReg r hm₁ (y := .X25) (o := 4608) (by decide +kernel)
      (by omega) hz25) (Facts.cons r (cfOfReg r hm₁ (y := .X20) (o := 5260)
      (by decide +kernel) (by omega) hz20) (Facts.nil r m₁)))
    (by fdec [Lq25]) (by fdec [Lq25]) (by decide +kernel) (by fdec [Lq25]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr25, List.map_cons, List.map_nil]; decide +kernel) (fun p hp ↦ h.2.2.2.2 p (by simp only [cr23]; exact List.mem_append_left _ hp)))
    ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b26`**: the third counter stored from X19, the paths moved to `3456`. -/
theorem l26 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sdA (ch2 r 5264 :: (cf r 4608 3186 (by decide) :: cf r 5260 3928 (by decide) ::
      Lq25 r)) kn25 (cr25 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b27Offset ∧
        PS r sdA (paF r :: cf r 5912 4670 (by decide) :: ch2 r 5264 ::
          (cf r 4608 3186 (by decide) :: cf r 5260 3928 (by decide) :: Lq25 r)) kn25 (cr25 r)
          st.data) ⟨m, r.pc b26Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  have hz19 := hC (.X19, (slice r.sigBytes 4670 4).reverse) (by simp [cr25])
  refine scall r hp hpre hc b26_in_code b26_next run_s26 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 3456) (b := 5960) (n := 504) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hp0K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (o := 5960) (s := 3838) (n := 90) (by omega)
    (by omega) (by decide +kernel) (hL (pa0 r) (by simp [Lq25]))
  have hp1K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (o := 6050) (s := 4580) (n := 90) (by omega)
    (by omega) (by decide +kernel) (hL (pa1 r) (by simp [Lq25]))
  have hp2K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (o := 6140) (s := 5322) (n := 324) (by omega)
    (by omega) (by decide +kernel) (hL (pa2 r) (by simp [Lq25]))
  have hl90 : (slice r.sigBytes 4580 90).length = 90 := by simp [slice, r.hsig]
  have hl90' : (slice r.sigBytes 3838 90).length = 90 := by simp [slice, r.hsig]
  have hc12 := bytesAt_cat (r := r) (o := 6050) (n := 90) hl90 hp1K hp2K
  have hc012 := bytesAt_cat (r := r) (o := 5960) (n := 90) hl90' hp0K hc12
  have hl504 : (slice r.sigBytes 3838 90 ++ (slice r.sigBytes 4580 90 ++
      slice r.sigBytes 5322 324)).length = 504 := by simp [slice, r.hsig]
  have hB' : BytesAt m₂.dmem (r.off 3456) (ParseMem.pbytesB r.sigBytes) := by
    have := bytesOf_eq hc012 hl504
    rw [this] at hB
    exact hB
  have hSp₂ : Facts r m₂ (spillFacts r sdA) :=
    Facts.of_range r hpre (by fdec [sdA, sd12, sd6, sd5]) (a := 3456) (n := 504) (by omega)
      (by fdec [sdA, sd12, sd6, sd5]) hout
      (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel))
    (Ln := [cf r 5912 4670 (by decide)]) (by fdec [Lq25]) (by fdec [Lq25]) (a := 3456) (n := 504)
    (by omega) (by fdec [Lq25]) hout
    (Facts.cons r (cfOfReg r hm₁ (y := .X19) (o := 5912) (by decide +kernel) (by omega) hz19)
      (Facts.nil r m₁)) hL
  refine .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel), ?_⟩
  exact CR.after' r hm₁ hS (by simp only [cr25, List.map_cons, List.map_nil]; decide +kernel) hC

end

end Parse

end NativeRustcArm.SphincsVerifyProof
