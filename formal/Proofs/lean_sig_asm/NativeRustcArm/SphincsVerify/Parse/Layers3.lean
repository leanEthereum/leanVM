module

public import NativeRustcArm.SphincsVerify.Parse.Layers2
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part3
public meta import NativeRustcArm.SphincsVerify.Parse.Layers2

/-!
# The parse's last blocks: `b23` to `b27`

`b23` copies the randomizer and the openings into the signature's frame, `b24` moves layer 0
there, `b25` layer 1 with the first counter (stored from X21), `b26` layer 2 with the second
counter (from X20), `b27` the paths with the third counter (from X19).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- The three layers' paths in the signature's frame. -/
def paF (r : Run) : Fact :=
  ⟨112, 600, ParseMem.pbytesB r.sigBytes, ParseMem.length_pbytesB r.hsig⟩

/-- The facts after `b22`. -/
def L22 (r : Run) : List Fact := ch2 r 15256 :: pa2 r :: ctr2 r :: LL1 r

/-- The facts after `b23`. -/
def L23 (r : Run) : List Fact := fors2 r :: rand2 r :: L22 r

/-- The facts without layer 0's chain values at `12056`. -/
def Lq24 (r : Run) : List Fact :=
  fors2 r :: rand2 r :: ch2 r 15256 :: pa2 r :: ctr2 r :: ch1 r 11256 :: pa1 r :: ctr1 r ::
    pa0 r :: ctr0 r :: B0 r

/-- The facts without layer 1's chain values at `11256`. -/
def Lq25 (r : Run) : List Fact :=
  ch0 r 4472 :: fors2 r :: rand2 r :: ch2 r 15256 :: pa2 r :: ctr2 r :: pa1 r :: ctr1 r ::
    pa0 r :: ctr0 r :: B0 r

/-- The facts without layer 2's chain values at `15256`. -/
def Lq26 (r : Run) : List Fact :=
  ch1 r 5276 :: cf r 5272 3760 (by native_decide) :: ch0 r 4472 :: fors2 r :: rand2 r :: pa2 r ::
    ctr2 r :: pa1 r :: ctr1 r :: pa0 r :: ctr0 r :: B0 r

/-- The facts after `b27`. -/
def L27 (r : Run) : List Fact :=
  paF r :: cf r 6880 5568 (by native_decide) :: ch2 r 6080 :: (cf r 6076 4664 (by native_decide) :: Lq26 r)

/-- The registers after `b23`. -/
def kn23 : List (XReg × Kind) :=
  [(.X22, .f 112), (.X23, .f 15256), (.X24, .f 7412), (.X25, .f 7252), (.X26, .f 7372),
    (.X27, .f 7332), (.X28, .f 7292)]

/-- The registers after `b25`. -/
def kn25 : List (XReg × Kind) := (.X21, .f 112) :: kn23

end

set_option Elab.async false

sym_block run_s23 := exec b23 (stageS kn19 sd18)
sym_block run_s24 := exec b24 (stageS kn23 sd18)
sym_block run_s25 := exec b25 (stageS kn23 sd18)
sym_block run_s26 := exec b26 (stageS kn25 sd18)
sym_block run_s27 := exec b27 (stageS kn25 sd18)

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b23`**: the randomizer copied to `712`, the openings to `732`. -/
theorem l23 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (L22 r) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b24Offset ∧ PS r sd18 (L23 r) kn23 (cr19 r) st.data) ⟨m, r.pc b23Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b23_in_code b23_next run_s23 (by native_decide) (by native_decide)
    (by native_decide) (a := 732) (b := 7512) (n := 3740) (by native_decide)
    (by native_decide) (by native_decide) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hrand0 : BytesAt m.dmem (r.off 6888) r.sig.randomizer :=
    hL (rand0 r) (by simp [L22, LL1, LL0, B0])
  have hrand : BytesAt m₁.dmem (r.off 712) r.sig.randomizer := by
    have := copy hm₁ (r := 0) (o := 712) (r' := 0) (o' := 6888) (n := 20) (B := r.base)
      (sz := 16960) rfl (by omega) (by native_decide) (bs := r.sig.randomizer)
      r.length_randomizer hrand0
    exact this
  have hfors0 : BytesAt m.dmem (r.off 7512) (r.openPre 17) :=
    hL (fors0 r) (by simp [L22, LL1, LL0, B0])
  have hl : (r.openPre 17).length = 3740 := by rw [length_openPre r (by native_decide)]
  have hforsK : BytesAt m₁.dmem (r.off 7512) (r.openPre 17) :=
    r.bytesAt_keptG hpre hm₁ hwf (by omega) hfors0 (frameWrites_all0 (by native_decide))
      (by rw [hl]; native_decide)
  have hB' : BytesAt m₂.dmem (r.off 732) (r.openPre 17) := by
    rwa [bytesOf_eq hforsK hl] at hB
  have hSp₂ : Facts r m₂ (spillFacts r sd18) :=
    Facts.of_range r hpre (by fdec [sd18]) (a := 732) (n := 3740) (by omega)
      (by fdec [sd18]) hout
      (spillOfHolds r hm₁ (by native_decide) (by native_decide))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by native_decide)) (Ln := [rand2 r])
    (by fdec [L22, LL1, LL0]) (by fdec [L22, LL1, LL0]) (a := 732) (n := 3740) (by omega)
    (by fdec [L22, LL1, LL0]) hout (Facts.cons r hrand (Facts.nil r m₁)) hL
  refine .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by native_decide), ?_⟩
  exact CR.after' r hm₁ hS (by simp only [cr19, cr26, cr27, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil]; native_decide) hC

/-- **`b24`**: layer 0's chain values moved to `4472`. -/
theorem l24 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (L23 r) kn23 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b25Offset ∧ PS r sd18 (ch0 r 4472 :: Lq24 r) kn23 (cr19 r) st.data)
      ⟨m, r.pc b24Offset⟩ := by
  have h' : PS r sd18 (ch0 r 12056 :: Lq24 r) kn23 (cr19 r) m :=
    ⟨h.1, h.2.1, Facts.mono r (by
      intro f hf
      simp only [Lq24, List.mem_cons] at hf
      simp only [L23, L22, LL1, LL0, List.mem_cons]
      tauto) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  refine shop r hp hpre hc b24_in_code b24_next run_s24 (by native_decide) (by native_decide)
    (by native_decide) (a := 4472) (b := 12056) (s := 3764) (n := 800) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn23) (cr' := cr19 r) h' (by native_decide) (by native_decide)
    (by fdec [sd18]) (by fdec [sd18]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [Lq24]) (by fdec [Lq24]) (by native_decide) (by fdec [Lq24]) (by native_decide)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr19, cr26, cr27, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]; native_decide) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b25`**: the first counter stored from X21, layer 1's chain values moved to `5276`. -/
theorem l25 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch0 r 4472 :: Lq24 r) kn23 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b26Offset ∧
        PS r sd18 (ch1 r 5276 :: (cf r 5272 3760 (by native_decide) :: Lq25 r)) kn25 (cr26 r) st.data)
      ⟨m, r.pc b25Offset⟩ := by
  have h' : PS r sd18 (ch1 r 11256 :: Lq25 r) kn23 (cr19 r) m :=
    ⟨h.1, h.2.1, Facts.mono r (by
      intro f hf
      simp only [Lq25, List.mem_cons] at hf
      simp only [Lq24, List.mem_cons]
      tauto) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hz21 := h.2.2.2.2 (.X21, (slice r.sigBytes 3760 4).reverse) (by simp [cr19, cr26, cr27])
  refine shop r hp hpre hc b25_in_code b25_next run_s25 (by native_decide) (by native_decide)
    (by native_decide) (a := 5276) (b := 11256) (s := 4668) (n := 800) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by omega) (by omega) (by omega)
    (Ln := [cf r 5272 3760 (by native_decide)]) (kn' := kn25) (cr' := cr26 r) h' (by native_decide)
    (by native_decide) (by fdec [sd18]) (by fdec [sd18])
    (fun m₁ hm₁ ↦ Facts.cons r (cfOfReg r hm₁ (y := .X21) (o := 5272) (by native_decide)
      (by omega) hz21) (Facts.nil r m₁))
    (by fdec [Lq25]) (by fdec [Lq25]) (by native_decide) (by fdec [Lq25]) (by native_decide)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr26, cr27, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]; native_decide)
      (fun p hp ↦ h.2.2.2.2 p (by simp only [cr19]; exact List.mem_append_left _ hp)))
    ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b26`**: the second counter stored from X20, layer 2's chain values moved to `6080`. -/
theorem l26 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch1 r 5276 :: (cf r 5272 3760 (by native_decide) :: Lq25 r)) kn25 (cr26 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b27Offset ∧
        PS r sd18 (ch2 r 6080 :: (cf r 6076 4664 (by native_decide) :: Lq26 r)) kn25 (cr27 r) st.data)
      ⟨m, r.pc b26Offset⟩ := by
  have h' : PS r sd18 (ch2 r 15256 :: Lq26 r) kn25 (cr26 r) m :=
    ⟨h.1, h.2.1, Facts.mono r (by
      intro f hf
      simp only [Lq26, List.mem_cons] at hf
      simp only [Lq25, List.mem_cons]
      tauto) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hz20 := h.2.2.2.2 (.X20, (slice r.sigBytes 4664 4).reverse) (by simp [cr26, cr27])
  refine shop r hp hpre hc b26_in_code b26_next run_s26 (by native_decide) (by native_decide)
    (by native_decide) (a := 6080) (b := 15256) (s := 5572) (n := 800) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by omega) (by omega) (by omega)
    (Ln := [cf r 6076 4664 (by native_decide)]) (kn' := kn25) (cr' := cr27 r) h' (by native_decide)
    (by native_decide) (by fdec [sd18]) (by fdec [sd18])
    (fun m₁ hm₁ ↦ Facts.cons r (cfOfReg r hm₁ (y := .X20) (o := 6076) (by native_decide)
      (by omega) hz20) (Facts.nil r m₁))
    (by fdec [Lq26]) (by fdec [Lq26]) (by native_decide) (by fdec [Lq26]) (by native_decide)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr27, List.map_cons, List.map_nil]; native_decide)
      (fun p hp ↦ h.2.2.2.2 p (by simp only [cr26]; exact List.mem_append_left _ hp)))
    ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b27`**: the third counter stored from X19, the paths moved to `112`. -/
theorem l27 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch2 r 6080 :: (cf r 6076 4664 (by native_decide) :: Lq26 r)) kn25 (cr27 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b28Offset ∧ PS r sd18 (L27 r) kn25 (cr27 r) st.data) ⟨m, r.pc b27Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  have hz19 := hC (.X19, (slice r.sigBytes 5568 4).reverse) (by simp [cr27])
  refine scall r hp hpre hc b27_in_code b27_next run_s27 (by native_decide) (by native_decide)
    (by native_decide) (a := 112) (b := 6912) (n := 600) (by native_decide)
    (by native_decide) (by native_decide) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hp0K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by native_decide)) (o := 6912) (s := 4564) (n := 100) (by omega)
    (by omega) (by native_decide) (hL (pa0 r) (by simp [Lq26]))
  have hp1K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by native_decide)) (o := 7012) (s := 5468) (n := 100) (by omega)
    (by omega) (by native_decide) (hL (pa1 r) (by simp [Lq26]))
  have hp2K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by native_decide)) (o := 7112) (s := 6372) (n := 400) (by omega)
    (by omega) (by native_decide) (hL (pa2 r) (by simp [Lq26]))
  have hl100 : (slice r.sigBytes 5468 100).length = 100 := by simp [slice, r.hsig]
  have hl100' : (slice r.sigBytes 4564 100).length = 100 := by simp [slice, r.hsig]
  have hc12 := bytesAt_cat (r := r) (o := 7012) (n := 100) hl100 hp1K hp2K
  have hc012 := bytesAt_cat (r := r) (o := 6912) (n := 100) hl100' hp0K hc12
  have hl600 : (slice r.sigBytes 4564 100 ++ (slice r.sigBytes 5468 100 ++
      slice r.sigBytes 6372 400)).length = 600 := by simp [slice, r.hsig]
  have hB' : BytesAt m₂.dmem (r.off 112) (ParseMem.pbytesB r.sigBytes) := by
    have := bytesOf_eq hc012 hl600
    rw [this] at hB
    exact hB
  have hSp₂ : Facts r m₂ (spillFacts r sd18) :=
    Facts.of_range r hpre (by fdec [sd18]) (a := 112) (n := 600) (by omega)
      (by fdec [sd18]) hout
      (spillOfHolds r hm₁ (by native_decide) (by native_decide))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by native_decide))
    (Ln := [cf r 6880 5568 (by native_decide)]) (by fdec [Lq26]) (by fdec [Lq26]) (a := 112) (n := 600)
    (by omega) (by fdec [Lq26]) hout
    (Facts.cons r (cfOfReg r hm₁ (y := .X19) (o := 6880) (by native_decide) (by omega) hz19)
      (Facts.nil r m₁)) hL
  refine .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by native_decide), ?_⟩
  exact CR.after' r hm₁ hS (by simp only [cr27, List.map_cons, List.map_nil]; native_decide) hC

end

end Parse

end NativeRustcArm.SphincsVerifyProof
