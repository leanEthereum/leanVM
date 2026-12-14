module

public import NativeRustcArm.SphincsVerify.Parse.Layers2
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part3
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
  ⟨120, 600, ParseMem.pbytesB r.sigBytes, ParseMem.length_pbytesB r.hsig⟩

/-- The facts after `b22`. -/
def L22 (r : Run) : List Fact := ch2 r 15264 :: pa2 r :: ctr2 r :: LL1 r

/-- The facts after `b23`. -/
def L23 (r : Run) : List Fact := fors2 r :: rand2 r :: L22 r

/-- The facts without layer 0's chain values at `12064`. -/
def Lq24 (r : Run) : List Fact :=
  fors2 r :: rand2 r :: ch2 r 15264 :: pa2 r :: ctr2 r :: ch1 r 11264 :: pa1 r :: ctr1 r ::
    pa0 r :: ctr0 r :: B0 r

/-- The facts without layer 1's chain values at `11264`. -/
def Lq25 (r : Run) : List Fact :=
  ch0 r 4480 :: fors2 r :: rand2 r :: ch2 r 15264 :: pa2 r :: ctr2 r :: pa1 r :: ctr1 r ::
    pa0 r :: ctr0 r :: B0 r

/-- The facts without layer 2's chain values at `15264`. -/
def Lq26 (r : Run) : List Fact :=
  ch1 r 5284 :: cf r 5280 3760 (by decide) :: ch0 r 4480 :: fors2 r :: rand2 r :: pa2 r ::
    ctr2 r :: pa1 r :: ctr1 r :: pa0 r :: ctr0 r :: B0 r

/-- The facts after `b27`. -/
def L27 (r : Run) : List Fact :=
  paF r :: cf r 6888 5568 (by decide) :: ch2 r 6088 :: (cf r 6084 4664 (by decide) :: Lq26 r)

/-- The registers after `b23`. -/
def kn23 : List (XReg × Kind) :=
  [(.X22, .f 7520), (.X23, .f 14464), (.X24, .f 16064), (.X25, .f 120), (.X26, .f 7220),
    (.X27, .f 6920), (.X28, .f 7380)]

/-- The registers after `b25`. -/
def kn25 : List (XReg × Kind) :=
  [(.X21, .f 120), (.X22, .f 7520), (.X23, .f 14464), (.X24, .f 16064), (.X25, .f 120),
    (.X26, .f 7220), (.X27, .f 6920), (.X28, .f 7380)]

end

set_option Elab.async false

sym_block run_s23 := exec b23 (stageS kn19 sd18)
sym_block run_s24 := exec b24 (stageS kn23 sd18)
sym_block run_s25 := exec b25 (stageS kn23 sd18)
sym_block run_s26 := exec b26 (stageS kn25 sd18)
sym_block run_s27 := exec b27 (stageS kn25 sd18)

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b23`**: the randomizer copied to `720`, the openings to `740`. -/
theorem l23 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (L22 r) kn19 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b24Offset ∧ PS r sd18 (L23 r) kn23 (cr19 r) st.data) ⟨m, r.pc b23Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  refine scall r hp hpre hc b23_in_code b23_next run_s23 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 740) (b := 7520) (n := 3740) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hrand0 : BytesAt m.dmem (r.off 6896) r.sig.randomizer :=
    hL (rand0 r) (by simp [L22, LL1, LL0, B0])
  have hrand : BytesAt m₁.dmem (r.off 720) r.sig.randomizer := by
    have := copy hm₁ (r := 0) (o := 720) (r' := 0) (o' := 6896) (n := 20) (B := r.base)
      (sz := 17344) rfl (by omega) (by decide +kernel) (bs := r.sig.randomizer)
      r.length_randomizer hrand0
    exact this
  have hfors0 : BytesAt m.dmem (r.off 7520) (r.openPre 17) :=
    hL (fors0 r) (by simp [L22, LL1, LL0, B0])
  have hl : (r.openPre 17).length = 3740 := by rw [length_openPre r (by decide)]
  have hforsK : BytesAt m₁.dmem (r.off 7520) (r.openPre 17) :=
    r.bytesAt_keptG hpre hm₁ hwf (by omega) hfors0 (frameWrites_all0 (by decide +kernel))
      (by rw [hl]; decide +kernel)
  have hB' : BytesAt m₂.dmem (r.off 740) (r.openPre 17) := by
    rwa [bytesOf_eq hforsK hl] at hB
  have hSp₂ : Facts r m₂ (spillFacts r sd18) :=
    Facts.of_range r hpre (by fdec [sd18]) (a := 740) (n := 3740) (by omega)
      (by fdec [sd18]) hout
      (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (Ln := [rand2 r])
    (by fdec [L22, LL1, LL0]) (by fdec [L22, LL1, LL0]) (a := 740) (n := 3740) (by omega)
    (by fdec [L22, LL1, LL0]) hout (Facts.cons r hrand (Facts.nil r m₁)) hL
  refine .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel), ?_⟩
  exact CR.after' r hm₁ hS (by simp only [cr19, cr26, cr27, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil]; decide +kernel) hC

/-- **`b24`**: layer 0's chain values moved to `4480`. -/
theorem l24 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (L23 r) kn23 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b25Offset ∧ PS r sd18 (ch0 r 4480 :: Lq24 r) kn23 (cr19 r) st.data)
      ⟨m, r.pc b24Offset⟩ := by
  have h' : PS r sd18 (ch0 r 12064 :: Lq24 r) kn23 (cr19 r) m :=
    ⟨h.1, h.2.1, Facts.mono r (by
      intro f hf
      simp only [Lq24, List.mem_cons] at hf
      simp only [L23, L22, LL1, LL0, List.mem_cons]
      tauto) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  refine shop r hp hpre hc b24_in_code b24_next run_s24 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 4480) (b := 12064) (s := 3764) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := []) (kn' := kn23) (cr' := cr19 r) h' (by decide +kernel) (by decide +kernel)
    (by fdec [sd18]) (by fdec [sd18]) (fun _ _ ↦ Facts.nil r _)
    (by fdec [Lq24]) (by fdec [Lq24]) (by decide +kernel) (by fdec [Lq24]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr19, cr26, cr27, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]; decide +kernel) h.2.2.2.2) ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b25`**: the first counter stored from X21, layer 1's chain values moved to `5284`. -/
theorem l25 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch0 r 4480 :: Lq24 r) kn23 (cr19 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b26Offset ∧
        PS r sd18 (ch1 r 5284 :: (cf r 5280 3760 (by decide) :: Lq25 r)) kn25 (cr26 r) st.data)
      ⟨m, r.pc b25Offset⟩ := by
  have h' : PS r sd18 (ch1 r 11264 :: Lq25 r) kn23 (cr19 r) m :=
    ⟨h.1, h.2.1, Facts.mono r (by
      intro f hf
      simp only [Lq25, List.mem_cons] at hf
      simp only [Lq24, List.mem_cons]
      tauto) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hz21 := h.2.2.2.2 (.X21, (slice r.sigBytes 3760 4).reverse) (by simp [cr19, cr26, cr27])
  refine shop r hp hpre hc b25_in_code b25_next run_s25 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 5284) (b := 11264) (s := 4668) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := [cf r 5280 3760 (by decide)]) (kn' := kn25) (cr' := cr26 r) h' (by decide +kernel)
    (by decide +kernel) (by fdec [sd18]) (by fdec [sd18])
    (fun m₁ hm₁ ↦ Facts.cons r (cfOfReg r hm₁ (y := .X21) (o := 5280) (by decide +kernel)
      (by omega) hz21) (Facts.nil r m₁))
    (by fdec [Lq25]) (by fdec [Lq25]) (by decide +kernel) (by fdec [Lq25]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr26, cr27, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]; decide +kernel)
      (fun p hp ↦ h.2.2.2.2 p (by simp only [cr19]; exact List.mem_append_left _ hp)))
    ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b26`**: the second counter stored from X20, layer 2's chain values moved to `6088`. -/
theorem l26 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch1 r 5284 :: (cf r 5280 3760 (by decide) :: Lq25 r)) kn25 (cr26 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b27Offset ∧
        PS r sd18 (ch2 r 6088 :: (cf r 6084 4664 (by decide) :: Lq26 r)) kn25 (cr27 r) st.data)
      ⟨m, r.pc b26Offset⟩ := by
  have h' : PS r sd18 (ch2 r 15264 :: Lq26 r) kn25 (cr26 r) m :=
    ⟨h.1, h.2.1, Facts.mono r (by
      intro f hf
      simp only [Lq26, List.mem_cons] at hf
      simp only [Lq25, List.mem_cons]
      tauto) h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hz20 := h.2.2.2.2 (.X20, (slice r.sigBytes 4664 4).reverse) (by simp [cr26, cr27])
  refine shop r hp hpre hc b26_in_code b26_next run_s26 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 6088) (b := 15264) (s := 5572) (n := 800) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega)
    (Ln := [cf r 6084 4664 (by decide)]) (kn' := kn25) (cr' := cr27 r) h' (by decide +kernel)
    (by decide +kernel) (by fdec [sd18]) (by fdec [sd18])
    (fun m₁ hm₁ ↦ Facts.cons r (cfOfReg r hm₁ (y := .X20) (o := 6084) (by decide +kernel)
      (by omega) hz20) (Facts.nil r m₁))
    (by fdec [Lq26]) (by fdec [Lq26]) (by decide +kernel) (by fdec [Lq26]) (by decide +kernel)
    (fun m₁ m₂ hm₁ hS ↦ CR.after' r hm₁ hS (by simp only [cr27, List.map_cons, List.map_nil]; decide +kernel)
      (fun p hp ↦ h.2.2.2.2 p (by simp only [cr26]; exact List.mem_append_left _ hp)))
    ?_
  intro m₂ hm₂
  exact .done _ ⟨rfl, hm₂⟩

/-- **`b27`**: the third counter stored from X19, the paths moved to `120`. -/
theorem l27 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : PS r sd18 (ch2 r 6088 :: (cf r 6084 4664 (by decide) :: Lq26 r)) kn25 (cr27 r) m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b28Offset ∧ PS r sd18 (L27 r) kn25 (cr27 r) st.data) ⟨m, r.pc b27Offset⟩ := by
  have hP := h
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  have hz19 := hC (.X19, (slice r.sigBytes 5568 4).reverse) (by simp [cr27])
  refine scall r hp hpre hc b27_in_code b27_next run_s27 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := 120) (b := 6920) (n := 600) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hP ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hwf := r.envG_wf hpre hF (r.sig_mapped hpre hF).1 (r.sig_mapped hpre hF).2 (r.pre_sig hpre).2.2
  have hp0K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (o := 6920) (s := 4564) (n := 100) (by omega)
    (by omega) (by decide +kernel) (hL (pa0 r) (by simp [Lq26]))
  have hp1K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (o := 7020) (s := 5468) (n := 100) (by omega)
    (by omega) (by decide +kernel) (hL (pa1 r) (by simp [Lq26]))
  have hp2K := keptSlice r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel)) (o := 7120) (s := 6372) (n := 400) (by omega)
    (by omega) (by decide +kernel) (hL (pa2 r) (by simp [Lq26]))
  have hl100 : (slice r.sigBytes 5468 100).length = 100 := by simp [slice, r.hsig]
  have hl100' : (slice r.sigBytes 4564 100).length = 100 := by simp [slice, r.hsig]
  have hc12 := bytesAt_cat (r := r) (o := 7020) (n := 100) hl100 hp1K hp2K
  have hc012 := bytesAt_cat (r := r) (o := 6920) (n := 100) hl100' hp0K hc12
  have hl600 : (slice r.sigBytes 4564 100 ++ (slice r.sigBytes 5468 100 ++
      slice r.sigBytes 6372 400)).length = 600 := by simp [slice, r.hsig]
  have hB' : BytesAt m₂.dmem (r.off 120) (ParseMem.pbytesB r.sigBytes) := by
    have := bytesOf_eq hc012 hl600
    rw [this] at hB
    exact hB
  have hSp₂ : Facts r m₂ (spillFacts r sd18) :=
    Facts.of_range r hpre (by fdec [sd18]) (a := 120) (n := 600) (by omega)
      (by fdec [sd18]) hout
      (spillOfHolds r hm₁ (by decide +kernel) (by decide +kernel))
  have hL₂ := Facts.thru2 r hpre hm₁ hwf (frameWrites_all0 (by decide +kernel))
    (Ln := [cf r 6888 5568 (by decide)]) (by fdec [Lq26]) (by fdec [Lq26]) (a := 120) (n := 600)
    (by omega) (by fdec [Lq26]) hout
    (Facts.cons r (cfOfReg r hm₁ (y := .X19) (o := 6888) (by decide +kernel) (by omega) hz19)
      (Facts.nil r m₁)) hL
  refine .done _ ⟨rfl, hF₂, hSp₂, Facts.cons r hB' hL₂, KR.after r hm₁ hS (by decide +kernel), ?_⟩
  exact CR.after' r hm₁ hS (by simp only [cr27, List.map_cons, List.map_nil]; decide +kernel) hC

end

end Parse

end NativeRustcArm.SphincsVerifyProof
