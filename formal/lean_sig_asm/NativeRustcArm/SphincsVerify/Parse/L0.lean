module

public import NativeRustcArm.SphincsVerify.Parse.Facts
public import NativeRustcArm.SphincsVerify.Parse.Hop
public meta import NativeRustcArm.SphincsVerify.Parse.Chain
public meta import NativeRustcArm.SphincsVerify.Parse.Hop
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part1
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part3

/-!
# The parse's layer stages: facts, registers and the first layer

`Base`: the facts every layer stage keeps (the key, the message pointer's word, the randomizer's
copy, the openings). `C1`: the registers the stages keep. The first layer: `memset` of the paths,
the counter, the chain values' loop, the `memcpy` shuffle and the path's nodes.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

variable (r : Run)

/-- The openings, 5544 bytes. -/
theorem length_open28 : (r.openPre 28).length = 5544 := by
  rw [length_openPre r (le_refl 28)]

/-- The facts every layer stage keeps. -/
def Base : List Fact :=
  [⟨56, 36, r.pkBytes, r.hpk⟩, ⟨48, 8, wordBytes (UInt64.ofBitVec r.msgPtr), length_wordBytes _⟩,
    ⟨10024, 18, r.sig.randomizer, r.length_randomizer⟩, ⟨10520, 5544, r.openPre 28, length_open28 r⟩]

/-- The registers the layer stages keep, as a conjunction. -/
def C1c (m : MachineData) : Prop :=
  Run.RegIs m .X20 r.sigPtr ∧ Run.RegIs m .X21 (r.off 22544) ∧ Run.RegIs m .X22 (r.off 10048) ∧
    Run.RegIs m .X23 (r.off 92) ∧ Run.RegIs m .X24 (r.off 10024) ∧ Run.RegIs m .X26 (r.off 10520) ∧
    Run.RegIs m .X27 (r.sigPtr + BitVec.ofNat 64 5562)

/-- The registers the layer stages keep. -/
def c1l : List (XReg × BitVec 64) :=
  [(.X20, r.sigPtr), (.X21, r.off 22544), (.X22, r.off 10048), (.X23, r.off 92),
    (.X24, r.off 10024), (.X26, r.off 10520), (.X27, r.sigPtr + BitVec.ofNat 64 5562)]

/-- The registers the layer stages keep. -/
def C1 (m : MachineData) : Prop := RegsAre m (c1l r)

theorem C1.of_c {m : MachineData} (h : C1c r m) : C1 r m := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact RegsAre.cons a (RegsAre.cons b (RegsAre.cons c (RegsAre.cons d (RegsAre.cons e
    (RegsAre.cons f (RegsAre.cons g (RegsAre.nil m)))))))

theorem C1.to_c {m : MachineData} (h : C1 r m) : C1c r m :=
  ⟨h.head, h.tail.head, h.tail.tail.head, h.tail.tail.tail.head, h.tail.tail.tail.tail.head,
    h.tail.tail.tail.tail.tail.head, h.tail.tail.tail.tail.tail.tail.head⟩

theorem Base_of_open [Labels] {m : MachineData} (h : r.OpenMem 28 m.dmem) : Facts r m (Base r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact Facts.cons r h1 (Facts.cons r h2 (Facts.cons r h3 (Facts.cons r h4 (Facts.nil r m))))

/-- A fact range inside the frame. -/
theorem inFrame_base : InFrame (Base r) = true := by
  simp only [InFrame, rng, Base, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  decide

/-- The first layer's counter, raw, at `40`. -/
def ctr0 : Fact := ⟨40, 4, slice r.sigBytes 5562 4, by simp [slice, r.hsig]⟩

/-- **At the first layer's chain loop** (`b9`, turn 0). -/
def LP0 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (Base r ++ [ctr0 r]) ∧ C1 r m ∧ Run.RegIs m .X8 0 ∧
    Run.RegIs m .X9 (r.sigPtr + BitVec.ofNat 64 5566) ∧ Run.RegIs m .X10 (r.off 92)

/-- `b7`: the frame. -/
def s7 : SState := init [(25776, true)] (.ptr 0 0) [(.X29, .ptr 0 25680)]

/-- `b11`: the frame and the raw signature, the pointers it stores through. -/
def s11 : SState := init [(25776, true), (9930, false)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X20, .ptr 1 0), (.X22, .ptr 0 10048), (.X24, .ptr 0 10024)]

/-- `b8`: the frame and the raw signature. -/
def s8 : SState := init [(25776, true), (9930, false)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X27, .ptr 1 5562), (.X20, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b7 := exec b7 s7
sym_block run_b8 := exec b8 s8
sym_block run_b9 := exec b9 (slotS .X10)
sym_block run_b10 := exec b10 s7'
sym_block run_b11 := exec b11 s11
sym_block run_b12 := exec b12 s7'
sym_block run_b13 := exec b13 s7'
sym_block run_b14 := exec b14 s7'
sym_block run_b15 := exec b15 s7'

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b7` and `b8`**: the paths' `memset`, the first counter, the loop's registers. -/
theorem l0a (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.AtOpen 28 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b9Offset ∧ LP0 r st.data) ⟨m, r.pc b7Offset⟩ := by
  obtain ⟨hF, hOM, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := h
  have hB := Base_of_open r hOM
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm : Match (r.envG m []) s7 m :=
    r.match_frame hpre hF (known := [(.X29, .ptr 0 25680)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r (m := m) (rs := []) 25680).symm, trivial⟩ trivial trivial trivial
  refine r.pmemset hp hpre hc (rs := []) b7_in_code b7_next run_b7 hF hwf hm (by decide)
    (by decide) (by decide) (a := 10192) (n := 324)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 10192))
    (fun m₁ hm₁ ↦ by
      have := regIs_lit hm₁ (y := .X1) (c := 0) rfl
      unfold Run.RegIs at this
      rw [← getXReg_X1, UInt64.toUInt8, UInt64.toNat, this]
      rfl)
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB₀ hout
  have hB₁ : Facts r m₁ (Base r) :=
    Facts.of_block r hpre hm₁ hwf (by decide) (inFrame_base r)
      (by simp only [rng, Base, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true]; decide) hB
  have hB₂ : Facts r m₂ (Base r) :=
    Facts.of_range r hpre (inFrame_base r) (a := 10192) (n := 324) (by omega)
      (by simp only [Apart', rng, Base, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hout hB₁
  have g20 : Run.RegIs m₂ .X20 r.sigPtr :=
    (regs_after hm₁ hS (y := .X20) (e := .reg .X20) rfl rfl).trans h20
  have g21 : Run.RegIs m₂ .X21 (r.off 22544) :=
    (regs_after hm₁ hS (y := .X21) (e := .reg .X21) rfl rfl).trans h21
  have g22 : Run.RegIs m₂ .X22 (r.off 10048) :=
    (regs_after hm₁ hS (y := .X22) (e := .ptr 0 ((10048 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r (m := m) (rs := []) 10048)
  have g23 : Run.RegIs m₂ .X23 (r.off 92) :=
    (regs_after hm₁ hS (y := .X23) (e := .reg .X23) rfl rfl).trans h23
  have g24 : Run.RegIs m₂ .X24 (r.off 10024) :=
    (regs_after hm₁ hS (y := .X24) (e := .reg .X24) rfl rfl).trans h24
  have g26 : Run.RegIs m₂ .X26 (r.off 10520) :=
    (regs_after hm₁ hS (y := .X26) (e := .reg .X26) rfl rfl).trans h26
  have g27 : Run.RegIs m₂ .X27 (r.sigPtr + BitVec.ofNat 64 5562) :=
    (regs_after hm₁ hS (y := .X27) (e := .reg .X27) rfl rfl).trans h27
  obtain ⟨hmapS, hnwS⟩ := r.sig_mapped hpre hF₂
  have hwf₈ := r.envG_wf hpre hF₂ hmapS hnwS (r.pre_sig hpre).2.2
  have hm₈ : Match (r.envG m₂ [(r.sigPtr, 9930)]) s8 m₂ :=
    r.match_frameG hpre hF₂ (known := [(.X29, .ptr 0 25680), (.X27, .ptr 1 5562), (.X20, .ptr 1 0)])
      ⟨hF₂.2.1.trans (Run.eval_ptr0G r 25680).symm, by
        show _ = Sym.eval _ (.ptr 1 ((5562 : Nat) : Int))
        rw [Run.eval_ptr1G]; exact g27, by
        show _ = Sym.eval _ (.ptr 1 ((0 : Nat) : Int))
        rw [Run.eval_ptr1G, add_ofNat_zero]; exact g20, trivial⟩ trivial trivial trivial
  have hb08 : (r.envG m₂ [(r.sigPtr, 9930)]).regions[0]? = some (r.base, 25776) := rfl
  refine r.pfall hp hpre b8_in_code b8_next (List.cons_ne_nil _ _) run_b8 hF₂ hwf₈ hm₈ (by decide)
    (by decide) (by decide) fun m₃ hm₃ hF₃ ↦ ?_
  have hctr : BytesAt m₃.dmem (r.off 40) (slice r.sigBytes 5562 4) := by
    have := copy hm₃ hb08 (o := 40) (r' := 1) (o' := 5562) (n := 4) (by decide) (by decide)
      (bs := slice r.sigBytes 5562 4) (by simp [slice, r.hsig]) (by
        show BytesAt m₂.dmem (r.sigPtr + BitVec.ofNat 64 5562) _
        exact wire_bytes r hpre hF₂ (by omega))
    exact this
  have hB₃ : Facts r m₃ (Base r) :=
    Facts.of_block r hpre hm₃ hwf₈ (by decide) (inFrame_base r)
      (by simp only [rng, Base, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true]; decide) hB₂
  refine .done _ ⟨rfl, hF₃, ?_, ?_, ?_, ?_, ?_⟩
  · exact Facts.append r hB₃ (Facts.cons r hctr (Facts.nil r m₃))
  · refine C1.of_c r ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hm₃.regs .X20 _ rfl).trans ((Run.eval_ptr1G r 0).trans (add_ofNat_zero _))
    · exact (hm₃.regs .X21 (.reg .X21) rfl).trans g21
    · exact (hm₃.regs .X22 (.reg .X22) rfl).trans g22
    · exact (hm₃.regs .X23 (.reg .X23) rfl).trans g23
    · exact (hm₃.regs .X24 (.reg .X24) rfl).trans g24
    · exact (hm₃.regs .X26 (.reg .X26) rfl).trans g26
    · exact (hm₃.regs .X27 _ rfl).trans (Run.eval_ptr1G r 5562)
  · exact (hm₃.regs .X8 _ rfl)
  · exact (hm₃.regs .X9 _ rfl).trans (Run.eval_ptr1G r 5566)
  · exact (hm₃.regs .X10 _ rfl).trans (Run.eval_ptr0G r 92)

/-- The facts the first loop keeps, as a predicate on memory. -/
@[expose] def K0 (d : DataMem) : Prop := ∀ f ∈ Base r ++ [ctr0 r], BytesAt d (r.off f.o) f.bs

/-- **At the first layer's loop exit** (`b10`): the chain values at `92`. -/
@[expose] def LP1 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (Base r ++ [ctr0 r]) ∧ C1 r m ∧
    BytesAt m.dmem (r.off 92) (slice r.sigBytes 5566 1296)

/-- **The first layer's chain loop.** -/
theorem l0b (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} (h : LP0 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b10Offset ∧ LP1 r st.data) ⟨m, r.pc b9Offset⟩ := by
  obtain ⟨hF, hFacts, hC, h8, h9, h10⟩ := h
  have hl : Labels.label ".LSphincsVerify_5" = r.pc b9Offset := r.label_of_block hp b9_in_code rfl
  have hr := chainLoop r hp hpre (K := K0 r) (Q := C1 r)
    (ks := [.X9, .X10, .X20, .X21, .X22, .X23, .X24, .X26, .X27])
    (fun m m₁ a n h1 h2 hout hK ↦ by
      intro f hf
      have hrng : (f.o + f.n ≤ 92 ∨ 10024 ≤ f.o) ∧ f.o + f.n ≤ 25776 := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Base, ctr0] at hf
        rcases hf with (h | h | h | h) | h <;> subst h <;> simp
      exact keep r hpre (hK f hf) hout f.hl (by omega) (by omega) (by omega))
    (fun m m₁ hs hC ↦ by
      obtain ⟨c20, c21, c22, c23, c24, c26, c27⟩ := C1.to_c r hC
      refine C1.of_c r ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Run.RegIs
      · rw [hs .X20 (by simp)]; exact c20
      · rw [hs .X21 (by simp)]; exact c21
      · rw [hs .X22 (by simp)]; exact c22
      · rw [hs .X23 (by simp)]; exact c23
      · rw [hs .X24 (by simp)]; exact c24
      · rw [hs .X26 (by simp)]; exact c26
      · rw [hs .X27 (by simp)]; exact c27)
    (dr := .X10) (by simp) (by simp) (sb := 5566) (by omega) b9_in_code b9_next (List.cons_ne_nil _ _)
    run_b9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
    (i := 0) (m := m) (by omega) hF hFacts hC h8 h9 h10 (fun i hi ↦ by simp [slice] at hi)
  exact Eventually.mono hr fun st ⟨hpc, hF', hK', hC', _, _, _, hbytes⟩ ↦
    ⟨hpc, hF', hK', hC', hbytes⟩

/-- The first layer's chain values, 1296 bytes of the raw signature. -/
@[expose] def cs0 : List UInt8 := slice r.sigBytes 5566 1296

omit [NativeRustcArm.Host] in
theorem length_cs0 : (cs0 r).length = 1296 := by simp [cs0, slice, r.hsig]

/-- **At `b11`**: the chain values at `23840`, `X25` the frame's `92`. -/
@[expose] def LP2 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (Base r ++ [ctr0 r]) ∧ RegsAre m (c1l r ++ [(.X25, r.off 92)]) ∧
    BytesAt m.dmem (r.off 23840) (cs0 r)

/-- **`b10`**: the chain values copied to `23840`. -/
theorem l0c (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LP1 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b11Offset ∧ LP2 r st.data) ⟨m, r.pc b10Offset⟩ := by
  obtain ⟨hF, hFacts, hC, hbytes⟩ := h
  refine hop r hp hpre hc (L := Base r ++ [ctr0 r]) (kn := c1l r) (a := 23840) (b := 92)
    (cs := cs0 r) (length_cs0 r) b10_in_code b10_next run_b10 (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by simp only [c1l, List.map_cons, List.map_nil]; decide)
    (kn' := [(.X25, r.off 92)]) (fun m₀ m₁ hm₁ ↦ ?_)
    (by simp only [List.map_cons, List.map_nil]; decide)
    (by simp only [InFrame, rng, Base, ctr0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, Base, ctr0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hFacts hbytes hC ?_
  · exact RegsAre.cons ((hm₁.regs .X25 _ rfl).trans (Run.eval_ptr0G r (m := m₀) (rs := []) 92))
      (RegsAre.nil m₁)
  · intro m₂ hF₂ hF₂' hB₂ hK₂
    exact .done _ ⟨rfl, hF₂, hF₂', hK₂, hB₂⟩

/-- The first layer's path nodes, raw. -/
@[expose] def pa0 : Fact := ⟨10048, 144, slice r.sigBytes 6862 144, by simp [slice, r.hsig]⟩

/-- **At `b12`**: the path nodes at `10048`, the chain values at `21248`. -/
@[expose] def LP3 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (Base r ++ [ctr0 r, pa0 r]) ∧
    RegsAre m (c1l r ++ [(.X25, r.off 92)]) ∧ BytesAt m.dmem (r.off 21248) (cs0 r)

/-- **`b11`**: the first layer's path nodes, the chain values copied to `21248`. -/
theorem l0d (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LP2 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b12Offset ∧ LP3 r st.data) ⟨m, r.pc b11Offset⟩ := by
  obtain ⟨hF, hFacts, hK, hbytes⟩ := h
  obtain ⟨k20, k21, k22, k23, k24, k26, k27⟩ := C1.to_c r (RegsAre.of_append_left hK)
  obtain ⟨hmapS, hnwS⟩ := r.sig_mapped hpre hF
  have hwf := r.envG_wf hpre hF hmapS hnwS (r.pre_sig hpre).2.2
  have hb0 : (r.envG m [(r.sigPtr, 9930)]).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m [(r.sigPtr, 9930)]) s11 m :=
    r.match_frameG hpre hF (known := [(.X29, .ptr 0 25680), (.X20, .ptr 1 0), (.X22, .ptr 0 10048),
      (.X24, .ptr 0 10024)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r 25680).symm, by
        show _ = Sym.eval _ (.ptr 1 ((0 : Nat) : Int))
        rw [Run.eval_ptr1G, add_ofNat_zero]; exact k20, by
        show _ = Sym.eval _ (.ptr 0 ((10048 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact k22, by
        show _ = Sym.eval _ (.ptr 0 ((10024 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact k24, trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := [(r.sigPtr, 9930)]) b11_in_code b11_next run_b11 hF hwf hm
    (by decide) (by decide) (by decide) (a := 21248) (b := 23840) (n := 1296)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r 21248))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r 23840))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hctr := hFacts (ctr0 r) (by simp)
  have hpa : BytesAt m₁.dmem (r.off 10048) (slice r.sigBytes 6862 144) := by
    have := copy hm₁ hb0 (o := 10048) (r' := 1) (o' := 6862) (n := 144) (by decide) (by decide)
      (bs := slice r.sigBytes 6862 144) (by simp [slice, r.hsig]) (by
        show BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 6862) _
        exact wire_bytes r hpre hF (by omega))
    exact this
  have hL₁ : Facts r m₁ (Base r ++ [ctr0 r]) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, Base, ctr0, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq]; decide)
      (by simp only [rng, Base, ctr0, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide) hFacts
  have hL₂ : Facts r m₁ (Base r ++ [ctr0 r, pa0 r]) :=
    Facts.append r (fun f hf ↦ hL₁ f (List.mem_append_left _ hf))
      (Facts.cons r (hL₁ (ctr0 r) (by simp)) (Facts.cons r hpa (Facts.nil r m₁)))
  have hL₃ : Facts r m₂ (Base r ++ [ctr0 r, pa0 r]) :=
    Facts.of_range r hpre (a := 21248) (n := 1296)
      (by simp only [InFrame, rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq]; decide) hout hL₂
  have hsrc₁ : BytesAt m₁.dmem (r.off 23840) (cs0 r) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [length_cs0]; omega) hbytes (by decide)
      (by rw [length_cs0]; decide)
  rw [bytesOf_eq hsrc₁ (length_cs0 r)] at hB
  have k25 := (RegsAre.of_append_right hK).head
  refine .done _ ⟨rfl, hF₂, hL₃, ?_, hB⟩
  refine RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_
    (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.nil m₂))))))))
  · exact (regs_after hm₁ hS (y := .X20) (e := .ptr 1 ((0 : Nat) : Int)) rfl rfl).trans
      ((Run.eval_ptr1G r 0).trans (add_ofNat_zero _))
  · exact (regs_after hm₁ hS (y := .X21) (e := .reg .X21) rfl rfl).trans k21
  · exact (regs_after hm₁ hS (y := .X22) (e := .ptr 0 ((10048 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r 10048)
  · exact (regs_after hm₁ hS (y := .X23) (e := .reg .X23) rfl rfl).trans k23
  · exact (regs_after hm₁ hS (y := .X24) (e := .ptr 0 ((10024 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r 10024)
  · exact (regs_after hm₁ hS (y := .X26) (e := .reg .X26) rfl rfl).trans k26
  · exact (regs_after hm₁ hS (y := .X27) (e := .reg .X27) rfl rfl).trans k27
  · exact (regs_after hm₁ hS (y := .X25) (e := .reg .X25) rfl rfl).trans k25

/-- The first layer's chain values at their final place, `17360`. -/
@[expose] def ch0 : Fact := ⟨17360, 1296, cs0 r, length_cs0 r⟩

/-- **At `b16`**: the first layer parsed. -/
@[expose] def LD0 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m ((Base r ++ [ctr0 r, pa0 r]) ++ [ch0 r]) ∧
    RegsAre m (c1l r ++ [(.X25, r.off 92)])

omit [NativeRustcArm.Host] in
theorem hop_nil_append {m : MachineData} {kn : List (XReg × BitVec 64)} (h : RegsAre m (kn ++ [])) :
    RegsAre m kn := by simpa using h

theorem l0hop12 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (Base r ++ [ctr0 r, pa0 r]))
    (hk : RegsAre m (c1l r ++ [(.X25, r.off 92)])) (hsrc : BytesAt m.dmem (r.off 21248) (cs0 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (Base r ++ [ctr0 r, pa0 r]) →
      BytesAt m₂.dmem (r.off 19952) (cs0 r) → RegsAre m₂ (c1l r ++ [(.X25, r.off 92)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b13Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b12Offset⟩ :=
  hop r hp hpre hc (L := Base r ++ [ctr0 r, pa0 r]) (kn := c1l r ++ [(.X25, r.off 92)])
    (kn' := []) (a := 19952) (b := 21248) (cs := cs0 r) (length_cs0 r) b12_in_code b12_next
    run_b12 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c1l, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

theorem l0hop13 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (Base r ++ [ctr0 r, pa0 r]))
    (hk : RegsAre m (c1l r ++ [(.X25, r.off 92)])) (hsrc : BytesAt m.dmem (r.off 19952) (cs0 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (Base r ++ [ctr0 r, pa0 r]) →
      BytesAt m₂.dmem (r.off 18656) (cs0 r) → RegsAre m₂ (c1l r ++ [(.X25, r.off 92)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b14Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b13Offset⟩ :=
  hop r hp hpre hc (L := Base r ++ [ctr0 r, pa0 r]) (kn := c1l r ++ [(.X25, r.off 92)])
    (kn' := []) (a := 18656) (b := 19952) (cs := cs0 r) (length_cs0 r) b13_in_code b13_next
    run_b13 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c1l, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

theorem l0hop14 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (Base r ++ [ctr0 r, pa0 r]))
    (hk : RegsAre m (c1l r ++ [(.X25, r.off 92)])) (hsrc : BytesAt m.dmem (r.off 18656) (cs0 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (Base r ++ [ctr0 r, pa0 r]) →
      BytesAt m₂.dmem (r.off 22544) (cs0 r) → RegsAre m₂ (c1l r ++ [(.X25, r.off 92)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b15Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b14Offset⟩ :=
  hop r hp hpre hc (L := Base r ++ [ctr0 r, pa0 r]) (kn := c1l r ++ [(.X25, r.off 92)])
    (kn' := []) (a := 22544) (b := 18656) (cs := cs0 r) (length_cs0 r) b14_in_code b14_next
    run_b14 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c1l, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

theorem l0hop15 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (Base r ++ [ctr0 r, pa0 r]))
    (hk : RegsAre m (c1l r ++ [(.X25, r.off 92)])) (hsrc : BytesAt m.dmem (r.off 22544) (cs0 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (Base r ++ [ctr0 r, pa0 r]) →
      BytesAt m₂.dmem (r.off 17360) (cs0 r) → RegsAre m₂ (c1l r ++ [(.X25, r.off 92)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b16Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b15Offset⟩ :=
  hop r hp hpre hc (L := Base r ++ [ctr0 r, pa0 r]) (kn := c1l r ++ [(.X25, r.off 92)])
    (kn' := []) (a := 17360) (b := 22544) (cs := cs0 r) (length_cs0 r) b15_in_code b15_next
    run_b15 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c1l, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, Base, ctr0, pa0, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

/-- **`b12` to `b15`**: the chain values moved to `17360`. -/
theorem l0e (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LP3 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b16Offset ∧ LD0 r st.data) ⟨m, r.pc b12Offset⟩ := by
  obtain ⟨hF, hL, hk, hb⟩ := h
  refine l0hop12 r hp hpre hc hF hL hk hb fun m₂ hF₂ hL₂ hB₂ hk₂ ↦ ?_
  refine l0hop13 r hp hpre hc hF₂ hL₂ hk₂ hB₂ fun m₃ hF₃ hL₃ hB₃ hk₃ ↦ ?_
  refine l0hop14 r hp hpre hc hF₃ hL₃ hk₃ hB₃ fun m₄ hF₄ hL₄ hB₄ hk₄ ↦ ?_
  refine l0hop15 r hp hpre hc hF₄ hL₄ hk₄ hB₄ fun m₅ hF₅ hL₅ hB₅ hk₅ ↦ ?_
  have hfin := Facts.append r hL₅ (Facts.cons r (f := ch0 r) hB₅ (Facts.nil r m₅))
  exact .done _ ⟨rfl, hF₅, hfin, hk₅⟩

end

end NativeRustcArm.SphincsVerifyProof.Parse
