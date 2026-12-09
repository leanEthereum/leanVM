module

public import NativeRustcArm.SphincsVerify.Parse.L0
public meta import NativeRustcArm.SphincsVerify.Parse.L0
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part1
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part3

/-!
# The parse's second layer stage

As the first layer's: the counter at `32`, the chain values' loop (destination X25), the `memcpy`
shuffle ending at `16064`, the path's nodes at `10192`.
-/

-- The fact lists' side conditions share one simp set.
set_option linter.unusedSimpArgs false

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

variable (r : Run)

/-- The facts after the first layer. -/
def F0 : List Fact := (Base r ++ [ctr0 r, pa0 r]) ++ [ch0 r]

/-- The second layer's counter, raw, at `32`. -/
def ctr1 : Fact := ⟨32, 4, slice r.sigBytes 7006 4, by simp [slice, r.hsig]⟩

/-- The second layer's path nodes, raw, at `10192`. -/
def pa1 : Fact := ⟨10192, 144, slice r.sigBytes 8306 144, by simp [slice, r.hsig]⟩

/-- The second layer's chain values, 1296 bytes of the raw signature. -/
def cs1 : List UInt8 := slice r.sigBytes 7010 1296

theorem length_cs1 : (cs1 r).length = 1296 := by simp [cs1, slice, r.hsig]

/-- The second layer's chain values at their final place, `16064`. -/
def ch1 : Fact := ⟨16064, 1296, cs1 r, length_cs1 r⟩

/-- **At the second layer's chain loop** (`b17`, turn 0). -/
def LQ0 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (F0 r ++ [ctr1 r]) ∧ RegsAre m (c1l r ++ [(.X25, r.off 92)]) ∧
    Run.RegIs m .X8 0 ∧ Run.RegIs m .X9 (r.sigPtr + BitVec.ofNat 64 7010)

/-- `b19`: the frame and the raw signature, the pointers it stores through. -/
def s19 : SState := init [(25776, true), (9930, false)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X20, .ptr 1 0), (.X22, .ptr 0 10048), (.X24, .ptr 0 10024),
    (.X28, .ptr 0 10300), (.X19, .ptr 0 10318)]

/-- `b16`: the frame and the raw signature. -/
def s16 : SState := init [(25776, true), (9930, false)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X27, .ptr 1 5562), (.X20, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b16 := exec b16 s16
sym_block run_b17 := exec b17 (slotS .X25)
sym_block run_b18 := exec b18 s7'
sym_block run_b19 := exec b19 s19
sym_block run_b20 := exec b20 s7'
sym_block run_b21 := exec b21 s7'
sym_block run_b22 := exec b22 s7'
sym_block run_b23 := exec b23 s7'

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b16`**: the second counter, the loop's registers. -/
theorem l1a (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} (h : LD0 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b17Offset ∧ LQ0 r st.data) ⟨m, r.pc b16Offset⟩ := by
  obtain ⟨hF, hFacts, hK⟩ := h
  obtain ⟨k20, k21, k22, k23, k24, k26, k27⟩ := C1.to_c r (RegsAre.of_append_left hK)
  have k25 := (RegsAre.of_append_right hK).head
  obtain ⟨hmapS, hnwS⟩ := r.sig_mapped hpre hF
  have hwf := r.envG_wf hpre hF hmapS hnwS (r.pre_sig hpre).2.2
  have hb0 : (r.envG m [(r.sigPtr, 9930)]).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m [(r.sigPtr, 9930)]) s16 m :=
    r.match_frameG hpre hF (known := [(.X29, .ptr 0 25680), (.X27, .ptr 1 5562), (.X20, .ptr 1 0)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r 25680).symm, by
        show _ = Sym.eval _ (.ptr 1 ((5562 : Nat) : Int))
        rw [Run.eval_ptr1G]; exact k27, by
        show _ = Sym.eval _ (.ptr 1 ((0 : Nat) : Int))
        rw [Run.eval_ptr1G, add_ofNat_zero]; exact k20, trivial⟩ trivial trivial trivial
  refine r.pfall hp hpre b16_in_code b16_next (List.cons_ne_nil _ _) run_b16 hF hwf hm (by decide)
    (by decide) (by decide) fun m₁ hm₁ hF₁ ↦ ?_
  have hctr : BytesAt m₁.dmem (r.off 32) (slice r.sigBytes 7006 4) := by
    have := copy hm₁ hb0 (o := 32) (r' := 1) (o' := 7006) (n := 4) (by decide) (by decide)
      (bs := slice r.sigBytes 7006 4) (by simp [slice, r.hsig]) (by
        show BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 7006) _
        exact wire_bytes r hpre hF (by omega))
    exact this
  have hL : Facts r m₁ (F0 r) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [F0, InFrame, rng, Base, ctr0, pa0, ch0, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [F0, rng, Base, ctr0, pa0, ch0, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true]; decide) hFacts
  refine .done _ ⟨rfl, hF₁, Facts.append r hL (Facts.cons r (f := ctr1 r) hctr (Facts.nil r m₁)), ?_, ?_, ?_⟩
  · refine RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_
      (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.nil m₁))))))))
    · exact (hm₁.regs .X20 _ rfl).trans ((Run.eval_ptr1G r 0).trans (add_ofNat_zero _))
    · exact (hm₁.regs .X21 (.reg .X21) rfl).trans k21
    · exact (hm₁.regs .X22 (.reg .X22) rfl).trans k22
    · exact (hm₁.regs .X23 (.reg .X23) rfl).trans k23
    · exact (hm₁.regs .X24 (.reg .X24) rfl).trans k24
    · exact (hm₁.regs .X26 (.reg .X26) rfl).trans k26
    · exact (hm₁.regs .X27 _ rfl).trans (Run.eval_ptr1G r 5562)
    · exact (hm₁.regs .X25 (.reg .X25) rfl).trans k25
  · exact (hm₁.regs .X8 _ rfl)
  · exact (hm₁.regs .X9 _ rfl).trans (Run.eval_ptr1G r 7010)

/-- The facts the second loop keeps, as a predicate on memory. -/
@[expose] def K1 (d : DataMem) : Prop := ∀ f ∈ F0 r ++ [ctr1 r], BytesAt d (r.off f.o) f.bs

/-- **At the second layer's loop exit** (`b18`). -/
@[expose] def LQ1 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (F0 r ++ [ctr1 r]) ∧ RegsAre m (c1l r ++ [(.X25, r.off 92)]) ∧
    BytesAt m.dmem (r.off 92) (cs1 r)

/-- **The second layer's chain loop.** -/
theorem l1b (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} (h : LQ0 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b18Offset ∧ LQ1 r st.data) ⟨m, r.pc b17Offset⟩ := by
  obtain ⟨hF, hFacts, hK, h8, h9⟩ := h
  have h25 := (RegsAre.of_append_right hK).head
  have hl : Labels.label ".LSphincsVerify_7" = r.pc b17Offset := r.label_of_block hp b17_in_code rfl
  have hr := chainLoop r hp hpre (K := K1 r) (Q := fun m ↦ RegsAre m (c1l r ++ [(.X25, r.off 92)]))
    (ks := [.X9, .X25, .X20, .X21, .X22, .X23, .X24, .X26, .X27])
    (fun m m₁ a n h1 h2 hout hK ↦ by
      intro f hf
      have hrng : (f.o + f.n ≤ 92 ∨ 10024 ≤ f.o) ∧ f.o + f.n ≤ 25776 := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, F0, Base, ctr0, pa0,
          ch0, ctr1] at hf
        rcases hf with (((h | h | h | h) | h | h) | h) | h <;> subst h <;> simp
      exact keep r hpre (hK f hf) hout f.hl (by omega) (by omega) (by omega))
    (fun m m₁ hs hC p hp ↦ by
      have hp1 : p.1 ∈ [XReg.X9, .X25, .X20, .X21, .X22, .X23, .X24, .X26, .X27] := by
        simp only [c1l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (h | h | h | h | h | h | h) | h <;> subst h <;> simp
      have := hC p hp
      unfold Run.RegIs at *
      rw [hs p.1 hp1]
      exact this)
    (dr := .X25) (by simp) (by simp) (sb := 7010) (by omega) b17_in_code b17_next (List.cons_ne_nil _ _)
    run_b17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
    (i := 0) (m := m) (by omega) hF hFacts hK h8 h9 h25 (fun i hi ↦ by simp [slice] at hi)
  exact Eventually.mono hr fun st ⟨hpc, hF', hK', hC', _, _, _, hbytes⟩ ↦ ⟨hpc, hF', hK', hC', hbytes⟩

/-- **At `b19`**: the chain values at `23840`, `X28`, `X19` the path stores' pointers. -/
@[expose] def LQ2 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (F0 r ++ [ctr1 r]) ∧
    RegsAre m (c1l r ++ [(.X25, r.off 92), (.X28, r.off 10300), (.X19, r.off 10318)]) ∧
    BytesAt m.dmem (r.off 23840) (cs1 r)

/-- **`b18`**: the chain values copied to `23840`. -/
theorem l1c (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LQ1 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b19Offset ∧ LQ2 r st.data) ⟨m, r.pc b18Offset⟩ := by
  obtain ⟨hF, hFacts, hC, hbytes⟩ := h
  refine hop r hp hpre hc (L := F0 r ++ [ctr1 r]) (kn := c1l r) (a := 23840) (b := 92)
    (cs := cs1 r) (length_cs1 r) b18_in_code b18_next run_b18 (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by simp only [c1l, List.map_cons, List.map_nil]; decide)
    (kn' := [(.X25, r.off 92), (.X28, r.off 10300), (.X19, r.off 10318)]) (fun m₀ m₁ hm₁ ↦ ?_)
    (by simp only [List.map_cons, List.map_nil]; decide)
    (by simp only [F0, InFrame, rng, Base, ctr0, pa0, ch0, ctr1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [F0, Apart', rng, Base, ctr0, pa0, ch0, ctr1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hFacts hbytes (RegsAre.of_append_left hC) ?_
  · exact RegsAre.cons ((hm₁.regs .X25 _ rfl).trans (Run.eval_ptr0G r (m := m₀) (rs := []) 92))
      (RegsAre.cons ((hm₁.regs .X28 _ rfl).trans (Run.eval_ptr0G r (m := m₀) (rs := []) 10300))
      (RegsAre.cons ((hm₁.regs .X19 _ rfl).trans (Run.eval_ptr0G r (m := m₀) (rs := []) 10318))
        (RegsAre.nil m₁)))
  · intro m₂ hF₂ hF₂' hB₂ hK₂
    exact .done _ ⟨rfl, hF₂, hF₂', hK₂, hB₂⟩

/-- **At `b20`**: the path nodes at `10192`, the chain values at `21248`. -/
@[expose] def LQ3 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (F0 r ++ [ctr1 r, pa1 r]) ∧ RegsAre m (c1l r ++ [(.X25, r.off 92)]) ∧
    BytesAt m.dmem (r.off 21248) (cs1 r)

/-- **`b19`**: the second layer's path nodes, the chain values copied to `21248`. -/
theorem l1d (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LQ2 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b20Offset ∧ LQ3 r st.data) ⟨m, r.pc b19Offset⟩ := by
  obtain ⟨hF, hFacts, hK, hbytes⟩ := h
  obtain ⟨k20, k21, k22, k23, k24, k26, k27⟩ := C1.to_c r (RegsAre.of_append_left hK)
  have hX := RegsAre.of_append_right hK
  have k25 := hX.head
  have k28 := hX.tail.head
  have k19 := hX.tail.tail.head
  obtain ⟨hmapS, hnwS⟩ := r.sig_mapped hpre hF
  have hwf := r.envG_wf hpre hF hmapS hnwS (r.pre_sig hpre).2.2
  have hb0 : (r.envG m [(r.sigPtr, 9930)]).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m [(r.sigPtr, 9930)]) s19 m :=
    r.match_frameG hpre hF (known := [(.X29, .ptr 0 25680), (.X20, .ptr 1 0), (.X22, .ptr 0 10048),
      (.X24, .ptr 0 10024), (.X28, .ptr 0 10300), (.X19, .ptr 0 10318)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r 25680).symm, by
        show _ = Sym.eval _ (.ptr 1 ((0 : Nat) : Int))
        rw [Run.eval_ptr1G, add_ofNat_zero]; exact k20, by
        show _ = Sym.eval _ (.ptr 0 ((10048 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact k22, by
        show _ = Sym.eval _ (.ptr 0 ((10024 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact k24, by
        show _ = Sym.eval _ (.ptr 0 ((10300 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact k28, by
        show _ = Sym.eval _ (.ptr 0 ((10318 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact k19, trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := [(r.sigPtr, 9930)]) b19_in_code b19_next run_b19 hF hwf hm
    (by decide) (by decide) (by decide) (a := 21248) (b := 23840) (n := 1296)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r 21248))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r 23840))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hpa : BytesAt m₁.dmem (r.off 10192) (slice r.sigBytes 8306 144) := by
    have := copy hm₁ hb0 (o := 10192) (r' := 1) (o' := 8306) (n := 144) (by decide) (by decide)
      (bs := slice r.sigBytes 8306 144) (by simp [slice, r.hsig]) (by
        show BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 8306) _
        exact wire_bytes r hpre hF (by omega))
    exact this
  have hL₁ : Facts r m₁ (F0 r ++ [ctr1 r]) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, F0, Base, ctr0, pa0, ch0, ctr1, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, F0, Base, ctr0, pa0, ch0, ctr1, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]; decide) hFacts
  have hL₂ : Facts r m₁ (F0 r ++ [ctr1 r, pa1 r]) :=
    Facts.append r (fun f hf ↦ hL₁ f (List.mem_append_left _ hf))
      (Facts.cons r (hL₁ (ctr1 r) (by simp)) (Facts.cons r hpa (Facts.nil r m₁)))
  have hL₃ : Facts r m₂ (F0 r ++ [ctr1 r, pa1 r]) :=
    Facts.of_range r hpre (a := 21248) (n := 1296)
      (by simp only [InFrame, rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append,
        List.nil_append, List.append_assoc, List.map_cons, List.map_nil, List.map_append,
        List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append,
        List.nil_append, List.append_assoc, List.map_cons, List.map_nil, List.map_append,
        List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq]; decide) hout hL₂
  have hsrc₁ : BytesAt m₁.dmem (r.off 23840) (cs1 r) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [length_cs1]; omega) hbytes (by decide)
      (by rw [length_cs1]; decide)
  rw [bytesOf_eq hsrc₁ (length_cs1 r)] at hB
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

/-- **At `b24`**: the second layer parsed. -/
@[expose] def LD1 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m ((F0 r ++ [ctr1 r, pa1 r]) ++ [ch1 r]) ∧
    RegsAre m (c1l r ++ [(.X25, r.off 92)])

theorem l1hop20 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (F0 r ++ [ctr1 r, pa1 r]))
    (hk : RegsAre m (c1l r ++ [(.X25, r.off 92)])) (hsrc : BytesAt m.dmem (r.off 21248) (cs1 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (F0 r ++ [ctr1 r, pa1 r]) →
      BytesAt m₂.dmem (r.off 19952) (cs1 r) → RegsAre m₂ (c1l r ++ [(.X25, r.off 92)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b21Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b20Offset⟩ :=
  hop r hp hpre hc (L := F0 r ++ [ctr1 r, pa1 r]) (kn := c1l r ++ [(.X25, r.off 92)])
    (kn' := []) (a := 19952) (b := 21248) (cs := cs1 r) (length_cs1 r) b20_in_code b20_next
    run_b20 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c1l, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

theorem l1hop21 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (F0 r ++ [ctr1 r, pa1 r]))
    (hk : RegsAre m (c1l r ++ [(.X25, r.off 92)])) (hsrc : BytesAt m.dmem (r.off 19952) (cs1 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (F0 r ++ [ctr1 r, pa1 r]) →
      BytesAt m₂.dmem (r.off 18656) (cs1 r) → RegsAre m₂ (c1l r ++ [(.X25, r.off 92)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b22Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b21Offset⟩ :=
  hop r hp hpre hc (L := F0 r ++ [ctr1 r, pa1 r]) (kn := c1l r ++ [(.X25, r.off 92)])
    (kn' := []) (a := 18656) (b := 19952) (cs := cs1 r) (length_cs1 r) b21_in_code b21_next
    run_b21 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c1l, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

theorem l1hop22 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (F0 r ++ [ctr1 r, pa1 r]))
    (hk : RegsAre m (c1l r ++ [(.X25, r.off 92)])) (hsrc : BytesAt m.dmem (r.off 18656) (cs1 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (F0 r ++ [ctr1 r, pa1 r]) →
      BytesAt m₂.dmem (r.off 22544) (cs1 r) → RegsAre m₂ (c1l r ++ [(.X25, r.off 92)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b23Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b22Offset⟩ :=
  hop r hp hpre hc (L := F0 r ++ [ctr1 r, pa1 r]) (kn := c1l r ++ [(.X25, r.off 92)])
    (kn' := []) (a := 22544) (b := 18656) (cs := cs1 r) (length_cs1 r) b22_in_code b22_next
    run_b22 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c1l, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

theorem l1hop23 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (F0 r ++ [ctr1 r, pa1 r]))
    (hk : RegsAre m (c1l r ++ [(.X25, r.off 92)])) (hsrc : BytesAt m.dmem (r.off 22544) (cs1 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (F0 r ++ [ctr1 r, pa1 r]) →
      BytesAt m₂.dmem (r.off 16064) (cs1 r) → RegsAre m₂ (c1l r ++ [(.X25, r.off 92)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b24Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b23Offset⟩ :=
  hop r hp hpre hc (L := F0 r ++ [ctr1 r, pa1 r]) (kn := c1l r ++ [(.X25, r.off 92)])
    (kn' := []) (a := 16064) (b := 22544) (cs := cs1 r) (length_cs1 r) b23_in_code b23_next
    run_b23 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c1l, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, F0, Base, ctr0, pa0, ch0, ctr1, pa1, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

/-- **`b20` to `b23`**: the chain values moved to `16064`. -/
theorem l1e (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LQ3 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b24Offset ∧ LD1 r st.data) ⟨m, r.pc b20Offset⟩ := by
  obtain ⟨hF, hL, hk, hb⟩ := h
  refine l1hop20 r hp hpre hc hF hL hk hb fun m₂ hF₂ hL₂ hB₂ hk₂ ↦ ?_
  refine l1hop21 r hp hpre hc hF₂ hL₂ hk₂ hB₂ fun m₃ hF₃ hL₃ hB₃ hk₃ ↦ ?_
  refine l1hop22 r hp hpre hc hF₃ hL₃ hk₃ hB₃ fun m₄ hF₄ hL₄ hB₄ hk₄ ↦ ?_
  refine l1hop23 r hp hpre hc hF₄ hL₄ hk₄ hB₄ fun m₅ hF₅ hL₅ hB₅ hk₅ ↦ ?_
  have hfin := Facts.append r hL₅ (Facts.cons r (f := ch1 r) hB₅ (Facts.nil r m₅))
  exact .done _ ⟨rfl, hF₅, hfin, hk₅⟩

end

end NativeRustcArm.SphincsVerifyProof.Parse
