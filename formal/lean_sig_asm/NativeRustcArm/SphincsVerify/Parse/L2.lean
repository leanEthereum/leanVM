module

public import NativeRustcArm.SphincsVerify.Parse.L1
public meta import NativeRustcArm.SphincsVerify.Parse.L1
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part1
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part3

/-!
# The parse's third layer stage

As the first two layers': the counter at `24`, the chain values' loop, then the pointers of the
path's nodes (a word at `16`), the `memcpy` shuffle ending at `22544`, the counters reversed into
X22, X26 and X19.
-/

-- The fact lists' side conditions share one simp set.
set_option linter.unusedSimpArgs false

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

variable (r : Run)

/-- The facts after the second layer. -/
def F1 : List Fact := (F0 r ++ [ctr1 r, pa1 r]) ++ [ch1 r]

/-- The third layer's counter, raw, at `24`. -/
def ctr2 : Fact := ⟨24, 4, slice r.sigBytes 8450 4, by simp [slice, r.hsig]⟩

/-- The third layer's path nodes, raw, at `10336`. -/
def pa2 : Fact := ⟨10336, 180, slice r.sigBytes 9750 180, by simp [slice, r.hsig]⟩

/-- The third layer's chain values, 1296 bytes of the raw signature. -/
def cs2 : List UInt8 := slice r.sigBytes 8454 1296

theorem length_cs2 : (cs2 r).length = 1296 := by simp [cs2, slice, r.hsig]

/-- The third layer's chain values at their final place, `22544`. -/
def ch2 : Fact := ⟨22544, 1296, cs2 r, length_cs2 r⟩

/-- The pointer to the last path node, stored at `16`. -/
def ptr16 : Fact := ⟨16, 8, wordBytes (UInt64.ofBitVec (r.off 10498)), length_wordBytes _⟩

/-- **At the third layer's chain loop** (`b25`, turn 0). -/
def LR0 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (F1 r ++ [ctr2 r]) ∧ RegsAre m (c1l r ++ [(.X25, r.off 92)]) ∧
    Run.RegIs m .X8 0 ∧ Run.RegIs m .X9 (r.sigPtr + BitVec.ofNat 64 8454)

/-- `b27`: the frame, the raw signature, the pointers it stores through. -/
def s27 : SState :=
  init [(25776, true), (9930, false)] (.ptr 0 0)
    [(.X29, .ptr 0 25680), (.X20, .ptr 1 0), (.X25, .ptr 0 10354), (.X21, .ptr 0 10372),
      (.X22, .ptr 0 10390), (.X28, .ptr 0 10426), (.X26, .ptr 0 10444), (.X19, .ptr 0 10462)]
    [] [] [(.load 0 16 8, 0, 10498)]

end

set_option Elab.async false

sym_block run_b24 := exec b24 s16
sym_block run_b25 := exec b25 (slotS .X25)
sym_block run_b26 := exec b26 s7
sym_block run_b27 := exec b27 s27
sym_block run_b28 := exec b28 s7'
sym_block run_b29 := exec b29 s7'
sym_block run_b30 := exec b30 s7'

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **A word stored whole from a value**: where the newest write of each of the 8 bytes of
region `r` at `o` is the value's. -/
def wordWrite (ws : List Write) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun i ↦ decide (findWrite r (o + i) ws = some (v, i))

omit [NativeRustcArm.Host] in
theorem bytesAt_val {env : Env} {S : SState} {m : MachineData} [Labels] (hm : Match env S m) {r o : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + 8 ≤ sz) {v : Sym}
    (hc : wordWrite S.mem r o v = true) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) (wordBytes (UInt64.ofBitVec (v.eval env))) := by
  intro i hi
  have hi8 : i < 8 := by rwa [length_wordBytes] at hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi8)
  simp only [decide_eq_true_eq] at hc
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc, getElem_wordBytes]

omit [NativeRustcArm.Host] in
theorem facts_hi (L : List Fact)
    (h : (rng L).all (fun p ↦ decide ((p.1 + p.2 ≤ 92 ∨ 10024 ≤ p.1) ∧ p.1 + p.2 ≤ 25776)) = true) :
    ∀ f ∈ L, (f.o + f.n ≤ 92 ∨ 10024 ≤ f.o) ∧ f.o + f.n ≤ 25776 := by
  intro f hf
  have := List.all_eq_true.mp h (f.o, f.n) (List.mem_map_of_mem hf)
  simpa using this

/-- The facts the third loop keeps, as a predicate on memory. -/
@[expose] def K2 (d : DataMem) : Prop := ∀ f ∈ F1 r ++ [ctr2 r], BytesAt d (r.off f.o) f.bs

/-- **`b24`**: the third counter, the loop's registers. -/
theorem l2a (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} (h : LD1 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b25Offset ∧ LR0 r st.data) ⟨m, r.pc b24Offset⟩ := by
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
  refine r.pfall hp hpre b24_in_code b24_next (List.cons_ne_nil _ _) run_b24 hF hwf hm (by decide)
    (by decide) (by decide) fun m₁ hm₁ hF₁ ↦ ?_
  have hctr : BytesAt m₁.dmem (r.off 24) (slice r.sigBytes 8450 4) := by
    have := copy hm₁ hb0 (o := 24) (r' := 1) (o' := 8450) (n := 4) (by decide) (by decide)
      (bs := slice r.sigBytes 8450 4) (by simp [slice, r.hsig]) (by
        show BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 8450) _
        exact wire_bytes r hpre hF (by omega))
    exact this
  have hL : Facts r m₁ (F1 r) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hFacts
  refine .done _ ⟨rfl, hF₁, Facts.append r hL (Facts.cons r (f := ctr2 r) hctr (Facts.nil r m₁)), ?_, ?_, ?_⟩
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
  · exact (hm₁.regs .X9 _ rfl).trans (Run.eval_ptr1G r 8454)

/-- **At the third layer's loop exit** (`b26`). -/
@[expose] def LR1 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (F1 r ++ [ctr2 r]) ∧ RegsAre m (c1l r ++ [(.X25, r.off 92)]) ∧
    BytesAt m.dmem (r.off 92) (cs2 r)

/-- **The third layer's chain loop.** -/
theorem l2b (hp : Placed code r.k) (hpre : r.Pre) {m : MachineData} (h : LR0 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b26Offset ∧ LR1 r st.data) ⟨m, r.pc b25Offset⟩ := by
  obtain ⟨hF, hFacts, hK, h8, h9⟩ := h
  have h25 := (RegsAre.of_append_right hK).head
  have hl : Labels.label ".LSphincsVerify_9" = r.pc b25Offset := r.label_of_block hp b25_in_code rfl
  have hhi := facts_hi (F1 r ++ [ctr2 r]) (by
    simp only [rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
  have hr := chainLoop r hp hpre (K := K2 r) (Q := fun m ↦ RegsAre m (c1l r ++ [(.X25, r.off 92)]))
    (ks := [.X9, .X25, .X20, .X21, .X22, .X23, .X24, .X26, .X27])
    (fun m m₁ a n h1 h2 hout hK ↦ by
      intro f hf
      obtain ⟨h3, h4⟩ := hhi f hf
      exact keep r hpre (hK f hf) hout f.hl (by omega) (by omega) (by omega))
    (fun m m₁ hs hC p hp ↦ by
      have hp1 : p.1 ∈ [XReg.X9, .X25, .X20, .X21, .X22, .X23, .X24, .X26, .X27] := by
        simp only [c1l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (h | h | h | h | h | h | h) | h <;> subst h <;> simp
      have := hC p hp
      unfold Run.RegIs at *
      rw [hs p.1 hp1]
      exact this)
    (dr := .X25) (by simp) (by simp) (sb := 8454) (by omega) b25_in_code b25_next (List.cons_ne_nil _ _)
    run_b25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
    (i := 0) (m := m) (by omega) hF hFacts hK h8 h9 h25 (fun i hi ↦ by simp [slice] at hi)
  exact Eventually.mono hr fun st ⟨hpc, hF', hK', hC', _, _, _, hbytes⟩ ↦ ⟨hpc, hF', hK', hC', hbytes⟩

/-- The registers after `b26`: the path nodes' addresses. -/
@[expose] def c2l : List (XReg × BitVec 64) :=
  [(.X20, r.sigPtr), (.X21, r.off 10372), (.X22, r.off 10390), (.X23, r.off 92),
    (.X24, r.off 10024), (.X25, r.off 10354), (.X26, r.off 10444),
    (.X27, r.sigPtr + BitVec.ofNat 64 5562), (.X28, r.off 10426), (.X19, r.off 10462)]

/-- **At `b27`**: the pointer to the last node at `16`, the chain values at `23840`. -/
@[expose] def LR2 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (F1 r ++ [ctr2 r, ptr16 r]) ∧ RegsAre m (c2l r) ∧
    BytesAt m.dmem (r.off 23840) (cs2 r)

/-- **`b26`**: the chain values copied to `23840`, the nodes' addresses. -/
theorem l2c (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LR1 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b27Offset ∧ LR2 r st.data) ⟨m, r.pc b26Offset⟩ := by
  obtain ⟨hF, hFacts, hK, hbytes⟩ := h
  obtain ⟨k20, k21, k22, k23, k24, k26, k27⟩ := C1.to_c r (RegsAre.of_append_left hK)
  have k25 := (RegsAre.of_append_right hK).head
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hb0 : (r.envG m []).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m []) s7 m :=
    r.match_frame hpre hF (known := [(.X29, .ptr 0 25680)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r (m := m) (rs := []) 25680).symm, trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) b26_in_code b26_next run_b26 hF hwf hm
    (by decide) (by decide) (by decide) (a := 23840) (b := 92) (n := 1296)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 23840))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hp16 : BytesAt m₁.dmem (r.off 16) (wordBytes (UInt64.ofBitVec (r.off 10498))) := by
    have := bytesAt_val hm₁ hb0 (o := 16) (by decide) (v := .ptr 0 10498) (by decide)
    rw [show (Sym.ptr 0 10498).eval (r.envG m []) = r.off 10498 from Run.eval_ptr0G r 10498] at this
    exact this
  have hL₁ : Facts r m₁ (F1 r ++ [ctr2 r]) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hFacts
  have hL₂ : Facts r m₁ (F1 r ++ [ctr2 r, ptr16 r]) :=
    Facts.append r (fun f hf ↦ hL₁ f (List.mem_append_left _ hf))
      (Facts.cons r (hL₁ (ctr2 r) (by simp)) (Facts.cons r hp16 (Facts.nil r m₁)))
  have hL₃ : Facts r m₂ (F1 r ++ [ctr2 r, ptr16 r]) :=
    Facts.of_range r hpre (a := 23840) (n := 1296)
      (by simp only [InFrame, rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hout hL₂
  have hsrc₁ : BytesAt m₁.dmem (r.off 92) (cs2 r) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [length_cs2]; omega) hbytes (by decide)
      (by rw [length_cs2]; decide)
  rw [bytesOf_eq hsrc₁ (length_cs2 r)] at hB
  refine .done _ ⟨rfl, hF₂, hL₃, ?_, hB⟩
  refine RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_
    (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_
    (RegsAre.nil m₂))))))))))
  · exact (regs_after hm₁ hS (y := .X20) (e := .reg .X20) rfl rfl).trans k20
  · exact (regs_after hm₁ hS (y := .X21) (e := .ptr 0 ((10372 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r (m := m) (rs := []) 10372)
  · exact (regs_after hm₁ hS (y := .X22) (e := .ptr 0 ((10390 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r (m := m) (rs := []) 10390)
  · exact (regs_after hm₁ hS (y := .X23) (e := .reg .X23) rfl rfl).trans k23
  · exact (regs_after hm₁ hS (y := .X24) (e := .reg .X24) rfl rfl).trans k24
  · exact (regs_after hm₁ hS (y := .X25) (e := .ptr 0 ((10354 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r (m := m) (rs := []) 10354)
  · exact (regs_after hm₁ hS (y := .X26) (e := .ptr 0 ((10444 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r (m := m) (rs := []) 10444)
  · exact (regs_after hm₁ hS (y := .X27) (e := .reg .X27) rfl rfl).trans k27
  · exact (regs_after hm₁ hS (y := .X28) (e := .ptr 0 ((10426 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r (m := m) (rs := []) 10426)
  · exact (regs_after hm₁ hS (y := .X19) (e := .ptr 0 ((10462 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r (m := m) (rs := []) 10462)

/-- A counter's value as `rev w` leaves it: the counter's four raw bytes, reversed. -/
@[expose] def rv (bs : List UInt8) : BitVec 64 := UnOp.apply .rev .W32 (BitVec.ofInt 64 (Int.ofBytes bs))

omit [NativeRustcArm.Host] in
theorem eval_rev_load [Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {o : Nat} {bs : List UInt8} (hl : bs.length = 4) (h : BytesAt m.dmem (r.off o) bs) :
    (Sym.un .rev .W32 (.load 0 o 4)).eval (r.envG m rs vars) = rv bs := by
  show UnOp.apply .rev .W32 ((r.envG m rs vars).load 0 o 4) = _
  rw [Env.load_of_bytesAt hl (by show BytesAt m.dmem (r.base + BitVec.ofNat 64 o) bs; exact h)]
  rfl

/-- The registers after `b27`: the counters reversed, the nodes' base. -/
@[expose] def c3r : List (XReg × BitVec 64) :=
  [(.X21, BitVec.ofNat 64 9912), (.X22, rv (slice r.sigBytes 5562 4)), (.X23, r.off 92),
    (.X24, r.off 10024), (.X26, rv (slice r.sigBytes 7006 4)), (.X19, rv (slice r.sigBytes 8450 4)),
    (.X27, r.off 10048)]

/-- **At `b28`**: the path nodes at `10336`, the chain values at `21248`. -/
@[expose] def LR3 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (F1 r ++ [ctr2 r, ptr16 r, pa2 r]) ∧ RegsAre m ((.X20, r.sigPtr) :: c3r r) ∧
    BytesAt m.dmem (r.off 21248) (cs2 r)

/-- **`b27`**: the last layer's path nodes, the counters reversed, the chain values copied to `21248`. -/
theorem l2d (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LR2 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b28Offset ∧ LR3 r st.data) ⟨m, r.pc b27Offset⟩ := by
  obtain ⟨hF, hFacts, hk, hbytes⟩ := h
  unfold c2l at hk
  have kx20 := hk.head
  have kx21 := hk.tail.head
  have kx22 := hk.tail.tail.head
  have kx23 := hk.tail.tail.tail.head
  have kx24 := hk.tail.tail.tail.tail.head
  have kx25 := hk.tail.tail.tail.tail.tail.head
  have kx26 := hk.tail.tail.tail.tail.tail.tail.head
  have kx28 := hk.tail.tail.tail.tail.tail.tail.tail.tail.head
  have kx19 := hk.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
  have hctr0 : BytesAt m.dmem (r.off 40) (slice r.sigBytes 5562 4) :=
    hFacts (ctr0 r) (by simp [F1, F0])
  have hctr1 : BytesAt m.dmem (r.off 32) (slice r.sigBytes 7006 4) :=
    hFacts (ctr1 r) (by simp [F1, F0])
  have hctr2 : BytesAt m.dmem (r.off 24) (slice r.sigBytes 8450 4) :=
    hFacts (ctr2 r) (by simp)
  have hp16 : BytesAt m.dmem (r.off 16) (wordBytes (UInt64.ofBitVec (r.off 10498))) :=
    hFacts (ptr16 r) (by simp)
  obtain ⟨hmapS, hnwS⟩ := r.sig_mapped hpre hF
  have hwf := r.envG_wf hpre hF hmapS hnwS (r.pre_sig hpre).2.2
  have hb0 : (r.envG m [(r.sigPtr, 9930)]).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m [(r.sigPtr, 9930)]) s27 m :=
    r.match_frameG hpre hF (known := [(.X29, .ptr 0 25680), (.X20, .ptr 1 0), (.X25, .ptr 0 10354),
      (.X21, .ptr 0 10372), (.X22, .ptr 0 10390), (.X28, .ptr 0 10426), (.X26, .ptr 0 10444),
      (.X19, .ptr 0 10462)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r 25680).symm, by
        show _ = Sym.eval _ (.ptr 1 ((0 : Nat) : Int))
        rw [Run.eval_ptr1G, add_ofNat_zero]; exact kx20, by
        show _ = Sym.eval _ (.ptr 0 ((10354 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact kx25, by
        show _ = Sym.eval _ (.ptr 0 ((10372 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact kx21, by
        show _ = Sym.eval _ (.ptr 0 ((10390 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact kx22, by
        show _ = Sym.eval _ (.ptr 0 ((10426 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact kx28, by
        show _ = Sym.eval _ (.ptr 0 ((10444 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact kx26, by
        show _ = Sym.eval _ (.ptr 0 ((10462 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact kx19, trivial⟩ trivial trivial ⟨by
        show (r.envG m [(r.sigPtr, 9930)]).load 0 16 8 = Sym.eval _ (.ptr 0 ((10498 : Nat) : Int))
        rw [Run.eval_ptr0G, Env.load_of_bytesAt (bs := wordBytes (UInt64.ofBitVec (r.off 10498)))
          (length_wordBytes _) (by show BytesAt m.dmem (r.base + BitVec.ofNat 64 16) _; exact hp16)]
        exact ofInt_ofBytes_wordBytes _, trivial⟩
  refine r.pmemcpy hp hpre hc (rs := [(r.sigPtr, 9930)]) b27_in_code b27_next run_b27 hF hwf hm
    (by decide) (by decide) (by decide) (a := 21248) (b := 23840) (n := 1296)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r 21248))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r 23840))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hpa : BytesAt m₁.dmem (r.off 10336) (slice r.sigBytes 9750 180) := by
    have := copy hm₁ hb0 (o := 10336) (r' := 1) (o' := 9750) (n := 180) (by decide) (by decide)
      (bs := slice r.sigBytes 9750 180) (by simp [slice, r.hsig]) (by
        show BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 9750) _
        exact wire_bytes r hpre hF (by omega))
    exact this
  have hL₁ : Facts r m₁ (F1 r ++ [ctr2 r, ptr16 r]) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hFacts
  have hL₂ : Facts r m₁ (F1 r ++ [ctr2 r, ptr16 r, pa2 r]) :=
    Facts.append r (fun f hf ↦ hL₁ f (List.mem_append_left _ hf))
      (Facts.cons r (hL₁ (ctr2 r) (by simp)) (Facts.cons r (hL₁ (ptr16 r) (by simp))
        (Facts.cons r hpa (Facts.nil r m₁))))
  have hL₃ : Facts r m₂ (F1 r ++ [ctr2 r, ptr16 r, pa2 r]) :=
    Facts.of_range r hpre (a := 21248) (n := 1296)
      (by simp only [InFrame, rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
        List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hout hL₂
  have hsrc₁ : BytesAt m₁.dmem (r.off 23840) (cs2 r) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [length_cs2]; omega) hbytes (by decide)
      (by rw [length_cs2]; decide)
  rw [bytesOf_eq hsrc₁ (length_cs2 r)] at hB
  refine .done _ ⟨rfl, hF₂, hL₃, ?_, hB⟩
  refine RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_
    (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.nil m₂))))))))
  · exact (regs_after hm₁ hS (y := .X20) (e := .ptr 1 ((0 : Nat) : Int)) rfl rfl).trans
      ((Run.eval_ptr1G r 0).trans (add_ofNat_zero _))
  · exact (regs_after hm₁ hS (y := .X21) (e := .lit 9912) rfl rfl)
  · exact (regs_after hm₁ hS (y := .X22) (e := .un .rev .W32 (.load 0 40 4)) rfl rfl).trans
      (eval_rev_load r (by simp [slice, r.hsig]) hctr0)
  · exact (regs_after hm₁ hS (y := .X23) (e := .reg .X23) rfl rfl).trans kx23
  · exact (regs_after hm₁ hS (y := .X24) (e := .reg .X24) rfl rfl).trans kx24
  · exact (regs_after hm₁ hS (y := .X26) (e := .un .rev .W32 (.load 0 32 4)) rfl rfl).trans
      (eval_rev_load r (by simp [slice, r.hsig]) hctr1)
  · exact (regs_after hm₁ hS (y := .X19) (e := .un .rev .W32 (.load 0 24 4)) rfl rfl).trans
      (eval_rev_load r (by simp [slice, r.hsig]) hctr2)
  · exact (regs_after hm₁ hS (y := .X27) (e := .ptr 0 ((10048 : Nat) : Int)) rfl rfl).trans
      (Run.eval_ptr0G r 10048)

/-- **At `b31`**: the third layer parsed, all that the assembly copies. -/
@[expose] def LD2 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m ((F1 r ++ [ctr2 r, ptr16 r, pa2 r]) ++ [ch2 r]) ∧ RegsAre m (c3r r ++ [(.X20, r.off 22544)])

theorem l2hop28 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (F1 r ++ [ctr2 r, ptr16 r, pa2 r]))
    (hk : RegsAre m ((.X20, r.sigPtr) :: c3r r)) (hsrc : BytesAt m.dmem (r.off 21248) (cs2 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (F1 r ++ [ctr2 r, ptr16 r, pa2 r]) →
      BytesAt m₂.dmem (r.off 19952) (cs2 r) → RegsAre m₂ ((.X20, r.sigPtr) :: c3r r) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b29Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b28Offset⟩ :=
  hop r hp hpre hc (L := F1 r ++ [ctr2 r, ptr16 r, pa2 r]) (kn := (.X20, r.sigPtr) :: c3r r)
    (kn' := []) (a := 19952) (b := 21248) (cs := cs2 r) (length_cs2 r) b28_in_code b28_next
    run_b28 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c3r, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

theorem l2hop29 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (F1 r ++ [ctr2 r, ptr16 r, pa2 r]))
    (hk : RegsAre m ((.X20, r.sigPtr) :: c3r r)) (hsrc : BytesAt m.dmem (r.off 19952) (cs2 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (F1 r ++ [ctr2 r, ptr16 r, pa2 r]) →
      BytesAt m₂.dmem (r.off 18656) (cs2 r) → RegsAre m₂ ((.X20, r.sigPtr) :: c3r r) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b30Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b29Offset⟩ :=
  hop r hp hpre hc (L := F1 r ++ [ctr2 r, ptr16 r, pa2 r]) (kn := (.X20, r.sigPtr) :: c3r r)
    (kn' := []) (a := 18656) (b := 19952) (cs := cs2 r) (length_cs2 r) b29_in_code b29_next
    run_b29 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c3r, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun _ m₁ _ ↦ RegsAre.nil m₁) (by simp)
    (by simp only [InFrame, rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk
    fun m₂ h1 h2 h3 h4 ↦ cont m₂ h1 h2 h3 (hop_nil_append h4)

theorem l2hop30 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    {R : MachineState → Prop} (hF : r.Frame m) (hL : Facts r m (F1 r ++ [ctr2 r, ptr16 r, pa2 r]))
    (hk : RegsAre m (c3r r)) (hsrc : BytesAt m.dmem (r.off 18656) (cs2 r))
    (cont : ∀ m₂, r.Frame m₂ → Facts r m₂ (F1 r ++ [ctr2 r, ptr16 r, pa2 r]) →
      BytesAt m₂.dmem (r.off 22544) (cs2 r) → RegsAre m₂ (c3r r ++ [(.X20, r.off 22544)]) →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc b31Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b30Offset⟩ :=
  hop r hp hpre hc (L := F1 r ++ [ctr2 r, ptr16 r, pa2 r]) (kn := c3r r)
    (kn' := [(.X20, r.off 22544)]) (a := 22544) (b := 18656) (cs := cs2 r) (length_cs2 r) b30_in_code
    b30_next run_b30 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by simp only [c3r, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; decide)
    (fun m₀ m₁ hm₁ ↦ RegsAre.cons ((hm₁.regs .X20 _ rfl).trans
      (Run.eval_ptr0G r (m := m₀) (rs := []) 22544)) (RegsAre.nil m₁))
    (by simp only [List.map_cons, List.map_nil]; decide)
    (by simp only [InFrame, rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by simp only [Apart', rng, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, List.cons_append, List.nil_append,
      List.append_assoc, List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
    (by omega) (by omega) (by omega) hF hL hsrc hk cont

/-- **`b28` to `b30`**: the chain values moved to `22544`. -/
theorem l2e (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LR3 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b31Offset ∧ LD2 r st.data) ⟨m, r.pc b28Offset⟩ := by
  obtain ⟨hF, hL, hk, hb⟩ := h
  refine l2hop28 r hp hpre hc hF hL hk hb fun m₂ hF₂ hL₂ hB₂ hk₂ ↦ ?_
  refine l2hop29 r hp hpre hc hF₂ hL₂ hk₂ hB₂ fun m₃ hF₃ hL₃ hB₃ hk₃ ↦ ?_
  refine l2hop30 r hp hpre hc hF₃ hL₃ hk₃.tail hB₃ fun m₄ hF₄ hL₄ hB₄ hk₄ ↦ ?_
  have hfin := Facts.append r hL₄ (Facts.cons r (f := ch2 r) hB₄ (Facts.nil r m₄))
  exact .done _ ⟨rfl, hF₄, hfin, hk₄⟩

end

end NativeRustcArm.SphincsVerifyProof.Parse
