module

public import NativeRustcArm.SphincsVerify.Parse.Open
public meta import NativeRustcArm.SphincsVerify.Frame
public meta import NativeRustcArm.SphincsVerify.Parse.Glue

/-!
# One turn of the openings' loop

Turn `c` of `b1` to `b4`: `turnA` (`b1`, the path to scratch and `memcpy` to `112`), `turnB` (`b2`,
the secret to `312`, `memcpy` of the opening to scratch), `turnC` (`b3`, `memcpy` to `7512 + 220 c`,
and `b4`, the counter and the branch). `open_loop`: all 17 openings built, `AtOpen 17` at `b5`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **A turn, first part**: `b1` and the `memcpy` of the path. -/
theorem turnA (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c : Nat} (hcl : c < 17)
    {m : MachineData} (h : r.AtOpen c m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b2Offset ∧ MidA r c st.data) ⟨m, r.pc b1Offset⟩ := by
  have hR := h.2.2
  obtain ⟨hF, hOM, h19, h20, h21, h22, h23, h24⟩ := h
  have hwf := wf_wire r hpre hF (s := 20 + 220 * c) (k := 220) (by omega) (by omega)
  have hb0 : (r.envG m [(r.sigPtr + BitVec.ofNat 64 (20 + 220 * c), 220)]).regions[0]? =
      some (r.base, 16960) := rfl
  have hm := match_open r hpre hF hR
  have hw1 := wire_bytes r hpre hF (s := 40 + 220 * c) (k := 200) (by omega)
  refine r.pmemcpy hp hpre hc (rs := [(r.sigPtr + BitVec.ofNat 64 (20 + 220 * c), 220)])
    b1_in_code b1_next run_b1 hF hwf hm (by native_decide) (by native_decide) (by native_decide) (a := 112) (b := 16056)
    (n := 200) (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r 112))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r 16056))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hpath₁ : BytesAt m₁.dmem (r.off 16056) (slice r.sigBytes (40 + 220 * c) 200) := by
    have := copy hm₁ hb0 (o := 16056) (r' := 1) (o' := 20) (n := 200) (by native_decide) (by native_decide)
      (bs := slice r.sigBytes (40 + 220 * c) 200) (by simp [slice, r.hsig]; omega) (by
        have e : r.sigPtr + BitVec.ofNat 64 (20 + 220 * c) + BitVec.ofNat 64 20 =
            r.sigPtr + BitVec.ofNat 64 (40 + 220 * c) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          congr 2
          omega
        show BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 (20 + 220 * c) + BitVec.ofNat 64 20) _
        rw [e]
        exact hw1)
    exact this
  have hB' : BytesAt m₂.dmem (r.off 112) (slice r.sigBytes (40 + 220 * c) 200) := by
    rwa [bytesOf_eq hpath₁ (by simp [slice, r.hsig]; omega)] at hB
  have hOM₁ : r.OpenMem c m₁.dmem :=
    OpenMem.of_block r hpre (by omega) hm₁ hwf (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (noWriteIn_mono (by decide : Run.noWriteIn _ 7512 3740 = true) le_rfl (by omega)) hOM
  have hOM₂ : r.OpenMem c m₂.dmem :=
    OpenMem.of_call r hpre (by omega) (a := 112) (n := 200) (by omega) hout (by omega)
      (by omega) (by omega) (by omega) hOM₁
  have hR₂ : r.OpenRegs c m₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regs_after hm₁ hS (e := .ptr 0 ((16056 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 16056)
    · exact (regs_after hm₁ hS (e := .reg .X20) rfl rfl).trans h20
    · exact (regs_after hm₁ hS (e := .ptr 0 ((112 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 112)
    · refine (regs_after hm₁ hS (e := .ptr 1 ((100 : Nat) : Int)) rfl rfl).trans ?_
      rw [Run.eval_ptr1G, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 20 + 220 * c + 100 = 120 + 220 * c by omega]
    · exact (regs_after hm₁ hS (e := .reg .X23) rfl rfl).trans h23
    · exact (regs_after hm₁ hS (e := .ptr 0 ((7512 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 7512)
  exact .done _ ⟨rfl, hF₂, hOM₂, hR₂, hB'⟩

/-- **A turn, second part**: `b2`, the secret, and the `memcpy` of the opening. -/
theorem turnB (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c : Nat} (hcl : c < 17)
    {m₂ : MachineData} (h : MidA r c m₂) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b3Offset ∧ MidB r c st.data) ⟨m₂, r.pc b2Offset⟩ := by
  obtain ⟨hF₂, hOM₂, hR₂, hB'⟩ := h
  have hR := hR₂
  obtain ⟨g19, g20, g21, g22, g23, g24⟩ := hR₂
  have hwf₂ := wf_wire r hpre hF₂ (s := 20 + 220 * c) (k := 220) (by omega) (by omega)
  have hb0₂ : (r.envG m₂ [(r.sigPtr + BitVec.ofNat 64 (20 + 220 * c), 220)]).regions[0]? =
      some (r.base, 16960) := rfl
  have hm₃ := match_open r hpre hF₂ hR
  have hw2 := wire_bytes r hpre hF₂ (s := 20 + 220 * c) (k := 20) (by omega)
  refine r.pmemcpy hp hpre hc (rs := [(r.sigPtr + BitVec.ofNat 64 (20 + 220 * c), 220)])
    b2_in_code b2_next run_b2 hF₂ hwf₂ hm₃ (by native_decide) (by native_decide) (by native_decide) (a := 16056) (b := 112)
    (n := 220) (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r 16056))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r 112))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₃ m₄ hm₃' hF₃ hF₄ hS₂ hB₂ hout₂
  have hsec : BytesAt m₃.dmem (r.off 312) (slice r.sigBytes (20 + 220 * c) 20) := by
    have := copy hm₃' hb0₂ (o := 312) (r' := 1) (o' := 0) (n := 20) (by native_decide) (by native_decide)
      (bs := slice r.sigBytes (20 + 220 * c) 20) (by simp [slice, r.hsig]; omega) (by
        show BytesAt m₂.dmem (r.sigPtr + BitVec.ofNat 64 (20 + 220 * c) + BitVec.ofNat 64 0) _
        rw [add_ofNat_zero]
        exact hw2)
    exact this
  have hl200 : (slice r.sigBytes (40 + 220 * c) 200).length = 200 := by
    simp [slice, r.hsig]; omega
  have hpath₃ : BytesAt m₃.dmem (r.off 112) (slice r.sigBytes (40 + 220 * c) 200) :=
    r.bytesAt_keptG hpre hm₃' hwf₂ (by omega) hB' (by native_decide) (by rw [hl200]; native_decide)
  have hcat : BytesAt m₃.dmem (r.off 112)
      (slice r.sigBytes (40 + 220 * c) 200 ++ slice r.sigBytes (20 + 220 * c) 20) :=
    bytesAt_cat (r := r) (o := 112) (n := 200) (by simp [slice, r.hsig]; omega) hpath₃ hsec
  have hlen220 : (slice r.sigBytes (40 + 220 * c) 200 ++ slice r.sigBytes (20 + 220 * c) 20).length
      = 220 := by simp [slice, r.hsig]; omega
  have hB₂' : BytesAt m₄.dmem (r.off 16056)
      (slice r.sigBytes (40 + 220 * c) 200 ++ slice r.sigBytes (20 + 220 * c) 20) := by
    rwa [bytesOf_eq hcat hlen220] at hB₂
  have hOM₃ : r.OpenMem c m₃.dmem :=
    OpenMem.of_block r hpre (by omega) hm₃' hwf₂ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (noWriteIn_mono (by decide : Run.noWriteIn _ 7512 3740 = true) le_rfl (by omega)) hOM₂
  have hOM₄ : r.OpenMem c m₄.dmem :=
    OpenMem.of_call r hpre (by omega) (a := 16056) (n := 220) (by omega) hout₂ (by omega)
      (by omega) (by omega) (by omega) hOM₃
  have hR₄ : r.OpenRegs c m₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regs_after hm₃' hS₂ (e := .ptr 0 ((16056 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 16056)
    · exact (regs_after hm₃' hS₂ (e := .reg .X20) rfl rfl).trans g20
    · exact (regs_after hm₃' hS₂ (e := .ptr 0 ((112 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 112)
    · refine (regs_after hm₃' hS₂ (e := .ptr 1 ((100 : Nat) : Int)) rfl rfl).trans ?_
      rw [Run.eval_ptr1G, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 20 + 220 * c + 100 = 120 + 220 * c by omega]
    · exact (regs_after hm₃' hS₂ (e := .reg .X23) rfl rfl).trans g23
    · exact (regs_after hm₃' hS₂ (e := .ptr 0 ((7512 : Nat) : Int)) rfl rfl).trans (Run.eval_ptr0G r 7512)
  exact .done _ ⟨rfl, hF₄, hOM₄, hR₄, hB₂'⟩

/-- **A turn, last part**: `b3` with the last `memcpy`, and `b4`. -/
theorem turnC (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c : Nat} (hcl : c < 17)
    {m₄ : MachineData} (h : MidB r c m₄) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      (st.pc = r.pc b1Offset ∧ r.AtOpen (c + 1) st.data ∧ c + 1 < 17) ∨
      (st.pc = r.pc b5Offset ∧ r.AtOpen 17 st.data ∧ c + 1 = 17))
      ⟨m₄, r.pc b3Offset⟩ := by
  obtain ⟨hF₄, hOM₄, hR₄, hB₂'⟩ := h
  unfold ParseMem.obytesB at hB₂'
  obtain ⟨k19, k20, k21, k22, k23, k24⟩ := hR₄
  have hwf₄ := r.frame_wf hpre hF₄ (fun _ ↦ 0)
  have hm₅ : Match (r.envG m₄ []) open3S m₄ :=
    r.match_frame hpre hF₄ (known := [(.X29, .ptr 0 16864), (.X24, .ptr 0 7512)])
      ⟨hF₄.2.1.trans (Run.eval_ptr0G r (m := m₄) (rs := []) 16864).symm,
        k24.trans (Run.eval_ptr0G r (m := m₄) (rs := []) 7512).symm, trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) b3_in_code b3_next run_b3 hF₄ hwf₄ hm₅ (by native_decide)
    (by native_decide) (by native_decide) (a := 7512 + 220 * c) (b := 16056) (n := 220) (fun m₁ hm₁ ↦ ?_)
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r (m := m₄) (rs := []) 16056))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  · have e := hm₁.regs .X0 _ rfl
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at e
    unfold Run.RegIs
    rw [e]
    have e23 : (r.envG m₄ []).regs .X23 = BitVec.ofNat 64 (220 * (c + 1)) := k23
    have eb : (r.envG m₄ []).base 0 = r.base := rfl
    rw [eb, e23, addr_b3]
    rfl
  intro m₅ m₆ hm₅' hF₅ hF₆ hS₃ hB₃ hout₃
  have hl220 : (slice r.sigBytes (40 + 220 * c) 200 ++ slice r.sigBytes (20 + 220 * c) 20).length
      = 220 := by simp [slice, r.hsig]; omega
  have hB5 : BytesAt m₅.dmem (r.off 16056)
      (slice r.sigBytes (40 + 220 * c) 200 ++ slice r.sigBytes (20 + 220 * c) 20) :=
    r.bytesAt_keptG hpre hm₅' hwf₄ (by omega) hB₂' (by native_decide) (by rw [hl220]; native_decide)
  have hB6 : BytesAt m₆.dmem (r.off (7512 + 220 * c)) (ParseMem.obytesB r.sigBytes c) := by
    rwa [bytesOf_eq hB5 hl220] at hB₃
  have hOM₅ : r.OpenMem c m₅.dmem :=
    OpenMem.of_block r hpre (by omega) hm₅' hwf₄ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (noWriteIn_mono (by decide : Run.noWriteIn _ 7512 3740 = true) le_rfl (by omega)) hOM₄
  have hOM₆ : r.OpenMem c m₆.dmem :=
    OpenMem.of_call r hpre (by omega) (a := 7512 + 220 * c) (n := 220) (by omega) hout₃
      (by omega) (by omega) (by omega) (by omega) hOM₅
  have hOM₆' : r.OpenMem (c + 1) m₆.dmem := by
    obtain ⟨o1, o2, o3, o4⟩ := hOM₆
    refine ⟨o1, o2, o3, ?_⟩
    have hcat := bytesAt_cat (r := r) (o := 7512) (n := 220 * c) (length_openPre r (by omega)) o4
      hB6
    have e : r.openPre (c + 1) = r.openPre c ++ ParseMem.obytesB r.sigBytes c := by
      unfold Run.openPre
      rw [List.range_succ, List.map_append, List.flatten_append]
      simp
    rw [e]
    exact hcat
  have g19 := (regs_after hm₅' hS₃ (y := .X19) (e := .reg .X19) rfl rfl).trans k19
  have g20 := (regs_after hm₅' hS₃ (y := .X20) (e := .reg .X20) rfl rfl).trans k20
  have g21 := (regs_after hm₅' hS₃ (y := .X21) (e := .reg .X21) rfl rfl).trans k21
  have g22 := (regs_after hm₅' hS₃ (y := .X22) (e := .reg .X22) rfl rfl).trans k22
  have g23 := (regs_after hm₅' hS₃ (y := .X23) (e := .reg .X23) rfl rfl).trans k23
  have g24 := (regs_after hm₅' hS₃ (y := .X24) (e := .ptr 0 ((7512 : Nat) : Int)) rfl rfl).trans
    (Run.eval_ptr0G r (m := m₄) (rs := []) 7512)
  have hwf₆ := r.frame_wf hpre hF₆ (fun _ ↦ 0)
  have hm₆ : Match (r.envG m₆ []) open3S m₆ :=
    r.match_frame hpre hF₆ (known := [(.X29, .ptr 0 16864), (.X24, .ptr 0 7512)])
      ⟨hF₆.2.1.trans (Run.eval_ptr0G r (m := m₆) (rs := []) 16864).symm,
        g24.trans (Run.eval_ptr0G r (m := m₆) (rs := []) 7512).symm, trivial⟩ trivial trivial trivial
  refine r.pcond hp hpre b4_in_code b4_next (List.cons_ne_nil _ _) run_b4 hF₆ hwf₆ hm₆ (by native_decide)
    (by native_decide) (by native_decide) fun m₇ hm₇ hF₇ ↦ ?_
  have hOM₇ : r.OpenMem (c + 1) m₇.dmem :=
    OpenMem.of_block r hpre (by omega) hm₇ hwf₆ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (noWriteIn_mono (by decide : Run.noWriteIn _ 7512 3740 = true) le_rfl (by omega)) hOM₆'
  have e22 : (r.envG m₆ []).regs .X22 = r.sigPtr + BitVec.ofNat 64 (120 + 220 * c) := g22
  have e23 : (r.envG m₆ []).regs .X23 = BitVec.ofNat 64 (220 * (c + 1)) := g23
  have hR₇ : r.OpenRegs (c + 1) m₇ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hm₇.regs .X19 (.reg .X19) rfl).trans g19
    · exact (hm₇.regs .X20 (.reg .X20) rfl).trans g20
    · exact (hm₇.regs .X21 (.reg .X21) rfl).trans g21
    · have e := hm₇.regs .X22 _ rfl
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at e
      unfold Run.RegIs
      rw [e, e22, BitVec.add_assoc, show 220#64 = BitVec.ofNat 64 220 from rfl,
        ← BitVec.ofNat_add, show 120 + 220 * c + 220 = 120 + 220 * (c + 1) by omega]
    · have e := hm₇.regs .X23 _ rfl
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at e
      unfold Run.RegIs
      rw [e, e23, next_x23]
    · exact (hm₇.regs .X24 _ rfl).trans (Run.eval_ptr0G r (m := m₆) (rs := []) 7512)
  refine ⟨fun htrue ↦ ?_, fun hfalse ↦ ?_⟩
  · sym_simp at htrue
    rw [e23, next_x23] at htrue
    by_cases h16 : c = 16
    · subst h16
      rw [x23_eq] at htrue
      simp at htrue
    · have hlt : c + 1 < 17 := by omega
      rw [hp.label NativeRustcArm.Sphincs.SphincsVerify.label_1_at]
      exact .done _ (Or.inl ⟨rfl, ⟨hF₇, hOM₇, hR₇⟩, hlt⟩)
  · sym_simp at hfalse
    rw [e23, next_x23] at hfalse
    by_cases h16 : c = 16
    · subst h16
      exact .done _ (Or.inr ⟨rfl, ⟨hF₇, hOM₇, hR₇⟩, rfl⟩)
    · rw [x23_ne (by omega)] at hfalse
      simp at hfalse

omit [NativeRustcArm.Host] in
/-- **A counted loop**: from turn `j < N` in `P j`, each turn reaches the exit `Q` or turn
`j + 1 < N`. -/
theorem count_loop {σ : Type} {tr : σ → (σ → Prop) → Prop} {Q : σ → Prop} {P : Nat → σ → Prop}
    (N : Nat) (step : ∀ j s, j < N → P j s →
      Eventually tr (fun s' ↦ Q s' ∨ (j + 1 < N ∧ P (j + 1) s')) s) :
    ∀ {j s}, j < N → P j s → Eventually tr Q s := by
  intro j s hj h
  refine Sym.loop (fun n s ↦ ∃ j, j < N ∧ n = N - j ∧ P j s) (fun n s ⟨j, hj, hn, h⟩ ↦ ?_)
    ⟨j, hj, rfl, h⟩
  refine eventually_weaken _ _ _ _ (fun s' h' ↦ ?_) (step j s hj h)
  rcases h' with hq | ⟨hj', hp⟩
  · exact Or.inl hq
  · exact Or.inr ⟨N - (j + 1), by omega, j + 1, hj', rfl, hp⟩

/-- **One turn of the openings' loop.** -/
theorem turn (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {c : Nat} (hcl : c < 17)
    {m : MachineData} (h : r.AtOpen c m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      (st.pc = r.pc b1Offset ∧ r.AtOpen (c + 1) st.data ∧ c + 1 < 17) ∨
      (st.pc = r.pc b5Offset ∧ r.AtOpen 17 st.data ∧ c + 1 = 17))
      ⟨m, r.pc b1Offset⟩ :=
  Eventually.bind (turnA r hp hpre hc hcl h) (at_pc fun _ hA ↦
    Eventually.bind (turnB r hp hpre hc hcl hA) (at_pc fun _ hB ↦ turnC r hp hpre hc hcl hB))

/-- **The openings' loop**: from turn 0 at `b1`, all 17 openings built, at `b5`. -/
theorem open_loop (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.AtOpen 0 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b5Offset ∧ r.AtOpen 17 st.data) ⟨m, r.pc b1Offset⟩ := by
  refine count_loop (tr := step1 NativeRustcArm.Host.exe)
    (P := fun j s ↦ s.pc = r.pc b1Offset ∧ r.AtOpen j s.data) 17 (fun j s hj ⟨hpc, hA⟩ ↦ ?_)
    (j := 0) (s := ⟨m, r.pc b1Offset⟩) (by native_decide) ⟨rfl, h⟩
  obtain ⟨m', pc⟩ := s
  simp only at hpc
  subst hpc
  refine Eventually.mono (turn r hp hpre hc hj hA) fun st hst ↦ ?_
  rcases hst with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h3, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

end

end Parse

end NativeRustcArm.SphincsVerifyProof
