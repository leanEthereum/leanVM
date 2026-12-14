module

public import NativeRustcVmArm.Tables.TableTerms.Cons
public import NativeRustcVmArm.Tables.TableTerms.Eval

/-! The three form values, accumulated with the form powers. -/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf ewOf EWAt)
open NativeRustcVmArm.Bus (after)

@[expose] public section

/-- The frame words of a three-limb field element. -/
def ewWords (o : Nat) (x : EW) : List (Nat × BitVec 64) :=
  [(o, x.c0.toBitVec), (o + 8, x.c1.toBitVec), (o + 16, x.c2.toBitVec)]

/-- Persistent words through the form evaluations. The high sum limb stays in X21. -/
def Lb (m0 : MachineData) (i : Nat) (f sm : EW) : List (Nat × BitVec 64) :=
  lws m0 i ++ [(64, f.c1.toBitVec), (72, f.c0.toBitVec)] ++ ewWords 144 sm

/-- The table's weight. -/
abbrev wt (m0 : MachineData) (i : Nat) : EW := (wts m0).getD i 0

end

public section

theorem fw_ewWords {m0 m : MachineData} {o : Nat} {x : EW}
    (h : EWAt m.dmem (base m0 384 + BitVec.ofNat 64 o) x) : FW m0 m (ewWords o x) := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  rw [NativeRustcVm.addr_add_add] at h1 h2
  intro p hp
  simp only [ewWords, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h0)
  · exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h1)
  · exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h2)

theorem ewOf_fw {m0 m : MachineData} {o : Nat} {x : EW} (h : FW m0 m (ewWords o x)) :
    ewOf m.dmem (base m0 384 + BitVec.ofNat 64 o) = x := by
  have h0 := UInt64.toBitVec_inj.mp (h (o, x.c0.toBitVec) (by simp [ewWords]))
  have h1 := UInt64.toBitVec_inj.mp (h (o + 8, x.c1.toBitVec) (by simp [ewWords]))
  have h2 := UInt64.toBitVec_inj.mp (h (o + 16, x.c2.toBitVec) (by simp [ewWords]))
  unfold ewOf
  rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add, h0, h1, h2]

private theorem copies {S : SState} {m0 m : MachineData} {o : Nat} {x : EW}
    (hle : o + 24 ≤ 264) (h : FW m0 m (ewWords 264 x))
    (l0 : loadSym S.mem 0 o 8 = .load 0 264 8)
    (l1 : loadSym S.mem 0 (o + 8) 8 = .load 0 272 8)
    (l2 : loadSym S.mem 0 (o + 16) 8 = .load 0 280 8) :
    ∀ p ∈ ewWords o x, ∃ src, p.1 + 8 ≤ 264 ∧
      loadSym S.mem 0 p.1 8 = .load 0 src 8 ∧ fw m0 m src = p.2 := by
  intro p hp
  simp only [ewWords, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨264, by dsimp; omega, l0, h (264, _) (by simp [ewWords])⟩
  · exact ⟨272, by dsimp; omega, l1, h (272, _) (by simp [ewWords])⟩
  · exact ⟨280, by dsimp; omega, l2, h (280, _) (by simp [ewWords])⟩

private theorem lb_le {m0 : MachineData} {i : Nat} {f sm : EW} {p : Nat × BitVec 64}
    (hp : p ∈ Lb m0 i f sm) : p.1 + 8 ≤ 264 := by
  simp only [Lb, lws, ewWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp; omega)

private theorem map_three {fs : Array FormW} (h : fs.size = 3) (g : FormW → EW) :
    fs.map g = #[g (fs.getD 0 #[]), g (fs.getD 1 #[]), g (fs.getD 2 #[])] := by
  apply Array.ext
  · simp [h]
  · intro j h1 h2
    simp only [Array.size_map] at h1
    rw [h] at h1
    simp only [Array.getElem_map, Array.getD_eq_getD_getElem?]
    interval_cases j <;> simp [h]

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- The three evaluations; the last is in scratch, the other two in their array. -/
theorem forms_eval (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {R : MachineState → Prop} {i : Nat} (hi : i < 6) {o : Array (Array EW × Array EW)}
    {xs : Array EW} {s' : TState} {m : MachineData} (H : It a m0 i o xs s' m) {f sm : EW}
    (hw : FW m0 m (Lb m0 i f sm))
    (x29 : m.regs.X29.toNat = (tb i).width) (hxs : xs.size = (tb i).width)
    (cont : ∀ m', It a m0 i o xs s' m' →
      FW m0 m' (Lb m0 i f sm ++ ewWords 168 ((fm forms i 0).evaluate xs) ++
        ewWords 192 ((fm forms i 1).evaluate xs)) →
      m'.regs.X19 = m.regs.X19 → m'.regs.X21 = m.regs.X21 →
      rg m' .X22 = base m0 384 + BitVec.ofNat 64 168 →
      EWAt m'.dmem (base m0 384 + BitVec.ofNat 64 264) ((fm forms i 2).evaluate xs) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  obtain ⟨a6, w6, f6, -⟩ := ok_b6
  refine eval_step h hev (hb6 hp) run_b6 (j := 0) (by decide) a6 w6 f6 (by decide)
    hi H (L' := []) (by simp [Lb, lws, ewWords]) hw (by simp) (fun _ hp ↦ lb_le hp)
    (by rw [Bus.after_eq run_b6]; decide) (z := .reg .X22) (by rw [Bus.after_eq run_b6]; decide)
    x29 hxs fun m1 it1 fw1 kr1 _ ev1 ↦ ?_
  rw [b6_length, b6Length]
  obtain ⟨a7, w7, f7, -, l168, l176, l184⟩ := ok_b7
  rw [List.append_nil] at fw1
  refine eval_step h hev (hb7 hp) run_b7 (j := 1) (by decide) a7 w7 f7 (by decide)
    hi it1 (by simp [Lb, lws, ewWords]) fw1 (copies (by decide) (fw_ewWords ev1) l168 l176 l184)
    (fun _ hp ↦ lb_le hp)
    (by rw [Bus.after_eq run_b7]; decide) (z := .reg .X22) (by rw [Bus.after_eq run_b7]; decide)
    (by show (m1.regs.getXReg .X29).toNat = _; rw [kr1 .X29 (by simp)]; exact x29)
    hxs fun m2 it2 fw2 kr2 _ ev2 ↦ ?_
  rw [b7_length, b7Length]
  obtain ⟨a8, w8, f8, k8, l192, l200, l208, x22⟩ := ok_b8
  refine eval_step h hev (hb8 hp) run_b8 (j := 2) (by decide) a8 w8 f8 (by decide)
    hi it2 (by simp [Lb, lws, ewWords]) fw2 (copies (by decide) (fw_ewWords ev2) l192 l200 l208)
    (fun p hp ↦ by
      rcases List.mem_append.mp hp with hp | hp
      · exact lb_le hp
      · simp only [ewWords, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> (dsimp; omega))
    k8 x22 (by show (m2.regs.getXReg .X29).toNat = _; rw [kr2 .X29 (by simp), kr1 .X29 (by simp)]; exact x29)
    hxs fun m3 it3 fw3 kr3 rp ev3 ↦ ?_
  rw [b8_length, b8Length]
  refine cont m3 it3 fw3 ?_ ?_ ?_ ev3
  · exact (kr3 .X19 (by simp)).trans ((kr2 .X19 (by simp)).trans (kr1 .X19 (by simp)))
  · exact (kr3 .X21 (by simp)).trans ((kr2 .X21 (by simp)).trans (kr1 .X21 (by simp)))
  · rw [rp, eval_ptr0]; rfl

/-- Dot the three evaluations with the powers and load the saved constraint sum. -/
theorem forms_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    (hdot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost) {R : MachineState → Prop}
    {i : Nat} (hi : i < 6) {o : Array (Array EW × Array EW)} {xs : Array EW} {s' : TState}
    {m : MachineData} (H : It a m0 i o xs s' m) {f sm : EW}
    (hw : FW m0 m (Lb m0 i f sm))
    (x29 : m.regs.X29.toNat = (tb i).width) (hxs : xs.size = (tb i).width)
    (x19 : m.regs.X19.toNat = (tb i).nConstraints) (x21 : m.regs.X21 = f.c2)
    (cont : ∀ m', It a m0 i o xs s' m' →
      FW m0 m' (lws m0 i ++ [(64, f.c1.toBitVec), (72, f.c0.toBitVec)]) →
      m'.regs.X19.toNat = (tb i).nConstraints → m'.regs.X21 = f.c2 →
      m'.regs.X23 = sm.c0 → m'.regs.X24 = sm.c1 → m'.regs.X29 = sm.c2 →
      EWAt m'.dmem (base m0 384 + BitVec.ofNat 64 264)
        (dot (fpw m0) ((forms.getD i #[]).map (·.evaluate xs))) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b10Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  have hS := Pre.stack h
  have hN := spN h
  refine forms_eval hp h hev hi H hw x29 hxs fun m3 it fw3 kr19 kr21 h22 v3 ↦ ?_
  have hwf := wf0 hS it.fr.kept
  have hm : Match (E0 m0 m3) dotFormsS m3 := by
    refine match_ofMachine (regions := [(base m0 384, 384)])
      ⟨rfl, fun _ ↦ Bus.base_aligned hS (by decide) rfl, trivial⟩ ?_ trivial trivial trivial ⟨?_, trivial⟩
    · exact it.fr.sp.trans (BitVec.add_zero (base m0 384)).symm
    · exact h22
  refine exec_then (hb9 hp) run_b9 hwf hm fun st hm' hpc ↦ ?_
  have ha : Match (E0 m0 m3) (after b9 dotFormsS) st.data := by rw [Bus.after_eq run_b9]; exact hm'
  obtain ⟨sp9, w9, f9, kr, l216, l224, l232, r0, r1, r2, r3, r4, r23, r24, r29⟩ := ok_b9
  have fr9 := fr_block it.fr hN hm ha hwf (sp9.trans rfl) rfl (hout_none (by decide)) w9
  have k9 : ∀ r ∈ [XReg.X19, .X20, .X21, .X25, .X26, .X27, .X28],
      st.data.regs.getXReg r = m3.regs.getXReg r := fun r hr ↦ rk ha (keeps_get kr hr)
  have It9 : It a m0 i o xs s' st.data :=
    It.step h hi it fr9 (ha.kept hwf) (ha.sameOutside hwf)
      (fun q hq ↦ .inl (written_stack hN (wok_frame (by decide) w9) hq))
      (FW.block ha hwf (fun p hp ↦ by
        have := cl_mem (i := 0) (List.mem_append_left (lws m0 0) hp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        tauto) f9 it.cw) fun r hr ↦ k9 r (by revert r hr; simp)
  have keep : ∀ p ∈ (lws m0 i ++ [(64, f.c1.toBitVec), (72, f.c0.toBitVec)]),
      p.1 ∈ [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 168, 176, 184, 192, 200, 208] := by
    intro p hp
    simp only [lws, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  have fw9 := FW.block ha hwf keep f9 (fun p hp ↦ fw3 p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))))
  have wf0' : FW m0 st.data (ewWords 168 ((fm forms i 0).evaluate xs)) :=
    FW.block ha hwf (fun p hp ↦ mem_of_all (by simp [ewWords]) hp) f9
      (fun p hp ↦ fw3 p (by simp [hp]))
  have wf1' : FW m0 st.data (ewWords 192 ((fm forms i 1).evaluate xs)) :=
    FW.block ha hwf (fun p hp ↦ mem_of_all (by simp [ewWords]) hp) f9
      (fun p hp ↦ fw3 p (by simp [hp]))
  have wf2' : FW m0 st.data (ewWords 216 ((fm forms i 2).evaluate xs)) := by
    intro p hp
    obtain ⟨src, hle, hsym, hv⟩ := copies (by decide) (fw_ewWords v3) l216 l224 l232 p hp
    rw [fw_write ha hwf (by omega), hsym, ld0, hv]
  have e0 : st.data.regs.X0.toBitVec = base m0 384 + BitVec.ofNat 64 264 := by
    show rg st.data .X0 = _
    rw [rv ha r0, eval_ptr0]; rfl
  have e1 : st.data.regs.X1 = m0.regs.X3 := by
    apply UInt64.toBitVec_inj.mp
    show rg st.data .X1 = _
    rw [rv ha r1, ld0, it.cw (32, rg m0 .X3) (by simp [cws])]; rfl
  have e2 : st.data.regs.X2 = 3 := UInt64.toBitVec_inj.mp (rv ha r2)
  have e3 : st.data.regs.X3.toBitVec = base m0 384 + BitVec.ofNat 64 168 := by
    show rg st.data .X3 = _
    rw [rv ha r3, eval_ptr0]; rfl
  have e4 : st.data.regs.X4 = 3 := UInt64.toBitVec_inj.mp (rv ha r4)
  have hpre : DotPre st.data := by
    refine ⟨fr9.stackOk hS rfl dot_le, ?_, ?_, ?_⟩
    · rw [SliceOk, e1, e2]
      exact ⟨Bus.Fr.readable fr9 (Pre.fp h).1, Bus.Fr.offStack fr9 hS (Pre.fp h).2.1 dot_le⟩
    · rw [SliceOk, e3, e4]; exact Bus.local_ok hS dot_le (by decide) fr9.kept fr9.sp
    · rw [e0]; exact Bus.local_ok hS dot_le (by decide) fr9.kept fr9.sp
  have hpc' : st.pc = Labels.label NativeRustcVmArm.Vm.Dot.entryLabel ∧
      retOf st.data = Host.addrOf (k + b10Offset) :=
    ⟨hpc.1, hpc.2.trans (addr_eq (by rw [Nat.add_assoc, b9_next]))⟩
  refine Bus.Gkr.Fr.callLocal (X := fun q ↦ InRange (base m0 384 + BitVec.ofNat 64 264) 24 q)
    (o := 264) (n := 24) fr9 hN dot_le (fun _ h ↦ nomatch h) (by decide) (by decide) (outs_frame h)
    (fun q hq ↦ .inr hq) hdot hpc' hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hw ↦ by rwa [e0, or_comm] at hw),
      hq.2.2⟩) fun m4 fr4 q4 cs4 hs4 ↦ ?_
  have hn : ∀ j < 264, ¬InRange (base m0 384 + BitVec.ofNat 64 264) 24
      (base m0 384 + BitVec.ofNat 64 j) :=
    fun j hj ↦ Bus.Gkr.not_loc (by rw [N_eq] at hN; omega) (by omega) (by omega) (.inl hj)
  have cf : ∀ p ∈ cws m0, p.1 + 8 ≤ 264 := fun p hp ↦ by have := cws_lt hp; omega
  refine cont m4 (It.call h hi It9 fr4 dot_le hs4
    (fun _ hq ↦ .inl (Bus.inRange_local hN (by rw [N_eq]; omega) (by omega) hq))
    (fun p hp j hj ↦ hn _ (by have := cf p hp; omega)) q4.2.2)
    (FW.call fr9.sp (le_trans dot_le hN) hs4 (fun p hp ↦ by have := body_lt hp; omega)
      (fun p hp j hj ↦ hn _ (by have := body_lt hp; omega)) fw9) ?_ ?_ ?_ ?_ ?_ ?_
  · show (m4.regs.getXReg .X19).toNat = _
    rw [cs4 .X19 (by decide), k9 .X19 (by simp)]; exact congrArg UInt64.toNat kr19 |>.trans x19
  · show m4.regs.getXReg .X21 = _
    rw [cs4 .X21 (by decide), k9 .X21 (by simp)]; exact kr21.trans x21
  · apply UInt64.toBitVec_inj.mp
    show rg m4 .X23 = _
    unfold rg; rw [cs4 .X23 (by decide), ← rg, rv ha r23, ld0]
    exact fw3 (144, _) (by simp [Lb, ewWords])
  · apply UInt64.toBitVec_inj.mp
    show rg m4 .X24 = _
    unfold rg; rw [cs4 .X24 (by decide), ← rg, rv ha r24, ld0]
    exact fw3 (152, _) (by simp [Lb, ewWords])
  · apply UInt64.toBitVec_inj.mp
    show rg m4 .X29 = _
    unfold rg; rw [cs4 .X29 (by decide), ← rg, rv ha r29, ld0]
    exact fw3 (160, _) (by simp [Lb, ewWords])
  · have hF := Pre.fms h
    have hi' : i < forms.size := by rw [hF.size, nTables, NativeVm.Math.Tables.tablesW_size]; exact hi
    have hrow : (forms.getD i #[]).size = 3 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
      exact hF.row_size i hi'
    have hpw : slice st.data st.data.regs.X1 st.data.regs.X2 = fpw m0 := by
      rw [e1, e2]; unfold slice
      rw [show (3 : UInt64).toNat = 3 from rfl, ewsOf_in h fr9 (n := 3) (Pre.fp h)]; rfl
    have hv : slice st.data st.data.regs.X3 st.data.regs.X4 = (forms.getD i #[]).map (·.evaluate xs) := by
      unfold slice
      rw [e3, e4, map_three hrow]
      simp only [ewsOf, show (3 : UInt64).toNat = 3 from rfl, List.range_succ, List.range_zero,
        List.nil_append, List.map_cons, List.map_nil, List.cons_append, NativeRustcVm.addr_add_add,
        Nat.mul_zero, Nat.add_zero]
      rw [ewOf_fw wf0', ewOf_fw wf1', ewOf_fw wf2']; rfl
    simpa only [e0, hpw, hv] using q4.1

end

end NativeRustcVmArm.Tables.TableTerms
