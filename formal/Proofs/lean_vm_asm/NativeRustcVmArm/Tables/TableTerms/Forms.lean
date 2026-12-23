module

public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names
public import NativeRustcVmArm.Tables.TableTerms.Eval

/-!
# `table_terms`: table `i`'s forms

`b4` to `b6` evaluate the table's three forms (`forms_eval`), their values copied to the frame's
bytes `56`, `80` and `104`; `b7` dots them with the form powers, the sum at the frame's byte `152`
(`forms_step`).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf ewOf EWAt)
open NativeRustcVmArm.Bus (after)

@[expose] public section

/-- The frame words of a three-limb field element. -/
def ewWords (o : Nat) (x : EW) : List (Nat × BitVec 64) :=
  [(o, x.c0.toBitVec), (o + 8, x.c1.toBitVec), (o + 16, x.c2.toBitVec)]

/-- Table `i`'s forms' sum. -/
abbrev smF (forms : Array (Array FormW)) (m0 : MachineData) (i : Nat) (xs : Array EW) : EW :=
  dot (fpw m0) ((forms.getD i #[]).map (·.evaluate xs))

end

public section

theorem fw_ewWords {m0 m : MachineData} {o : Nat} {x : EW}
    (h : EWAt m.dmem (base m0 272 + BitVec.ofNat 64 o) x) : FW m0 m (ewWords o x) := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  rw [NativeRustcVm.addr_add_add] at h1 h2
  intro p hp
  simp only [ewWords, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h0)
  · exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h1)
  · exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h2)

theorem ewOf_fw {m0 m : MachineData} {o : Nat} {x : EW} (h : FW m0 m (ewWords o x)) :
    ewOf m.dmem (base m0 272 + BitVec.ofNat 64 o) = x := by
  have h0 := UInt64.toBitVec_inj.mp (h (o, x.c0.toBitVec) (by simp [ewWords]))
  have h1 := UInt64.toBitVec_inj.mp (h (o + 8, x.c1.toBitVec) (by simp [ewWords]))
  have h2 := UInt64.toBitVec_inj.mp (h (o + 16, x.c2.toBitVec) (by simp [ewWords]))
  unfold ewOf
  rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add, h0, h1, h2]

private theorem copies {S : SState} {m0 m : MachineData} {o : Nat} {x : EW}
    (hle : o + 24 ≤ 152) (h : FW m0 m (ewWords 152 x))
    (l0 : loadSym S.mem 0 o 8 = .load 0 152 8)
    (l1 : loadSym S.mem 0 (o + 8) 8 = .load 0 160 8)
    (l2 : loadSym S.mem 0 (o + 16) 8 = .load 0 168 8) :
    ∀ p ∈ ewWords o x, ∃ src, p.1 + 8 ≤ 152 ∧
      loadSym S.mem 0 p.1 8 = .load 0 src 8 ∧ fw m0 m src = p.2 := by
  intro p hp
  simp only [ewWords, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨152, by dsimp; omega, l0, h (152, _) (by simp [ewWords])⟩
  · exact ⟨160, by dsimp; omega, l1, h (160, _) (by simp [ewWords])⟩
  · exact ⟨168, by dsimp; omega, l2, h (168, _) (by simp [ewWords])⟩

private theorem map_three {fs : Array FormW} (h : fs.size = 3) (g : FormW → EW) :
    fs.map g = #[g (fs.getD 0 #[]), g (fs.getD 1 #[]), g (fs.getD 2 #[])] := by
  apply Array.ext
  · simp [h]
  · intro j h1 h2
    simp only [Array.size_map] at h1
    rw [h] at h1
    simp only [Array.getElem_map, Array.getD_eq_getD_getElem?]
    interval_cases j <;> simp [h]

theorem dot_le : 272 + dotStack ≤ N := by rw [N_eq]; native_decide

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- **The three evaluations**: the first two in the frame at `56` and `80`, the last at `152`,
X23 at the frame's byte `56`. -/
theorem forms_eval (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {R : MachineState → Prop} {i : Nat} (hi : i < 6) {f : EW} {o : Array (Array EW × Array EW)}
    {xs : Array EW} {s' : TState} {m : MachineData} (H : It a m0 i f o xs s' m)
    (hxs : xs.size = (tb i).width)
    (cont : ∀ m', It a m0 i f o xs s' m' →
      FW m0 m' (ewWords 56 ((fm forms i 0).evaluate xs) ++
        ewWords 80 ((fm forms i 1).evaluate xs)) →
      rg m' .X23 = base m0 272 + BitVec.ofNat 64 56 →
      EWAt m'.dmem (base m0 272 + BitVec.ofNat 64 152) ((fm forms i 2).evaluate xs) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  obtain ⟨a4, -, -⟩ := ok_b4
  refine eval_step h hev (hb4 hp) run_b4 (j := 0) (by native_decide) a4
    (by rw [Bus.after_eq run_b4]; native_decide) (os := [16, 24, 32, 40, 48])
    (by rw [Bus.after_eq run_b4]; native_decide) (by native_decide) hi H (L := []) (L' := []) (by native_decide)
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (by rw [Bus.after_eq run_b4]; native_decide) (z := .reg .X23) (by rw [Bus.after_eq run_b4]; native_decide)
    hxs fun m1 it1 _ _ ev1 ↦ ?_
  rw [b4_length, b4Length]
  obtain ⟨a5, mem5, -⟩ := ok_b5
  refine eval_step h hev (hb5 hp) run_b5 (j := 1) (by native_decide) a5
    (by rw [Bus.after_eq run_b5]; native_decide) (os := [16, 24, 32, 40, 48])
    (by rw [Bus.after_eq run_b5]; native_decide) (by native_decide) hi it1 (L := [])
    (L' := ewWords 56 ((fm forms i 0).evaluate xs)) (by native_decide) (fun _ h ↦ nomatch h)
    (copies (by native_decide) (fw_ewWords ev1) (by rw [mem5]; native_decide)
      (by rw [mem5]; native_decide) (by rw [mem5]; native_decide))
    (fun _ h ↦ nomatch h) (by rw [Bus.after_eq run_b5]; native_decide) (z := .reg .X23)
    (by rw [Bus.after_eq run_b5]; native_decide) hxs fun m2 it2 fw2 _ ev2 ↦ ?_
  rw [b5_length, b5Length]
  obtain ⟨a6, mem6, k6, x23⟩ := ok_b6
  rw [List.nil_append] at fw2
  refine eval_step h hev (hb6 hp) run_b6 (j := 2) (by native_decide) a6
    (by rw [Bus.after_eq run_b6]; native_decide) (os := [16, 24, 32, 40, 48, 56, 64, 72])
    (by rw [Bus.after_eq run_b6]; native_decide) (by native_decide) hi it2
    (L := ewWords 56 ((fm forms i 0).evaluate xs))
    (L' := ewWords 80 ((fm forms i 1).evaluate xs)) (by simp [ewWords]) fw2
    (copies (by native_decide) (fw_ewWords ev2) (by rw [mem6]; native_decide)
      (by rw [mem6]; native_decide) (by rw [mem6]; native_decide))
    (fun p hp ↦ by
      simp only [ewWords, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> (dsimp; omega))
    k6 x23 hxs fun m3 it3 fw3 r23 ev3 ↦ ?_
  rw [b6_length, b6Length]
  exact cont m3 it3 fw3 (by rw [r23, eval_ptr0]; rfl) ev3

/-- **The forms' sum**: the three evaluations dotted with the form powers, at the frame's byte
`152`. -/
theorem forms_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    (hdot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost) {R : MachineState → Prop}
    {i : Nat} (hi : i < 6) {f : EW} {o : Array (Array EW × Array EW)} {xs : Array EW} {s' : TState}
    {m : MachineData} (H : It a m0 i f o xs s' m) (hxs : xs.size = (tb i).width)
    (cont : ∀ m', It a m0 i f o xs s' m' →
      EWAt m'.dmem (base m0 272 + BitVec.ofNat 64 152) (smF forms m0 i xs) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have hS := Pre.stack h
  have hN := spN h
  refine forms_eval hp h hev hi H hxs fun m3 it fw3 h23 v3 ↦ ?_
  have hwf := wf0 hS it.fr.kept
  have hm : Match (E0 m0 m3) dotFormsS m3 := by
    refine match_ofMachine (regions := [(base m0 272, 272)])
      ⟨rfl, fun _ ↦ Bus.base_aligned hS (by native_decide) rfl, trivial⟩ ?_ trivial trivial trivial ⟨?_, trivial⟩
    · exact it.fr.sp.trans (BitVec.add_zero (base m0 272)).symm
    · exact h23
  refine exec_then (hb7 hp) run_b7 hwf hm fun st hm' hpc ↦ ?_
  have ha : Match (E0 m0 m3) (after b7 dotFormsS) st.data := by rw [Bus.after_eq run_b7]; exact hm'
  obtain ⟨sp7, mem7, kr, r0, r1, r2, r3, r4⟩ := ok_b7
  have w7 : wok (after b7 dotFormsS) [272] [false] = true := by rw [Bus.after_eq run_b7]; native_decide
  have f7 : fok (after b7 dotFormsS) [16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96] = true := by
    rw [Bus.after_eq run_b7]; native_decide
  have fr7 := fr_block (szs := [272]) it.fr hN hm ha hwf (sp7.trans rfl) rfl (hout_none (by native_decide)) w7
  have It7 : It a m0 i f o xs s' st.data :=
    It.step h hi it fr7 (ha.kept hwf) (ha.sameOutside hwf)
      (fun q hq ↦ .inl (written_stack hN (wok_frame (by native_decide) w7) hq))
      (FW.block ha hwf (fun p hp ↦ by
        have := cws_mem hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        omega) f7 it.cw) fun r hr ↦ rk ha (keeps_get kr hr)
  have wf0' : FW m0 st.data (ewWords 56 ((fm forms i 0).evaluate xs)) :=
    FW.block ha hwf (fun p hp ↦ mem_of_all (by simp [ewWords]) hp) f7
      (fun p hp ↦ fw3 p (by simp [hp]))
  have wf1' : FW m0 st.data (ewWords 80 ((fm forms i 1).evaluate xs)) :=
    FW.block ha hwf (fun p hp ↦ mem_of_all (by simp [ewWords]) hp) f7
      (fun p hp ↦ fw3 p (by simp [hp]))
  have wf2' : FW m0 st.data (ewWords 104 ((fm forms i 2).evaluate xs)) := by
    intro p hp
    obtain ⟨src, hle, hsym, hv⟩ := copies (by native_decide) (fw_ewWords v3) (by rw [mem7]; native_decide)
      (by rw [mem7]; native_decide) (by rw [mem7]; native_decide) p hp
    rw [fw_write ha hwf (by omega), hsym, ld0, hv]
  have e0 : st.data.regs.X0.toBitVec = base m0 272 + BitVec.ofNat 64 152 := by
    show rg st.data .X0 = _
    rw [rv ha r0, eval_ptr0]; rfl
  have e1 : st.data.regs.X1 = m0.regs.X2 := by
    apply UInt64.toBitVec_inj.mp
    show rg st.data .X1 = _
    rw [rv ha r1, ld0, it.cw (24, rg m0 .X2) (by simp [cws])]; rfl
  have e2 : st.data.regs.X2 = 3 := UInt64.toBitVec_inj.mp (rv ha r2)
  have e3 : st.data.regs.X3.toBitVec = base m0 272 + BitVec.ofNat 64 56 := by
    show rg st.data .X3 = _
    rw [rv ha r3, eval_ptr0]; rfl
  have e4 : st.data.regs.X4 = 3 := UInt64.toBitVec_inj.mp (rv ha r4)
  have hpre : DotPre st.data := by
    have hl := Bus.local_ok (o := 152) (n := 24) hS dot_le (by native_decide) fr7.kept fr7.sp
    refine ⟨fr7.stackOk hS rfl dot_le, ?_, ?_, by rw [e0]; exact hl.1, by rw [e0]; exact hl.2,
      by rw [e2, e4]; decide⟩
    · rw [SliceOk, e1, e2]
      exact ⟨Bus.Fr.readable fr7 (Pre.fp h).1, Bus.Fr.offStack fr7 hS (Pre.fp h).2.1 dot_le⟩
    · rw [SliceOk, e3, e4]; exact Bus.local_ok hS dot_le (by native_decide) fr7.kept fr7.sp
  have hpc' : st.pc = Labels.label NativeRustcVmArm.Vm.Dot.entryLabel ∧
      retOf st.data = Host.addrOf (k + b8Offset) :=
    ⟨hpc.1, hpc.2.trans (addr_eq (by rw [Nat.add_assoc, b7_next]))⟩
  refine Bus.Gkr.Fr.callLocal (X := fun q ↦ InRange (base m0 272 + BitVec.ofNat 64 152) 24 q)
    (o := 152) (n := 24) fr7 hN dot_le (fun _ h ↦ nomatch h) (by native_decide) (by native_decide) (outs_frame h)
    (fun q hq ↦ .inr hq) hdot hpc' hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hw ↦ by rwa [e0, or_comm] at hw),
      hq.2.2⟩) fun m4 fr4 q4 _ hs4 ↦ ?_
  have hn : ∀ j < 152, ¬InRange (base m0 272 + BitVec.ofNat 64 152) 24
      (base m0 272 + BitVec.ofNat 64 j) :=
    fun j hj ↦ Bus.Gkr.not_loc (by rw [N_eq] at hN; omega) (by omega) (by omega) (.inl hj)
  refine cont m4 (It.call h hi It7 fr4 dot_le hs4
    (fun _ hq ↦ .inl (Bus.inRange_local hN (by rw [N_eq]; omega) (by omega) hq))
    (fun p hp j hj ↦ hn _ (by have := cws_lt hp; omega)) q4.2.2) ?_
  have hF := Pre.fms h
  have hi' : i < forms.size := by rw [hF.size, nTables, NativeVm.Math.Tables.tablesW_size]; exact hi
  have hrow : (forms.getD i #[]).size = 3 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
    exact hF.row_size i hi'
  have hpw : slice st.data st.data.regs.X1 st.data.regs.X2 = fpw m0 := by
    rw [e1, e2]; unfold slice
    rw [show (3 : UInt64).toNat = 3 from rfl, ewsOf_in h fr7 (n := 3) (Pre.fp h)]; rfl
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
