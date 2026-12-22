module

public import NativeRustcVmArm.Arrays.IndexMleFrom.Exec
public import NativeRustcVm.Arrays.Folds
public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare.Names
public meta import NativeRustcVmArm.Arrays.IndexMleFrom.Exec

/-! `index_mle_from` on AArch64: the accumulator and generator power are distinct caller words.
Each iteration builds two products in the frame and squares the generator in place. -/

namespace NativeRustcVmArm.Arrays.IndexMleFrom

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.IndexMleFrom NativeVm.Model
open NativeRustcVm (EWAt ewOf ewsOf)
open ArrayFrame
open NativeRustcVmArm.Field (dataEnv dataEnv_wf match_data frameApart Readable.keep)

set_option linter.concreteInstances false

private abbrev out (m : MachineData) := m.regs.X0.toBitVec
private abbrev power (m : MachineData) := m.regs.X1.toBitVec
private abbrev src (m : MachineData) := m.regs.X2.toBitVec
private abbrev len (m : MachineData) := m.regs.X3.toNat
private abbrev sc (m : MachineData) (o : Nat) := atOff (fb m 96) o
private abbrev pts (m : MachineData) := ewsOf m.dmem (src m) (len m)
private abbrev coord (m : MachineData) (i : Nat) (hi : i < len m) : EW := (pts m)[i]'(by simpa using hi)
private def f (acc : EW × EW) (r : EW) : EW × EW := (acc.1 * (1 + r * (1 + acc.2)), acc.2.square)
private def st (m : MachineData) (i : Nat) : EW × EW := ((pts m).take i).foldl f (1, ewOf m.dmem (power m))

private theorem model (m : MachineData) :
    indexMleFrom (ewOf m.dmem (power m)) (slice m m.regs.X2 m.regs.X3) = (st m (len m)).1 := by
  unfold slice st indexMleFrom
  rw [← Array.foldl_toList, List.take_of_length_le (by simp)]
  rfl

private theorem st_succ (m : MachineData) {i : Nat} (hi : i < len m) :
    st m (i + 1) = f (st m i) (coord m i hi) := NativeRustcVm.foldl_take_succ _ _ _ _

private theorem sq_iter (i : Nat) (x : EW) : EW.sqIter (i + 1) x = (EW.sqIter i x).square := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih x.square

private theorem st_power (m : MachineData) (i : Nat) (hi : i ≤ len m) :
    (st m i).2 = EW.sqIter i (ewOf m.dmem (power m)) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [st_succ m (by omega), f, sq_iter, ih (by omega)]

private abbrev Writes (m : MachineData) (p : BitVec 64) := InRange (out m) 24 p ∨ InRange (power m) 24 p
private abbrev Fr (m0 m : MachineData) := Frame m0 96 indexMleFromStack slots (Writes m0) m
private theorem frame_le : 96 ≤ indexMleFromStack := by native_decide
private theorem mul_le : 96 + ewMulStack ≤ indexMleFromStack := by native_decide
private theorem square_le : 96 + ewSquareStack ≤ indexMleFromStack := by native_decide

private theorem window [Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {A B : SState}
    (h : Fr m0 m) (hS : StackOk m0 indexMleFromStack)
    (ha : Match (Env.ofMachine m rs) A m) (hb : Match (Env.ofMachine m rs) B m')
    (hwf : (Env.ofMachine m rs).WF) (hbase : rs[0]? = some (fb m0 96, 96))
    (hw : ∀ w ∈ B.mem, w.r = 0 ∧ 24 ≤ w.off ∧ w.off + w.n ≤ 48)
    (hk : keepsAll A { B with mem := [] } (calleeRegs.filter fun r ↦ !inSlots slots r) = true) :
    Fr m0 m' ∧ SameOutside m.dmem m'.dmem (InRange (sc m0 24) 24) := by
  have hs := window_same hb hwf hbase (o := 24) (n := 24) (by native_decide) hw
  exact ⟨h.window hS frame_le ha hb hwf (by native_decide) hs hk slots_bounds, hs⟩

private theorem offData {m0 : MachineData} {a p : BitVec 64} {t : Nat}
    (hS : StackOk m0 indexMleFromStack) (ha : Readable m0 a 24) (ho : OffStack m0 a 24 indexMleFromStack)
    (ht : t < 96) (hp : InRange a 24 p) (he : p = sc m0 t) : False := by
  apply Field.data_offStack hS ha.2 ho hp
  rw [he]
  apply frame_range hS frame_le (o := 0) (n := 96) (by native_decide)
  change InRange (fb m0 96 + 0#64) 96 _
  rw [BitVec.add_zero]
  exact inRange_add (frame_ok hS frame_le).2.1 ht

private theorem keepExt {m0 : MachineData} {d d' : DataMem} {a : BitVec 64} {x : EW} {W : BitVec 64 → Prop}
    (hS : StackOk m0 indexMleFromStack) (hr : Readable m0 a 24) (ho : OffStack m0 a 24 indexMleFromStack)
    (hp : ∀ p, W p → InRange (stackBelow m0 indexMleFromStack) indexMleFromStack p)
    (hv : EWAt d a x) (he : SameOutside d d' W) : EWAt d' a x :=
  Field.ewAt_keep hv he fun _ h h' ↦ Field.data_offStack hS hr.2 ho h (hp _ h')

private theorem coordinate {m0 m : MachineData} (hpre : IndexMleFromPre m0) (h : Fr m0 m)
    {i : Nat} (hi : i < len m0) :
    Readable m (atOff (src m0) (24 * i)) 24 ∧
      OffStack m0 (atOff (src m0) (24 * i)) 24 indexMleFromStack ∧
      EWAt m.dmem (atOff (src m0) (24 * i)) (coord m0 i hi) := by
  obtain ⟨hS, ⟨hr, hOff⟩, ho, -, hg, -, -, hd1, hd2⟩ := hpre
  have hpn : (src m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hr.2
  have he := toNat_add_ofNat' (a := src m0) (i := 24*i) (by omega)
  have helem := elem_mapped hr h.kept hi
  refine ⟨helem, ?_, ?_⟩
  · change Apart (atOff (src m0) (24 * i)) 24 (stackBelow m0 indexMleFromStack) indexMleFromStack
    change Apart (src m0) (24 * len m0) (stackBelow m0 indexMleFromStack) indexMleFromStack at hOff
    unfold Apart at *
    rw [he]
    omega
  · have eq : ewOf m.dmem (atOff (src m0) (24 * i)) = coord m0 i hi := by
      change ewOf m.dmem _ = (ewsOf m0.dmem (src m0) (len m0))[i]'(by simpa using hi)
      rw [NativeRustcVm.getElem_ewsOf]
      apply NativeRustcVm.ewOf_congr
      intro j hj
      rw [NativeRustcVm.addr_add]
      have hj' : 24*i+j < 24*len m0 := by omega
      exact h.same _ (fun hq ↦ hq.elim
        (fun hh ↦ hh.elim (not_inRange_of_apart (Or.symm hd1) hr.2 ho.2 hj')
          (not_inRange_of_apart (Or.symm hd2) hr.2 hg.2 hj'))
        (not_inRange_of_apart hOff hr.2 (stack_noWrap hS) hj'))
    rw [← eq]
    exact NativeRustcVm.ewAt_of_mapped helem.1

private structure Inv (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  frame : Fr m0 m
  lt : i < len m0
  x1 : m.regs.X1.toBitVec = atOff (src m0) (24 * i)
  x19 : m.regs.X19.toBitVec = power m0
  x20 : m.regs.X20.toBitVec = out m0
  x21 : m.regs.X21.toBitVec = BitVec.ofNat 64 (24 * (len m0 - i))
  acc : EWAt m.dmem (out m0) (st m0 i).1
  gen : EWAt m.dmem (power m0) (st m0 i).2

variable [Host] {k : Nat}
private abbrev MulSpec := Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost
private abbrev SquareSpec := Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost
private abbrev Post (m0 : MachineData) (s : MachineState) := s.pc = retOf m0 ∧ IndexMleFromPost m0 s.data

private theorem placed (hp : Placed code k) {b : List Directive} {i : Nat}
    (hb : b.IsInfixAt code i) (hne : b ≠ []) : b.IsInfixAt Host.prog (k + i) := hb.trans hp.1 hne

private theorem mul_scratch (hmul : MulSpec) {env : Env} {next : Int64} {m0 : MachineData}
    {s : MachineState} {a : BitVec 64} (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next s)
    (h : Fr m0 s.data) (hS : StackOk m0 indexMleFromStack) (hr : Readable m0 a 24)
    (ho : OffStack m0 a 24 indexMleFromStack)
    (h0 : s.data.regs.X0.toBitVec = sc m0 0) (h1 : s.data.regs.X1.toBitVec = a)
    (h2 : s.data.regs.X2.toBitVec = sc m0 24)
    {x y : EW} (hx : EWAt s.data.dmem a x) (hy : EWAt s.data.dmem (sc m0 24) y)
    {Q : MachineState → Prop}
    (cont : ∀ s', s'.pc = next → Fr m0 s'.data → EWAt s'.data.dmem (sc m0 0) (x * y) →
      Saved s.data s'.data → Changes s.data s'.data ewMulStack (sc m0 0) 24 →
      Eventually (step1 Host.exe) Q s') : Eventually (step1 Host.exe) Q s := by
  have hp := h.body.stackOk hS rfl mul_le
  have ha := scratch (o := 0) h hS mul_le (by native_decide) hp
  have hb := scratch (o := 24) h hS mul_le (by native_decide) hp
  have hpre : EWMulPre s.data := by
    rw [EWMulPre, h0, h1, h2]
    exact ⟨hp, ha.1, ha.2, Readable.keep hr h.kept, external h hS mul_le hp ho, hb.1, hb.2⟩
  refine call_then hpc hmul hpre fun s' pc q ↦ ?_
  have hd := q.2.1
  rw [Changes, h0] at hd
  have hq := q.1 x y (h1 ▸ hx) (h2 ▸ hy)
  rw [h0] at hq
  exact cont s' pc (h.callScratch hS mul_le (by native_decide) hd q.2.2
    (fun p hp ↦ ⟨(by decide : 24 ≤ 48).trans (slots_bounds p hp).1, (slots_bounds p hp).2⟩)) hq q.2.2 hd

private theorem finish (hp : Placed code k) {m0 : MachineData} (hS : StackOk m0 indexMleFromStack)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b6Offset)) (h : Fr m0 s.data)
    (ha : EWAt s.data.dmem (out m0) (st m0 (len m0)).1)
    (hg : EWAt s.data.dmem (power m0) (st m0 (len m0)).2) : Eventually (step1 Host.exe) (Post m0) s := by
  obtain ⟨wf, hm⟩ := h.body.exit_match hS frame_le rfl
  refine exec_at (placed hp b6_in_code (by native_decide)) run_b6 wf hpc hm fun s6 hm6 pc6 ↦ ?_
  obtain ⟨hsv, hret, hdm⟩ := h.body.saved hm6 wf
    (List.mem_map.mpr ⟨(48, .X30), by simp [slots], rfl⟩) (by native_decide) rfl
  simp only [PcOk, b6_length, b6Length] at pc6
  refine exec_at (placed hp b7_in_code (by native_decide)) run_b7 (Env.wf_nil _) pc6 (match_nil _)
    fun s7 hm7 pc7 ↦ .done _ ?_
  have hd : s7.data.dmem = s6.data.dmem := hm7.dmem_eq (Env.wf_nil _) rfl
  have hr := Match.reg_eq (r := .X30) (match_nil _) hm7 rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hret' : s7.data.regs.X30 = m0.regs.X30 := hr.trans hret
    simpa only [PcOk, retOf, hret'] using pc7
  · rw [hd, hdm, model]; exact ha
  · rw [hd, hdm, ← st_power m0 (len m0) (Nat.le_refl _)]; exact hg
  · intro p hp'; rw [hd, hdm]; exact h.same p (by tauto)
  · exact ⟨fun r hr ↦ (Match.reg_eq (v := .reg r) (match_nil _) hm7
      (by cases r <;> rfl) (by cases r <;> rfl)).trans (hsv.1 r hr),
      (Match.sp_eq (match_nil _) hm7 rfl).trans hsv.2.1, fun p hp' ↦ by rw [hd]; exact hsv.2.2 p hp'⟩

omit [Host] in
private theorem last_count {i n : Nat} (hi : i < n) (hn : 24 * n ≤ 2 ^ 64) :
    BitVec.ofNat 64 (24 * (n - i)) = 24#64 ↔ i+1 = n := by
  have hb : 24 * (n - i) < 2 ^ 64 := by omega
  constructor
  · intro he
    have h := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at h
    change 24 * (n - i) = 24 at h
    omega
  · intro he; rw [show n - i = 1 by omega]

private theorem step (hp : Placed code k) (hmul : MulSpec) (hsq : SquareSpec) {m0 : MachineData}
    (hpre : IndexMleFromPre m0) {i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b2Offset)) (h : Inv m0 i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m0 s' ∨
      (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 (i + 1) s'.data)) s := by
  obtain ⟨hS, hs, ho, hos, hg, hgs, hog, -, -⟩ := id hpre
  have hi := h.lt
  obtain ⟨hr, hOff, hv⟩ := coordinate hpre h.frame hi
  let geo : Field.Geo m0 96 indexMleFromStack := ⟨hS, rfl, frame_le⟩
  have wf := dataEnv_wf geo h.frame.kept (Readable.keep hg h.frame.kept) (frameApart geo hgs)
  have hm := match_data (n := 24) (r := .X19) (o := 0) geo (by simpa using h.frame.sp) h.x19
  refine exec_at (placed hp b2_in_code (by native_decide)) run_b2 wf hpc hm fun s2 hm2 pc2 ↦ ?_
  have ⟨h2, hd2⟩ := window h.frame hS hm hm2 wf rfl (by native_decide) (by native_decide)
  have lc := loads (e := dataEnv m0 s.data 96 (power m0) 24) (r := 1) (o := 0)
    (v := (st m0 i).2) (by simpa [dataEnv, Env.base, atOff] using h.gen)
  have vpow : EWAt s2.data.dmem (sc m0 24) (1 + (st m0 i).2) := by
    have hw := ewWrite (r := 0) (o := 24) (v0 := .bin .eor .W64 (.load 1 0 8) (.lit 1))
      (v1 := .load 1 8 8) (v2 := .load 1 16 8) hm2 rfl (by native_decide)
      (by native_decide) (by native_decide) (by native_decide)
    rw [one_add]
    sym_simp at hw
    simpa only [lc.1, lc.2.1, lc.2.2, show 1#64 = (1 : UInt64).toBitVec from rfl,
      ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] using hw
  have x22 : s2.data.regs.X22.toBitVec = atOff (src m0) (24 * (i+1)) := by
    have he := hm2.regs .X22 _ rfl
    sym_simp at he
    change (s2.data.regs.getXReg .X22).toBitVec = s.data.regs.X1.toBitVec + 24#64 at he
    change (s2.data.regs.getXReg .X22).toBitVec = _
    rw [he, h.x1, NativeRustcVm.addr_add]
    rfl
  have hw2 : ∀ p, InRange (sc m0 24) 24 p → InRange (stackBelow m0 indexMleFromStack) indexMleFromStack p :=
    fun _ h' ↦ frame_range hS frame_le (o := 24) (n := 24) (by native_decide) h'
  have hr0 := elem_mapped hs.1 (fun _ hp ↦ hp) hi (st := m0)
  have vpt := keepExt hS (a := atOff (src m0) (24*i)) hr0 hOff hw2 hv hd2
  have vg2 := keepExt hS hg hgs hw2 h.gen hd2
  have va2 := keepExt hS ho hos hw2 h.acc hd2
  simp only [b2_length, b2Length] at pc2
  refine mul_scratch hmul pc2 h2 hS hr0 hOff (hm2.regs .X0 _ rfl)
    ((hm2.regs .X1 _ rfl).trans h.x1) (hm2.regs .X2 _ rfl) vpt vpow fun s3 pc3 h3 prod sv3 hd3 ↦ ?_
  have mulWrites {m : MachineData} (h : Fr m0 m) (p : BitVec 64)
      (hm : InRange (sc m0 0) 24 p ∨ InRange (stackBelow m ewMulStack) ewMulStack p) :
      InRange (stackBelow m0 indexMleFromStack) indexMleFromStack p :=
    hm.elim (frame_range hS frame_le (by native_decide)) (call_range h hS mul_le)
  have va3 := keepExt hS ho hos (mulWrites h2) va2 hd3
  have vg3 := keepExt hS hg hgs (mulWrites h2) vg2 hd3
  obtain ⟨wf3, hm3⟩ := h3.body.exit_match hS frame_le rfl
  refine exec_at (placed hp b3_in_code (by native_decide)) run_b3 wf3 pc3 hm3 fun s4 hm4 pc4 ↦ ?_
  have ⟨h4, hd4⟩ := window h3 hS hm3 hm4 wf3 rfl (by native_decide) (by native_decide)
  have prod4 : EWAt s4.data.dmem (sc m0 24) (1 + coord m0 i hi * (1 + (st m0 i).2)) := by
    have lc := loads (e := frameEnv m0 s3.data 96) (r := 0) (o := 0) prod
    have hw := ewWrite (r := 0) (o := 24) (v0 := .bin .eor .W64 (.load 0 0 8) (.lit 1))
      (v1 := .load 0 8 8) (v2 := .load 0 16 8) hm4 rfl (by native_decide)
      (by native_decide) (by native_decide) (by native_decide)
    rw [one_add]
    sym_simp at hw
    simp only [lc.1, lc.2.1, lc.2.2, show 1#64 = (1 : UInt64).toBitVec from rfl,
      ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at hw
    exact hw
  have va4 := keepExt hS ho hos hw2 va3 hd4
  have vg4 := keepExt hS hg hgs hw2 vg3 hd4
  have x20' : s4.data.regs.X20.toBitVec = out m0 :=
    (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X20) hm3 hm4 rfl rfl).trans
      ((sv3.1 .X20 rfl).trans (Match.reg_eq hm hm2 rfl rfl)))).trans h.x20
  simp only [b3_length, b3Length] at pc4
  refine mul_scratch hmul pc4 h4 hS ho hos (hm4.regs .X0 _ rfl) (hm4.regs .X1 _ rfl |>.trans
    ((congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm3 hm4 rfl rfl)).symm.trans x20'))
    (hm4.regs .X2 _ rfl) va4 prod4 fun s5 pc5 h5 acc sv5 hd5 ↦ ?_
  have vg5 := keepExt hS hg hgs (mulWrites h4) vg4 hd5
  have acc5 : EWAt s5.data.dmem (sc m0 0) (st m0 (i+1)).1 := by rw [st_succ m0 hi]; exact acc
  have keep5 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22], s5.data.regs.getXReg r = s2.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (sv5.1 _ rfl).trans ((Match.reg_eq hm3 hm4 rfl rfl).trans (sv3.1 _ rfl))
  have x19' : s5.data.regs.X19.toBitVec = power m0 :=
    (congrArg UInt64.toBitVec (keep5 .X19 (by simp))).trans ((hm2.regs .X19 _ rfl).trans (BitVec.add_zero _))
  have x20'' : s5.data.regs.X20.toBitVec = out m0 := (congrArg UInt64.toBitVec (sv5.1 .X20 rfl)).trans x20'
  let rs := [(fb m0 96, 96), (power m0, 24), (out m0, 24)]
  have wf5 : (Env.ofMachine s5.data rs).WF := by
    have fw := geo.frame_wf h5.kept
    refine Env.wf_of ⟨⟨fw.mapped 0 _ _ rfl, fw.noWrap 0 _ _ rfl⟩, Readable.keep hg h5.kept,
      Readable.keep ho h5.kept, trivial⟩ ?_
    exact .cons (by simp [frameApart geo hgs, frameApart geo hos])
      (.cons (fun p hp ↦ by
        have he : p = (out m0, 24) := List.mem_singleton.mp hp
        subst p
        exact Or.symm hog) (.cons nofun .nil))
  have hm5 : Match (Env.ofMachine s5.data rs) writeS s5.data := by
    refine match_ofMachine ⟨rfl, (fun _ ↦ frame_aligned hS frame_le rfl), rfl, nofun, rfl, nofun, trivial⟩
      ?_ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · change s5.data.regs.SP.toBitVec = fb m0 96 + 0#64
      rw [BitVec.add_zero]; exact h5.sp
    · change s5.data.regs.X19.toBitVec = power m0 + 0#64
      rw [BitVec.add_zero]; exact x19'
    · change s5.data.regs.X20.toBitVec = out m0 + 0#64
      rw [BitVec.add_zero]; exact x20''
  refine exec_at (placed hp b4_in_code (by native_decide)) run_b4 wf5 pc5 hm5 fun s6 hm6 pc6 ↦ ?_
  have hwm : ∀ w ∈ (after b4 writeS).mem, (w.r = 0 ∧ 24 ≤ w.off ∧ w.off+w.n ≤ 48) ∨
      (w.r = 2 ∧ w.off+w.n ≤ 24) := by native_decide
  have hh6 := after_eq run_b4 ▸ hwm
  have hd6 : SameOutside s5.data.dmem s6.data.dmem (fun p ↦ InRange (sc m0 24) 24 p ∨ InRange (out m0) 24 p) := by
    refine block_same hm6 wf5 fun w hw b n hb p hl hh ↦ ?_
    rcases hh6 w hw with ⟨hr, hlow, hhigh⟩ | ⟨hr, hend⟩
    · rw [hr] at hb
      cases hb
      left
      have hn : (fb m0 96).toNat + 96 ≤ 2 ^ 64 := (frame_ok hS frame_le).2.1
      rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub hn (by decide : 24 + 24 ≤ 96)),
        toNat_add_ofNat' (by omega)]
      omega
    · rw [hr] at hb
      cases hb
      have hn : NoWrap (out m0) 24 := ho.2
      exact Or.inr ((Sym.inRange_iff hn).mpr ⟨by omega, by omega⟩)
  have h6 := h5.block hm5 hm6 wf5 hd6 (by native_decide)
    (fun _ hq ↦ hq.elim (fun hq ↦ Or.inr (hw2 _ hq)) (fun hq ↦ Or.inl (Or.inl hq))) (by
      intro o r hr j hj hq
      obtain ⟨hlo, hhi⟩ := slots_bounds (o, r) hr
      rcases hq with hq | hq
      · exact frame_disjoint hS frame_le (by decide : 24 + 24 ≤ 96) (by omega) (Or.inr (by omega)) hq
      · exact offData hS ho hos (by omega) hq rfl)
  have vpow6 : EWAt s6.data.dmem (sc m0 24) (st m0 i).2 := by
    have lc := loads (e := Env.ofMachine s5.data rs) (r := 1) (o := 0) (v := (st m0 i).2)
      (by simpa [rs, Env.base, atOff] using vg5)
    have hw := ewWrite (r := 0) (o := 24) (v0 := .load 1 0 8) (v1 := .load 1 8 8)
      (v2 := .load 1 16 8) hm6 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    simp only [Sym.eval, lc.1, lc.2.1, lc.2.2, UInt64.ofBitVec_toBitVec] at hw
    exact hw
  have vout6 : EWAt s6.data.dmem (out m0) (st m0 (i+1)).1 := by
    have lc := loads (e := Env.ofMachine s5.data rs) (r := 0) (o := 0) acc5
    have hw := ewWrite (r := 2) (o := 0) (v0 := .load 0 0 8) (v1 := .load 0 8 8)
      (v2 := .load 0 16 8) hm6 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    simp only [atOff, add_ofNat_zero, Sym.eval, lc.1, lc.2.1, lc.2.2, UInt64.ofBitVec_toBitVec] at hw
    exact hw
  have p6 := h6.body.stackOk hS rfl square_le
  have h0 : s6.data.regs.X0.toBitVec = power m0 := (hm6.regs .X0 _ rfl).trans (BitVec.add_zero _)
  have h1 : s6.data.regs.X1.toBitVec = sc m0 24 := hm6.regs .X1 _ rfl
  have pre6 : EWSquarePre s6.data := by
    rw [EWSquarePre, h0, h1]
    have hsc := scratch (o := 24) h6 hS square_le (by native_decide) p6
    exact ⟨p6, Readable.keep hg h6.kept, external h6 hS square_le p6 hgs, hsc.1, hsc.2⟩
  simp only [b4_length, b4Length] at pc6
  refine call_then pc6 hsq pre6 fun s7 pc7 q ↦ ?_
  have hd7 := q.2.1
  rw [Changes, h0] at hd7
  have h7 := h6.afterCall hS square_le hd7 q.2.2 (fun p hp ↦ (slots_bounds p hp).2)
    (fun _ hp ↦ Or.inl (Or.inr hp)) (fun o r hr j hj hp ↦ offData hS hg hgs
      (by have := (slots_bounds (o, r) hr).2; omega) hp rfl)
  have vg7 := q.1 (st m0 i).2 (h1 ▸ vpow6)
  rw [h0] at vg7
  have va7 : EWAt s7.data.dmem (out m0) (st m0 (i+1)).1 := by
    refine bytesAt_congr vout6 fun j hj ↦ hd7 _ (fun hq ↦ hq.elim ?_ ?_)
    · rw [NativeRustcVm.length_ewBytes] at hj
      exact not_inRange_of_apart hog ho.2 hg.2 hj
    · intro ht
      rw [NativeRustcVm.length_ewBytes] at hj
      exact Field.data_offStack hS ho.2 hos (inRange_add ho.2 hj) (call_range h6 hS square_le ht)
  refine exec_at (placed hp b5_in_code (by native_decide)) run_b5 (Env.wf_nil _) pc7 (match_nil _)
    fun s8 hm8 pc8 ↦ ?_
  have hd : s8.data.dmem = s7.data.dmem := hm8.dmem_eq (Env.wf_nil _) rfl
  have h8 : Fr m0 s8.data := by
    have hb := h7.body.of_block (match_nil _) hm8 (Env.wf_nil _) rfl (by native_decide)
    exact ⟨hb.sp, hb.frame, hb.regs, fun p hp ↦ by rw [hd]; exact h7.same p hp, hb.kept⟩
  have x21 : s7.data.regs.X21.toBitVec = BitVec.ofNat 64 (24 * (len m0 - i)) :=
    (congrArg UInt64.toBitVec ((q.2.2.1 .X21 rfl).trans ((Match.reg_eq (r := .X21) hm5 hm6 rfl rfl).trans
      ((keep5 .X21 (by simp)).trans (Match.reg_eq hm hm2 rfl rfl))))).trans h.x21
  simp only [PcOk] at pc8
  sym_simp at pc8
  have br := pc_ne pc8
  have hn : (src m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hs.1.2
  have heq : s7.data.regs.X21.toBitVec = 24#64 ↔ i+1 = len m0 := by
    rw [x21]
    exact last_count hi (by omega)
  by_cases hlast : i+1 = len m0
  · have pc' := br.2 (heq.mpr hlast)
    simp only [b5_length, b5Length] at pc'
    exact Eventually.mono (finish hp hS pc' h8 (by rw [hd, ← hlast]; exact va7)
      (by rw [hd, ← hlast, st_succ m0 hi]; exact vg7)) fun _ hq ↦ Or.inl hq
  · refine .done _ (Or.inr ⟨(br.1 (fun he ↦ hlast (heq.mp he))).trans
      (hp.label (j := b2Offset) label_2_at), h8, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · have hq : s7.data.regs.X22.toBitVec = _ :=
        (congrArg UInt64.toBitVec ((q.2.2.1 .X22 rfl).trans ((Match.reg_eq (r := .X22) hm5 hm6 rfl rfl).trans
          (keep5 .X22 (by simp))))).trans x22
      exact (hm8.regs .X1 _ rfl).trans hq
    · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X19) (match_nil _) hm8 rfl rfl).trans
        (q.2.2.1 .X19 rfl))).trans ((hm6.regs .X19 _ rfl).trans (BitVec.add_zero _))
    · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X20) (match_nil _) hm8 rfl rfl).trans
        (q.2.2.1 .X20 rfl))).trans ((hm6.regs .X20 _ rfl).trans (BitVec.add_zero _))
    · have he := hm8.regs .X21 _ rfl
      sym_simp at he
      change (s8.data.regs.getXReg .X21).toBitVec = s7.data.regs.X21.toBitVec - 24#64 at he
      change (s8.data.regs.getXReg .X21).toBitVec = _
      rw [he, x21]
      have hn' : 24 * (len m0 - i) = 24 * (len m0 - (i+1)) + 24 := by omega
      rw [hn', BitVec.ofNat_add, BitVec.add_sub_cancel]
    · rw [hd]; exact va7
    · rw [hd, st_succ m0 hi]; exact vg7

public theorem indexMleFrom_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost) :
    Spec (Labels.label entryLabel) IndexMleFromPre IndexMleFromPost := by
  intro m0 hpre
  obtain ⟨hS, hs, ho, hos, hg, hgs, hog, hps, hpg⟩ := id hpre
  rw [hp.label (j := b0Offset) entry_at]
  have wf0 := wf_one ho.1 ho.2
  have hm0 : Match (Env.ofMachine m0 [(out m0, 24)]) startS m0 :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (placed hp b0_in_code (by native_decide)) run_b0 wf0 rfl hm0 fun s0 hm0' pc0 ↦ ?_
  have hsame := same_of_region0 hm0' wf0 (by native_decide)
  have hkeep := hm0'.kept wf0
  have hsp := Match.sp_eq hm0 hm0' rfl
  have hr (r : XReg) (h : r ≠ .X8) : s0.data.regs.getXReg r = m0.regs.getXReg r := by
    cases r
    case X0 => exact UInt64.toBitVec_inj.mp ((hm0'.regs .X0 _ rfl).trans (BitVec.add_zero _))
    case X8 => exact False.elim (h rfl)
    all_goals exact Match.reg_eq hm0 hm0' rfl rfl
  have hv : EWAt s0.data.dmem (out m0) 1 := by
    have q := ewWrite (r := 0) (o := 0) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) hm0' rfl
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have q' : EWAt s0.data.dmem (atOff (out m0) 0) 1 := q
    simpa only [atOff, add_ofNat_zero] using q'
  have hg0 : EWAt s0.data.dmem (power m0) (ewOf m0.dmem (power m0)) :=
    bytesAt_congr (NativeRustcVm.ewAt_of_mapped hg.1) fun j hj ↦
      hsame _ (not_inRange_of_apart (Or.symm hog) hg.2 ho.2 (by
        rw [NativeRustcVm.length_ewBytes] at hj; exact hj))
  simp only [PcOk] at pc0
  sym_simp at pc0
  change s0.pc = (if (m0.regs.X3.toBitVec == 0#64) = true then _ else _) at pc0
  by_cases hz : len m0 = 0
  · have he : m0.regs.X3.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hz
    rw [ite_eq_left (beq_iff_eq.mpr he)] at pc0
    have pc := pc0.trans (hp.label (j := b7Offset) label_4_at)
    refine exec_at (placed hp b7_in_code (by native_decide)) run_b7 (Env.wf_nil _) pc (match_nil _)
      fun s7 hm7 pc7 ↦ .done _ ?_
    have hd : s7.data.dmem = s0.data.dmem := hm7.dmem_eq (Env.wf_nil _) rfl
    have he (r : XReg) : s7.data.regs.getXReg r = s0.data.regs.getXReg r :=
      Match.reg_eq (v := .reg r) (match_nil _) hm7 (by cases r <;> rfl) (by cases r <;> rfl)
    have hret : s7.data.regs.X30 = m0.regs.X30 := (he .X30).trans (hr .X30 (by native_decide))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [PcOk, retOf, hret] using pc7
    · rw [hd, model, hz]; exact hv
    · change EWAt s7.data.dmem (power m0) (EW.sqIter (len m0) (ewOf m0.dmem (power m0)))
      rw [hd, hz]; exact hg0
    · intro p hp; rw [hd]; exact hsame p (fun hq ↦ hp (Or.inl hq))
    · exact ⟨fun r hs ↦ (he r).trans (hr r (by intro h; subst r; contradiction)),
        (Match.sp_eq (match_nil _) hm7 rfl).trans hsp, fun p hp ↦ by rw [hd]; exact hkeep p hp⟩
  · have hn : m0.regs.X3.toBitVec ≠ 0#64 := fun he ↦ hz (congrArg BitVec.toNat he)
    rw [ite_eq_right (fun he ↦ hn (beq_iff_eq.mp he))] at pc0
    simp only [b0_length, b0Length] at pc0
    have hS0 : StackOk s0.data indexMleFromStack := by
      unfold StackOk
      rw [hsp]
      exact ⟨hS.1, hS.2.1, fun j hj ↦ hkeep _ (hS.2.2 _ hj)⟩
    obtain ⟨wf1, hm1⟩ := entry_match hS0 frame_le rfl
    refine exec_at (placed hp b1_in_code (by native_decide)) run_b1 wf1 pc0 hm1 fun s1 hm1' pc1 ↦ ?_
    simp only [PcOk, b1_length, b1Length] at pc1
    have hb : Body s0.data 96 indexMleFromStack slots 0 0 s1.data :=
      Body.of_entry hS0 frame_le hm1' rfl (by native_decide) (by native_decide) (by native_decide)
    have hstack : stackBelow s0.data indexMleFromStack = stackBelow m0 indexMleFromStack := by
      unfold stackBelow; rw [hsp]
    have hf : Fr m0 s1.data := by
      refine ⟨?_, ?_, fun r h hn' ↦ (hb.regs r h hn').trans (hr r (by intro h; subst r; contradiction)),
        ?_, fun p hp ↦ hb.kept _ (hkeep _ hp)⟩
      rotate_left 2
      · intro p hp
        have hno : ¬InRange (stackBelow s0.data indexMleFromStack) indexMleFromStack p :=
          fun hq ↦ hp (Or.inr (hstack ▸ hq))
        exact (hb.same p (by simpa only [InRange, Nat.not_lt_zero, false_or] using hno)).trans
          (hsame p (fun hq ↦ hp (Or.inl (Or.inl hq))))
      · simpa only [hsp, fb, stackBelow] using hb.sp
      · intro p hp
        have hne : p.2 ≠ .X8 := by
          have : ∀ q ∈ slots, q.2 ≠ .X8 := by native_decide
          exact this p hp
        simpa only [hsp, fb, stackBelow, hr p.2 hne] using hb.frame p hp
    have after1 {a : BitVec 64} {x : EW} (ha : Readable m0 a 24) (ho : OffStack m0 a 24 indexMleFromStack)
        (hv : EWAt s0.data.dmem a x) : EWAt s1.data.dmem a x := by
      apply Field.ewAt_keep hv hb.same
      intro p hp hq
      exact hq.elim (by simp [InRange]) (fun hq ↦ Field.data_offStack hS ha.2 ho hp (hstack ▸ hq))
    have hI : Inv m0 0 s1.data := by
      refine ⟨hf, Nat.pos_of_ne_zero hz, ?_, ?_, ?_, ?_, after1 ho hos hv, after1 hg hgs hg0⟩
      · have he := hm1'.regs .X1 _ rfl
        change (s1.data.regs.getXReg .X1).toBitVec = (s0.data.regs.getXReg .X2).toBitVec at he
        change (s1.data.regs.getXReg .X1).toBitVec = _
        simp only [atOff, Nat.mul_zero, add_ofNat_zero]
        exact he.trans (congrArg UInt64.toBitVec (hr .X2 (by native_decide)))
      · exact (hm1'.regs .X19 _ rfl).trans (congrArg UInt64.toBitVec (hr .X1 (by native_decide)))
      · exact (hm1'.regs .X20 _ rfl).trans (congrArg UInt64.toBitVec (hr .X0 (by native_decide)))
      · have he := hm1'.regs .X21 _ rfl
        simp only [Sym.eval] at he
        rw [lsl3] at he
        simp only [BinOp.apply, UnOp.apply, shiftW, low_W64, ext_W64, Env.ofMachine_regs,
          hr .X3 (by native_decide)] at he
        change (s1.data.regs.getXReg .X21).toBitVec = _
        rw [he]
        congr 1
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, UInt64.toNat_toBitVec, Nat.sub_zero, Nat.shiftLeft_eq]
        have hn : (src m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hs.1.2
        change 8 * ((len m0 + (len m0 * 2) % 2 ^ 64) % 2 ^ 64) = 24 * len m0
        omega
    refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, len m0 - i = n ∧ Inv m0 i s.data)
      (fun n s ⟨hc, i, hn', hi⟩ ↦ ?_) ⟨pc1, 0, rfl, hI⟩
    exact Eventually.mono (step hp hmul hsq hpre hc hi) fun _ hq ↦ hq.elim Or.inl fun ⟨hc', hi'⟩ ↦
      Or.inr ⟨len m0 - (i+1), by have := hi'.lt; omega, hc', i+1, rfl, hi'⟩

end NativeRustcVmArm.Arrays.IndexMleFrom
