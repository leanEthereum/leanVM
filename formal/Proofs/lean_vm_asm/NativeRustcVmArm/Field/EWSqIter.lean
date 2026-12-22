module

public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWSqIter.Names
public import NativeRustcVmArm.Field.EWSqIter.Exec
public import NativeRustcVmArm.Field.EWMem
public import NativeRustcVmArm.Field.W32
public meta import NativeRustcVmArm.Field.Call
public meta import NativeRustcVmArm.Spec.Field

/-! # `EW::sq_iter` on AArch64: square to a scratch word, then copy it to the argument -/

namespace NativeRustcVmArm.Field.EWSqIter

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWSqIter
open NativeVm.Model (EW)
open NativeRustcVm (EWAt ewOf)

private def slots : List (XReg × Nat) := [(.X30, 32), (.X21, 40), (.X20, 48), (.X19, 56)]
private def used : List XReg := [.X19, .X20, .X21]
private abbrev Geometry (m : MachineData) := Geo m 64 ewSqIterStack
private abbrev arg (m : MachineData) := m.regs.X2.toBitVec
private abbrev out (m : MachineData) := m.regs.X0.toBitVec
private abbrev scratch (m : MachineData) := stackBelow m 64 + 8#64
private abbrev Post (m : MachineData) (st : MachineState) := st.pc = retOf m ∧ EWSqIterPost m st.data

private structure Body (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = stackBelow m0 64
  regs : ∀ r, calleeSaved r = true → r ∉ used → m.regs.getXReg r = m0.regs.getXReg r
  slots : Slots m0 m 64 slots
  same : Changes m0 m ewSqIterStack (arg m0) 24
  kept : Kept m0.dmem m.dmem
  dest : m.regs.X19.toBitVec = out m0
  src : m.regs.X20.toBitVec = arg m0

private abbrev rebase (m0 m : MachineData) := { m0 with dmem := m.dmem }

private theorem Body.geo {m0 m : MachineData} (h : Body m0 m) (g : Geometry m0) :
    Geometry (rebase m0 m) :=
  ⟨⟨g.ok.1, g.ok.2.1, fun i hi => h.kept _ (g.ok.2.2 i hi)⟩, g.f16, g.le⟩

private theorem Body.fr {m0 m : MachineData} (h : Body m0 m) :
    Fr (rebase m0 m) m 64 ewSqIterStack used m :=
  ⟨h.sp, h.regs, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩

/-- A block or callee that leaves the saved slots alone retains their contents. -/
private theorem slots_keep {m0 m m' : MachineData} (h : Slots m0 m 64 slots)
    (hs : ∀ i, 32 ≤ i → i < 64 → m'.dmem.get? (stackBelow m0 64 + BitVec.ofNat 64 i) =
      m.dmem.get? (stackBelow m0 64 + BitVec.ofNat 64 i)) : Slots m0 m' 64 slots := by
  have hmin : ∀ p ∈ slots, 32 ≤ p.2 := by native_decide
  intro p hp
  obtain ⟨hle, h⟩ := h p hp
  refine ⟨hle, fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  have hp := hmin p hp
  rw [addr_add, hs _ (by omega) (by omega), ← addr_add]
  exact h i (by simp [hi])

private theorem blockReg [Labels] {m m' : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)}
    (h : Match (Env.ofMachine m rs) S m') {r r' : XReg} (hr : S.reg r = some (.reg r')) :
    (m'.regs.getXReg r).toBitVec = (m.regs.getXReg r').toBitVec := h.regs r _ hr

private theorem blockPtr [Labels] {m0 m m' : MachineData} {p : BitVec 64} {S : SState}
    (h : Match (dataEnv m0 m 64 p 24) S m') {r : XReg} (hr : S.reg r = some (.ptr 1 0)) :
    (m'.regs.getXReg r).toBitVec = p := by
  have h := h.regs r _ hr
  change (m'.regs.getXReg r).toBitVec = p + 0#64 at h
  rwa [BitVec.add_zero] at h

private theorem arg_mem {m0 m : MachineData} (h : Body m0 m) (hp : EWSqIterPre m0) :
    Readable m (arg m0) 24 := Readable.keep hp.2.2.2.1 h.kept

section
variable [Host] {k : Nat}

private theorem hb (hp : Placed code k) {b : List Directive} {i : Nat}
    (h : b.IsInfixAt code i) (hne : b ≠ []) : b.IsInfixAt Host.prog (k + i) := h.trans hp.1 hne

private theorem finish (hp : Placed code k) {m0 m : MachineData} {x : EW}
    (hpre : EWSqIterPre m0) (g : Geometry m0) (h : Body m0 m) (hx : EWAt m.dmem (arg m0) x)
    (hres : x = EW.sqIter m0.regs.X1.toNat (ewOf m0.dmem (arg m0))) :
    Eventually (step1 Host.exe) (Post m0) ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have hbk := hb hp b4_in_code (by native_decide)
  rw [← List.take_append_drop 3 b4] at hbk
  obtain ⟨hread, hwrite⟩ := hbk.append
  have ga := h.geo g
  refine block_data (r := .X20) ga h.fr (arg_mem h hpre) (frameApart ga hpre.2.2.2.2) h.src
    hread run_b4a rfl (by native_decide) rfl fun st1 hm1 pc1 hf1 => ?_
  have w0 : st1.data.regs.X8.toBitVec = x.c0.toBitVec :=
    (hm1.regs .X8 _ rfl).trans (load_word (by simpa using hx.limb0))
  have w1 : st1.data.regs.X9.toBitVec = x.c1.toBitVec :=
    (hm1.regs .X9 _ rfl).trans (load_word hx.limb1)
  have w2 : st1.data.regs.X10.toBitVec = x.c2.toBitVec :=
    (hm1.regs .X10 _ rfl).trans (load_word hx.limb2)
  have hout : st1.data.regs.X19.toBitVec = out m0 := (blockReg hm1 (r := .X19) (r' := .X19) rfl).trans h.dest
  obtain ⟨m1, p1⟩ := st1
  change p1 = Host.addrOf (k + b4Offset + (b4.take 3).length) at pc1
  subst p1
  refine Eventually.mono (epilogue_data (r := .X19) ga hf1 h.slots
    (Readable.keep (Readable.keep hpre.2.1 h.kept) hf1.kept) (frameApart ga hpre.2.2.1) hout
    hwrite run_b4b rfl (by native_decide) (by native_decide)) fun st ⟨hret, hsame, hsv, hm⟩ =>
    ⟨hret, ?_, ?_, ⟨hsv.1, hsv.2.1, fun p hp => hsv.2.2 p (h.kept p hp)⟩⟩
  · intro a ha
    rw [← NativeRustcVm.ewOf_of_ewAt ha, ← hres]
    apply NativeRustcVm.ewAt_iff.mpr
    have h0 := wordAt_write hm (r := 1) (o := 0) (v := .reg .X8) rfl (by native_decide) (by native_decide)
    have h1 := wordAt_write hm (r := 1) (o := 8) (v := .reg .X9) rfl (by native_decide) (by native_decide)
    have h2 := wordAt_write hm (r := 1) (o := 16) (v := .reg .X10) rfl (by native_decide) (by native_decide)
    change (m1.regs.getXReg .X8).toBitVec = x.c0.toBitVec at w0
    change (m1.regs.getXReg .X9).toBitVec = x.c1.toBitVec at w1
    change (m1.regs.getXReg .X10).toBitVec = x.c2.toBitVec at w2
    simp only [Sym.eval, Env.ofMachine_regs, BitVec.add_zero, w0, w1, w2, UInt64.ofBitVec_toBitVec] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · intro p hp
    exact (hsame p (fun hc => hp (hc.elim Or.inl (fun h => Or.inr (Or.inr h))))).trans
      (h.same p (fun hc => hp (Or.inr hc)))

private abbrev SquareSpec := Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost

/-- The subroutine's stack is below the iterator's frame. Its output is the frame's scratch,
strictly below the saved slots. -/
private theorem square_call {m0 m : MachineData} {env : Env} {st : MachineState} {pc : Int64}
    (g : Geometry m0) (hpre : EWSqIterPre m0) (h : Body m0 m)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWSquare.entryLabel) pc st) (hs : SquareSpec)
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 64)
    (ha0 : st.data.regs.X0.toBitVec = scratch m0) (ha1 : st.data.regs.X1.toBitVec = arg m0)
    (hm : st.data.dmem = m.dmem) (h19 : st.data.regs.X19.toBitVec = out m0)
    (h20 : st.data.regs.X20.toBitVec = arg m0)
    (hreg : ∀ r, calleeSaved r = true → r ∉ used → st.data.regs.getXReg r = m0.regs.getXReg r)
    {x : EW} (hx : EWAt m.dmem (arg m0) x) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = pc → Body m0 st'.data → EWAt st'.data.dmem (scratch m0) x.square →
      Saved st.data st'.data → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have gb := h.geo g
  have hb : Fr (rebase m0 m) m 64 ewSqIterStack used st.data :=
    ⟨hsp, hreg, fun _ _ => by rw [hm], fun _ _ => by rw [hm], fun p hp => by rwa [hm]⟩
  have hok := hb.stackOk gb (S := ewSquareStack) (by native_decide)
  have hbase : stackBelow st.data ewSquareStack = stackBelow m0 ewSqIterStack := by
    change st.data.regs.SP.toBitVec - 32#64 = m0.regs.SP.toBitVec - 96#64
    rw [hsp]
    change m0.regs.SP.toBitVec - 64#64 - 32#64 = _
    bv_omega
  have hn := noWrap_stackBelow g.ok
  have hfn := (g.frame_wf (fun _ h => h)).noWrap 0 (stackBelow m0 64) 64 rfl
  have hsc : NoWrap (scratch m0) 24 := NativeRustcVm.NoWrap.sub hfn (by native_decide)
  have fNat : (stackBelow m0 64).toNat = m0.regs.SP.toNat - 64 := g.base_toNat
  have scNat : (scratch m0).toNat = m0.regs.SP.toNat - 64 + 8 := by
    change (stackBelow m0 64 + BitVec.ofNat 64 8).toNat = _
    rw [add_ofNat_toNat (by omega), fNat]
  have stackNat : (stackBelow m0 ewSqIterStack).toNat = m0.regs.SP.toNat - 96 := g.below_toNat
  have hspNat : 96 ≤ m0.regs.SP.toNat := g.sp_toNat
  have hpre' : EWSquarePre st.data := by
    refine ⟨hok, ?_, ?_, ?_, ?_⟩
    · rw [ha0]
      refine ⟨fun i hi => ?_, hsc⟩
      rw [hm]
      apply h.kept
      have hsc' : (scratch m0).toNat + 24 ≤ 2 ^ 64 := hsc
      have ht := add_ofNat_toNat (a := scratch m0) (i := i) (by omega)
      refine g.mapped ?_ ?_
      · change m0.regs.SP.toNat - 96 ≤ (scratch m0 + BitVec.ofNat 64 i).toNat
        rw [ht, scNat]
        omega
      · rw [ht, scNat]
        omega
    · rw [ha0]
      change Apart (scratch m0) 24 (stackBelow st.data ewSquareStack) ewSquareStack
      rw [hbase]
      right
      change (stackBelow m0 ewSqIterStack).toNat + 32 ≤ (scratch m0).toNat
      omega
    · rw [ha1]
      exact ⟨fun i hi => hm ▸ (arg_mem h hpre).1 i hi, (arg_mem h hpre).2⟩
    · rw [ha1]
      change Apart (arg m0) 24 (stackBelow st.data ewSquareStack) ewSquareStack
      rw [hbase]
      have ha := hpre.2.2.2.2
      change (arg m0).toNat + 24 ≤ (stackBelow m0 ewSqIterStack).toNat ∨
        (stackBelow m0 ewSqIterStack).toNat + 96 ≤ (arg m0).toNat at ha
      change (arg m0).toNat + 24 ≤ (stackBelow m0 ewSqIterStack).toNat ∨
        (stackBelow m0 ewSqIterStack).toNat + 32 ≤ (arg m0).toNat
      omega
  refine call_then hpc hs hpre' fun st' pc' hq => cont st' pc' ?_ ?_ hq.2.2
  · have hs : SameOutside st.data.dmem st'.data.dmem (fun p => InRange (scratch m0) 24 p ∨
        InRange (stackBelow m0 ewSqIterStack) ewSquareStack p) := by
      simpa only [Changes, ha0, hbase] using hq.2.1
    have hbelow {p : BitVec 64} (hp : InRange (stackBelow m0 ewSqIterStack) ewSquareStack p) :
        p.toNat < (stackBelow m0 64).toNat := by
      rw [NativeRustcVmArm.inRange_iff, NativeRustcVm.inRange_iff (NativeRustcVm.NoWrap.mono hn (by native_decide)), stackNat] at hp
      rw [fNat]
      change m0.regs.SP.toNat - 96 ≤ p.toNat ∧ p.toNat < m0.regs.SP.toNat - 96 + 32 at hp
      omega
    have hsv := hq.2.2
    refine ⟨(congrArg UInt64.toBitVec hsv.2.1).trans hsp, fun r hr hu => (hsv.1 r hr).trans (hreg r hr hu),
      slots_keep h.slots (fun i hlo hhi => ?_), fun p hp => ?_, fun p hp => hsv.2.2 p (by rw [hm]; exact h.kept p hp),
      (congrArg UInt64.toBitVec (hsv.1 .X19 rfl)).trans h19, (congrArg UInt64.toBitVec (hsv.1 .X20 rfl)).trans h20⟩
    · rw [hs _ (fun hc => ?_), hm]
      have ht := add_ofNat_toNat (a := stackBelow m0 64) (i := i) (by omega)
      rcases hc with hc | hc
      · rw [NativeRustcVmArm.inRange_iff, NativeRustcVm.inRange_iff hsc, scNat, ht, fNat] at hc
        omega
      · have hb := hbelow hc
        rw [ht, fNat] at hb
        omega
    · rw [hs p (fun hc => ?_), hm, h.same p hp]
      apply hp
      right
      rcases hc with hc | hc
      · rw [NativeRustcVmArm.inRange_iff, NativeRustcVm.inRange_iff hsc, scNat] at hc
        rw [NativeRustcVmArm.inRange_iff, NativeRustcVm.inRange_iff hn, stackNat]
        change m0.regs.SP.toNat - 96 ≤ p.toNat ∧ p.toNat < m0.regs.SP.toNat - 96 + 96
        omega
      · exact NativeRustcVm.InRange.mono hc (NativeRustcVm.NoWrap.mono hn (by native_decide)) hn
          (Nat.le_refl _) (Nat.add_le_add_left (by decide : 32 ≤ 96) _)
  · rw [← ha0]
    exact hq.1 x (by rw [ha1, hm]; exact hx)

private structure Inv (m0 : MachineData) (k j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b2Offset)
  pos : 0 < j
  frame : Body m0 st.data
  count : st.data.regs.X21.toNat = j
  value : ∃ x, EWAt st.data.dmem (arg m0) x ∧
    EW.sqIter j x = EW.sqIter m0.regs.X1.toNat (ewOf m0.dmem (arg m0))

omit [Host] in
private theorem copy_writes {S : SState} {x : Exit}
    (h : exec b3 (init [(64, true), (24, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]) = some (S, x)) :
    ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by
  rw [run_b3] at h
  cases h
  native_decide

private theorem step (hp : Placed code k) {m0 : MachineData} (hpre : EWSqIterPre m0)
    (g : Geometry m0) (hs : SquareSpec) {j : Nat} {st : MachineState} (hi : Inv m0 k j st) :
    Eventually (step1 Host.exe) (fun st' => Post m0 st' ∨ Inv m0 k (j - 1) st') st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨hpc, hj, h, hcount, x, hx, hv⟩ := hi
  simp only at hpc h hcount hx
  subst pc
  refine exec_then (hb hp b2_in_code (by native_decide)) run_b2 (Env.wf_nil m) (match_nil m)
    fun st1 hm1 pc1 => ?_
  have hsp := (hm1.sp.trans h.sp : st1.data.regs.SP.toBitVec = stackBelow m0 64)
  have h0 : st1.data.regs.X0.toBitVec = scratch m0 := by
    have he := hm1.regs .X0 (.bin .add .W64 .sp (.lit 8)) rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
    change (st1.data.regs.getXReg .X0).toBitVec = m.regs.SP.toBitVec + 8#64 at he
    rw [h.sp] at he
    exact he
  have h1 : st1.data.regs.X1.toBitVec = arg m0 := (blockReg hm1 (r := .X1) (r' := .X20) rfl).trans h.src
  have h19 := (blockReg hm1 (r := .X19) (r' := .X19) rfl).trans h.dest
  have h20 := (blockReg hm1 (r := .X20) (r' := .X20) rfl).trans h.src
  have hc1 : st1.data.regs.X21 = m.regs.X21 := UInt64.toBitVec_inj.mp (blockReg hm1 (r := .X21) (r' := .X21) rfl)
  refine square_call g hpre h pc1 hs hsp h0 h1 (hm1.dmem_eq (Env.wf_nil m) rfl) h19 h20
    (fun r hr hu => (UInt64.toBitVec_inj.mp (hm1.regs r _ (keepsExcept_reg (by native_decide) hr hu))).trans (h.regs r hr hu))
    hx fun st2 pc2 h2 hx2 hsv => ?_
  have hc2 : st2.data.regs.X21.toNat = j := by
    change (st2.data.regs.getXReg .X21).toNat = j
    rw [hsv.1 .X21 rfl]
    change st1.data.regs.X21.toNat = j
    rwa [hc1]
  obtain ⟨m2, pct2⟩ := st2
  simp only [Nat.add_assoc, b2_next] at pc2
  subst pct2
  have hr := arg_mem h2 hpre
  have hwf := dataEnv_wf g h2.kept hr (frameApart g hpre.2.2.2.2)
  have hmatch := match_data (n := 24) (r := .X20) (o := 0) g (by simpa using h2.sp) h2.src
  refine exec_then (hb hp b3_in_code (by native_decide)) run_b3 hwf hmatch fun st3 hm3 pc3 => ?_
  have hs : SameOutside m2.dmem st3.data.dmem (InRange (arg m0) 24) := by
    intro p hp
    refine hm3.get?_mem0 hwf fun ⟨w, hw, b, n, hb, h1, h2⟩ => hp ?_
    obtain ⟨he, hlen⟩ := copy_writes run_b3 _ hw
    rw [he] at hb
    cases hb
    exact (NativeRustcVm.inRange_iff hr.2).mpr ⟨by omega, by omega⟩
  have h3 : Body m0 st3.data := by
    refine ⟨?_, fun r hr hu => ?_, slots_keep h2.slots (fun i hlo hhi => ?_),
      fun p hp => (hs p (fun hin => hp (Or.inl hin))).trans (h2.same p hp),
      fun p hp => hm3.kept hwf p (h2.kept p hp),
      (blockReg hm3 (r := .X19) (r' := .X19) rfl).trans h2.dest, blockPtr hm3 (r := .X20) rfl⟩
    · have hsp := hm3.sp
      change st3.data.regs.SP.toBitVec = stackBelow m0 64 + 0#64 at hsp
      rwa [BitVec.add_zero] at hsp
    · exact (UInt64.toBitVec_inj.mp (hm3.regs r _ (keepsExcept_reg (by native_decide) hr hu))).trans (h2.regs r hr hu)
    · refine hs _ fun hp => data_offStack g.ok hr.2 hpre.2.2.2.2 hp ?_
      change NativeRustcVm.InRange (stackBelow m0 ewSqIterStack) ewSqIterStack _
      rw [NativeRustcVm.inRange_iff (noWrap_stackBelow g.ok), g.below_toNat]
      have hsp : 96 ≤ m0.regs.SP.toNat := g.sp_toNat
      have hBelow : (stackBelow m0 64).toNat = m0.regs.SP.toNat - 64 := g.base_toNat
      have := m0.regs.SP.toNat_lt
      rw [add_ofNat_toNat (by omega), hBelow]
      change m0.regs.SP.toNat - 96 ≤ m0.regs.SP.toNat - 64 + i ∧
        m0.regs.SP.toNat - 64 + i < m0.regs.SP.toNat - 96 + 96
      omega
  have h3val : EWAt st3.data.dmem (arg m0) x.square := by
    have w0 := wordAt_write hm3 (r := 1) (o := 0) (v := .load 0 8 8) rfl (by native_decide) (by native_decide)
    have w1 := wordAt_write hm3 (r := 1) (o := 8) (v := .load 0 16 8) rfl (by native_decide) (by native_decide)
    have w2 := wordAt_write hm3 (r := 1) (o := 16) (v := .load 0 24 8) rfl (by native_decide) (by native_decide)
    have e0 := load_word (env := dataEnv m0 m2 64 (arg m0) 24) (r := 0) hx2.limb0
    have e1 := load_word (env := dataEnv m0 m2 64 (arg m0) 24) (r := 0) (o := 16)
      (by
        change NativeRustcVm.WordAt m2.dmem (stackBelow m0 64 + BitVec.ofNat 64 (8 + 8)) x.square.c1
        rw [← NativeRustcVm.addr_add_add]
        exact hx2.limb1)
    have e2 := load_word (env := dataEnv m0 m2 64 (arg m0) 24) (r := 0) (o := 24)
      (by
        change NativeRustcVm.WordAt m2.dmem (stackBelow m0 64 + BitVec.ofNat 64 (8 + 16)) x.square.c2
        rw [← NativeRustcVm.addr_add_add]
        exact hx2.limb2)
    simp only [Sym.eval, BitVec.add_zero, e0, e1, e2, UInt64.ofBitVec_toBitVec] at w0 w1 w2
    exact NativeRustcVm.ewAt_iff.mpr ⟨w0, w1, w2⟩
  have nextValue : EW.sqIter (j - 1) x.square = EW.sqIter m0.regs.X1.toNat (ewOf m0.dmem (arg m0)) := by
    rw [← hv]
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rfl
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eq64_lit _ 1 (by native_decide)] at pc3
  change st3.pc = (if !decide (m2.regs.X21.toNat = 1) = true then Labels.label label_2 else _) at pc3
  rw [show m2.regs.X21.toNat = j from hc2] at pc3
  by_cases he : j = 1
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_assoc, b3_next] at pc3
    obtain ⟨m3, pct3⟩ := st3
    change pct3 = Host.addrOf (k + b4Offset) at pc3
    subst pct3
    exact Eventually.mono (finish hp hpre g h3 h3val (by simpa [he, EW.sqIter] using nextValue)) fun _ h => Or.inl h
  · simp only [he, decide_false] at pc3
    have hnext : st3.data.regs.X21.toNat = j - 1 := by
      change (st3.data.regs.getXReg .X21).toBitVec.toNat = _
      rw [hm3.regs .X21 _ rfl]
      change (BinOp.apply .sub .W64 m2.regs.X21.toBitVec (BitVec.ofNat 64 1)).toNat = _
      rw [sub64_toNat]
      · exact congrArg (· - 1) hc2
      · change 1 ≤ m2.regs.X21.toNat
        rw [show m2.regs.X21.toNat = j from hc2]
        exact hj
    exact .done _ (Or.inr ⟨pc3.trans (hp.label label_2_at), by omega, h3, hnext, x.square, h3val, nextValue⟩)

/-- `EW::sq_iter` squares the argument in place and copies it to the return slot. -/
public theorem ewSqIter_spec (hp : Placed code k)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost) :
    Spec (Labels.label NativeRustcVmArm.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost := by
  intro m0 hpre
  have g : Geometry m0 := ⟨hpre.1, rfl, by decide⟩
  have harg := ewAt_readable hpre.2.2.2.1
  rw [show Labels.label NativeRustcVmArm.Vm.EWSqIter.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine prologue (used := used) (slots := slots) g (hb hp b0_in_code (by native_decide)) run_b0 rfl
    (by native_decide) (by native_decide) (by native_decide) fun st0 hm0 pc0 f0 sl0 => ?_
  have b : Body m0 st0.data := ⟨f0.sp, f0.regs, sl0, fun p hp => f0.same p (fun hs => hp (Or.inr hs)),
    f0.kept, hm0.regs .X19 _ rfl, hm0.regs .X20 _ rfl⟩
  have harg0 := ewAt_keep harg f0.same (fun _ hp => data_offStack g.ok hpre.2.2.2.1.2 hpre.2.2.2.2 hp)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eq64_lit _ 0 (by native_decide)] at pc0
  change st0.pc = (if decide (m0.regs.X1.toNat = 0) = true then Labels.label label_3 else _) at pc0
  obtain ⟨m, pc⟩ := st0
  by_cases hz : m0.regs.X1.toNat = 0
  · simp only [hz, decide_true, ite_true, hp.label label_3_at] at pc0
    subst pc
    exact finish hp hpre g b harg0 (by rw [hz]; rfl)
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false, Nat.add_assoc, b0_next] at pc0
    subst pc
    refine block b.fr (hb hp b1_in_code (by native_decide)) run_b1 rfl rfl (by native_decide) fun st1 hm1 pc1 hf1 => ?_
    have hmem : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil m) rfl
    have hcount : st1.data.regs.X21.toNat = m0.regs.X1.toNat := by
      have he := (blockReg hm1 (r := .X21) (r' := .X1) rfl).trans (hm0.regs .X1 _ rfl)
      exact congrArg BitVec.toNat he
    have hB : Body m0 st1.data := ⟨hf1.sp, hf1.regs, slots_keep b.slots (fun _ _ _ => by rw [hmem]),
      fun p hp => by rw [hmem]; exact b.same p hp, fun p hp => by rw [hmem]; exact b.kept p hp,
      (blockReg hm1 (r := .X19) (r' := .X19) rfl).trans b.dest,
      (blockReg hm1 (r := .X20) (r' := .X20) rfl).trans b.src⟩
    refine Sym.loop (Inv m0 k) (fun n st hi => Eventually.mono (step hp hpre g hs hi)
      (fun st' h => h.imp_right fun h' => ⟨n - 1, by have := hi.pos; omega, h'⟩))
      (n := m0.regs.X1.toNat) ?_
    exact ⟨by simpa only [PcOk, Nat.add_assoc, b1_next] using pc1, Nat.pos_of_ne_zero hz, hB,
      hcount, _, by rw [hmem]; exact harg0, rfl⟩

end
end NativeRustcVmArm.Field.EWSqIter
