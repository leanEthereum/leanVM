module

public import NativeRustcVmX64.Field.EWSqIter.Exec
public import NativeRustcVmX64.Field.PtrFrame
public import NativeRustcVmX64.Field.W32
public import Bridge.NativeRustcVmX64.Code.Vm.EWSquare.Names
public meta import NativeRustcVmX64.Field.Call
public meta import NativeRustcVmX64.Spec.Field

namespace NativeRustcVmX64.Field.EWSqIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EWSqIter
open NativeRustcVm (EWAt ewOf ewAt_iff ewAt_of_mapped ewOf_of_ewAt)
open NativeVm.Model (EW)

private abbrev slots : List (Reg64 × Nat) := [(.r15, 56), (.r14, 48), (.r12, 40), (.rbx, 32)]
private abbrev used : List Reg64 := slots.map Prod.fst
private abbrev input (m0 : MachineData) := reg m0 .rdx
private abbrev output (m0 : MachineData) := reg m0 .rdi
private abbrev work (m0 : MachineData) := stackBelow m0 64 + 8#64
private abbrev answer (m0 : MachineData) := EW.sqIter (reg m0 .rsi).toNat (ewOf m0.dmem (input m0))

-- The scratch argument is mutable. Refresh its memory baseline at each loop iteration while
-- retaining the original register values and remembering the allowed modifications separately.
private abbrev anchor (m0 m : MachineData) : MachineData := { m0 with dmem := m.dmem }
private abbrev localFrame (m0 m : MachineData) (o : Nat) := Live (anchor m0 m) m 64 ewSqIterStack o used slots
private abbrev changed (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (input m0) 24 p ∨ InRange (stackBelow m0 ewSqIterStack) ewSqIterStack p

private structure Cursor (m0 m : MachineData) (o : Nat) : Prop where
  frame : localFrame m0 m o
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (changed m0)
  rbx : reg m .rbx = output m0
  r14 : reg m .r14 = input m0

private theorem Cursor.geo {m0 m : MachineData} {o : Nat} (h : Cursor m0 m o)
    (g : Geo m0 64 ewSqIterStack) : Geo (anchor m0 m) 64 ewSqIterStack :=
  ⟨⟨g.ok.1, g.ok.2.1, fun i hi ↦ h.kept _ (g.ok.2.2 i hi)⟩, g.le, g.f8⟩

private theorem Cursor.updated {m0 m m' : MachineData} {o o' : Nat} (h : Cursor m0 m o)
    (hs : SameOutside m.dmem m'.dmem (changed m0)) (hk : Kept m.dmem m'.dmem)
    (hsp : rspOf m' = stackBelow m0 64 + BitVec.ofNat 64 o')
    (hreg : ∀ r, calleeSaved r = true → r ∉ used → reg m' r = reg m r)
    (hout : reg m' .rbx = reg m .rbx) (hin : reg m' .r14 = reg m .r14)
    (hslot : ∀ i, 32 ≤ i → i < 64 → m'.dmem.get? (stackBelow m0 64 + BitVec.ofNat 64 i) =
      m.dmem.get? (stackBelow m0 64 + BitVec.ofNat 64 i)) : Cursor m0 m' o' := by
  refine ⟨⟨⟨hsp, fun r hr hn ↦ (hreg r hr hn).trans (h.frame.1.regs r hr hn), fun _ _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun _ h ↦ h⟩, fun s hs' ↦ ?_⟩, fun p h' ↦ hk _ (h.kept p h'),
    fun p hp ↦ (hs p hp).trans (h.same p hp), hout.trans h.rbx, hin.trans h.r14⟩
  obtain ⟨h8, h64, hv⟩ := h.frame.2 s hs'
  have h32 : s.2 ≥ 32 := by
    change s ∈ [(.r15, 56), (.r14, 48), (.r12, 40), (.rbx, 32)] at hs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with h | h | h | h <;> rw [h] <;> native_decide
  refine ⟨h8, h64, fun i hi ↦ ?_⟩
  simp only [List.length_map, List.length_range] at hi
  change m'.dmem.get? (stackBelow m0 64 + BitVec.ofNat 64 s.2 + BitVec.ofNat 64 i) = _
  rw [addr_add, hslot _ (by omega) (by omega), ← addr_add]
  exact hv i (by simp [hi])

private theorem currentArg {m0 m : MachineData} {o : Nat} (h : Cursor m0 m o)
    {p : BitVec 64} (hp : EWArgOk m0 p ewSqIterStack) : EWArgOk (anchor m0 m) p ewSqIterStack :=
  ⟨fun i hi ↦ h.kept _ (hp.1 i hi), hp.2⟩

private theorem offFrame {m0 : MachineData} (g : Geo m0 64 ewSqIterStack) {p : BitVec 64}
    (hp : EWArgOk m0 p ewSqIterStack) {i : Nat} (hi : i < 72) :
    ¬ InRange p 24 (stackBelow m0 64 + BitVec.ofNat 64 i) := by
  have ha := arg_apart g hp
  rw [inRange_iff hp.2.1, g.addr hi]
  unfold Apart at ha
  rw [g.base] at ha
  omega

private theorem argOutside {a b : BitVec 64} (ha : NoWrap a 24) (hb : NoWrap b 24)
    (hap : Apart a 24 b 24) {i : Nat} (hi : i < 24) : ¬ InRange b 24 (a + BitVec.ofNat 64 i) := by
  have h : a.toNat + 24 ≤ 2 ^ 64 := ha
  rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega)]
  unfold Apart at hap
  omega

private theorem storesIn [Labels] {E : Env} {S : SState} {m : MachineData} {a : BitVec 64}
    (hm : Match E S m) (wf : E.WF) (hbase : E.regions[1]? = some (a, 24))
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) :
    SameOutside E.mem0 m.dmem (InRange a 24) := by
  intro p hp
  apply hm.get?_mem0 wf
  rintro ⟨w, hw', b, sz, hb, h1, h2⟩
  obtain ⟨hr, hn⟩ := hw w hw'
  rw [hr, hbase] at hb
  cases hb
  apply hp
  rw [inRange_iff (wf.noWrap _ _ _ hbase)]
  omega

private theorem squareBelow {m0 m : MachineData} (g : Geo (anchor m0 m) 64 ewSqIterStack)
    (f : localFrame m0 m 0) : (stackBelow m ewSquareStack).toNat = (rspOf m0).toNat - 112 := by
  have hN : 112 ≤ (rspOf m0).toNat := g.sp
  have hSP : (rspOf m).toNat = (rspOf m0).toNat - 64 := f.1.sp_toNat g (o := 0) (by native_decide)
  rw [stackBelow_toNat' (by change 48 ≤ (rspOf m).toNat; omega), hSP]
  change (rspOf m0).toNat - 64 - 48 = _
  omega

private theorem tempOk {m0 m : MachineData} (g : Geo (anchor m0 m) 64 ewSqIterStack)
    (f : localFrame m0 m 0) : EWArgOk m (work m0) ewSquareStack := by
  have hN : 112 ≤ (rspOf m0).toNat := g.sp
  have ht : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := g.top
  have hA : (work m0).toNat = (rspOf m0).toNat - 64 + 8 := g.addr (i := 8) (by native_decide)
  have hB := squareBelow g f
  refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · apply g.mapped
    · change (rspOf m0).toNat - 112 ≤ (work m0 + BitVec.ofNat 64 i).toNat
      rw [toNat_add_ofNat _ _ (by rw [hA]; omega), hA]
      omega
    · change (work m0 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8
      rw [toNat_add_ofNat _ _ (by rw [hA]; omega), hA]
      omega
  · show (work m0).toNat + 24 ≤ 2 ^ 64
    omega
  · unfold Apart
    rw [hA, hB]
    right
    change (rspOf m0).toNat - 112 + (48 + 8) ≤ (rspOf m0).toNat - 64 + 8
    omega

private theorem inputCallOk {m0 m : MachineData} (g : Geo (anchor m0 m) 64 ewSqIterStack)
    (f : localFrame m0 m 0) (hi : EWArgOk (anchor m0 m) (input m0) ewSqIterStack) :
    EWArgOk m (input m0) ewSquareStack := by
  refine ⟨hi.1, hi.2.1, ?_⟩
  have hB := squareBelow g f
  have hap := hi.2.2
  unfold Apart at hap ⊢
  rw [hB, g.below] at *
  change (input m0).toNat + 24 ≤ (rspOf m0).toNat - 112 ∨
    (rspOf m0).toNat - 112 + (48 + 8) ≤ (input m0).toNat
  change (input m0).toNat + 24 ≤ (rspOf m0).toNat - 112 ∨
    (rspOf m0).toNat - 112 + (112 + 8) ≤ (input m0).toNat at hap
  omega

private theorem Cursor.frameStep {m0 m m' : MachineData} {o o' : Nat} (h : Cursor m0 m o)
    (f : Live (anchor m0 m) m' 64 ewSqIterStack o' used slots)
    (hbx : reg m' .rbx = output m0) (h14 : reg m' .r14 = input m0) : Cursor m0 m' o' :=
  ⟨⟨⟨f.1.sp, f.1.regs, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ h⟩, f.2⟩,
    fun p hp ↦ f.1.kept _ (h.kept p hp),
    fun _ hp ↦ (f.1.same _ (fun h' ↦ hp (Or.inr h'))).trans (h.same _ hp), hbx, h14⟩

private theorem callRanges {m0 m : MachineData} (g : Geo (anchor m0 m) 64 ewSqIterStack)
    (f : localFrame m0 m 0) {p : BitVec 64}
    (h : InRange (work m0) 24 p ∨ InRange (stackBelow m ewSquareStack) ewSquareStack p) :
    InRange (stackBelow m0 ewSqIterStack) ewSqIterStack p ∧ p.toNat < (stackBelow m0 64).toNat + 32 := by
  have hs : 112 ≤ (rspOf m0).toNat := g.sp
  have ht : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := g.top
  have hb : (stackBelow m0 64).toNat = (rspOf m0).toNat - 64 := g.base
  have hw : (work m0).toNat = (rspOf m0).toNat - 64 + 8 := g.addr (i := 8) (by native_decide)
  have hc := squareBelow g f
  change InRange (stackBelow (anchor m0 m) ewSqIterStack) ewSqIterStack p ∧ _
  rw [inRange_N g, hb]
  change ((rspOf m0).toNat - 112 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat) ∧ _
  rcases h with hp | hp
  · rw [inRange_iff (by rw [hw]; omega), hw] at hp
    omega
  · have h48 : ewSquareStack = 48 := rfl
    rw [inRange_iff (by rw [hc, h48]; omega), hc, h48] at hp
    omega

private theorem cursorAfterSquare {m0 m m' : MachineData} (g : Geo m0 64 ewSqIterStack)
    (h : Cursor m0 m 0) (hsp : rspOf m' = rspOf m + 8#64)
    (hs : SameOutside m.dmem m'.dmem (fun p ↦
      InRange (work m0) 24 p ∨ InRange (stackBelow m ewSquareStack) ewSquareStack p))
    (hsv : Saved m m') : Cursor m0 m' 8 := by
  have hgeo := h.geo g
  refine h.updated (fun p hp ↦ hs _ (fun h' ↦ hp (Or.inr (callRanges hgeo h.frame h').1)))
    hsv.2 ?_ (fun r hr _ ↦ hsv.1 r hr) (hsv.1 .rbx rfl) (hsv.1 .r14 rfl) ?_
  · have hr : rspOf m = stackBelow m0 64 := h.frame.1.sp.trans (BitVec.add_zero _)
    rw [hsp, hr]
  · intro i hl hu
    apply hs _
    intro hb
    have hc := (callRanges hgeo h.frame hb).2
    rw [g.base, g.addr (by omega)] at hc
    omega

private abbrev Post (m0 : MachineData) (st : MachineState) :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EWSqIterPost m0 st.data

section
variable [Host] {k : Nat}

private theorem hb (hp : Placed code k) {ds : List Directive} {j : Nat} (h : ds.IsInfixAt code j)
    (hne : ds ≠ []) : ds.IsInfixAt Host.prog (k + j) := h.trans hp.1 hne

private theorem finish (hp : Placed code k) {m0 : MachineData} {st : MachineState}
    (g : Geo m0 64 ewSqIterStack) (pre : EWSqIterPre m0) (h : Cursor m0 st.data 8)
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (hv : EWAt st.data.dmem (input m0) (answer m0)) :
    Eventually (step1 Host.exe) (Post m0) st := by
  obtain ⟨_, ho, hi, hap⟩ := pre
  let d := st.data
  let A := anchor m0 d
  let E := ptrEnv A d 64 [(output m0, 24), (input m0, 24)] [] (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  have ga := h.geo g
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨ga.okF.2.2, frame_noWrap ga.okF⟩, ⟨(currentArg h ho).1, ho.2.1⟩,
      ⟨(currentArg h hi).1, hi.2.1⟩, trivial⟩ ?_
    refine List.pairwise_cons.mpr ⟨fun p hp ↦ ?_, List.pairwise_pair.mpr hap⟩
    rcases List.mem_cons.mp hp with he | hp
    · subst p
      exact arg_apart g ho
    · have he := List.mem_singleton.mp hp
      subst p
      exact arg_apart g hi
  have hm0 : Match E returnS d := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨h.frame.1.sp, by change reg d .rbx = output m0 + 0#64; rw [BitVec.add_zero]; exact h.rbx,
      by change reg d .r14 = input m0 + 0#64; rw [BitVec.add_zero]; exact h.r14, trivial⟩
    trivial trivial trivial
  refine exec_at (hb hp b4_in_code (List.cons_ne_nil _ _)) run_b4 hwf nofun hpc hm0 fun res hm hc ↦ ?_
  obtain ⟨hr, hs, hso, hsv⟩ := h.frame.finishIn ga hwf hm hc rfl (by native_decide) (by native_decide)
  have keepInput := storesIn hm hwf (rfl : E.regions[1]? = some (output m0, 24)) (by native_decide)
  have hret : retOf A = retOf m0 := retOf_eq rfl fun j hj ↦ by
    change d.dmem.get? _ = _
    apply h.same _
    intro hp'
    rcases hp' with hin | hst
    · have hnot := offFrame g hi (i := 64 + j) (by omega)
      rw [frame_add] at hnot
      exact hnot hin
    · rw [inRange_N g, toNat_add_ofNat _ _ (by have := g.top; omega)] at hst
      omega
  have source := loadEW (E := E) (r := 2) hv
  refine .done _ ⟨hr.trans hret, hs, ewAt_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have hw := storeWord (r := 1) (o := 0) (v := .load 2 0 8) hm rfl (by native_decide)
      (by native_decide) source.1
    change NativeRustcVm.WordAt res.data.dmem (output m0 + 0#64) (answer m0).c0 at hw
    rwa [BitVec.add_zero] at hw
  · exact storeWord (r := 1) (o := 8) (v := .load 2 8 8) hm rfl (by native_decide)
      (by native_decide) source.2.1
  · exact storeWord (r := 1) (o := 16) (v := .load 2 16 8) hm rfl (by native_decide)
      (by native_decide) source.2.2
  · intro j hj
    have h24 : j < 24 := by simpa only [NativeRustcVm.length_ewBytes] using hj
    rw [keepInput _ (argOutside hi.2.1 ho.2.1 hap.symm h24)]
    exact hv j hj
  · intro p hn
    exact (hso p (fun hc' ↦ hn (hc'.imp_right Or.inr))).trans (h.same p (fun hc' ↦ hn (Or.inr hc')))
  · exact ⟨hsv.1, fun p hp' ↦ hsv.2 _ (h.kept p hp')⟩

private structure Inv (m0 : MachineData) (k n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b2Offset)
  body : Cursor m0 st.data 8
  tmp : reg st.data .r12 = work m0
  count : (reg st.data .r15).toNat = n
  pos : 0 < n
  target : EW.sqIter n (ewOf st.data.dmem (input m0)) = answer m0

private theorem step (hp : Placed code k)
    (hsquare : Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost)
    {m0 : MachineData} (g : Geo m0 64 ewSqIterStack) (pre : EWSqIterPre m0)
    {n : Nat} {st : MachineState} (I : Inv m0 k n st) :
    Eventually (step1 Host.exe) (fun t ↦ Post m0 t ∨ Inv m0 k (n - 1) t) st := by
  let d := st.data
  let A := anchor m0 d
  let E := ptrEnv A d 64 [] [] (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have ga := I.body.geo g
  have wf : E.WF := ga.wf I.body.frame.1.kept
  have hm0 : Match E callS d := match_ofMachine ⟨rfl, trivial⟩
    ⟨I.body.frame.1.sp, I.tmp, trivial⟩ trivial trivial trivial
  refine exec_at (hb hp b2_in_code (List.cons_ne_nil _ _)) run_b2 wf (fun _ _ ↦ rfl)
    I.pc hm0 fun c hm hc ↦ ?_
  have fc : Live A c.data 64 ewSqIterStack 0 used slots := I.body.frame.frameBlock ga hm wf.toWFRo
    (L := 8) rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have C := I.body.frameStep fc
    ((hm.regs .rbx _ rfl).trans I.body.rbx) ((hm.regs .r14 _ rfl).trans I.body.r14)
  have ptrTmp : reg c.data .rdi = work m0 := hm.regs .rdi _ rfl
  have ptrIn : reg c.data .rsi = input m0 := (hm.regs .rsi _ rfl).trans I.body.r14
  have hcount : (reg c.data .r15).toNat = n := (congrArg BitVec.toNat (hm.regs .r15 _ rfl)).trans I.count
  have gC := C.geo g
  have hP : EWSquarePre c.data := by
    refine ⟨C.frame.1.stackOk gC (by native_decide), ?_, ?_⟩
    · rw [ptrTmp]
      exact tempOk gC C.frame
    · rw [ptrIn]
      exact inputCallOk gC C.frame (currentArg C pre.2.2.1)
  refine call_then hc hsquare hP fun t pc3 hsp hq ↦ ?_
  obtain ⟨hTemp, hSo, hSv⟩ := hq
  rw [ptrTmp] at hSo
  rw [ptrTmp, ptrIn] at hTemp
  let x := ewOf d.dmem (input m0)
  have hTemp' : EWAt t.data.dmem (work m0) x.square := by
    have hr : ewOf c.data.dmem (input m0) = x := arg_ewOf ga (currentArg I.body pre.2.2.1) fc.1.same
    rwa [hr] at hTemp
  have D := cursorAfterSquare g C hsp hSo hSv
  have ct : (reg t.data .r15).toNat = n := (congrArg BitVec.toNat (hSv.1 .r15 rfl)).trans hcount
  have tt : reg t.data .r12 = work m0 := (hSv.1 .r12 rfl).trans (hm.regs .r12 _ rfl)
  rw [Nat.add_assoc, b2_next] at pc3
  let B := anchor m0 t.data
  let E3 := ptrEnv B t.data 64 [(input m0, 24)] [] (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have gd := D.geo g
  have w3 : E3.WF := ptr_wf_one gd D.frame.1.kept (currentArg D pre.2.2.1)
  have m3 : Match E3 copyBackS t.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨D.frame.1.sp, by change reg t.data .r14 = input m0 + 0#64; rw [BitVec.add_zero]; exact D.r14,
      trivial⟩ trivial trivial trivial
  refine exec_at (hb hp b3_in_code (List.cons_ne_nil _ _)) run_b3 w3 nofun pc3 m3 fun s hs hpc ↦ ?_
  have keep := storesIn hs w3 (rfl : E3.regions[1]? = some (input m0, 24)) (by native_decide)
  have H : Cursor m0 s.data 8 := D.updated (fun _ hn ↦ keep _ (fun h' ↦ hn (Or.inl h')))
    (hs.kept w3) (hs.regs .rsp _ rfl)
    (fun r hr hn ↦ hs.regs r _ (keepsExcept_reg (by native_decide) hr hn))
    (hs.regs .rbx _ rfl) ((hs.regs .r14 _ (show _ = some (.ptr 1 0) by rfl)).trans
      (show input m0 + 0#64 = reg t.data .r14 by rw [BitVec.add_zero, D.r14]))
    (fun _ _ hu ↦ keep _ (offFrame g pre.2.2.1 (by omega)))
  obtain ⟨hx0, hx1, hx2⟩ := ewAt_iff.mp hTemp'
  have v0 : E3.load 0 8 8 = x.square.c0.toBitVec := loadWord hx0
  have v1 : E3.load 0 16 8 = x.square.c1.toBitVec := by
    apply loadWord
    change NativeRustcVm.WordAt t.data.dmem (stackBelow m0 64 + (8#64 + 8#64)) x.square.c1
    rw [← BitVec.add_assoc]
    exact hx1
  have v2 : E3.load 0 24 8 = x.square.c2.toBitVec := by
    apply loadWord
    change NativeRustcVm.WordAt t.data.dmem (stackBelow m0 64 + (8#64 + 16#64)) x.square.c2
    rw [← BitVec.add_assoc]
    exact hx2
  have newX : EWAt s.data.dmem (input m0) x.square := by
    refine ewAt_iff.mpr ⟨?_, ?_, ?_⟩
    · have hw := storeWord (r := 1) (o := 0) (v := .load 0 8 8) hs rfl (by native_decide) (by native_decide) v0
      change NativeRustcVm.WordAt s.data.dmem (input m0 + 0#64) x.square.c0 at hw
      rwa [BitVec.add_zero] at hw
    · exact storeWord (r := 1) (o := 8) (v := .load 0 16 8) hs rfl (by native_decide) (by native_decide) v1
    · exact storeWord (r := 1) (o := 16) (v := .load 0 24 8) hs rfl (by native_decide) (by native_decide) v2
  have hdec : (reg s.data .r15).toNat = n - 1 := by
    rw [show reg s.data .r15 = _ from hs.regs .r15 _ rfl]
    change (BinOp.apply .sub .W64 (reg t.data .r15) (BitVec.ofNat 64 1)).toNat = _
    rw [sub64_toNat (by rw [ct]; have := I.pos; omega), ct]
  have hval : EW.sqIter (n - 1) x.square = answer m0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt I.pos)
    exact I.target
  simp only [PcOk] at hpc
  have hcond : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0))).eval E3 =
      !decide (n = 1) := by
    simp only [SBool.eval, Sym.eval, eq64_zero]
    change (!decide ((BinOp.apply .sub .W64 (reg t.data .r15) 1#64).toNat = 0)) = _
    rw [sub64_toNat (show 1 ≤ (reg t.data .r15).toNat by rw [ct]; have := I.pos; omega), ct]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have := I.pos
    omega
  rw [hcond] at hpc
  by_cases hn : n = 1
  · simp only [hn, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_assoc, b3_next] at hpc
    have hv : x.square = answer m0 := by simpa only [hn, Nat.sub_self, EW.sqIter] using hval
    exact Eventually.mono (finish hp g pre H hpc (hv ▸ newX)) (fun _ h ↦ Or.inl h)
  · simp only [hn, decide_false, Bool.not_false, ite_true] at hpc
    refine .done _ (Or.inr ⟨hpc.trans (hp.label label_2_at), H,
      (hs.regs .r12 _ rfl).trans tt, hdec, by have := I.pos; omega, ?_⟩)
    rwa [ewOf_of_ewAt newX]

/-- **`EW::sq_iter` squares the by-value input in its caller-provided temporary,
then copies the result to the return slot.** -/
public theorem ewSqIter_spec (hp : Placed code k)
    (hsquare : Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost) :
    Spec (Labels.label NativeRustcVmX64.Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost := by
  intro m0 pre
  let n := (reg m0 .rsi).toNat
  have g : Geo m0 64 ewSqIterStack := ⟨pre.1, by native_decide, by decide⟩
  rw [show Labels.label NativeRustcVmX64.Vm.EWSqIter.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  let E := ptrEnv m0 m0 64 [] [] (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have wf : E.WF := frame_wf g.okF fun _ h ↦ h
  have hM : Match E (frameS 64) m0 := match_frame
  refine exec_then (hb hp b0_in_code (List.cons_ne_nil _ _)) run_b0 wf nofun hM fun d hm hpc ↦ ?_
  have L : Live m0 d.data 64 ewSqIterStack 8 used slots := Live.start g hm wf.toWFRo rfl
    (by native_decide) (by native_decide) (by native_decide)
  have C : Cursor m0 d.data 8 :=
    ⟨⟨⟨L.1.sp, L.1.regs, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ h⟩, L.2⟩,
      L.1.kept, fun p hp' ↦ L.1.same _ (fun h' ↦ hp' (Or.inr h')),
      hm.regs .rbx _ rfl, hm.regs .r14 _ rfl⟩
  have Hx : ewOf d.data.dmem (input m0) = ewOf m0.dmem (input m0) :=
    arg_ewOf g pre.2.2.1 L.1.same
  simp only [PcOk] at hpc
  have hTest : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E =
      decide (n = 0) := by
    simp only [SBool.eval, Sym.eval, and_self_apply, eq64_zero]
    rfl
  rw [hTest] at hpc
  by_cases hn : n = 0
  · simp only [hn, decide_true, ite_true] at hpc
    have hv := ewAt_of_mapped (currentArg C pre.2.2.1).1
    rw [Hx] at hv
    have he : answer m0 = ewOf m0.dmem (input m0) := by
      change EW.sqIter n _ = _
      rw [hn]
      rfl
    exact finish hp g pre C (hpc.trans (hp.label label_3_at)) (he ▸ hv)
  · simp only [hn, decide_false, Bool.false_eq_true, ite_false, Nat.add_assoc, b0_next] at hpc
    let B := anchor m0 d.data
    let E1 := ptrEnv B d.data 64 [] [] (Host.addrOf (k + b1Offset + b1.length)).toBitVec
    have gd := C.geo g
    have w1 : E1.WF := gd.wf C.frame.1.kept
    refine exec_at (hb hp b1_in_code (List.cons_ne_nil _ _)) run_b1 w1 nofun hpc
      (match_mid C.frame.1) fun s hs hpc1 ↦ ?_
    have CS : Live B s.data 64 ewSqIterStack 8 used slots := C.frame.frameBlock gd hs w1.toWFRo
      (L := 8) rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    have T := C.frameStep CS ((hs.regs .rbx _ rfl).trans C.rbx) ((hs.regs .r14 _ rfl).trans C.r14)
    simp only [PcOk, Nat.add_assoc, b1_next] at hpc1
    have hI : Inv m0 k n s := by
      refine ⟨hpc1, T, hs.regs .r12 _ rfl, ?_, Nat.pos_of_ne_zero hn, ?_⟩
      · exact (congrArg BitVec.toNat (hs.regs .r15 _ rfl)).trans (congrArg BitVec.toNat (hm.regs .rsi _ rfl))
      · rw [arg_ewOf gd (currentArg C pre.2.2.1) CS.1.same, Hx]
    exact Sym.loop (fun μ t ↦ ∃ j, μ = j ∧ Inv m0 k j t)
      (fun _ _ ⟨j, hμ, hi⟩ ↦ Eventually.mono (step hp hsquare g pre hi) fun _ h ↦
        h.imp_right fun h' ↦ ⟨j - 1, by have := hi.pos; omega, j - 1, rfl, h'⟩)
      ⟨n, rfl, hI⟩

end

end NativeRustcVmX64.Field.EWSqIter