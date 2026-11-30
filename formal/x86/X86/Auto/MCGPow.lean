module

public import X86.Auto.MCGPowWalks
public import X86.Auto.Leaf
public import X86.Pilot.LayoutBuildGpFam
public meta import X86.Auto.MCGPowWalks
public meta import X86.Sym

/-!
# `map_collect` for `g_powers` by the pool-wrapper template

`map_collect(n, |i| F64(g_pow(i as u32)))`: the `Vec` of `n` words, word `i` `g_pow(i as u32)`, from the task's
program theorem (`New_call_390ccfe5`, `GPowersTask`), `malloc`'s contract and `dispatch`'s as a parameter
(`DispSpecX D X`: `DispatchSpecI` on one thread, `DispatchSpec` for the multithreaded statement). The task family is
`LayoutBuild.gpF` (stack 152, the closure's word and `g_pow`'s tables read, slots `s..e` written).
-/

namespace X86.Auto.MCGPow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Stable_parallel_map_collect_b9b798d7 X86.Pilot
  X86.Pilot.DispatchKit
open X86.Pilot.LayoutBuild (gpF GpD gpTasks gpJoin gpRo)
open X86.End (dispatchLabel stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {k D : Nat} {m : MachineData}

/-- `dispatch`'s window below the frame: its own `D` bytes and the task's 152. -/
abbrev cw (D : Nat) : Nat := D + 152

/-- `g_pow`'s tables. -/
def tabs : List (BitVec 64 × Nat) := [(GPow.loT, 524288), (GPow.hiT, 524288), (GPow.mT, 8)]

/-- **The entry**: the frame and the header (`MCWin`), `n ≤ 2^32`, `g_pow`'s tables read-only, the task's code below
`2^32` (`movl $call, %esi`). -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  w : MCWin 32 (cw D) m
  n32 : nIn m ≤ 2 ^ 32
  ro : ROk 32 (cw D) m tabs
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lab : (Labels.label X86.Code.F.New_call_390ccfe5.sym).toBitVec.toNat < 2 ^ 32

/-- Slot `i` holds `g_pow(i as u32)`. -/
def R (m : MachineData) (i : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  word d a = GPowersTask.gpowE m (i % 2 ^ 32)

/-- **The return**: the `Vec` of `n` words, word `i` `g_pow(i as u32)`. -/
abbrev Post (D : Nat) : MachineData → MachineData → Prop := MCPost 8 8 32 (cw D) R

/-- Back from `malloc`: `n` the count, the block fresh at the entry. -/
def InvA (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = reg m .rsi ∧ 0 < nIn m ∧ g 19 ≠ 0 ∧ NoWrap (g 19) (8 * nIn m) ∧ Mapped d.dmem (g 19) (8 * nIn m) ∧
    Apart (g 19) (8 * nIn m) base size ∧ ∀ i < 8 * nIn m, m.dmem.get? (g 19 + BitVec.ofNat 64 i) = none

/-- Back from `dispatch`: the header's capacity and pointer, the buffer, its slots. -/
def InvD (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = reg m .rsi ∧ word d.dmem (outOf m) = reg m .rsi ∧ (nIn m = 0 → ptrOf m d.dmem = 8#64) ∧
    (0 < nIn m → Fresh m.dmem d.dmem (ptrOf m d.dmem) (8 * nIn m)) ∧
    ∀ i < nIn m, R m i d.dmem (ptrOf m d.dmem + BitVec.ofNat 64 (8 * i))

/-! ## `dispatch`'s family at its entry -/

omit [AllocModel] in
theorem tab_mem : (GPow.loT, 524288) ∈ tabs ∧ (GPow.hiT, 524288) ∈ tabs ∧ (GPow.mT, 8) ∈ tabs := by
  simp [tabs]

/-- A byte of `g_pow`'s tables is data memory at the entry. -/
theorem tab_some (hpre : Pre D m) {p : BitVec 64}
    (h : InRange GPow.loT 524288 p ∨ InRange GPow.hiT 524288 p ∨ InRange GPow.mT 8 p) : (m.dmem.get? p).isSome := by
  obtain ⟨t1, t2, t3⟩ := tab_mem
  rcases h with h | h | h
  · exact mapped_at (hpre.ro.map _ t1) (hpre.ro.nw _ t1) h
  · exact mapped_at (hpre.ro.map _ t2) (hpre.ro.nw _ t2) h
  · exact mapped_at (hpre.ro.map _ t3) (hpre.ro.nw _ t3) h

/-- The buffer at `dispatch`'s entry: none for `n = 0`, else `8 n` bytes fresh at the entry, apart from the
registry, data memory. -/
def Buf (m d : MachineData) (G : BitVec 64) : Prop :=
  nIn m = 0 ∨ (NoWrap G (8 * nIn m) ∧ Mapped d.dmem G (8 * nIn m) ∧ Apart G (8 * nIn m) base size ∧
    ∀ i < 8 * nIn m, m.dmem.get? (G + BitVec.ofNat 64 i) = none)

omit [XHost] in
/-- A byte of the buffer is not data memory at the entry. -/
theorem Buf.none {d : MachineData} {G p : BitVec 64} (hb : Buf m d G) (hp : InRange G (8 * nIn m) p) :
    m.dmem.get? p = none ∧ ¬ InRange base size p := by
  rcases hb with h0 | ⟨hnw, -, hg, hf⟩
  · rw [h0] at hp
    exact absurd hp (by unfold InRange; omega)
  · have h' := (inRange_iff hnw).mp hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
    exact ⟨hf i hi, fun h => not_in_apart hnw base_nw hg hp h⟩

/-- **What `dispatch`'s entry knows** (`GpD`), from the contract and the leaf's registers and task word. -/
theorem gpd_at (hpre : Pre D m) {d : MachineData} (hE : DispEntry 32 (cw D) m d) {G : BitVec 64}
    (hn : reg d .rdi = reg m .rsi) (hdx : reg d .rdx = rspOf d + 8#64) (hG : word d.dmem (rspOf d + 8#64) = G)
    (hsi : reg d .rsi = (Labels.label X86.Code.F.New_call_390ccfe5.sym).toBitVec) (hb : Buf m d G) :
    GpD d G (nIn m) := by
  obtain ⟨t1, t2, t3⟩ := tab_mem
  obtain ⟨fm, fn, -⟩ := frame_at hpre.w hE (o := 8) (n := 8) (by omega) (by omega)
  have hdat : dataOf d = rspOf d + 8#64 := hdx
  refine ⟨by rw [hdat]; exact hG, by unfold nOf nIn; rw [hn], hpre.n32, by rw [hdat]; exact fm,
    by rw [hdat]; exact fn, (hpre.ro.map _ t1).of_kept hE.kept, hpre.ro.nw _ t1, (hpre.ro.map _ t2).of_kept hE.kept,
    hpre.ro.nw _ t2, fun i hi => ?_, hpre.ro.nw _ t3, hpre.lh, ?_, ?_, fun p hp hro => ?_, ?_⟩
  · rw [ROk.same hpre.w hpre.ro hE t3 (DispatchKit.inRange_self (hpre.ro.nw _ t3) (by simpa [GPow.mBytes] using hi))]
    exact hpre.mAt i hi
  · rcases hb with h0 | ⟨-, hm, -, -⟩
    · rw [h0]; exact fun _ h => absurd h (by omega)
    · exact hm
  · rcases hb with h0 | ⟨hnw, -, -, -⟩
    · rw [h0]; unfold NoWrap; exact Nat.le_of_lt (by simpa using G.isLt)
    · exact hnw
  · have hn' := (hb.none hp).1
    rcases hro with h | h
    · rw [hdat] at h
      have := hpre.w.mapped (.inl ((frame_at hpre.w hE (o := 8) (n := 8) (by omega) (by omega)).2.2 p h))
      rw [hn'] at this
      cases this
    · have := tab_some hpre h
      rw [hn'] at this
      cases this
  · show Int64.ofBitVec (reg d .rsi) = _
    rw [hsi]
    rfl

omit [AllocModel] in
/-- Range `0..n`'s outputs are the buffer's `8 n` bytes. -/
theorem out0 {d : MachineData} {G : BitVec 64} (hD : GpD d G (nIn m)) {p : BitVec 64} :
    gpF.out d 0 (nOf d) p ↔ InRange G (8 * nIn m) p := by
  show nOf d ≤ nOf d ∧ InRange (word d.dmem (dataOf d) + BitVec.ofNat 64 (8 * 0)) (8 * (nOf d - 0)) p ↔ _
  rw [hD.clo, hD.nn, Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_refl _, h⟩⟩

/-- **`dispatch`'s precondition's caller part** over `gpF`: the window apart from the closure's word, the tables
and the buffer; the slots' tiling; the tasks from `New_call_390ccfe5`'s theorem. -/
theorem preF_at (hpre : Pre D m) {d : MachineData} (hE : DispEntry 32 (cw D) m d) {G : BitVec 64}
    (hD : GpD d G (nIn m)) (hb : Buf m d G) (hdat : dataOf d = rspOf d + 8#64)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    (hwin : ∀ a, InRange (stackWin (D + gpF.S) d) (D + gpF.S + 8) a →
      InOuter (allocO m 32 (cw D)) a ∨ InRange (rspOf d) 8 a) : PreF D gpF d := by
  obtain ⟨t1, t2, t3⟩ := tab_mem
  have hnw : NoWrap G (8 * nIn m) := by
    rcases hb with h0 | ⟨h, -⟩
    · rw [h0]; unfold NoWrap; exact Nat.le_of_lt (by simpa using G.isLt)
    · exact h
  have hout : ∀ s e p, gpF.out d s e p → InRange (G + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p := fun s e p h => by
    have h2 := h.2
    rwa [hD.clo] at h2
  have hsub : ∀ s e p, s < e → e ≤ nOf d → gpF.out d s e p → InRange G (8 * nIn m) p := fun s e p hs he h =>
    slots_sub hnw hs (hD.nn ▸ he) (hout s e p h)
  refine ⟨fun p hp hx => ?_, fun s e p hs he h => ⟨(out0 hD).mpr (hsub s e p hs he h), hD.oRo p (hsub s e p hs he h)⟩,
    fun s1 e1 s2 e2 p h1 h12 h2 he hp1 hp2 => slots_disj hnw h1 h12 h2 (hD.nn ▸ he) (hout _ _ _ hp1)
      (hout _ _ _ hp2), gpTasks ht hD⟩
  rcases hx with (hx | hx) | hx
  · -- the closure's word lies just above the return address's slot, the window below it
    obtain ⟨-, fn, -⟩ := frame_at hpre.w hE (o := 8) (n := 8) (by omega) (by omega)
    have hsp : stack + (D + 152) + 32 ≤ (rspOf m).toNat := hpre.w.win.sp
    unfold NoWrap at fn
    have hr : (rspOf d).toNat = (rspOf m).toNat - 32 := by rw [hE.rsp, toNat_below (by omega)]
    have hK : D + 152 ≤ (rspOf d).toNat := by omega
    have hp' : InRange (rspOf d - BitVec.ofNat 64 (D + 152)) (D + 152 + 8) p := hp
    rw [inRange_iff (by rw [toNat_below hK]; omega), toNat_below hK] at hp'
    rw [hdat, inRange_iff fn, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rcases win_in hpre.w hE (hwin p hp) with h | h
    · rcases hx with hx | hx | hx
      · exact not_in_apart (hpre.ro.nw _ t1) hpre.w.win.nw (hpre.ro.win _ t1) hx h
      · exact not_in_apart (hpre.ro.nw _ t2) hpre.w.win.nw (hpre.ro.win _ t2) hx h
      · exact not_in_apart (hpre.ro.nw _ t3) hpre.w.win.nw (hpre.ro.win _ t3) hx h
    · rcases hx with hx | hx | hx
      · exact not_in_apart (hpre.ro.nw _ t1) base_nw (hpre.ro.reg _ t1) hx h
      · exact not_in_apart (hpre.ro.nw _ t2) base_nw (hpre.ro.reg _ t2) hx h
      · exact not_in_apart (hpre.ro.nw _ t3) base_nw (hpre.ro.reg _ t3) hx h
  · have hb' := hb.none ((out0 hD).mp hx)
    rcases win_in hpre.w hE (hwin p hp) with h | h
    · have := hpre.w.mapped (.inl h)
      rw [hb'.1] at this
      cases this
    · exact hb'.2 h

/-- `g_pow` at `dispatch`'s entry as at the wrapper's: the tables are kept. -/
theorem gpow_same (hpre : Pre D m) {d : MachineData} (hE : DispEntry 32 (cw D) m d) {e : Nat} (he : e < 2 ^ 32) :
    GPowersTask.gpowE d e = GPowersTask.gpowE m e := by
  obtain ⟨t1, t2, -⟩ := tab_mem
  refine GPowersTask.gpowE_congr (fun i hi => word_congr fun j hj => ?_) (fun i hi => word_congr fun j hj => ?_) he
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ROk.same hpre.w hpre.ro hE t1 (DispatchKit.inRange_self (hpre.ro.nw _ t1) (by omega))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ROk.same hpre.w hpre.ro hE t2 (DispatchKit.inRange_self (hpre.ro.nw _ t2) (by omega))

/-- **Back from `dispatch`**: the header's capacity and pointer kept, the slots `g_pow`'s values, the buffer fresh. -/
theorem afterDisp (hpre : Pre D m) {d d' : MachineData} (hE : DispEntry 32 (cw D) m d) {G : BitVec 64}
    (hD : GpD d G (nIn m)) (hb : Buf m d G) (h0 : nIn m = 0 → G = 8#64)
    (hcap : word d.dmem (outOf m) = reg m .rsi) (hptr : ptrOf m d.dmem = G) (hq : DispatchKit.Post D gpF d d')
    {g : Nat → BitVec 64} (h18 : g 18 = reg m .rsi) : InvD m g d' := by
  have hof : ∀ p, gpF.out d 0 (nOf d) p → m.dmem.get? p = none := fun p h => (hb.none ((out0 hD).mp h)).1
  have hK : D + gpF.S ≤ stack + cw D := by show D + 152 ≤ stack + (D + 152); omega
  have hh := fun p (hp : InRange (outOf m) 24 p) => post_header hpre.w hE hK hof hq hp
  have hP : ptrOf m d'.dmem = G := by
    rw [← hptr]
    exact word_congr fun i hi => hh _ (inRange_off hpre.w.oNw (o := 8) (by omega))
  refine ⟨h18, ?_, fun hn => hP.trans (h0 hn), fun hn => ?_, fun i hi => ?_⟩
  · rw [← hcap]
    exact word_congr fun i hi => hh _ (DispatchKit.inRange_self hpre.w.oNw (by omega))
  · rcases hb with h | ⟨hnw, hmap, hg, hf⟩
    · omega
    · rw [hP]
      exact ⟨hnw, hf, hmap.of_kept hq.2.2.2.1, hg⟩
  · unfold R
    rw [hP, gpJoin hD hq.1 i hi, gpow_same hpre hE (Nat.mod_lt _ (by decide))]

/-! ## The steps -/

/-- What a contract's caller gives for `dispatch`'s entry condition, from what the wrapper's frame knows. -/
def XOk (D : Nat) (X : Family → MachineData → Prop) (m : MachineData) : Prop :=
  ∀ d G, DispEntry 32 (cw D) m d → GpD d G (nIn m) → Buf m d G → dataOf d = rspOf d + 8#64 → X gpF d

/-- **`dispatch` at a leaf** of the entry (`n = 0`) or of the cut with the buffer given back: `GpD`, `PreF`, `X`,
and on return `InvD`. -/
theorem dispLeaf (hpre : Pre D m) {X : Family → MachineData → Prop} (hd : DispSpecX D X)
    (hX : XOk D X m) (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    {J : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 32 (allocO m 32 (cw D) ++ J) A P g st) (hJ : J1 m J)
    (hrs : A.rs = [(17, 40), (5, 24)]) (hH : A.heap = []) {σ0 : List (Nat × Sym)} {S : SState}
    {cs : List (SBool × Bool)} (hok : callOkO σ0 32 [] [] A cD S [] = true)
    (hlim : (A.dirty ++ limOf S).all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hsi : S.reg .rsi = some (.un .trunc .W32 (.label X86.Code.F.New_call_390ccfe5.sym)))
    (hdx : S.reg .rdx = some (.ptr 0 8)) (hS0 : S.regions[0]? = some 40) (hS1 : S.regions[1]? = some 24)
    {G : BitVec 64} {nT : Sym} (hdi : S.reg .rdi = some nT) (hnT : nT.eval (A.envAt k g st.data) = reg m .rsi)
    (hG : (loadSym S.mem 0 8 8).eval (A.envAt k g st.data) = G)
    (hcap : (loadSym S.mem 1 0 8).eval (A.envAt k g st.data) = reg m .rsi)
    (hptr : (loadSym S.mem 1 8 8).eval (A.envAt k g st.data) = G)
    (hb : ∀ d : MachineData, Kept st.data.dmem d.dmem → Buf m d G) (h0 : nIn m = 0 → G = 8#64)
    (hJout : ∀ a, InRange G (8 * nIn m) a → InOuter J a)
    (h18 : ∀ d2, gCH σ0 [] [] A cD (relinE σ0 A.toCut cD.toCut S) (A.envAt k g st.data) d2 18 = reg m .rsi)
    {st1 : MachineState} (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call X86.End.dispatchLabel 25⟩ st1)
    (hfs : st1.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m J' ∧ At2H k m 32 (allocO m 32 (cw D) ++ J') cD (InvD m)
      (gCH σ0 [] [] A cD (relinE σ0 A.toCut cD.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  have hm := hl.1
  have hfc : frameCall A.toCut S 32 = true := by
    simp only [callOkO, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hr := hA.rsp_call hm hfc
  have hk := hA.kept.trans (hm.kept hA.wf)
  have hr0 : A.rs[0]? = some (17, 32 + 8) := by rw [hrs]; rfl
  have hr1 : A.rs[1]? = some (5, 24) := by rw [hrs]; rfl
  obtain ⟨hsiv, hdxv⟩ := dispArgs hA hr0 hm hr hsi hdx hpre.lab
  have hn : reg st1.data .rdi = reg m .rsi := by rw [reg, hm.regs .rdi nT hdi, hnT]
  have hGw : word st1.data.dmem (rspOf st1.data + 8#64) = G := by
    rw [frameWord hA hr0 hm hr hS0 (by omega), hG]
  have hbd := hb st1.data (hm.kept hA.wf)
  have hcapw : word st1.data.dmem (outOf m) = reg m .rsi := by
    rw [← BitVec.add_zero (outOf m), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      hdrWord hA hr1 hm hS1 (by omega), hcap]
  have hptrw : ptrOf m st1.data.dmem = G := by
    unfold ptrOf
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hdrWord hA hr1 hm hS1 (by omega), hptr]
  have hE := dispEntry_of hA hJ hpre.w.win hrs hH hlim hk (At2H.leafFoot hA hm) hr hfs
  have hD := gpd_at hpre hE hn hdxv hGw hsiv hbd
  exact At2H.callDispatch hd gpF hA hJ hpre.w.win hok rfl (by show D + 152 ≤ stack + (D + 152); omega)
    hpre.w.al (by decide) hl (fun _ _ _ hwin => ⟨preF_at hpre hE hD hbd hdxv ht hwin, hX _ _ hE hD hbd hdxv⟩)
    (fun a ha => .inr (hJout a ((out0 hD).mp ha)))
    (fun st2 _ hq => afterDisp hpre hE hD hbd h0 hcapw hptrw hq (h18 _))

omit [XHost] [AllocModel] in
theorem eqz_eval [Labels] (env : Env) (t : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 t t) (.lit 0)).eval env = (t.eval env == 0#64) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self]

omit [AllocModel] in
theorem ev_rsi {O : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {c : Cut2H} (hA : At2H k m 32 O c P g st) :
    (Sym.var 4).eval (c.envAt k g st.data) = reg m .rsi := by
  rw [ev_var, vars_envAt, Fixed.rsi hA.fixed]

/-- The `n = 0` path. -/
def InvZ (m : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop := g 18 = reg m .rsi ∧ nIn m = 0

/-- **The entry**: `malloc(8 n)` back at `cA`, or the `n = 0` path at `cZ`. -/
theorem entry (hp : Placed code k) (hpre : Pre D m)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) :
    Eventually (stepX) (fun st => (∃ g, At2H k m 32 (allocO m 32 (cw D) ++ []) cA (InvA m) g st) ∨
      ∃ g, At2H k m 32 (allocO m 32 (cw D) ++ []) cZ (InvZ m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE : At2H k m 32 (allocO m 32 (cw D) ++ []) cE (fun _ _ => True) (entryG m 32 []) ⟨m, Host.addrOf k⟩ :=
    mcEntry hpre.w
  have h8 := hpre.n32
  have h4 := ev_rsi hE
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves (fail "no return")
    (refine leafToH hE (σ0 := named) (B := cZ) (P' := InvZ m) (by decide +kernel) fun st' _ hc => ?_
     refine ⟨fun q hq => absurd (List.ne_nil_of_mem hq) (by decide +kernel), ⟨?_, ?_⟩, fun hB => .inr ⟨_, hB⟩⟩
     · auto_vc [h4]
     · have hc1 : _ = _ := hc.1
       rw [eqz_eval, h4] at hc1
       unfold nIn
       rw [beq_iff_eq.mp hc1]
       rfl)
    (intro st1 hl
     have hc1 : _ = _ := hl.2.1.1
     rw [eqz_eval, h4] at hc1
     have hn0 : 0 < nIn m := by
       unfold nIn
       have := (beq_eq_false_iff_ne).mp hc1
       bv_omega
     refine (At2H.mallocH hE hpre.w.win (by show 0 < D + 152; omega) (fun o ho => by cases ho)
       (relinE_match named cE.toCut cA.toCut hl.1) hl.2.2 hmal rfl (σ0 := named) (res := [(.rax, 19)])
       (resM := []) (lim := limOf wE.S1) mallocOk mallocFc fun st2 hq => ?_).mono fun _ h => .inl ⟨_, h⟩
     obtain ⟨⟨-, hok2, -⟩, h0⟩ := hq
     obtain ⟨⟨hnw, hnone, hmap, hreg⟩, -, -, -⟩ := hok2 h0
     have hdi : reg st1.data .rdi = reg m .rsi * 8#64 := by
       rw [reg, (relinE_match named cE.toCut cA.toCut hl.1).regs .rdi (.bin .mul .W64 (.var 4) (.lit 8))
         (by decide +kernel), ev_bin, h4, ev_lit, ap_mul]
     have hsz : (reg st1.data .rdi).toNat = 8 * nIn m := by
       rw [hdi]
       unfold nIn at h8 ⊢
       bv_omega
     rw [hsz] at hnw hnone hmap hreg
     have g19 : gCH named [(.rax, 19)] [] cE cA (relinE named cE.toCut cA.toCut wE.S1)
         (cE.envAt k (entryG m 32 []) m) st2.data 19 = reg st2.data .rax := gCH_res
     have g18 : gCH named [(.rax, 19)] [] cE cA (relinE named cE.toCut cA.toCut wE.S1)
         (cE.envAt k (entryG m 32 []) m) st2.data 18 = reg m .rsi := by
       rw [gCH_lin (t := .var 4) (by decide) (by decide) (by decide +kernel), h4]
     have hk1 := hE.kept.trans (hl.1.kept hE.wf)
     refine ⟨?_, aliases_var (by decide +kernel) _ _ _, ⟨g18, hn0, ?_, ?_, ?_, ?_, fun i hi => ?_⟩⟩
     · rw [show cA.heap.drop cE.heap.length = [blk] by decide +kernel]
       simp only [heapOf, blk, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul, g18, g19,
         ← hdi, hsz]
     · rw [g19]; exact h0
     · rw [g19]; exact hnw
     · rw [g19]; exact hmap
     · rw [g19]; exact hreg
     · rw [g19]
       cases h : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with
       | none => rfl
       | some v =>
         have := hk1 _ (by rw [h]; rfl)
         rw [hnone i hi] at this
         cases this)

/-- **The `n = 0` path**: `dispatch` over no tasks, back at `cD`. -/
theorem zStep (hp : Placed code k) (hx : ExtFs) (hpre : Pre D m) {X : Family → MachineData → Prop}
    (hd : DispSpecX D X) (hX : XOk D X m)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 32 (allocO m 32 (cw D) ++ []) cZ (InvZ m) g st)
    (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J, J1 m J ∧ ∃ g, At2H k m 32 (allocO m 32 (cw D) ++ J) cD (InvD m) g st2)
      st := by
  obtain ⟨h18, hn0⟩ := hA.p
  have h18' : (Sym.var 18).eval (cZ.envAt k g st.data) = reg m .rsi := by rw [ev_var, vars_envAt, h18]
  refine At2H.walkFs hx hp hA wZ (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (intro st1 hl hfs1
     refine (dispLeaf hpre hd hX ht hA J1.nil rfl rfl disp0Ok lim0
       (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G := 8#64) (nT := .var 18)
       (by decide +kernel) h18' (by rw [show loadSym wZ.S0.mem 0 8 8 = .lit 8 by decide +kernel]; rfl)
       (by rw [show loadSym wZ.S0.mem 1 0 8 = .lit 0 by decide +kernel, ev_lit]
           apply BitVec.eq_of_toNat_eq
           rw [show (reg m .rsi).toNat = nIn m from rfl, hn0]; rfl)
       (by rw [show loadSym wZ.S0.mem 1 8 8 = .lit 8 by decide +kernel]; rfl) (fun _ _ => .inl hn0) (fun _ => rfl)
       (fun a ha => by rw [hn0] at ha; exact absurd ha (by unfold InRange; omega))
       (fun _ => by rw [gCH_lin (t := .var 18) (by decide) (by decide) (by decide +kernel), h18'])
       hl (hfs1.trans hfs)).mono fun _ ⟨J, hJ, h⟩ => ⟨J, hJ, _, h⟩)

/-- **Back from `malloc`**: the block given back to the outer bytes, the null check's trap refuted, `dispatch` over
the `n` slots, back at `cD`. -/
theorem bStep (hp : Placed code k) (hx : ExtFs) (hpre : Pre D m) {X : Family → MachineData → Prop}
    (hd : DispSpecX D X) (hX : XOk D X m)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 32 (allocO m 32 (cw D) ++ []) cA (InvA m) g st)
    (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J, J1 m J ∧ ∃ g, At2H k m 32 (allocO m 32 (cw D) ++ J) cD (InvD m) g st2)
      st := by
  obtain ⟨h18, hn0, h19, hnw, hmap, hreg, hf⟩ := hA.p
  have h8 := hpre.n32
  have hB0 := At2H.heapToOut hA rfl (T := []) (e := blk) rfl (x := g 19) (l := 8 * nIn m) (by
    simp only [blk, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul, h18, Prod.mk.injEq, true_and]
    unfold nIn at h8 ⊢
    bv_omega) (by decide)
  have hB : At2H k m 32 (allocO m 32 (cw D) ++ bytesJ (g 19) (8 * nIn m)) cB (InvA m) g st := by
    rw [List.append_nil] at hB0
    exact hB0
  have h18' : (Sym.var 18).eval (cB.envAt k g st.data) = reg m .rsi := by rw [ev_var, vars_envAt, h18]
  have h19' : (Sym.var 19).eval (cB.envAt k g st.data) = g 19 := by rw [ev_var, vars_envAt]
  refine At2H.walkFs hx hp hB wB (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (intro st1 hl hfs1
     refine (dispLeaf hpre hd hX ht hB (J1.bytes hf) rfl rfl disp1Ok lim1
       (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G := g 19) (nT := .var 18)
       (by decide +kernel) h18' (by rw [show loadSym wB.S1.mem 0 8 8 = .var 19 by decide +kernel, h19'])
       (by rw [show loadSym wB.S1.mem 1 0 8 = .var 18 by decide +kernel, h18'])
       (by rw [show loadSym wB.S1.mem 1 8 8 = .var 19 by decide +kernel, h19'])
       (fun _ hk => .inr ⟨hnw, hmap.of_kept hk, hreg, hf⟩) (fun h => absurd h (by omega))
       (fun a ha => inOuter_bytesJ hnw ha)
       (fun _ => by rw [gCH_lin (t := .var 18) (by decide) (by decide) (by decide +kernel), h18'])
       hl (hfs1.trans hfs)).mono fun _ ⟨J, hJ, h⟩ => ⟨J, hJ, _, h⟩)
    (refine fun st' hl _ => leafNo (fun hc => ?_) st' hl
     have hc1 : _ = _ := hc.1
     rw [eqz_eval, h19'] at hc1
     exact h19 (beq_iff_eq.mp hc1))

/-- **Back from `dispatch`**: the length set, the return. -/
theorem retStep (hp : Placed code k) (hpre : Pre D m) {J : List (BitVec 64 × Nat)} (hJ : J1 m J)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 32 (allocO m 32 (cw D) ++ J) cD (InvD m) g st) :
    Eventually (stepX) (fun st' => st'.pc = X86.retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post D m st'.data) st := by
  obtain ⟨h18, hcap, hz, hfr, hit⟩ := hA.p
  have hr1 : cD.rs[1]? = some (5, 24) := rfl
  refine hA.walk hp wD (by walk_ret) ?_
  auto_leaves
    (refine leafRetW hA (ws := [1]) retOk fun st' hm _ h1 h2 h3 h4 => ⟨h1, h2, ?_⟩
     have hS1 : wD.S0.regions[1]? = some 24 := by decide +kernel
     have hP : ptrOf m st'.data.dmem = ptrOf m st.data.dmem :=
       hdrKeep hA hr1 hm hS1 (o := 8) (by omega) (by decide +kernel)
     have hkeep : ∀ a, m.dmem.get? a = none → st'.data.dmem.get? a = st.data.dmem.get? a :=
       fun a ha => leaf_fresh hpre.w hA rfl limD hm ha
     refine ⟨?_, ?_, fun hn => hP.trans (hz hn), fun hn => ?_, fun i hi => ?_, h4.mono fun a h =>
       mc_frame hpre.w hJ rfl hA.fixed h, h3⟩
     · rw [← hcap, ← BitVec.add_zero (outOf m), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
       exact hdrKeep hA hr1 hm hS1 (by omega) (by decide +kernel)
     · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hdrWord hA hr1 hm hS1 (by omega),
         show loadSym wD.S0.mem 1 16 8 = .var 18 by decide +kernel, ev_var, vars_envAt, h18]
     · obtain ⟨hnw, hf, hmap, hg⟩ := hfr hn
       rw [hP]
       exact ⟨hnw, hf, hmap.of_kept (hm.kept hA.wf), hg⟩
     · have := hit i hi
       unfold R at this ⊢
       rw [hP, ← this]
       refine word_congr fun j hj => hkeep _ ?_
       have hn : 0 < nIn m := by omega
       obtain ⟨-, hf, -, -⟩ := hfr hn
       rw [BitVec.add_assoc, ← BitVec.ofNat_add]
       exact hf _ (by omega))
    (fail "no cut") (fail "no call")

/-- **`map_collect` for `g_powers`**: from the task's program theorem, `malloc`'s contract and `dispatch`'s
(`DispSpecX D X`, `X` from the frame's facts at the call, `XOk`), for any entry predicate `Pw` giving `Pre`. -/
theorem spec (hp : Placed code k) (hx : ExtFs) {X : Family → MachineData → Prop} (hd : DispSpecX D X)
    {Pw : MachineData → Prop} (hP : ∀ m, Pw m → Pre D m) (hX : ∀ m, Pw m → XOk D X m)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) : Spec (Host.addrOf k) Pw (Post D) :=
  fun m hw => have hpre := hP m hw
  bindFs hx (entry hp hpre hmal) fun _ h hfs => h.elim
    (fun ⟨_, hA⟩ => (bStep hp hx hpre hd (hX m hw) ht hA hfs).bind fun _ ⟨_, hJ, _, hD⟩ => retStep hp hpre hJ hD)
    (fun ⟨_, hA⟩ => (zStep hp hx hpre hd (hX m hw) ht hA hfs).bind fun _ ⟨_, hJ, _, hD⟩ => retStep hp hpre hJ hD)

/-- **The multithreaded side**: `DispatchSpec D`, no entry condition. -/
theorem specMT (hp : Placed code k) (hx : ExtFs) (hd : DispatchSpec D)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) : Spec (Host.addrOf k) (Pre D) (Post D) :=
  spec hp hx (DispSpecX.ofMT hd) (fun _ h => h) (fun _ _ _ _ _ _ _ _ => trivial) ht hmal

open X86.End (numThreadsAddr inTaskAddr) in
/-- **On one thread**: the entry's ambient state over the wrapper's window, the statics apart from the header and the
tables. -/
structure PreI (D : Nat) (m : MachineData) : Prop where
  toPre : Pre D m
  amb : Amb (stack + cw D + 32) m
  no : Apart numThreadsAddr 8 (outOf m) 24
  io : ¬ InRange (outOf m) 24 (inTaskAddr m)
  it : ∀ x ∈ tabs, ¬ InRange x.1 x.2 (inTaskAddr m)

open X86.End (inTaskAddr) in
/-- `dispatch`'s inline entry from `PreI`. -/
theorem xokI {m : MachineData} (hI : PreI D m) : XOk D (PoolInline.InlineEntry D) m := by
  intro d G hE hD hb hdat
  have hia : inTaskAddr d = inTaskAddr m := by simp only [inTaskAddr, hE.fs]
  have hsw : stackWin (stack + cw D + 32) m = winBase m 32 (cw D) := rfl
  refine inline_of_amb hI.toPre.w hI.amb hI.no hI.io hE (by show D + 152 ≤ stack + (D + 152); omega) ?_ ?_
  · rw [hia]
    rintro (h | h)
    · rw [hdat] at h
      exact hI.amb.inTaskWin (by
        rw [hsw]
        exact inRange_mono ((frame_at hI.toPre.w hE (o := 8) (n := 8) (by omega) (by omega)).2.2 _ h) (Nat.le_refl _))
    · obtain ⟨t1, t2, t3⟩ := tab_mem
      rcases h with h | h | h
      · exact hI.it _ t1 h
      · exact hI.it _ t2 h
      · exact hI.it _ t3 h
  · intro h
    have := (hb.none ((out0 hD).mp h)).1
    rw [hia, hI.amb.inTask] at this
    cases this

/-- **The single-thread statement**: `DispatchSpecI D` (proved of the code for `144 ≤ D`, `dispatchSpecI_of`). -/
theorem specI (hp : Placed code k) (hx : ExtFs) (hd : DispatchKit.DispatchSpecI D)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) : Spec (Host.addrOf k) (PreI D) (Post D) :=
  spec hp hx (DispSpecX.ofI hd) (fun _ h => h.toPre) (fun _ h => xokI h) ht hmal

end

end

end X86.Auto.MCGPow
