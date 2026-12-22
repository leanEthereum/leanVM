module

public import NativeRustcVmX64.Layout.ReadAnnouncedSizes.Model
public import Bridge.NativeRustcVmX64.Code.Vm.ReadAnnouncedSizes.Names

/-!
# `read_announced_sizes`: the body (x86-64)

The body (`Bod`, `Tables.Body.Bd` with `F = 288`): the frame, memory changed only in the outputs
(the layout at RDX, the `TState` at RDI, `outs`) and the stack. A callee entered at the frame's
offset `0` gets its stack (`ctx`, `at0`), the read-only data (`rodata_call`); the `TState` stays
across changes of the stack and the layout (`ts_keep`). The epilogue (`b15` from either label,
`fin`) returns RAX, R15 as RDX; the failures (`fail78`, `fail79`, `fail75`) return RAX = `0`.
After the scalars (`Mid`) the high limbs' checks keep the body (`check`).
-/

namespace NativeRustcVmX64.Layout.ReadAnnouncedSizes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ReadAnnouncedSizes NativeVm.Model
open NativeRustcVm.Layout NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck

@[expose] public section

/-- The stack. -/
abbrev NS : Nat := readAnnouncedSizesStack
/-- The `TState`. -/
abbrev tA (m : MachineData) : BitVec 64 := reg m .rdi
/-- The layout. -/
abbrev lA (m : MachineData) : BitVec 64 := reg m .rdx
/-- The frame's base. -/
abbrev fb (m : MachineData) : BitVec 64 := stackBelow m 288

/-- The outputs: the layout and the `TState`. -/
def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (lA m0) layoutBytes q ∨ NativeRustcVm.InRange (tA m0) tstateBytes q

/-- The body, RSP at the frame's offset `o`. -/
abbrev Bod (m0 : MachineData) (o : Nat) (d : MachineData) : Prop := Bd m0 288 NS slots (outs m0) o d

/-- The contract's postcondition, reached. -/
abbrev Goal [Kraken.Labels] (bc : Nat) (a : NativeRustcVm.Region) (s : TState) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ReadAnnouncedSizesPost bc a s m0 st.data

/-- **After the scalars**: the body, the layout in RBX, the bytecode length in R15,
the announced scalars in the frame and the `TState` after their reads. -/
structure Mid (a : NativeRustcVm.Region) (m0 : MachineData) (xs : Array EW) (s1 : TState)
    (d : MachineData) : Prop where
  bd : Bod m0 8 d

  rbx : reg d .rbx = lA m0
  r15 : reg d .r15 = reg m0 .rsi
  ann : NativeRustcVm.EWsAt d.dmem (off (fb m0) 56) xs.toList
  size : xs.size = 8
  ts : TStateAt d.dmem (tA m0) a s1

end

public section

theorem F_le : 288 ≤ NS := by show _ ≤ 288 + max _ _; omega
theorem le_rs : 288 + readScalarsStack ≤ NS := by show _ ≤ 288 + max _ _; omega
theorem le_bl : 288 + buildLayoutStack ≤ NS := by show _ ≤ 288 + max _ _; omega
theorem slots_ge : ∀ p ∈ slots, 248 ≤ p.1 ∧ p.1 + 8 ≤ 288 := by decide

/-- `test` of an `Option<()>`'s AL against zero. -/
theorem okWord_test (b : Bool) : decide ((okWord b).toNat = 0) = !b := by cases b <;> rfl

theorem pc_true {pc x y : Int64} {b : Bool} (h : pc = if b = true then x else y) (hb : b = true) :
    pc = x := by subst hb; simpa using h

theorem pc_false {pc x y : Int64} {b : Bool} (h : pc = if b = true then x else y)
    (hb : b = false) : pc = y := by subst hb; simpa using h

section
variable [Kraken.Labels] {bc : Nat} {a : NativeRustcVm.Region} {s : TState} {m0 : MachineData}

theorem pre_parts (h : ReadAnnouncedSizesPre bc a s m0) :
    StackOk m0 NS ∧ RcAt m0 NS ∧ RodataAt m0 NS ∧ TStateAt m0.dmem (tA m0) a s ∧
      TStateOk m0 (tA m0) a NS ∧ RodataApart (tA m0) tstateBytes ∧ (reg m0 .rsi).toNat = bc ∧
      Readable m0 (lA m0) layoutBytes ∧ OffStack m0 (lA m0) layoutBytes NS ∧
      RodataApart (lA m0) layoutBytes ∧ Apart (lA m0) layoutBytes rcAddr 192 ∧
      Apart (lA m0) layoutBytes (tA m0) tstateBytes ∧
      Apart (lA m0) layoutBytes a.addr a.size := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

theorem ctx (h : ReadAnnouncedSizesPre bc a s m0) : Ctx m0 (tA m0) a NS 288 :=
  let p := pre_parts h
  ⟨p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.1.footprint, F_le⟩

/-- The precise loader slots used by the transcript and layout callees. -/
theorem pre_got (h : ReadAnnouncedSizesPre bc a s m0) :
    GotAt m0 NS [(tA m0, tstateBytes), (a.addr, a.size), (lA m0, layoutBytes), (rcAddr, 192)]
      ["memcpy", "memset"] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hg⟩ := h
  exact hg

/-- Body writes preserve both slots. -/
theorem got_bytes (h : ReadAnnouncedSizesPre bc a s m0) {d : MachineData} {o : Nat}
    (hb : Bod m0 o d) :
    ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
      d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hst, -, -, hts, -, -, -, hlr, -⟩ := pre_parts h
  exact got_keep (pre_got h) hst (writes := [(lA m0, layoutBytes), (tA m0, tstateBytes)])
    (by simp) (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hlr.2
      · exact hts.footprint.1.2)
    (hb.same.mono (by intro q hq; simpa [outs] using hq))

/-- The outputs are apart from the frame and the return address. -/
theorem outs_not_frame (h : ReadAnnouncedSizesPre bc a s m0) {q : BitVec 64} (hq : outs m0 q) :
    ¬ NativeRustcVm.InRange (fb m0) (288 + 8) q := by
  obtain ⟨-, -, -, hts0, htok, -, -, hlr, hlo, -⟩ := pre_parts h
  have c := ctx h
  rcases hq with hq | hq
  · exact not_inRange_of_apart (apart_frame hlo c.spN F_le) hlr.2 c.noWrap_frame hq
  · exact not_inRange_of_apart (apart_frame htok.1 c.spN F_le) hts0.footprint.1.2 c.noWrap_frame
      hq

/-- A byte of the frame or the return address is not an output. -/
theorem outs_frame (h : ReadAnnouncedSizesPre bc a s m0) {j : Nat} (hj : j < 296) :
    ¬ outs m0 (off (fb m0) j) :=
  fun hq ↦ outs_not_frame h hq (frame_in (ctx h).stack F_le hj)

theorem outs_not_rc (h : ReadAnnouncedSizesPre bc a s m0) {q : BitVec 64} (hq : outs m0 q) :
    ¬ NativeRustcVm.InRange rcAddr 192 q := by
  obtain ⟨-, -, -, -, -, -, -, hlr, -, -, hlrc, -⟩ := pre_parts h
  have c := ctx h
  rcases hq with hq | hq
  · exact not_inRange_of_apart hlrc hlr.2 c.rc.2.1 hq
  · exact c.not_rc_tstate hq

/-- **At a call** from the body. -/
theorem at0 (h : ReadAnnouncedSizesPre bc a s m0) {d : MachineData} (hb : Bod m0 0 d) :
    At m0 288 d :=
  ⟨by rw [hb.rsp_at (by omega)], hb.fr.kept, fun i hi ↦ hb.same _ fun hq ↦ by
    have hin : NativeRustcVm.InRange rcAddr 192 (rcAddr + BitVec.ofNat 64 i) :=
      inRange_off_self hi (by omega)
    rcases hq with hq | hq
    · exact outs_not_rc h hq hin
    · exact (ctx h).not_rc_stack hq hin⟩

/-- The callee's stack is in the function's. -/
theorem callee_stack (h : ReadAnnouncedSizesPre bc a s m0) {d : MachineData} (hb : Bod m0 0 d)
    {Nc : Nat} (hle : 288 + Nc ≤ NS) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (stackBelow d Nc) Nc q) :
    NativeRustcVm.InRange (stackBelow m0 NS) NS q :=
  (hb.callee_in (ctx h).stack (Nat.zero_le _) (by simpa using hle) hq).1

/-- A byte of the frame or the return address is not in a callee's stack. -/
theorem not_callee (h : ReadAnnouncedSizesPre bc a s m0) {d : MachineData} (hb : Bod m0 0 d)
    {Nc : Nat} (hle : 288 + Nc ≤ NS) {j : Nat} (hj : j < 296) :
    ¬ NativeRustcVm.InRange (stackBelow d Nc) Nc (off (fb m0) j) := fun hq ↦
  (hb.callee_in (ctx h).stack (Nat.zero_le _) (by simpa using hle) hq).2
    (by rw [off_zero]; exact frame_in (ctx h).stack F_le hj)

/-- **The `TState` kept** where memory changed in the stack and the layout. -/
theorem ts_keep (h : ReadAnnouncedSizesPre bc a s m0) {d d' : MachineData} {s1 : TState}
    (hts : TStateAt d.dmem (tA m0) a s1) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → NativeRustcVm.InRange (stackBelow m0 NS) NS q ∨
      NativeRustcVm.InRange (lA m0) layoutBytes q) :
    TStateAt d'.dmem (tA m0) a s1 := by
  obtain ⟨-, -, -, -, -, -, -, hlr, -, -, -, hlt, hla⟩ := pre_parts h
  have c := ctx h
  refine hts.frame hk (fun q hq ↦ ?_) hs
  rcases hW q hq with hq' | hq'
  · exact c.stack_not_t hq'
  · exact ⟨not_inRange_of_apart hlt hlr.2 c.fp.1.2 hq',
      not_inRange_of_apart hla hlr.2 c.fp.2.1.2 hq'⟩

/-- **The read-only data** for a callee entered at the frame's offset `0`. -/
theorem rodata_call (h : ReadAnnouncedSizesPre bc a s m0) {d : MachineData} (hb : Bod m0 0 d)
    {Nc : Nat} (hle : 288 + Nc ≤ NS) : RodataAt d Nc := by
  obtain ⟨-, -, hrod, hts0, -, htr, -, hlr, -, hlrod, -⟩ := pre_parts h
  have c := ctx h
  have hat := at0 h hb
  have hT : NativeRustcVm.RodataAt m0.dmem rodataAddr (stackBelow m0 NS) (NS + 8) := hrod
  intro t
  obtain ⟨hbt, hnw, hap⟩ := hT t
  refine ⟨fun i hi ↦ ?_, hnw, apart_callee hap hat.sp c.spN hle⟩
  rw [hb.same _ fun hq ↦ ?_]
  · exact hbt i hi
  rcases hq with (hq | hq) | hq
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm (hlrod t)) hnw hlr.2 hi hq
  · exact NativeRustcVm.Apart.not_inRange_add (NativeRustcVm.Apart.symm (htr t)) hnw
      hts0.footprint.1.2 hi hq
  · exact NativeRustcVm.Apart.not_inRange_add hap hnw c.noWrap_stack hi (inRange_mono hq (by omega))

/-- The frame's environment. -/
theorem wf0 (h : ReadAnnouncedSizesPre bc a s m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (ret : BitVec 64) : (frameEnv m0 d 288 [] (fun _ ↦ 0) ret).WF :=
  frame_wf' (ctx h).stack F_le hk (by simp) (List.pairwise_singleton _ _)

omit [Kraken.Labels] in
theorem ld0 {d : MachineData} {ret : BitVec 64} {rest : List (BitVec 64 × Nat)} {o : Nat}
    {w : UInt64} (hw : NativeRustcVm.WordAt d.dmem (off (fb m0) o) w) :
    (frameEnv m0 d 288 rest (fun _ ↦ 0) ret).load 0 o 8 = w.toBitVec :=
  load_ofMachine rfl hw

/-- A body block's start. -/
theorem match_mid {d : MachineData} (hb : Bod m0 8 d) (ret : BitVec 64) :
    Match (frameEnv m0 d 288 [] (fun _ ↦ 0) ret) frS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial

/-- A body block writing nothing. -/
theorem step0 (h : ReadAnnouncedSizesPre bc a s m0) {d d' : MachineData} {o o' : Nat}
    (hb : Bod m0 o d) {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {Sy : SState}
    (hwf : (frameEnv m0 d 288 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 288 rest (fun _ ↦ 0) ret) Sy d')
    (hmid : MidOk 288 o' slots Sy = true) (hmem : Sy.mem = []) :
    Bod m0 o' d' ∧ d'.dmem = d.dmem :=
  ⟨hb.step (ctx h).stack F_le hwf hm hmid slots_le (outs := []) (by rw [WrOk, hmem]; rfl) nofun,
    hm.dmem_eq hwf hmem⟩

omit [Kraken.Labels] in
/-- Limb words of scalar `i`. -/
theorem Mid.word {s1 : TState} {xs : Array EW} {d : MachineData} (hM : Mid a m0 xs s1 d) {i : Nat}
    (hi : i < 8) :
    NativeRustcVm.WordAt d.dmem (off (fb m0) (56 + 24 * i))
        (xs[i]'(by rw [hM.size]; exact hi)).c0 ∧
      NativeRustcVm.WordAt d.dmem (off (fb m0) (64 + 24 * i))
        (xs[i]'(by rw [hM.size]; exact hi)).c1 ∧
      NativeRustcVm.WordAt d.dmem (off (fb m0) (64 + 24 * i + 8))
        (xs[i]'(by rw [hM.size]; exact hi)).c2 := by
  have hw := NativeRustcVm.ewsAt_getElem hM.ann (i := i)
    (by simp only [Array.length_toList, hM.size]; exact hi)
  rw [NativeRustcVm.ewAt_iff] at hw
  simp only [Array.getElem_toList] at hw
  refine ⟨?_, ?_, ?_⟩
  · rw [← off_off]; exact hw.1
  · rw [show 64 + 24 * i = (56 + 24 * i) + 8 by omega, ← off_off, ← off_off]; exact hw.2.1
  · rw [show 64 + 24 * i + 8 = (56 + 24 * i) + 16 by omega, ← off_off, ← off_off]; exact hw.2.2

end

variable [Host] {k : Nat} {bc : Nat} {a : NativeRustcVm.Region} {s : TState} {m0 : MachineData}

theorem lbl_entry (hp : Placed code k) :
    Kraken.Labels.label! NativeRustcVmX64.Vm.ReadAnnouncedSizes.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.ReadAnnouncedSizes.b0Offset) := hp.label NativeRustcVmX64.Vm.ReadAnnouncedSizes.entry_at
theorem lbl_13 (hp : Placed code k) :
    Kraken.Labels.label! label_13 = Host.addrOf (k + b15Offset) := hp.label label_13_at
theorem lbl_14 (hp : Placed code k) :
    Kraken.Labels.label! label_14 = Host.addrOf (k + b16Offset) := hp.label label_14_at
theorem lbl_15 (hp : Placed code k) :
    Kraken.Labels.label! label_15 = Host.addrOf (k + label_15Offset) := hp.label label_15_at
theorem lbl_17 (hp : Placed code k) :
    Kraken.Labels.label! label_17 = Host.addrOf (k + b17Offset) := hp.label label_17_at

theorem addr_eq {i j : Nat} (h : i = j) : Host.addrOf i = Host.addrOf j := by rw [h]

/-- The two entry labels of the epilogue: R14 gives RAX (the tag), R12 gives RDX (the rate). -/
theorem fin {ds : List Directive} {kk : Nat} (hk : ds.IsInfixAt Host.prog kk)
    (hx : exec ds frS = some (after ds frS, .ret (.load 0 288 8)))
    (hE : EpiOk 288 slots (after ds frS) = true) (hmem : (after ds frS).mem = [])
    (hax : (after ds frS).reg .rax = some (.reg .r14))
    (hdx : (after ds frS).reg .rdx = some (.reg .r12))
    (h : ReadAnnouncedSizesPre bc a s m0) {st : MachineState} (hb : Bod m0 8 st.data)
    (hpc : st.pc = Host.addrOf kk)
    (htag : reg st.data .r14 = (okWord ((readAnnouncedSizes bc).run s).isSome).toBitVec)
    (hsome : ∀ L rate s', (readAnnouncedSizes bc).run s = some ((L, rate), s') →
      (reg st.data .r12).toNat = rate ∧ LayoutWAt st.data.dmem (lA m0) L ∧
        TStateAt st.data.dmem (tA m0) a s') :
    Eventually (step1 Host.exe) (Goal bc a s m0) st := by
  have c := ctx h
  refine Bd.done' hb c.stack F_le hk hx hpc (match_mid hb 0) hE hmem
    fun st' hm' hpc' hrsp' hsv' hd' ↦ ?_
  have e0 : reg st'.data .rax = reg st.data .r14 := hm'.regs .rax _ hax
  have e2 : reg st'.data .rdx = reg st.data .r12 := hm'.regs .rdx _ hdx
  refine ⟨hpc', hrsp', by rw [e0]; exact htag, fun L rate s' hr ↦ ?_, fun q hq ↦ ?_, hsv'⟩
  · obtain ⟨h1, h2, h3⟩ := hsome L rate s' hr
    exact ⟨by rw [e2]; exact h1, by rw [hd']; exact h2, by rw [hd']; exact h3⟩
  · rw [hd']
    exact hb.same q fun h' ↦ hq (Or.elim h' (fun h'' ↦ Or.elim h'' Or.inl fun x ↦ .inr (.inl x))
      fun x ↦ .inr (.inr x))

/-- The first entry label of the epilogue, with a zero tag. -/
theorem fail_read (hp : Placed code k) (h : ReadAnnouncedSizesPre bc a s m0) {st : MachineState}
    (hb : Bod m0 8 st.data) (hpc : st.pc = Host.addrOf (k + b16Offset)) (htag : reg st.data .r14 = 0)
    (hr : (readAnnouncedSizes bc).run s = none) :
    Eventually (step1 Host.exe) (Goal bc a s m0) st :=
  fin (infix_of b16_in_code (by simp [b16]) hp) exit_b16 ok_b16.1 ok_b16.2.1 ok_b16.2.2.1
    ok_b16.2.2.2 h hb hpc (by rw [htag, hr]; rfl) fun _ _ _ h' ↦ by rw [hr] at h'; cases h'

/-- A nonzero high limb (`b15`), then the epilogue. -/
theorem fail_high (hp : Placed code k) (h : ReadAnnouncedSizesPre bc a s m0) {st : MachineState}
    (hb : Bod m0 8 st.data) (hpc : st.pc = Host.addrOf (k + b15Offset))
    (hr : (readAnnouncedSizes bc).run s = none) :
    Eventually (step1 Host.exe) (Goal bc a s m0) st := by
  have hwf := wf0 h hb.fr.kept 0
  refine exec_at (infix_of b15_in_code (by simp [b15]) hp) exit_b15 hwf nofun hpc (match_mid hb 0)
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hmid, hmem, htag⟩ := ok_b15
  exact fail_read hp h (step0 h hb hwf hm' hmid hmem).1
    (hpc'.trans (addr_eq (by rw [Nat.add_assoc, b15_next]))) (hm'.regs .r14 _ htag) hr

/-- A bad rate or failed `build_layout` (`b17`), then the epilogue. -/
theorem fail_late (hp : Placed code k) (h : ReadAnnouncedSizesPre bc a s m0) {st : MachineState}
    (hb : Bod m0 8 st.data) (hpc : st.pc = Host.addrOf (k + b17Offset))
    (hr : (readAnnouncedSizes bc).run s = none) :
    Eventually (step1 Host.exe) (Goal bc a s m0) st := by
  have hwf := wf0 h hb.fr.kept 0
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) exit_b17 hwf nofun hpc (match_mid hb 0)
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hmid, hmem, htag⟩ := ok_b17
  refine fin (infix_of ((infix_drop b16 1).trans b16_in_code (by simp [b16])) (by simp [b16]) hp)
    exit_b16d ok_b16d.1 ok_b16d.2.1 ok_b16d.2.2.1 ok_b16d.2.2.2 h (step0 h hb hwf hm' hmid hmem).1
    (hpc'.trans (lbl_15 hp)) ?_ (fun _ _ _ h' ↦ by rw [hr] at h'; cases h')
  rw [show reg st'.data .r14 = 0 from hm'.regs .r14 _ htag, hr]; rfl

/-- A pair of high limbs checked by the OR and its zero flag. -/
theorem check (h : ReadAnnouncedSizesPre bc a s m0) {ds : List Directive} {kk o : Nat} {l : Label}
    {S1 : SState} (hk : ds.IsInfixAt Host.prog kk) (hx : exec ds frS = some (S1, .cond (cnz o) l))
    (hok : OkC S1) {xs : Array EW} {s1 : TState} {st : MachineState}
    (hpc : st.pc = Host.addrOf kk) (hM : Mid a m0 xs s1 st.data) {u v : UInt64}
    (hu : NativeRustcVm.WordAt st.data.dmem (off (fb m0) o) u)
    (hv : NativeRustcVm.WordAt st.data.dmem (off (fb m0) (o + 8)) v) {R : MachineState → Prop}
    (hne : ∀ st', st'.pc = Kraken.Labels.label! l → Mid a m0 xs s1 st'.data → ¬ (u = 0 ∧ v = 0) →
      Eventually (step1 Host.exe) R st')
    (heq : ∀ st', st'.pc = Host.addrOf (kk + ds.length) → Mid a m0 xs s1 st'.data → u = 0 ∧ v = 0 →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := wf0 h hM.bd.fr.kept 0
  refine exec_at hk hx hwf nofun hpc (match_mid hM.bd 0) fun st' hm' hpc' ↦ ?_
  obtain ⟨hmid, hmem, hkp⟩ := hok
  obtain ⟨hb', hd⟩ := step0 h hM.bd hwf hm' hmid hmem
  have hM' : Mid a m0 xs s1 st'.data :=
    ⟨hb', (keeps_reg hm' hkp (by simp)).trans hM.rbx, (keeps_reg hm' hkp (by simp)).trans hM.r15,
      hd ▸ hM.ann, hM.size, hd ▸ hM.ts⟩
  simp only [PcOk] at hpc'
  rw [cnz_eval _ (ld0 hu) (ld0 hv)] at hpc'
  by_cases hz : u = 0 ∧ v = 0
  · exact heq st' (by simp [hpc', hz]) hM' hz
  · exact hne st' (by simp [hpc', hz]) hM' hz

end

end NativeRustcVmX64.Layout.ReadAnnouncedSizes
