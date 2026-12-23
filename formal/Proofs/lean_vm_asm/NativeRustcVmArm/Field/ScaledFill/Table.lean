module

public import NativeRustcVmArm.Field.ScaledFill.Model
public import NativeRustcVmArm.Field.EWMem
public import NativeRustcVmArm.Spec.Scaled

/-! One table of `Scaled::fill`: the unrolled lower half, the upper-half loop, and the next power. -/

namespace NativeRustcVmArm.Field.ScaledFill

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.ScaledFill
  NativeRustcVmArm.Field NativeRustcVmArm.Arrays NativeRustcVmArm.Field.Lin NativeRustcVmArm.Field.LinS
open NativeRustcVm (EWAt EWsAt WordAt ewOf)
open NativeRustcVm.Field

@[expose] public section

abbrev dst (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
abbrev arg (m : MachineData) : EW := ewOf m.dmem m.regs.X1.toBitVec
abbrev fb (m : MachineData) : BitVec 64 := stackBelow m 208
abbrev tab (m : MachineData) (j : Nat) : BitVec 64 := dst m + BitVec.ofNat 64 (1536 * j)
abbrev cell (m : MachineData) (j i : Nat) : BitVec 64 := tab m j + BitVec.ofNat 64 (24 * i)
abbrev B (m : MachineData) := Body m 208 scaledFillStack ScaledFill.slots (dst m) scaledBytes

/-- The monomial at the head of limb `t`. -/
def mono (m : MachineData) (t : Nat) : EW := Nat.repeat EW.timesY t (arg m)

/-- The complete tables before the current window. -/
def done (m : MachineData) (t k : Nat) : Array (Array EW) :=
  (match t with
  | 0 => #[]
  | 1 => Scaled.limb (arg m)
  | _ => Scaled.limb (arg m) ++ Scaled.limb (arg m).timesY) ++ (limbAcc (mono m t) k).1

/-- The unmodified descriptor list in the frame and the current monomial's stored limbs. -/
structure Loc (m : MachineData) (t : Nat) (d : DataMem) : Prop where
  desc : WordAt d (fb m) (UInt64.ofBitVec (fb m + BitVec.ofNat 64 64))
  ptr : ∀ i < 3, WordAt d (fb m + BitVec.ofNat 64 (64 + 16 * i)) (UInt64.ofBitVec (tab m (11 * i)))
  count : ∀ i < 3, WordAt d (fb m + BitVec.ofNat 64 (72 + 16 * i)) 11
  c0 : WordAt d (fb m + BitVec.ofNat 64 32) (mono m t).c0
  c2 : WordAt d (fb m + BitVec.ofNat 64 24) (mono m t).c2

/-- Each already-built table has 64 entries at its exact machine offset. -/
def Built (m : MachineData) (t k : Nat) (d : DataMem) : Prop :=
  ∀ j < 11 * t + k, ((done m t k).getD j #[]).size = 64 ∧
    EWsAt d (tab m j) ((done m t k).getD j #[]).toList

/-- At the head of a window (or past the last window), the saved body, iterator and current power. -/
structure TInv (m : MachineData) (t k : Nat) (s : MachineData) : Prop where
  body : B m s
  loc : Loc m t s.dmem
  tag : WordAt s.dmem (fb m + BitVec.ofNat 64 8) t.toUInt64
  c1 : WordAt s.dmem (fb m + BitVec.ofNat 64 16) (mono m t).c1
  stop : WordAt s.dmem (fb m + BitVec.ofNat 64 40) (UInt64.ofBitVec (tab m (11 * t + 11)))
  prior : Built m t k s.dmem
  x15 : s.regs.X15.toBitVec = tab m (11 * t + k)
  x17 : s.regs.X17.toBitVec = tab m (11 * t + k) + 16#64
  x13 : s.regs.X13.toBitVec = 27#64
  x14 : s.regs.X14.toBitVec = 24#64
  x3 : s.regs.X3 = (limbAcc (mono m t) k).2.c0
  x2 : s.regs.X2 = (limbAcc (mono m t) k).2.c1
  x1 : s.regs.X1 = (limbAcc (mono m t) k).2.c2

/-- The first `n` entries of a model window, stored in the table. -/
def WindowAt (m : MachineData) (j : Nat) (q : EW) (n : Nat) (d : DataMem) : Prop :=
  ∀ i, i < n → ∀ hw : i < (Scaled.window q).1.size,
    EWAt d (cell m j i) (Scaled.window q).1[i]

/-- At upper-half iteration `i`, the first `32+i` cells are written, and `p` is the fifth power. -/
structure UInv (m : MachineData) (j : Nat) (q : EW) (p : EW) (i : Nat) (s : MachineData) : Prop where
  mem : WindowAt m j q (32 + i) s.dmem
  x15 : s.regs.X15.toBitVec = tab m j
  x17 : s.regs.X17.toBitVec = tab m j + 16#64
  x13 : s.regs.X13.toBitVec = 27#64
  x14 : s.regs.X14.toBitVec = 24#64
  x18 : s.regs.X18.toBitVec = BitVec.ofNat 64 i
  x2 : s.regs.X2.toBitVec = cell m j i + 16#64
  p0 : s.regs.X11 = p.c0
  p1 : s.regs.X12 = p.c1
  p2 : s.regs.X0 = p.c2
  s0 : UnOp.apply (.shift .ASR 63) .W64 s.regs.X9.toBitVec =
    UnOp.apply (.shift .ASR 63) .W64 p.c0.toBitVec
  s1 : UnOp.apply (.shift .ASR 63) .W64 s.regs.X10.toBitVec =
    UnOp.apply (.shift .ASR 63) .W64 p.c1.toBitVec
  s2 : UnOp.apply (.shift .ASR 63) .W64 s.regs.X1.toBitVec =
    UnOp.apply (.shift .ASR 63) .W64 p.c2.toBitVec

end

public section

theorem window_size (q : EW) : (Scaled.window q).1.size = 64 := by
  rw [window_eq, size_windowAcc]
  rfl

theorem done_size (m : MachineData) {t : Nat} (ht : t < 3) (k : Nat) : (done m t k).size = 11 * t + k := by
  have h0 := size_limbAcc (arg m) 11
  have h1 := size_limbAcc (arg m).timesY 11
  interval_cases t <;> simp [done, size_limbAcc, limb_eq, h0, h1]
  omega

theorem done_push (m : MachineData) (t k : Nat) :
    done m t (k + 1) = (done m t k).push (Scaled.window (limbAcc (mono m t) k).2).1 := by
  unfold done
  rw [limbAcc_succ, ← Array.push_append]

theorem done_switch (m : MachineData) {t : Nat} (ht : t < 2) : done m (t + 1) 0 = done m t 11 := by
  interval_cases t
  · change Scaled.limb (arg m) ++ #[] = #[] ++ (limbAcc (arg m) 11).1
    rw [Array.append_empty, Array.empty_append, limb_eq]
  · change (Scaled.limb (arg m) ++ Scaled.limb (arg m).timesY) ++ #[] =
      Scaled.limb (arg m) ++ (limbAcc (arg m).timesY 11).1
    rw [Array.append_empty, limb_eq (arg m).timesY]

theorem slots_all (r : XReg) (h : calleeSaved r = true) : r ∈ ScaledFill.slots.map (·.2) := by
  cases r <;> simp_all [calleeSaved, ScaledFill.slots]

theorem slots_bound : ∀ p ∈ ScaledFill.slots, 112 ≤ p.1 ∧ p.1 + 8 ≤ 208 := by native_decide

theorem tab_readable {m s : MachineData} (h : ScaledFillPre m) (hk : Kept m.dmem s.dmem)
    {j : Nat} (hj : j < 33) : Readable s (tab m j) 1536 := by
  have hr := Readable.keep h.2.1 hk
  refine ⟨NativeRustcVm.Mapped.sub hr.1 ?_, NativeRustcVm.NoWrap.sub hr.2 ?_⟩ <;>
    rw [scaledBytes_val] <;> omega

theorem cell_readable {m s : MachineData} (h : ScaledFillPre m) (hk : Kept m.dmem s.dmem)
    {j i : Nat} (hj : j < 33) (hi : i < 64) : Readable s (cell m j i) 24 :=
  ⟨NativeRustcVm.Mapped.sub (tab_readable h hk hj).1 (by omega),
    NativeRustcVm.NoWrap.sub (tab_readable h hk hj).2 (by omega)⟩

theorem tab_subset {m : MachineData} {j n : Nat} {p : BitVec 64} (hj : j < 33) (hn : n ≤ 1536)
    (hp : InRange (tab m j) n p) : InRange (dst m) scaledBytes p :=
  Arrays.inRange_mono hp (by rw [scaledBytes_val]; omega)

theorem tab_toNat {m : MachineData} (h : ScaledFillPre m) {j : Nat} (hj : j < 33) :
    (tab m j).toNat = (dst m).toNat + 1536 * j := by
  have hn := h.2.1.2
  change (dst m).toNat + scaledBytes ≤ 2 ^ 64 at hn
  rw [scaledBytes_val] at hn
  exact toNat_add_ofNat' (by omega)

theorem cell_toNat {m : MachineData} (h : ScaledFillPre m) {j i : Nat} (hj : j < 33) (hi : i < 64) :
    (cell m j i).toNat = (tab m j).toNat + 24 * i := by
  have hn := (tab_readable h (s := m) (fun _ h => h) hj).2
  change (tab m j).toNat + 1536 ≤ 2 ^ 64 at hn
  exact toNat_add_ofNat' (by omega)

theorem word_keep {d d' : DataMem} {a : BitVec 64} {w : UInt64} {R : BitVec 64 → Prop}
    (h : WordAt d a w) (hs : SameOutside d d' R) (hn : ∀ i < 8, ¬ R (a + BitVec.ofNat 64 i)) : WordAt d' a w :=
  NativeRustcVm.BytesAt.of_sameOutside h hs (fun i hi => hn i (by rwa [NativeRustcVm.length_wordBytes] at hi))

/-- A symbolically executed block whose writes are confined to one region. -/
theorem same_region [Labels] {e : Env} {S : SState} {s : MachineData} (hm : Match e S s) (hwf : e.WF)
    {r : Nat} {b : BitVec 64} {N lo hi : Nat} (hb : e.regions[r]? = some (b, N))
    (h : ∀ w ∈ S.mem, w.r = r ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    SameOutside e.mem0 s.dmem (fun p => b.toNat + lo ≤ p.toNat ∧ p.toNat < b.toNat + hi) := by
  intro p hp
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw, a, n, ha, hlo, hhi⟩
  obtain ⟨hr, hel, heh⟩ := h w hw
  rw [hr, hb] at ha
  cases ha
  exact hp ⟨by omega, by omega⟩

/-- A block updating table bytes or frame temporaries keeps the save slots and the call footprint. -/
theorem B.transfer {m s s' : MachineData} (h : B m s) (hsp : s'.regs.SP.toBitVec = fb m)
    (hk : Kept s.dmem s'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside s.dmem s'.dmem W)
    (hw : ∀ p, W p → InRange (dst m) scaledBytes p ∨ InRange (fb m) 208 p)
    (hn : ∀ o, 112 ≤ o → o < 208 → ¬ W (fb m + BitVec.ofNat 64 o)) : B m s' := by
  refine ⟨hsp, fun p hp i hi => ?_, fun r hr hn' => absurd (slots_all r hr) hn',
    fun p hp => (hs p (fun h => hp (hw p h))).trans (h.same p hp), fun p hp => hk p (h.kept p hp)⟩
  have hb := slots_bound p hp
  simp only [List.length_map, List.length_range] at hi
  change s'.dmem.get? (fb m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) = _
  rw [addr_add, hs _ (hn _ (by omega) (by omega)), ← addr_add]
  exact h.frame p hp i (by simpa using hi)

/-- No table write changes any byte in the frame. -/
theorem table_off_frame {m : MachineData} (h : ScaledFillPre m) {o : Nat} (ho : o < 208) :
    ¬ InRange (dst m) scaledBytes (fb m + BitVec.ofNat 64 o) := by
  exact not_inRange_of_apart (h.2.2.1.elim Or.inr Or.inl) (stack_noWrap h.1) h.2.1.2 ho

theorem frameByteNat {m : MachineData} (hp : ScaledFillPre m) {i : Nat} (hi : i < 208) :
    (fb m + BitVec.ofNat 64 i).toNat = (fb m).toNat + i := by
  have hn := stack_noWrap hp.1
  change (fb m).toNat + 208 ≤ 2 ^ 64 at hn
  exact toNat_add_ofNat' (by omega)

theorem Loc.keep {m : MachineData} {t : Nat} {d d' : DataMem} (h : Loc m t d)
    (hs : ∀ i < 208, d'.get? (fb m + BitVec.ofNat 64 i) = d.get? (fb m + BitVec.ofNat 64 i)) : Loc m t d' := by
  have keep : ∀ {w off}, off + 8 ≤ 208 → WordAt d (fb m + BitVec.ofNat 64 off) w →
      WordAt d' (fb m + BitVec.ofNat 64 off) w := fun ho hw i hi => by
    rw [NativeRustcVm.length_wordBytes] at hi
    rw [addr_add, hs _ (by omega), ← addr_add]
    exact hw i (by rwa [NativeRustcVm.length_wordBytes])
  exact ⟨by simpa using keep (off := 0) (by native_decide) (by simpa using h.desc),
    fun i hi => keep (by omega) (h.ptr i hi), fun i hi => keep (by omega) (h.count i hi),
    keep (by native_decide) h.c0, keep (by native_decide) h.c2⟩

theorem Built.keep {m : MachineData} {t k : Nat} {d d' : DataMem} (h : Built m t k d)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hr : ∀ j < 11 * t + k, ∀ p, InRange (tab m j) 1536 p → ¬ R p) : Built m t k d' := by
  intro j hj
  obtain ⟨hz, hb⟩ := h j hj
  refine ⟨hz, NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi => hr j hj _ ?_⟩
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hz] at hi
  exact NativeRustcVm.inRange_add hi (by native_decide)

private theorem wordOk_spec {S : SState} {o : Nat} {f : Form} (h : wordOk S o f = true) :
    ∃ v, written 0 o S v ∧ checkF 40 v f = true := by
  unfold wordOk at h
  split at h
  · rename_i v hv
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact ⟨v, h.2, h.1⟩
  · cases h

variable [Host] {k : Nat} (hp : Placed code k)
include hp

theorem hbi {b : List Directive} {i : Nat} (hi : b.IsInfixAt code i) (hne : b ≠ []) :
    b.IsInfixAt Host.prog (k + i) := hi.trans hp.1 hne

omit hp in
private theorem lower_word {e : Env} {s : MachineData} (hm : Match e lowerOut s)
    {b : BitVec 64} (hb : e.regions[0]? = some (b, 1536)) {o : Nat} (ho : o + 8 ≤ 1536)
    {f : Form} {w : UInt64} (hc : wordOk lowerOut o f = true) (hs : Sound e [] w.toBitVec f) :
    WordAt s.dmem (b + BitVec.ofNat 64 o) w := by
  obtain ⟨v, hv, hc⟩ := wordOk_spec hc
  have hw := wordAt_write hm hb ho hv
  rwa [(sound_of_checkF hc).eq hs, UInt64.ofBitVec_toBitVec] at hw
omit hp in

private theorem form_reg {e : Env} {S : SState} {s : MachineData} (hm : Match e S s)
    {r : XReg} {f : Form} {w : BitVec 64} {fuel : Nat} (hc : (S.reg r).map (checkF fuel · f) = some true)
    (hs : Sound e [] w f) : (s.regs.getXReg r).toBitVec = w := by
  obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hc
  exact (hm.regs r v hv).trans ((sound_of_checkF hc).eq hs)
omit hp in
private theorem sign_reg {e : Env} {S : SState} {s : MachineData} (hm : Match e S s)
    {r : XReg} {f : Form} {w : BitVec 64}
    (hc : (S.reg r).map (fun v => checkF 40 (asr63 v) (sarF f)) = some true) (hs : Sound e [] w f) :
    UnOp.apply (.shift .ASR 63) .W64 (s.regs.getXReg r).toBitVec = UnOp.apply (.shift .ASR 63) .W64 w := by
  obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp hc
  rw [hm.regs r v hv, EWSquare.asr63_apply w]
  exact (sound_of_checkF hc).eq (sound_sar hs)

omit hp in

private theorem sound_reg {e : Env} {r : XReg} {w : UInt64} (h : e.regs r = w.toBitVec) :
    Sound e [] w.toBitVec (atomF (r.idx + 1)) := by
  rw [← h, ← keyVal_reg (tbl := []) r]
  exact sound_atom _

/-- The first half of a window is written by `b4`; the second half starts with index zero. -/
theorem lower_step {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState} {t j : Nat}
    (ht : t < 3) (hj : j < 11) (hpc : s.pc = Host.addrOf (k + b4Offset)) (h : TInv m t j s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = Host.addrOf (k + b5Offset) ∧
      (let q := (limbAcc (mono m t) j).2
       UInv m (11 * t + j) q (windowAcc q 5).2 0 s'.data) ∧
      s'.data.regs.SP = s.data.regs.SP ∧ Kept s.data.dmem s'.data.dmem ∧
      SameOutside s.data.dmem s'.data.dmem (InRange (tab m (11 * t + j)) 1536)) s := by
  let w := 11 * t + j
  let q := (limbAcc (mono m t) j).2
  let e := Env.ofMachine s.data [(tab m w, 1536)]
  have hr := tab_readable hpre h.body.kept (j := w) (by dsimp [w]; omega)
  have hwf : e.WF := wf_one hr.1 hr.2
  have hm : Match e lowerS s.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨h.x15.trans (BitVec.add_zero _).symm, h.x17, h.x13, h.x14, trivial⟩ trivial trivial trivial
  obtain ⟨hsp, hw, hx2, hx15, hx17, hx18, hx13, hx14, hp0, hp1, hp2, hsh0, hsh1, hsh2, hentries⟩ := lower_facts
  refine exec_at (hbi hp b4_in_code (by native_decide)) lower_run hwf hpc hm fun s' hs hpc' => .done _ ⟨?_, ?_,
    Match.sp_eq hm hs hsp, hs.kept hwf, ?_⟩
  · change s'.pc = Host.addrOf (k + b4Offset + b4.length) at hpc'
    rw [hpc', Nat.add_assoc, b4_next]
  · obtain ⟨hw0, hv0⟩ := window_forms limbProj_c0 5 (sound_reg (e := e) (r := .X3) (congrArg UInt64.toBitVec h.x3))
    obtain ⟨hw1, hv1⟩ := window_forms limbProj_c1 5 (sound_reg (e := e) (r := .X2) (congrArg UInt64.toBitVec h.x2))
    obtain ⟨hw2, hv2⟩ := window_forms limbProj_c2 5 (sound_reg (e := e) (r := .X1) (congrArg UInt64.toBitVec h.x1))
    let p := (windowAcc q 5).2
    have p0 : (s'.data.regs.getXReg .X11).toBitVec = p.c0.toBitVec := form_reg hs hp0 hv0
    have p1 : (s'.data.regs.getXReg .X12).toBitVec = p.c1.toBitVec := form_reg hs hp1 hv1
    have p2 : (s'.data.regs.getXReg .X0).toBitVec = p.c2.toBitVec := form_reg hs hp2 hv2
    refine ⟨?_, ?_, hs.regs _ _ hx17,
      hs.regs _ _ hx13, hs.regs _ _ hx14, hs.regs _ _ hx18, ?_,
      UInt64.toBitVec_inj.mp p0, UInt64.toBitVec_inj.mp p1, UInt64.toBitVec_inj.mp p2,
      sign_reg hs (r := .X9) hsh0 hv0, sign_reg hs (r := .X10) hsh1 hv1,
      sign_reg hs (r := .X1) hsh2 hv2⟩
    · intro i hi hwi
      have hi' : i < (windowAcc q 5).1.toList.length := by rw [Array.length_toList, size_windowAcc]; exact hi
      have hf {r : XReg} {pr : EW → UInt64}
          (hp : List.Forall₂ (fun e' F => Sound e [] (pr e').toBitVec F) (windowAcc q 5).1.toList (F r).1) :
          Sound e [] (pr ((Scaled.window q).1[i]'hwi)).toBitVec ((F r).1.getD i []) := by
        have hsnd := hp.get hi' (by rw [← hp.length_eq]; exact hi')
        simp only [List.get_eq_getElem, Array.getElem_toList] at hsnd
        rw [window_lower q hi, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [← hp.length_eq]; exact hi'), Option.getD_some]
        exact hsnd
      obtain ⟨ha, hb, hc⟩ := hentries i hi
      refine NativeRustcVm.ewAt_iff.mpr ⟨lower_word hs rfl (by omega) ha (hf hw0), ?_, ?_⟩
      · rw [addr_add]; exact lower_word hs rfl (by omega) hb (hf hw1)
      · rw [addr_add]; exact lower_word hs rfl (by omega) hc (hf hw2)
    · exact (hs.regs .X15 _ hx15).trans (BitVec.add_zero _)
    · refine (hs.regs .X2 _ hx2).trans ?_
      change tab m w + 16#64 = tab m w + 0#64 + 16#64
      rw [BitVec.add_zero]
  · intro p hp'
    apply same_region hs hwf (r := 0) (b := tab m w) (N := 1536) (lo := 0) (hi := 768) rfl
      (fun a ha => ⟨(hw a ha).1, Nat.zero_le _, (hw a ha).2⟩)
    rw [Sym.inRange_iff hr.2] at hp'
    omega

omit hp [Host] in
private theorem or32 {i : Nat} (hi : i < 32) :
    BitVec.ofNat 64 i ||| 32#64 = BitVec.ofNat 64 (32 + i) := by
  interval_cases i <;> native_decide

/-- One upper iteration reads the lower cell, adds the power and writes the paired upper cell. -/
theorem upper_step {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState} {j i : Nat}
    (hj : j < 33) (hi : i < 32) (hk : Kept m.dmem s.data.dmem)
    {q : EW} (hpc : s.pc = Host.addrOf (k + b5Offset)) (h : UInv m j q (windowAcc q 5).2 i s.data) :
    Eventually (step1 Host.exe) (fun s' =>
      s'.pc = (if i + 1 < 32 then Host.addrOf (k + b5Offset) else Host.addrOf (k + b6Offset)) ∧
      UInv m j q (windowAcc q 5).2 (i + 1) s'.data ∧
      s'.data.regs.SP = s.data.regs.SP ∧ Kept s.data.dmem s'.data.dmem ∧
      SameOutside s.data.dmem s'.data.dmem (InRange (tab m j) 1536)) s := by
  let e := Env.ofMachine s.data [(cell m j i, 24), (cell m j (32 + i), 24)]
  have hr0 := cell_readable hpre hk hj (i := i) (by omega)
  have hr1 := cell_readable hpre hk hj (i := 32 + i) (by omega)
  have h0 := cell_toNat hpre hj (i := i) (by omega)
  have h1 := cell_toNat hpre hj (i := 32 + i) (by omega)
  have hwf : e.WF := Env.wf_of ⟨hr0, hr1, trivial⟩ (List.pairwise_pair.mpr (Or.inl (by
    change (cell m j i).toNat + 24 ≤ (cell m j (32 + i)).toNat
    rw [h0, h1]; omega)))
  have hm : Match e upperS s.data := by
    refine match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl ⟨h.x2, h.x14, trivial⟩
      trivial trivial ⟨?_, trivial⟩
    change upperAddr.eval e = cell m j (32 + i) + 0#64
    simp only [upperAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.add_zero]
    rw [show e.regs .X18 = _ from h.x18, show e.regs .X15 = _ from h.x15, or32 hi, BitVec.add_comm]
    change tab m j + BitVec.ofNat 64 (32 + i) * BitVec.ofNat 64 24 = _
    rw [← BitVec.ofNat_mul]
    exact congrArg (tab m j + ·) (congrArg (BitVec.ofNat 64) (by omega))
  obtain ⟨hsp, hw, hx2, hx18, hregs, ha, hb, hc⟩ := upper_facts
  have hn : nextIndex.eval e = BitVec.ofNat 64 (i + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64,
      show e.regs .X18 = _ from h.x18]
    exact (BitVec.ofNat_add (n := 64) i 1).symm
  refine exec_at (hbi hp b5_in_code (by native_decide)) upper_run hwf hpc hm fun s' hs hpc' => .done _ ?_
  have hbranch : s'.pc = if i + 1 < 32 then Host.addrOf (k + b5Offset) else Host.addrOf (k + b6Offset) := by
    have he : (SBool.not (.cmp .eq .W64 nextIndex (.lit 32))).eval e = decide (i + 1 < 32) := by
      change (!(CmpOp.apply .eq .W64 (nextIndex.eval e) 32#64)) = _
      rw [hn, CmpOp.apply, low_W64, low_W64, ofNat_beq (by omega : i + 1 < 2 ^ 64) (by decide : 32 < 2 ^ 64)]
      by_cases hlt : i + 1 < 32
      · rw [decide_eq_true hlt, decide_eq_false (show i + 1 ≠ 32 by omega)]; rfl
      · rw [decide_eq_false hlt, decide_eq_true (show i + 1 = 32 by omega)]; rfl
    simp only [PcOk] at hpc'
    rw [hpc', he, hp.label label_5_at, Nat.add_assoc, b5_next, show label_5Offset = b5Offset from rfl]
    simp
  have hsame : SameOutside s.data.dmem s'.data.dmem (InRange (cell m j (32 + i)) 24) := by
    intro p hp'
    exact same_region hs hwf (r := 1) (N := 24) (lo := 0) (hi := 24) rfl
      (fun a ha => ⟨(hw a ha).1, Nat.zero_le _, (hw a ha).2⟩) p
      (by rw [Sym.inRange_iff hr1.2] at hp'; simpa using hp')
  have hold := h.mem i (by omega) (by rw [window_size]; omega)
  let low := (windowAcc q 5).1[i]'(by rw [size_windowAcc]; exact hi)
  let p := (windowAcc q 5).2
  rw [window_lower q hi] at hold
  have hlo0 : e.load 0 0 8 = low.c0.toBitVec := load_word (by
    change WordAt s.data.dmem (cell m j i + BitVec.ofNat 64 0) low.c0
    rw [add_ofNat_zero]; exact hold.limb0)
  have hlo1 : e.load 0 8 8 = low.c1.toBitVec := load_word hold.limb1
  have hlo2 : e.load 0 16 8 = low.c2.toBitVec := load_word hold.limb2
  have hv : EWAt s'.data.dmem (cell m j (32 + i)) (low + p) := by
    have ea := wordAt_write hs (r := 1) (n := 24) (a := cell m j (32 + i)) rfl (by native_decide) ha
    have eb := wordAt_write hs (r := 1) (n := 24) (a := cell m j (32 + i)) rfl (by native_decide) hb
    have ec := wordAt_write hs (r := 1) (n := 24) (a := cell m j (32 + i)) rfl (by native_decide) hc
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlo0, hlo1, hlo2,
      show e.regs .X11 = p.c0.toBitVec from congrArg UInt64.toBitVec h.p0,
      show e.regs .X12 = p.c1.toBitVec from congrArg UInt64.toBitVec h.p1,
      show e.regs .X0 = p.c2.toBitVec from congrArg UInt64.toBitVec h.p2, ← UInt64.toBitVec_xor,
      UInt64.ofBitVec_toBitVec, add_ofNat_zero] at ea eb ec
    exact NativeRustcVm.ewAt_iff.mpr ⟨ea, eb, ec⟩
  have hreg (r : XReg) (hr : r ∈ [XReg.X0, .X1, .X9, .X10, .X11, .X12, .X13, .X14, .X15, .X17])
      (hv : upperS.reg r = some (.reg r)) : s'.data.regs.getXReg r = s.data.regs.getXReg r :=
    Match.reg_eq hm hs hv ((hregs r hr).trans hv)
  have h14 : s'.data.regs.X14.toBitVec = 24#64 := hs.regs .X14 _ ((hregs _ (by simp)).trans rfl)
  refine ⟨hbranch, ⟨?_, ?_, ?_, ?_, h14, (hs.regs _ _ hx18).trans hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    Match.sp_eq hm hs hsp, hs.kept hwf, ?_⟩
  · intro l hl hwl
    by_cases hlt : l < 32 + i
    · refine ewAt_keep (h.mem l hlt hwl) hsame fun a ha hb => ?_
      have hrl := cell_readable hpre hk hj (i := l) (by omega)
      rw [Sym.inRange_iff hrl.2, cell_toNat hpre hj (by omega)] at ha
      rw [Sym.inRange_iff hr1.2, h1] at hb
      omega
    · have he : l = 32 + i := by omega
      subst l
      simpa only [window_upper q hi] using hv
  · exact (congrArg UInt64.toBitVec (hreg .X15 (by simp) rfl)).trans h.x15
  · exact (congrArg UInt64.toBitVec (hreg .X17 (by simp) rfl)).trans h.x17
  · exact (congrArg UInt64.toBitVec (hreg .X13 (by simp) rfl)).trans h.x13
  · change (s'.data.regs.getXReg .X2).toBitVec = _
    rw [hs.regs .X2 _ hx2]
    change cell m j i + BitVec.ofNat 64 40 = cell m j (i + 1) + BitVec.ofNat 64 16
    simp only [cell, addr_add]
    exact congrArg (dst m + ·) (congrArg (BitVec.ofNat 64) (by omega))
  · exact (hreg .X11 (by simp) rfl).trans h.p0
  · exact (hreg .X12 (by simp) rfl).trans h.p1
  · exact (hreg .X0 (by simp) rfl).trans h.p2
  · exact (congrArg (UnOp.apply (.shift .ASR 63) .W64 ∘ UInt64.toBitVec) (hreg .X9 (by simp) rfl)).trans h.s0
  · exact (congrArg (UnOp.apply (.shift .ASR 63) .W64 ∘ UInt64.toBitVec) (hreg .X10 (by simp) rfl)).trans h.s1
  · exact (congrArg (UnOp.apply (.shift .ASR 63) .W64 ∘ UInt64.toBitVec) (hreg .X1 (by simp) rfl)).trans h.s2
  · intro a ha'
    exact hsame a fun hz => ha' (Arrays.inRange_mono hz (by omega))

theorem upper_loop {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState} {j i : Nat}
    (hj : j < 33) (hi : i < 32) (hk : Kept m.dmem s.data.dmem)
    {q : EW} (hpc : s.pc = Host.addrOf (k + b5Offset)) (h : UInv m j q (windowAcc q 5).2 i s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = Host.addrOf (k + b6Offset) ∧
      UInv m j q (windowAcc q 5).2 32 s'.data ∧
      s'.data.regs.SP = s.data.regs.SP ∧ Kept s.data.dmem s'.data.dmem ∧
      SameOutside s.data.dmem s'.data.dmem (InRange (tab m j) 1536)) s := by
  refine Eventually.bind (upper_step hp hpre hj hi hk hpc h) fun s' ⟨hc, h', hsp, hk', hs⟩ => ?_
  by_cases hn : i + 1 < 32
  · refine Eventually.mono (upper_loop hpre hj hn (fun a ha => hk' a (hk a ha)) (by simpa [hn] using hc) h')
      fun s'' ⟨hpc'', h'', hsp'', hk'', hs''⟩ => ⟨hpc'', h'', hsp''.trans hsp,
      fun a ha => hk'' a (hk' a ha), fun a ha => (hs'' a ha).trans (hs a ha)⟩
  · have e : i + 1 = 32 := by omega
    exact .done _ ⟨by simpa [hn] using hc, e ▸ h', hsp, hk', hs⟩
termination_by 32 - i
decreasing_by omega

omit hp in
private theorem double_eval (e : Env) {r s : XReg} {x : UInt64}
    (hx : e.regs r = x.toBitVec)
    (hs : UnOp.apply (.shift .ASR 63) .W64 (e.regs s) = UnOp.apply (.shift .ASR 63) .W64 x.toBitVec) :
    (doublePower r s).eval e = (mulX x).toBitVec := by
  simp only [doublePower, asr63, Sym.eval, hx, hs]
  rw [EWSquare.timesX_apply, mulX_toBitVec]

/-- Assemble the two halves, advance the power, and branch iff there is another table in the limb. -/
theorem table_step {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState} {t j : Nat}
    (ht : t < 3) (hj : j < 11) (hpc : s.pc = Host.addrOf (k + b4Offset)) (h : TInv m t j s.data) :
    Eventually (step1 Host.exe) (fun s' =>
      s'.pc = (if j + 1 < 11 then Host.addrOf (k + b4Offset) else Host.addrOf (k + b7Offset)) ∧
      TInv m t (j + 1) s'.data) s := by
  let w := 11 * t + j
  have hw : w < 33 := by dsimp [w]; omega
  let q := (limbAcc (mono m t) j).2
  refine Eventually.bind (lower_step hp hpre ht hj hpc h) fun s1 ⟨hc1, hu1, hsp1, hk1, hs1⟩ => ?_
  refine Eventually.bind (upper_loop hp hpre hw (i := 0) (by native_decide)
    (fun p hmap => hk1 p (h.body.kept p hmap)) hc1 hu1) fun s2 ⟨hc2, hu2, hsp2, hk2, hs2⟩ => ?_
  have hs : SameOutside s.data.dmem s2.data.dmem (InRange (tab m w) 1536) :=
    fun p h => (hs2 p h).trans (hs1 p h)
  have hframe (o : Nat) (ho : o < 208) : ¬ InRange (tab m w) 1536 (fb m + BitVec.ofNat 64 o) :=
    fun h => table_off_frame hpre ho (tab_subset hw le_rfl h)
  have hsp : s2.data.regs.SP.toBitVec = fb m := by rw [hsp2, hsp1]; exact h.body.sp
  have hb : B m s2.data := h.body.transfer hsp (fun p hmap => hk2 p (hk1 p hmap)) hs
    (fun p h => Or.inl (tab_subset hw le_rfl h)) (fun o _ ho => hframe o ho)
  let e := Arrays.frameEnv m s2.data 208
  obtain ⟨hwf, _⟩ := hb.exit_match hpre.1 (by native_decide) (by native_decide)
  have hm : Match e tableEndS s2.data := match_ofMachine
    ⟨rfl, fun _ => frame_aligned hpre.1 (by native_decide) (by native_decide), trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) ⟨hu2.x13, trivial⟩ trivial trivial trivial
  obtain ⟨hSP, hmem, h15, h17, h13, h14, h3, h2, h1⟩ := tableEnd_facts
  refine exec_at (hbi hp b6_in_code (by native_decide)) tableEnd_run hwf hc2 hm fun s' hm' hc' => .done _ ?_
  have hdm : s'.data.dmem = s2.data.dmem := hm'.dmem_eq hwf hmem
  have hstop := word_keep h.stop hs fun i hi => by rw [addr_add]; exact hframe _ (by omega)
  have hstopload : (loadWord 40).eval e = tab m (11 * t + 11) :=
    (load_word hstop).trans (UInt64.toBitVec_ofBitVec _)
  have ha15 : (Sym.bin .add .W64 (.reg .X15) (.lit 1536)).eval e = tab m (11 * t + (j + 1)) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show e.regs .X15 = _ from hu2.x15]
    rw [addr_add]
    exact congrArg (dst m + ·) (congrArg (BitVec.ofNat 64) (by dsimp [w]; omega))
  have ha17 : (Sym.bin .add .W64 (.reg .X17) (.lit 1536)).eval e = tab m (11 * t + (j + 1)) + 16#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show e.regs .X17 = _ from hu2.x17]
    have he : tab m w + BitVec.ofNat 64 1536 = tab m (11 * t + (j + 1)) := by
      rw [addr_add]
      exact congrArg (dst m + ·) (congrArg (BitVec.ofNat 64) (by dsimp [w]; omega))
    calc
      tab m w + 16#64 + BitVec.ofNat 64 1536 = (tab m w + BitVec.ofNat 64 1536) + 16#64 := by ac_rfl
      _ = _ := congrArg (· + 16#64) he
  refine ⟨?_, ?_⟩
  · have htest : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X15) (.lit 1536)) (loadWord 40))).eval e =
        decide (j + 1 < 11) := by
      change (!(CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.reg .X15) (.lit 1536)).eval e)
        ((loadWord 40).eval e))) = _
      rw [ha15, hstopload, CmpOp.apply, low_W64, low_W64]
      have he : (tab m (11 * t + (j + 1)) == tab m (11 * t + 11)) = decide (j + 1 = 11) := by
        by_cases hn : j + 1 = 11
        · simp [hn]
        · rw [decide_eq_false hn]
          apply beq_eq_false_iff_ne.mpr
          intro he
          have he' : (BitVec.ofNat 64 (1536 * (11 * t + (j + 1)))).toNat =
              (BitVec.ofNat 64 (1536 * (11 * t + 11))).toNat := by
            apply congrArg BitVec.toNat
            change dst m + BitVec.ofNat 64 _ = dst m + BitVec.ofNat 64 _ at he
            bv_omega
          simp only [BitVec.toNat_ofNat] at he'
          omega
      rw [he]
      by_cases hn : j + 1 < 11
      · rw [decide_eq_true hn, decide_eq_false (by omega : j + 1 ≠ 11)]; rfl
      · rw [decide_eq_false hn, decide_eq_true (by omega : j + 1 = 11)]; rfl
    simp only [PcOk] at hc'
    rw [hc', htest, hp.label label_4_at, Nat.add_assoc, b6_next, show label_4Offset = b4Offset from rfl]
    simp
  · have hb' : B m s'.data := hb.transfer (hm'.sp.trans (by rw [hSP]; exact BitVec.add_zero _)) (hm'.kept hwf)
      (W := fun _ => False) (fun p _ => congrArg (·.get? p) hdm) (fun _ h => h.elim) (fun _ _ _ => id)
    have hfr : ∀ i < 208, s'.data.dmem.get? (fb m + BitVec.ofNat 64 i) =
        s.data.dmem.get? (fb m + BitVec.ofNat 64 i) := fun i hi => by rw [hdm]; exact hs _ (hframe i hi)
    have keep : ∀ {o v}, o + 8 ≤ 208 → WordAt s.data.dmem (fb m + BitVec.ofNat 64 o) v →
        WordAt s'.data.dmem (fb m + BitVec.ofNat 64 o) v := by
      intro o v ho hv i hi
      rw [addr_add, hfr _ (by rw [NativeRustcVm.length_wordBytes] at hi; omega), ← addr_add]
      exact hv i hi
    refine ⟨hb', h.loc.keep hfr, keep (by native_decide) h.tag, keep (by native_decide) h.c1, hdm.symm ▸ hstop,
      ?_, (hm'.regs _ _ h15).trans ha15, (hm'.regs _ _ h17).trans ha17, hm'.regs _ _ h13,
      (hm'.regs _ _ h14).trans hu2.x14, ?_, ?_, ?_⟩
    · intro l hl
      have hsize := done_size m ht j
      have hdone : (done m t (j + 1)).getD l #[] =
          if l = w then (Scaled.window q).1 else (done m t j).getD l #[] := by
        rw [done_push]
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsize, w]
        split <;> rfl
      by_cases hlw : l = w
      · subst l
        rw [hdone, ite_eq_left rfl]
        refine ⟨window_size q, NativeRustcVm.ewsAt_iff.mpr fun i hi => ?_⟩
        have hi' : i < (Scaled.window q).1.size := by simpa using hi
        rw [Array.getElem_toList, hdm]
        exact hu2.mem i (by rw [window_size] at hi'; exact hi') hi'
      · rw [hdone, ite_eq_right hlw, hdm]
        have hprev := h.prior.keep hs fun l hl p hp' hz => by
          have hl' : l < w := hl
          have hnl := (tab_readable hpre h.body.kept (j := l) (by omega)).2
          have hn := (tab_readable hpre h.body.kept hw).2
          rw [Sym.inRange_iff hnl, tab_toNat hpre (by omega)] at hp'
          rw [Sym.inRange_iff hn, tab_toNat hpre hw] at hz
          omega
        exact hprev l (by dsimp [w] at hlw; omega)
    · apply UInt64.toBitVec_inj.mp
      rw [limbAcc_succ, window_next]
      exact (hm'.regs .X3 _ h3).trans (double_eval e (congrArg UInt64.toBitVec hu2.p0) hu2.s0)
    · apply UInt64.toBitVec_inj.mp
      rw [limbAcc_succ, window_next]
      exact (hm'.regs .X2 _ h2).trans (double_eval e (congrArg UInt64.toBitVec hu2.p1) hu2.s1)
    · apply UInt64.toBitVec_inj.mp
      rw [limbAcc_succ, window_next]
      exact (hm'.regs .X1 _ h1).trans (double_eval e (congrArg UInt64.toBitVec hu2.p2) hu2.s2)

end

end NativeRustcVmArm.Field.ScaledFill
