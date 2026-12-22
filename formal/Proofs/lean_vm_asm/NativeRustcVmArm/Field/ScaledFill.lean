module

public import NativeRustcVmArm.Field.ScaledFill.Table

/-! `Scaled::fill` on AArch64: a 208-byte frame carries three limb descriptors and the saved
registers. Each descriptor supplies eleven window tables. The limb step multiplies the monomial
by `y` using `y³ = y + 1`; the window step in `Table` multiplies its power by `x⁶`. -/

namespace NativeRustcVmArm.Field.ScaledFill

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.ScaledFill
  NativeRustcVmArm.Field NativeRustcVmArm.Arrays
open NativeRustcVm (EWAt EWsAt WordAt ewOf)
open NativeRustcVm.Field

@[expose] public section

/-- At the head of a limb the previous tables and descriptors are intact, and X9 carries the
middle limb of the new monomial until it is stored by `b2`. -/
structure Head (m : MachineData) (t : Nat) (s : MachineData) : Prop where
  body : B m s
  loc : Loc m t s.dmem
  prior : Built m t 0 s.dmem
  x8 : s.regs.X8.toBitVec = BitVec.ofNat 64 t
  x9 : s.regs.X9 = (mono m t).c1
  x13 : s.regs.X13.toBitVec = 27#64
  x14 : s.regs.X14.toBitVec = 24#64

end

private theorem geo {m : MachineData} (h : ScaledFillPre m) : Geo m 208 scaledFillStack :=
  ⟨h.1, by native_decide, le_rfl⟩

private theorem readLocal [Labels] {m s : MachineData} {o : Nat} {v : UInt64}
    (h : WordAt s.dmem (fb m + BitVec.ofNat 64 o) v) :
    (loadWord o).eval (Arrays.frameEnv m s 208) = v.toBitVec := load_word h

private theorem mo_next (m : MachineData) {t : Nat} (ht : t < 3) :
    mono m (t + 1) = (mono m t).timesY := by interval_cases t <;> rfl

private theorem keep_scratch {m : MachineData} (hpre : ScaledFillPre m) {d d' : DataMem} {Lo Hi : Nat}
    (hs : SameOutside d d' (fun p => (fb m).toNat + Lo ≤ p.toNat ∧ p.toNat < (fb m).toNat + Hi))
    {o : Nat} (ho : o + 8 ≤ 208) (ha : o + 8 ≤ Lo ∨ Hi ≤ o) {x : UInt64}
    (hx : WordAt d (fb m + BitVec.ofNat 64 o) x) : WordAt d' (fb m + BitVec.ofNat 64 o) x :=
  word_keep hx hs fun i hi => by rw [addr_add, frameByteNat hpre (by omega)]; omega

private theorem body_frame [Labels] {m s s' : MachineData} (hpre : ScaledFillPre m) (h : B m s)
    {S : SState} (hm : Match (Arrays.frameEnv m s 208) S s') (hwf : (Arrays.frameEnv m s 208).WF)
    (hsp : S.sp = .ptr 0 0) {Lo Hi : Nat} (hHi : Hi ≤ 112)
    (hwr : ∀ w ∈ S.mem, w.r = 0 ∧ Lo ≤ w.off ∧ w.off + w.n ≤ Hi) :
    B m s' ∧ SameOutside s.dmem s'.dmem (fun p => (fb m).toNat + Lo ≤ p.toNat ∧ p.toNat < (fb m).toNat + Hi) := by
  have hs := same_region hm hwf (r := 0) (N := 208) (b := fb m) rfl hwr
  refine ⟨h.transfer ?_ (hm.kept hwf) hs ?_ ?_, hs⟩
  · rw [hm.sp, hsp]; exact BitVec.add_zero _
  · intro p hp
    right
    rw [Sym.inRange_iff (show NoWrap (fb m) 208 from stack_noWrap hpre.1)]
    omega
  · intro o hlo hhi
    rw [frameByteNat hpre hhi]
    omega

private theorem frame_away {m : MachineData} (hpre : ScaledFillPre m) {j : Nat} (hj : j < 33)
    {p : BitVec 64} {Lo Hi : Nat} (hHi : Hi ≤ 208) (hp : InRange (tab m j) 1536 p) :
    ¬ ((fb m).toNat + Lo ≤ p.toNat ∧ p.toNat < (fb m).toNat + Hi) := by
  have hdst := tab_subset hj (Nat.le_refl _) hp
  rw [Sym.inRange_iff hpre.2.1.2] at hdst
  change (dst m).toNat ≤ p.toNat ∧ p.toNat < (dst m).toNat + scaledBytes at hdst
  have hA := hpre.2.2.1
  change (dst m).toNat + scaledBytes ≤ (fb m).toNat ∨ (fb m).toNat + 208 ≤ (dst m).toNat at hA
  omega

section
variable [Host] {k : Nat} (hp : Placed code k)
include hp

private theorem enter {m : MachineData} (hpre : ScaledFillPre m) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + b2Offset) ∧ Head m 0 s.data)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let e := dataEnv m m 208 m.regs.X1.toBitVec 24
  have g := geo hpre
  have hr := hpre.2.2.2.1
  have hwf : e.WF := dataEnv_wf g (fun _ h => h) hr (frameApart g hpre.2.2.2.2)
  have hm : Match e entryS m := match_data (o := 208) (r := .X1) g
    (BitVec.sub_add_cancel _ _).symm rfl
  obtain ⟨hsp, hs, hw, h8, h9, h13, h14, hD, h24, h32, hgroup⟩ := entry_facts
  refine exec_then (hbi hp b0_in_code (by native_decide)) entry_run hwf hm fun s hm' hc => .done _ ⟨?_, ?_⟩
  · change s.pc = Labels.label label_2 at hc
    exact hc.trans (hp.label label_2_at)
  · have hb : B m s.data := by
      refine ⟨?_, slotsAt_of_writes hm' hs, fun r hr hn => absurd (slots_all r hr) hn, ?_, hm'.kept hwf⟩
      · rw [hm'.sp, hsp]; exact BitVec.add_zero _
      · intro p hp'
        refine hm'.get?_mem0 hwf fun ⟨w, hw', b, sz, hh, hlo, hhi⟩ => hp' (Or.inr ?_)
        obtain ⟨he, hn⟩ := hw w hw'
        rw [he] at hh
        change some (fb m, 208) = some (b, sz) at hh
        cases hh
        exact written_stack g hn hlo hhi
    have ha : arg m = ⟨UInt64.ofBitVec (e.load 1 0 8), UInt64.ofBitVec (e.load 1 8 8),
        UInt64.ofBitVec (e.load 1 16 8)⟩ := by
      have he := ewOf_loads e 1 0
      rw [add_ofNat_zero] at he
      exact he
    have hword {o : Nat} {v : Sym} (ho : o + 8 ≤ 208) (hw : written 0 o entryOut v) :=
      wordAt_write hm' (r := 0) (a := fb m) (n := 208) rfl ho hw
    refine ⟨hb, ⟨?_, ?_, ?_, ?_, ?_⟩, fun j hj => by omega, hm'.regs _ _ h8, ?_,
      hm'.regs _ _ h13, hm'.regs _ _ h14⟩
    · have h := hword (by native_decide) hD
      rwa [add_ofNat_zero] at h
    · intro i hi
      have h := hword (by omega) (hgroup i hi).1
      have he : (mkBin .add .W64 (.reg .X0) (.lit (16896 * i))).eval e = tab m (11 * i) := by
        rw [eval_mkBin]
        change BinOp.apply .add .W64 (dst m) (BitVec.ofNat 64 (16896 * i)) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        exact congrArg (dst m + ·) (congrArg (BitVec.ofNat 64) (by omega))
      rwa [he] at h
    · intro i hi
      have hh := hword (o := 72 + 16 * i) (v := .lit 11) (by omega) (hgroup i hi).2
      exact hh
    · rw [show (mono m 0).c0 = (arg m).c0 from rfl, ha]
      exact hword (o := 32) (v := .load 1 0 8) (by native_decide) h32
    · rw [show (mono m 0).c2 = (arg m).c2 from rfl, ha]
      exact hword (o := 24) (v := .load 1 16 8) (by native_decide) h24
    · exact (reg_word hm' h9).trans (congrArg EW.c1 ha.symm)

/-- Load the descriptor and set the bound and first power of a limb. -/
private theorem head {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState} {t : Nat}
    (ht : t < 3) (hc : s.pc = Host.addrOf (k + b2Offset)) (h : Head m t s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = Host.addrOf (k + b4Offset) ∧ TInv m t 0 s'.data) s := by
  let e := Arrays.frameEnv m s.data 208
  obtain ⟨hwf, _⟩ := h.body.exit_match hpre.1 (by native_decide) (by native_decide)
  have hm : Match e (headS t) s.data := by
    refine match_ofMachine ⟨rfl, fun _ => frame_aligned hpre.1 (by native_decide) (by native_decide), trivial⟩
      (h.body.sp.trans (BitVec.add_zero _).symm) ⟨h.x8, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change e.load 0 0 8 = fb m + BitVec.ofInt 64 64
    have hv := load_word (env := e) (r := 0) (o := 0) (by
      change WordAt s.data.dmem (fb m + BitVec.ofNat 64 0) _
      rw [add_ofNat_zero]; exact h.loc.desc)
    exact hv.trans (UInt64.toBitVec_ofBitVec _)
  have hcount : (loadWord (72 + 16 * t)).eval e = (11 : UInt64).toBitVec := readLocal (h.loc.count t ht)
  have hptr : (loadWord (64 + 16 * t)).eval e = tab m (11 * t) :=
    (readLocal (h.loc.ptr t ht)).trans (UInt64.toBitVec_ofBitVec _)
  refine exec_at (hbi hp b2_in_code (by native_decide)) (head_run ht) hwf hc hm fun s2 hm2 hc2 => ?_
  have hc2' : s2.pc = Host.addrOf (k + b3Offset) := by
    have htest : (SBool.cmp .eq .W64 (loadWord (72 + 16 * t)) (.lit 0)).eval e = false := by
      change CmpOp.apply .eq .W64 ((loadWord (72 + 16 * t)).eval e) 0#64 = false
      rw [hcount]
      native_decide
    change s2.pc = (if (SBool.cmp .eq .W64 (loadWord (72 + 16 * t)) (.lit 0)).eval e
      then Labels.label label_1 else Host.addrOf (k + b2Offset + b2.length)) at hc2
    rw [htest] at hc2
    simpa [Nat.add_assoc, b2_next] using hc2
  refine exec_at (hbi hp b3_in_code (by native_decide)) (set_run ht) hwf hc2' hm2 fun s3 hm3 hc3 => .done _ ⟨?_, ?_⟩
  · change s3.pc = Host.addrOf (k + b3Offset + b3.length) at hc3
    rw [hc3, Nat.add_assoc, b3_next]
  · obtain ⟨hsp, hwr, h15, h17, h3, h2, h1, h13, h14, h8, h16, h40⟩ := head_facts t ht
    obtain ⟨hb, hs⟩ := body_frame hpre h.body hm3 hwf hsp (by native_decide) hwr
    have hword {o : Nat} {v : Sym} (ho : o + 8 ≤ 208) (hw : written 0 o (headOut t) v) :=
      wordAt_write hm3 (r := 0) (a := fb m) (n := 208) rfl ho hw
    have hsame {o v} (ho : o + 8 ≤ 208) (hdis : o + 8 ≤ 8 ∨ 48 ≤ o)
        (hv : WordAt s.data.dmem (fb m + BitVec.ofNat 64 o) v) := keep_scratch hpre hs ho hdis hv
    have hlocal (o : Nat) (ho : o = 24 ∨ o = 32) {x : UInt64}
        (hv : WordAt s.data.dmem (fb m + BitVec.ofNat 64 o) x) : WordAt s3.data.dmem (fb m + BitVec.ofNat 64 o) x := by
      intro i hi
      have hi' : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
      rw [addr_add, hm3.get?_mem0 hwf (a := fb m + BitVec.ofNat 64 (o + i)) ?_, ← addr_add]
      · exact hv i hi
      · rintro ⟨w, hw, b, n, hb, hlo, hhi⟩
        have hwr' := (hwr w hw).1
        rw [hwr'] at hb
        change some (fb m, 208) = some (b, n) at hb
        cases hb
        have hdis := head_monomial_kept t ht w hw
        rw [frameByteNat hpre (by omega)] at hlo hhi
        omega
    have hend : (writeEnd t).eval e = tab m (11 * t + 11) := by
      change BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((loadWord (72 + 16 * t)).eval e) 1536#64)
        ((loadWord (64 + 16 * t)).eval e) = _
      rw [hcount, hptr]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show (11 : UInt64).toBitVec * 1536#64 = 16896#64 by native_decide, BitVec.add_comm, addr_add]
      exact congrArg (dst m + ·) (congrArg (BitVec.ofNat 64) (by omega))
    refine ⟨hb, ⟨?_, fun i hi => hsame (o := 64 + 16 * i) (by omega) (by omega) (h.loc.ptr i hi),
      fun i hi => hsame (o := 72 + 16 * i) (by omega) (by omega) (h.loc.count i hi),
      hlocal 32 (Or.inr rfl) h.loc.c0, hlocal 24 (Or.inl rfl) h.loc.c2⟩,
      hword (o := 8) (v := .lit t) (by native_decide) h8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [add_ofNat_zero] using hsame (o := 0) (by native_decide) (by native_decide)
        (by simpa only [add_ofNat_zero] using h.loc.desc)
    · have hh := hword (by native_decide) h16
      exact (show UInt64.ofBitVec ((Sym.reg .X9).eval e) = _ from h.x9) ▸ hh
    · have hh := hword (by native_decide) h40
      rwa [hend] at hh
    · exact h.prior.keep hs fun l hl p hp' => frame_away hpre (by omega) (by native_decide) hp'
    · exact (hm3.regs .X15 _ h15).trans hptr
    · change (s3.data.regs.getXReg .X17).toBitVec = _
      rw [hm3.regs .X17 _ h17]
      change BinOp.apply .add .W64 ((loadWord (64 + 16 * t)).eval e) 16#64 = _
      rw [hptr]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.add_zero]
    · exact (hm3.regs .X13 _ h13).trans h.x13
    · exact (hm3.regs .X14 _ h14).trans h.x14
    · exact (reg_word hm3 h3).trans ((congrArg UInt64.ofBitVec (readLocal h.loc.c0)).trans
        (UInt64.ofBitVec_toBitVec _))
    · exact (reg_word hm3 h2).trans h.x9
    · exact (reg_word hm3 h1).trans ((congrArg UInt64.ofBitVec (readLocal h.loc.c2)).trans
        (UInt64.ofBitVec_toBitVec _))

private theorem tables {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState} {t j : Nat}
    (ht : t < 3) (hj : j < 11) (hc : s.pc = Host.addrOf (k + b4Offset)) (h : TInv m t j s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = Host.addrOf (k + b7Offset) ∧ TInv m t 11 s'.data) s := by
  refine Eventually.bind (table_step hp hpre ht hj hc h) fun s' ⟨hc', h'⟩ => ?_
  by_cases hn : j + 1 < 11
  · exact tables hpre ht hn (by simpa [hn] using hc') h'
  · have e : j + 1 = 11 := by omega
    exact .done _ ⟨by simpa [hn] using hc', e ▸ h'⟩
termination_by 11 - j
decreasing_by omega

private theorem advance {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState} {t : Nat}
    (ht : t < 3) (hc : s.pc = Host.addrOf (k + b7Offset)) (h : TInv m t 11 s.data) :
    Eventually (step1 Host.exe) (fun s' =>
      (s'.pc = Host.addrOf (k + b2Offset) ∧ t + 1 < 3 ∧ Head m (t + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b8Offset) ∧ t = 2 ∧ B m s'.data ∧ Built m t 11 s'.data.dmem)) s := by
  let e := Arrays.frameEnv m s.data 208
  obtain ⟨hwf, hm⟩ := h.body.exit_match hpre.1 (by native_decide) (by native_decide)
  refine exec_at (hbi hp b7_in_code (by native_decide)) repeat_run hwf hc hm fun s1 hm1 hc1 => ?_
  have hm1' : Match e limbEndS s1.data := by rwa [repeat_state] at hm1
  change s1.pc = Labels.label label_1 at hc1
  refine exec_at (hbi hp b1_in_code (by native_decide)) limbEnd_run hwf (hc1.trans (hp.label label_1_at)) hm1'
    fun s2 hm2 hc2 => .done _ ?_
  obtain ⟨hsp, hwr, h8, h9, h13, h14, h24, h32⟩ := limbEnd_facts
  obtain ⟨hb, hs⟩ := body_frame hpre h.body hm2 hwf hsp (by native_decide) hwr
  have hNext : limbNext.eval e = BitVec.ofNat 64 (t + 1) := by
    change BinOp.apply .add .W64 ((loadWord 8).eval e) 1#64 = _
    rw [readLocal h.tag]
    change BinOp.apply .add .W64 (UInt64.ofNat t).toBitVec 1#64 = _
    simp only [BinOp.apply, low_W64, ext_W64, UInt64.toBitVec_ofNat']
    exact (BitVec.ofNat_add (n := 64) t 1).symm
  have hTables : Built m t 11 s2.data.dmem := h.prior.keep hs fun j hj p hp' =>
    frame_away hpre (by omega) (by native_decide) hp'
  simp only [PcOk] at hc2
  have htest : (SBool.cmp .eq .W64 limbNext (.lit 3)).eval e = decide (t + 1 = 3) := by
    change CmpOp.apply .eq .W64 (limbNext.eval e) 3#64 = _
    rw [hNext, CmpOp.apply, low_W64, low_W64, ofNat_beq (by omega) (by native_decide)]
  rw [htest] at hc2
  by_cases hn : t + 1 = 3
  · exact Or.inr ⟨by simpa [hn, hp.label label_7_at, show label_7Offset = b8Offset from rfl] using hc2,
      by omega, hb, hTables⟩
  · have ht' : t + 1 < 3 := by omega
    have hpc' : s2.pc = Host.addrOf (k + b2Offset) := by simpa [hn, Nat.add_assoc, b1_next] using hc2
    have hword {o v} (ho : o + 8 ≤ 208) (hw : written 0 o limbEndOut v) :=
      wordAt_write hm2 (r := 0) (n := 208) (a := fb m) rfl ho hw
    have hm' := mo_next m ht
    have ha := hword (by native_decide) h32
    rw [readLocal h.loc.c2, UInt64.ofBitVec_toBitVec] at ha
    have hc := hword (by native_decide) h24
    rw [readLocal h.c1, UInt64.ofBitVec_toBitVec] at hc
    refine Or.inl ⟨hpc', ht', hb, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, (hm2.regs _ _ h8).trans hNext,
      ?_, (hm2.regs _ _ h13).trans h.x13, (hm2.regs _ _ h14).trans h.x14⟩
    · simpa only [add_ofNat_zero] using keep_scratch hpre hs (o := 0) (by native_decide) (by native_decide)
        (by simpa only [add_ofNat_zero] using h.loc.desc)
    · exact fun i hi => keep_scratch hpre hs (by omega) (by omega) (h.loc.ptr i hi)
    · exact fun i hi => keep_scratch hpre hs (by omega) (by omega) (h.loc.count i hi)
    · rw [hm']; exact ha
    · rw [hm']; exact hc
    · intro j hj
      rw [done_switch m (by omega)]
      exact hTables j (by omega)
    · change s2.data.regs.getXReg .X9 = _
      rw [reg_word hm2 h9, hm']
      change UInt64.ofBitVec (BinOp.apply .eor .W64 ((loadWord 32).eval e) ((loadWord 24).eval e)) = _
      rw [readLocal h.loc.c0, readLocal h.loc.c2]
      simp only [BinOp.apply, low_W64, ext_W64, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec]
      rfl

private theorem finish {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState}
    (hc : s.pc = Host.addrOf (k + b8Offset)) (hb : B m s.data) (hd : Built m 2 11 s.data.dmem) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = retOf m ∧ ScaledFillPost m s'.data) s := by
  obtain ⟨hwf, hm⟩ := hb.exit_match hpre.1 (by native_decide) (by native_decide)
  refine exec_at (hbi hp b8_in_code (by native_decide)) return_run hwf hc hm fun s' hm' hc' => .done _ ?_
  obtain ⟨hsv, hret, hm⟩ := hb.saved hm' hwf (by simp [ScaledFill.slots]) return_facts.2 return_facts.1
  refine ⟨?_, ?_, fun p hp' => ?_, hsv⟩
  · change s'.pc = retOf s'.data at hc'
    rwa [retOf, hret] at hc'
  · intro a ha
    have ha' : arg m = a := NativeRustcVm.ewOf_of_ewAt ha
    rw [← ha', hm]
    change ScaledAt s.data.dmem (dst m) ⟨done m 2 11⟩
    have hz : (done m 2 11).size = 33 := done_size m (t := 2) (by native_decide) 11
    refine ⟨hz, fun j hj => ?_⟩
    have hh : j < 33 := hz ▸ hj
    have ht := hd j hh
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at ht
    exact ht
  · rw [hm]
    exact hb.same p hp'

private theorem limbs {m : MachineData} (hpre : ScaledFillPre m) {s : MachineState} {t : Nat}
    (ht : t < 3) (hc : s.pc = Host.addrOf (k + b2Offset)) (h : Head m t s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = retOf m ∧ ScaledFillPost m s'.data) s := by
  refine Eventually.bind (head hp hpre ht hc h) fun s1 ⟨hc1, h1⟩ => ?_
  refine Eventually.bind (tables hp hpre ht (by native_decide) hc1 h1) fun s2 ⟨hc2, h2⟩ => ?_
  refine Eventually.bind (advance hp hpre ht hc2 h2) fun s3 h3 => ?_
  rcases h3 with ⟨hc3, ht', h3⟩ | ⟨hc3, he, hb, hd⟩
  · exact limbs hpre ht' hc3 h3
  · exact finish hp hpre hc3 hb (he ▸ hd)
termination_by 3 - t
decreasing_by omega

end

/-- `Scaled::fill` constructs the exact 33 cubic tables, writing only those tables and its stack. -/
public theorem scaledFill_spec [Host] {k : Nat} (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost := by
  intro m hpre
  rw [show Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label entry_at]
  exact Eventually.bind (enter hp hpre) fun s ⟨hc, h⟩ => limbs hp hpre (by native_decide) hc h

end NativeRustcVmArm.Field.ScaledFill
