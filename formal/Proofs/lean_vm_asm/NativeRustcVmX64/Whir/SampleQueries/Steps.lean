module

public import NativeRustcVmX64.Whir.SampleQueries.Mid

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv)
open NativeRustcVm (BufWordsAt WordAt EWAt)

@[expose] public section

structure EmptyChunk (m : MachineData) (a : NativeRustcVm.Region) (j r : Nat) (s : TState)
    (qs : List UInt64) (d : MachineData) : Prop where
  challenge : Challenge m a j r s d
  buf : BufWordsAt d.dmem (output m) queryCap qs
  n : WordAt d.dmem (loc m 56) 0
  rbp : reg d .rbp = u (per m)
  r12 : reg d .r12 = u (count m)
  r13 : reg d .r13 = transcript m
  r14 : reg d .r14 = u qs.length
  rem : reg d .rcx = u r

end

public section

variable [Host] {k : Nat} {m : MachineData} {a : NativeRustcVm.Region} {s0 : TState}

private abbrev S7 := after b7 midS
private abbrev S8 := after b8 S7
private abbrev input (m d : MachineData) := frameEnv m d 144 []
private abbrev scratch (m : MachineData) := InRange (loc m 56) 16

private theorem hscratch (h : SampleQueriesPre a s0 m) {d d' : MachineData} {S : SState}
    (hwf : (input m d).WF) (hm : Match (input m d) S d')
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ 56 ≤ w.off ∧ w.off + w.n ≤ 72) :
    SameOutside d.dmem d'.dmem (scratch m) := by
  have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := (context h).fnw
  intro q hq
  apply hm.get?_mem0 hwf
  intro hr
  obtain ⟨w, hw', b, l, hb, i, hi, hli, rfl⟩ := Transcript.written_off hwf hr
  obtain ⟨h0, hlo, hhi⟩ := hw w hw'
  rw [h0] at hb
  cases hb
  apply hq
  have hidx : 56 + (i - 56) = i := by omega
  rw [← hidx, ← off_off]
  exact inRange_off_self (by omega) (by native_decide)

private theorem keep_challenge (h : SampleQueriesPre a s0 m) {d d' : MachineData} {S : SState}
    (hwf : (input m d).WF) (hm : Match (input m d) S d')
    (hmid : Transcript.MidOk 144 8 slots S = true)
    (hwr : ∀ w ∈ S.mem, w.r = 0 ∧ 56 ≤ w.off ∧ w.off + w.n ≤ 72)
    {j r : Nat} {s : TState} (hc : Challenge m a j r s d)
    (hb : S.reg .rbx = some (.reg .rbx)) (hd : S.reg .r15 = some (.reg .r15)) :
    Challenge m a j r s d' := by
  have c := context h
  have hs := hscratch h hwf hm hwr
  have hFrame : ∀ q, scratch m q → InRange (samplerFrame m) 144 q :=
    fun _ ↦ Transcript.inRange_of_off (c.fnw.mono (by decide : 144 ≤ 152)) (by native_decide)
  have hf : Body m d' := hc.body.block c hwf hm hmid slots_le (fun q hq ↦ .inl
    (Transcript.inRange_mono
      (written0 hwf (by decide : 72 ≤ 144 + 8) (fun w hw ↦ ⟨(hwr w hw).1, (hwr w hw).2.2⟩) hq) (by native_decide)))
  have hloc : ∀ {o : Nat}, o + 8 ≤ 56 → ∀ {v : UInt64}, WordAt d.dmem (loc m o) v →
      WordAt d'.dmem (loc m o) v := by
    intro o ho v hv
    apply local_keep hs hv
    intro i hi hq
    have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := c.fnw
    unfold scratch at hq
    rw [Sym.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega), toNat_off (by omega)] at hq
    omega
  refine ⟨hf, (hm.regs _ _ hb).trans hc.out, (hm.regs _ _ hd).trans hc.dep,
    c.ts_frame (hm.kept hwf) (by decide : 144 ≤ 152) (SameOutside.mono hs hFrame) hc.ts, ?_,
    hloc (by native_decide) hc.locJ, hloc (by native_decide) hc.locRem, hloc (by native_decide) hc.locPer,
    hloc (by native_decide) hc.locT, hloc (by native_decide) hc.locFuel⟩
  apply NativeRustcVm.BytesAt.of_sameOutside hc.x hs
  intro i hi hq
  rw [NativeRustcVm.length_ewBytes] at hi
  have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := c.fnw
  rw [show challengeSlot m + BitVec.ofNat 64 i = loc m (72 + i) from off_off _ _ _] at hq
  unfold scratch at hq
  rw [Sym.inRange_iff (by rw [toNat_off (by omega)]; omega), toNat_off (by omega), toNat_off (by omega)] at hq
  omega

private theorem keep_buf (h : SampleQueriesPre a s0 m) {d d' : MachineData} {S : SState}
    (hwf : (input m d).WF) (hm : Match (input m d) S d')
    (hwr : ∀ w ∈ S.mem, w.r = 0 ∧ 56 ≤ w.off ∧ w.off + w.n ≤ 72)
    {qs : List UInt64} (hbuf : BufWordsAt d.dmem (output m) queryCap qs) :
    BufWordsAt d'.dmem (output m) queryCap qs :=
  buf_frame h (by decide : 152 ≤ 152) (SameOutside.mono (hscratch h hwf hm hwr) fun _ ↦
    Transcript.inRange_of_off (context h).fnw (by native_decide)) hbuf

/-- `b7` selects the exact chunk length; if nonzero `b8` initializes the inner loop.
If `per=0`, the challenge is still squeezed and the outer step skips only the pushes. -/
theorem setupChunk (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    {st : MachineState} {j r : Nat} {s : TState} {qs : List UInt64}
    (hc : Challenge m a j r s st.data) (hb : BufWordsAt st.data.dmem (output m) queryCap qs)
    (hpv : reg st.data .rbp = u (per m)) (hf : reg st.data .r12 = u (count m))
    (ht : reg st.data .r13 = transcript m) (hl : reg st.data .r14 = u qs.length)
    (hrem : r ≠ 0) (htot : qs.length + r = count m)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦
      if per m = 0 then st'.pc = Labels.label label_10 ∧ EmptyChunk m a j r s qs st'.data
      else st'.pc = Labels.label label_7 ∧ Inner m a j r s qs 0 st'.data) st := by
  have hcap : count m ≤ 226 := count_le h
  have hper : per m ≤ 192 := Nat.div_le_self ..
  have hrl : r ≤ 226 := by omega
  have hlen : qs.length < 226 := by omega
  have hwf : (input m st.data).WF := (context h).wf0 hc.body.fr.kept
  have hload : (input m st.data).load 0 24 8 = u r := Transcript.load_ofMachine rfl hc.locRem
  have evalN : chunkLen.eval (input m st.data) = u (nOf m r) := by
    simp only [chunkLen, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hload]
    change (if (u r).ult (reg st.data .rbp) = true then u r else reg st.data .rbp) = _
    simp only [BitVec.ult_iff_lt]
    rw [hpv]
    have he : u r < u (per m) ↔ r < per m := by
      change (u r).toNat < (u (per m)).toNat ↔ _
      simp only [u, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : per m < 2 ^ 64)]
    rw [if_congr he rfl rfl]
    split <;> rename_i hh
    · rw [show nOf m r = r from Nat.min_eq_right (by omega)]
    · rw [show nOf m r = per m from Nat.min_eq_left (by omega)]
  refine exec_at (Transcript.infix_of b7_in_code (by native_decide) hp) run_b7 hwf (fun _ hl ↦ nomatch hl)
    hpc hc.body.mid fun st1 hm pc1 ↦ ?_
  have hm1 : Match (input m st.data) S7 st1.data := by unfold S7; rwa [after_eq run_b7]
  have hpc1 : st1.pc = (if per m = 0 then Labels.label label_10 else Host.addrOf (k + b8Offset)) := by
    have hnext : k + b7Offset + b7.length = k + b8Offset := by rw [Nat.add_assoc, b7_next]
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at pc1
    have hx : (input m st.data).regs .rbp = u (per m) := hpv
    rw [hx, BitVec.and_self, hnext] at pc1
    have hu : u (per m) = 0#64 ↔ per m = 0 := by
      constructor
      · intro hh
        have hh' := congrArg BitVec.toNat hh
        change per m % 2 ^ 64 = 0 at hh'
        rwa [Nat.mod_eq_of_lt (by omega)] at hh'
      · intro hh; rw [hh]
    simpa [hu] using pc1
  split
  next hz =>
    have hwr : ∀ w ∈ S7.mem, w.r = 0 ∧ 56 ≤ w.off ∧ w.off + w.n ≤ 72 := by native_decide
    have hch := keep_challenge h hwf hm1 (by native_decide) hwr hc (by native_decide) (by native_decide)
    have hN := Transcript.wordAt_write hm1 (r := 0) (o := 56) rfl (by native_decide) (wrote_spec min_ok.2)
    refine .done _ ⟨by simpa only [hz, ite_true] using hpc1, ⟨hch, keep_buf h hwf hm1 hwr hb, ?_,
      (hm1.regs _ (.reg .rbp) (by native_decide)).trans hpv,
      (hm1.regs _ (.reg .r12) (by native_decide)).trans hf,
      (hm1.regs _ (.reg .r13) (by native_decide)).trans ht,
      (hm1.regs _ (.reg .r14) (by native_decide)).trans hl,
      (hm1.regs _ (.load 0 24 8) (by native_decide)).trans hload⟩⟩
    rw [evalN, nOf, hz, Nat.zero_min] at hN
    exact hN
  next hz =>
    refine exec_at (Transcript.infix_of b8_in_code (by native_decide) hp) run_b8 hwf (fun _ hl ↦ nomatch hl)
      (by simpa only [hz, ite_false] using hpc1) hm1 fun st2 hm2 pc2 ↦ .done _ ?_
    have hm' : Match (input m st.data) S8 st2.data := by unfold S8; rwa [after_eq run_b8]
    have hwr : ∀ w ∈ S8.mem, w.r = 0 ∧ 56 ≤ w.off ∧ w.off + w.n ≤ 72 := by native_decide
    have hch := keep_challenge h hwf hm' (by native_decide) hwr hc (by native_decide) (by native_decide)
    have hN := Transcript.wordAt_write hm' (r := 0) (o := 56) rfl (by native_decide)
      (wrote_spec (show wrote S8 0 56 chunkLen = true by native_decide))
    let scaled := Sym.bin .mul .W64 chunkLen (.lit 8)
    have hB := Transcript.wordAt_write hm' (r := 0) (o := 64) rfl (by native_decide)
      (wrote_spec (show wrote S8 0 64 scaled = true by native_decide))
    have hfall : st2.pc = Host.addrOf (k + b9Offset) := pc2.trans (by rw [Nat.add_assoc, b8_next])
    rw [evalN] at hN
    have hzero : (0#64 : BitVec 64) = 0#64 - u (8 * 0) := by native_decide
    have hs0 : u (0 * depth m) = 0#64 := by rw [Nat.zero_mul]
    refine ⟨hfall.trans (hp.label label_7_at).symm, ⟨hch, hN, ?_,
      (hm'.regs .r13 (.lit 0) (by native_decide)).trans hzero, ?_,
      (hm'.regs .rbp (.lit 0) (by native_decide)).trans hs0.symm, ?_, ?_⟩⟩
    · change WordAt st2.data.dmem (loc m 64) (UInt64.ofBitVec (scaled.eval (input m st.data))) at hB
      simp only [scaled, Sym.eval, BinOp.apply, low_W64, ext_W64, evalN] at hB
      change WordAt st2.data.dmem (loc m 64) (UInt64.ofBitVec (u (nOf m r) * 8#64)) at hB
      rw [BitVec.mul_comm, ← BitVec.ofNat_mul] at hB
      exact hB
    · let idx := Sym.ite (.cmp .ult .W64 (.reg .r14) (.lit 226)) (.reg .r14) (.lit 226)
      let lim := Sym.bin .add .W64 (.bin .mul .W64 (.un .trunc .W32 idx) (.lit 8)) (.lit 18446744073709549808)
      have hh := hm'.regs .r12 lim (by native_decide)
      have hei : idx.eval (input m st.data) = u qs.length := by
        simp only [idx, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
        have he : (input m st.data).regs .r14 = u qs.length := hl
        rw [he]
        have ht' : (u qs.length).toNat < (226#64).toNat := by
          change qs.length % 2 ^ 64 < 226
          rwa [Nat.mod_eq_of_lt (by omega)]
        simp only [BitVec.ult_eq_decide, ht', decide_true, ite_true]
      simp only [lim, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hei] at hh
      have hr : BitVec.setWidth 64 (BitVec.setWidth 32 (u qs.length)) = u qs.length := by
        apply BitVec.eq_of_toNat_eq
        simp only [u, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : qs.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : qs.length < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : qs.length < 2 ^ 64)]
      change reg st2.data .r12 =
        BitVec.setWidth 64 (BitVec.setWidth 32 (u qs.length)) * 8#64 + 18446744073709549808#64 at hh
      rw [hh, hr]
      have ha : u (8 * qs.length) = u qs.length * 8#64 := (BitVec.ofNat_mul 8 _).trans (BitVec.mul_comm ..)
      rw [BitVec.sub_eq_add_neg, ha]
      rfl
    · have hh := hm'.regs .r14 (.bin .add .W64 (.reg .r14) (.lit 1)) (by native_decide)
      change reg st2.data .r14 = reg st.data .r14 + 1#64 at hh
      rw [hh, hl]
      exact (BitVec.ofNat_add ..).symm
    · simpa only [List.take_zero, List.append_nil] using keep_buf h hwf hm' hwr hb

end

end NativeRustcVmX64.Whir.SampleQueries
