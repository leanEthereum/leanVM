module

public import ProverX64V3Clmul.Ntt.Replicate.Values
public import ProverX64V3Clmul.Ntt.Replicate.Copy

/-!
# `replicate`'s task loop: a task

`Next t d`: the machine `d` at `.L…_9` after task `t`: as at the head (`Head`), with memory as after
the tasks `[lo, t + 1)`. From the head of task `t`:

- `copy_then`: the copy's block `b3` and its call of `memcpy` (`MemcpySpec`) do task `t`'s copy
  (`memInv_copy`), the frame's words kept (`step_same`);
- `skip_then`: a skipped task leaves memory as it was;
- `task_step`: the head's tests and the `div` (`step_div`, 64- or 32-bit), then the copy or the skip.
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0 ProverAsm.Runtime

namespace Run

@[expose] public section

/-- **After task `t`**, at `.L…_9`: as at the head, memory as after `[lo, t + 1)`. -/
structure Next [Kraken.Labels] (R : Run) (t : Nat) (d : MachineData) : Prop where
  lo_le : R.lo ≤ t
  lt_hi : t < R.hi
  r14 : reg d .r14 = BitVec.ofNat 64 t
  rbx : reg d .rbx = BitVec.ofNat 64 R.hi
  r15 : reg d .r15 = R.c.cl
  r12 : reg d .r12 = R.c.pR
  r13 : reg d .r13 = BitVec.ofNat 64 16384
  rbp : reg d .rbp = (Kraken.Labels.label! "memcpy").toBitVec
  rsp : reg d .rsp = R.F + 8#64
  pushed : ∀ q ∈ pushedSlots, KeccakF.WordAt d.dmem (R.F + BitVec.ofNat 64 q.1) (reg R.m0 q.2)
  mem : R.MemInv (t + 1) d.dmem
  df : d.df = false

end

variable {R : Run}

public section

variable [Host] (h : R.Pre)
include h

theorem F_sub : (R.F - BitVec.ofNat 64 R.S).toNat = R.F.toNat - R.S ∧ R.S ≤ R.F.toNat := by
  have := stk_toNat h
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := R.F.isLt
  have := stk_noWrap h
  have hS : R.S < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hS]
  omega

/-- The bytes a task's step changes besides its copy, the `S` bytes below the frame and the return
address at its base, are the call's stack. -/
theorem below_in {a : BitVec 64} (ha : InRange (R.F - BitVec.ofNat 64 R.S) (R.S + 8) a) :
    InRange (stackBelow R.m0 R.n) R.n a := by
  have hst := stk_toNat h
  have hn := stk_noWrap h
  obtain ⟨hf, hle⟩ := F_sub h
  have hF := F_noWrap h
  have hnn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
  rw [inRange_iff (by omega), hf] at ha
  rw [inRange_iff (by omega)]
  omega

/-- A frame word from offset 8 is not one of those bytes. -/
theorem frame_not_below {o i : Nat} (ho : 8 ≤ o) (hoi : o + i < 72) :
    ¬InRange (R.F - BitVec.ofNat 64 R.S) (R.S + 8) (R.F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hF := F_noWrap h
  obtain ⟨hf, hle⟩ := F_sub h
  rw [inRange_iff (by omega), hf, addr_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- Nor of a task's copy. -/
theorem frame_not_copy {t o i : Nat} (ht : t < R.c.chunks * R.c.replicas) (hoi : o + i < 72) :
    ¬InRange (R.c.copyDst t) (8 * R.c.len t) (R.F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hF := F_noWrap h
  have hd := copyDst_toNat h ht
  have hw := win_noWrap h
  have hap := copy_apart_stack h ht
  have hst := stk_toNat h
  rw [inRange_iff (by omega), hd.1, addr_add, toNat_add_ofNat _ _ (by omega)]
  unfold Apart at hap
  rw [hd.1] at hap
  omega

/-- A frame word from offset 8, kept by a step that changes only a copy and the bytes below the frame. -/
theorem frame_word_kept {t : Nat} (ht : t < R.c.chunks * R.c.replicas) {d d' : DataMem}
    (hs : SameOutside d d' (fun p ↦ InRange (R.c.copyDst t) (8 * R.c.len t) p ∨
      InRange (R.F - BitVec.ofNat 64 R.S) (R.S + 8) p)) {o : Nat} (ho : 8 ≤ o) (ho' : o + 8 ≤ 72)
    {v : BitVec 64} (hv : KeccakF.WordAt d (R.F + BitVec.ofNat 64 o) v) :
    KeccakF.WordAt d' (R.F + BitVec.ofNat 64 o) v := by
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [hs _ fun hin ↦ hin.elim (frame_not_copy h ht (by omega)) (frame_not_below h ho (by omega))]
  exact hv i (by simp; omega)

theorem below_sub {a : BitVec 64} (ha : InRange (R.F - BitVec.ofNat 64 R.S) R.S a) :
    InRange (R.F - BitVec.ofNat 64 R.S) (R.S + 8) a := by
  have hF := F_noWrap h
  obtain ⟨hf, hle⟩ := F_sub h
  rw [inRange_iff (by omega)] at ha ⊢
  omega

theorem ret_sub {a : BitVec 64} (ha : InRange R.F 8 a) : InRange (R.F - BitVec.ofNat 64 R.S) (R.S + 8) a := by
  have hF := F_noWrap h
  obtain ⟨hf, hle⟩ := F_sub h
  rw [inRange_iff (by omega)] at ha ⊢
  omega

/-- The `S` bytes below the frame and the return address at its base are mapped, after `[lo, t)`. -/
theorem below_mapped {t : Nat} {d : DataMem} (hmem : R.MemInv t d) :
    Mapped d (R.F - BitVec.ofNat 64 R.S) (R.S + 8) := by
  have hst := stk_toNat h
  obtain ⟨hf, hle⟩ := F_sub h
  have hnn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
  intro i hi
  refine hmem.kept _ ?_
  have := (stack_ok h).2.2 i (by omega)
  rwa [show rspOf R.m0 - BitVec.ofNat 64 R.n = R.F - BitVec.ofNat 64 R.S by
    apply BitVec.eq_of_toNat_eq
    rw [show rspOf R.m0 - BitVec.ofNat 64 R.n = stackBelow R.m0 R.n from rfl, hf]
    omega] at this

/-- The window is mapped, after `[lo, t)`. -/
theorem win_mapped {t : Nat} {d : DataMem} (hmem : R.MemInv t d) : Mapped d R.c.dst R.c.winBytes :=
  fun i hi ↦ hmem.kept _ (h.2.2.2.2.2.1 i hi)

variable {k : Nat} (hp : Placed code k)
include hp

/-- **Task `t`'s copy**: from `b3`, in the environment of task `t`'s head `d0`, the call of `memcpy`
does the copy and returns to `.L…_9` (`b4`), after task `t`. -/
theorem copy_then (hmc : MemcpySpec R.S) {t : Nat} {d0 : MachineData} (hd : R.Head t d0) (hns : ¬R.c.Skip t)
    {S S' : SState} {x : Exit} (hrun : exec b3 S = some (S', x)) (hok : copyOk S' x = true)
    {st : MachineState} (hm : Match (R.env k t d0) S st.data) (hpc : st.pc = Host.addrOf (k + b3Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b4Offset) ∧ R.Next t st'.data) st := by
  have hhi := hd.lt_hi
  have hlt : R.lo < R.hi := Nat.lt_of_le_of_lt hd.lo_le hhi
  have ht := tasks_lt h hhi hlt
  have hwf := wf_env (k := k) h (Nat.le_of_lt hhi) hd.mem
  have hs := src_ok h ht hns
  have hdt := copyDst_toNat h ht
  have hw := win_noWrap h
  have hF := F_noWrap h
  have hst := stk_toNat h
  obtain ⟨hf, hle⟩ := F_sub h
  have hm0 := match_headS h hd (k := k)
  simp only [copyOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hx, hrdi⟩, hrsi⟩, hrdx⟩, hrsp⟩, hkeep⟩, hmemS⟩ := hok
  subst hx
  refine exec_at_ro (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) hrun hwf (fun l _ ↦ ?_) hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  · show (Host.addrOf (k + b4Offset)).toBitVec = (Host.addrOf (k + b3Offset + b3.length)).toBitVec
    rw [Nat.add_assoc, b3_next]
  have hdst : reg st1.data .rdi = R.c.copyDst t := (hm1.regs .rdi _ hrdi).trans (eval_dstS h hd)
  have hsrc : reg st1.data .rsi = R.c.copySrc t := (hm1.regs .rsi _ hrsi).trans (eval_srcS h hd)
  have hcnt : reg st1.data .rdx = BitVec.ofNat 64 (8 * R.c.len t) :=
    (hm1.regs .rdx _ hrdx).trans (eval_cntS h hd ht)
  have hl8 := len_le (R := R) t
  have hc : chunk = 16384 := rfl
  have hn8 : (BitVec.ofNat 64 (8 * R.c.len t)).toNat = 8 * R.c.len t := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrsp1 : rspOf st1.data = R.F := (hm1.regs .rsp _ hrsp).trans (by
    show R.F + BitVec.ofInt 64 0 = R.F
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hkept1 : Kept d0.dmem st1.data.dmem := Match.kept_ro hm1 hwf
  -- The call's block writes only the return address at the frame's base.
  have hsame1 : SameOutside d0.dmem st1.data.dmem (InRange R.F 8) := fun a ha ↦
    Match.get?_mem0_ro hm1 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ha (by
      rw [hmemS] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      have hb' : some (R.F, 72) = some (b, sz) := hb
      cases hb'
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega)
  have hmapF : Mapped st1.data.dmem R.F 8 := fun i hi ↦
    hkept1 _ (hwf.mapped 0 R.F 72 rfl i (by omega))
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data R.S ∧ st1.data.df = false := by
    refine ⟨⟨⟨by omega, by rw [hrsp1]; omega, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hm1.df.trans hd.df⟩
    · rw [hrsp1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hmapF
    · rw [hdst, hcnt, hn8]
      intro i hi
      have := win_mapped h hd.mem (8 * R.off t + i) (by omega)
      rw [← addr_add] at this
      exact hkept1 _ (by rwa [show R.c.copyDst t = R.c.dst + BitVec.ofNat 64 (8 * R.off t) from rfl])
    · rw [hsrc, hcnt, hn8]
      exact fun i hi ↦ hkept1 _ (hd.mem.kept _ (hs.mapped i hi))
    · rw [hdst, hcnt, hn8]
      unfold NoWrap
      omega
    · rw [hsrc, hcnt, hn8]
      exact hs.noWrap
    · rw [hdst, hsrc, hcnt, hn8]
      exact hs.copy
    · rw [hdst, hcnt, hn8, hrsp1]
      have := copy_apart_stack h ht
      have hnn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
      unfold Apart at this ⊢
      omega
    · rw [hrsp1]; exact hle
    · rw [hrsp1]; omega
    · rw [hrsp1]
      exact fun i hi ↦ hkept1 _ (below_mapped h hd.mem i hi)
  refine call_then hpc1 hmc hpre fun st2 hpc2 hrsp2 hQ ↦ .done _ ?_
  obtain ⟨⟨⟨dd, ⟨-, hcopyd, hsamed, hsaved⟩, hscr⟩, hkept2⟩, hdf2⟩ := hQ
  rw [hdst, hsrc, hcnt, hn8] at hcopyd
  rw [hdst, hcnt, hn8] at hsamed
  have hscr' : SameOutside dd st2.data.dmem (InRange (R.F - BitVec.ofNat 64 R.S) R.S) := fun p hp' ↦
    hscr p (by unfold scratch; rw [hrsp1]; exact hp')
  have hall : SameOutside d0.dmem st2.data.dmem (fun p ↦ InRange (R.c.copyDst t) (8 * R.c.len t) p ∨
      InRange (R.F - BitVec.ofNat 64 R.S) (R.S + 8) p) := fun p hp' ↦ by
    rw [hscr' p fun hin ↦ hp' (.inr (below_sub h hin)), show dd.get? p = st1.data.dmem.get? p from
      hsamed p fun hin ↦ hp' (.inl hin), hsame1 p fun hin ↦ hp' (.inr (ret_sub h hin))]
  have hsrcb : NativeRustcX64.bytesOf st1.data.dmem (R.c.copySrc t) (8 * R.c.len t) =
      NativeRustcX64.bytesOf d0.dmem (R.c.copySrc t) (8 * R.c.len t) := by
    unfold NativeRustcX64.bytesOf
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [hsame1 _ fun hin ↦ not_in hs.stack hs.noWrap (stk_noWrap h) hi
      (stack_in h (below_in h (ret_sub h hin)))]
  have hcopy : BytesAt st2.data.dmem (R.c.copyDst t)
      (NativeRustcX64.bytesOf d0.dmem (R.c.copySrc t) (8 * R.c.len t)) := by
    intro i hi
    have hi' : i < 8 * R.c.len t := by simpa [NativeRustcX64.bytesOf] using hi
    rw [hscr' _ fun hin ↦ not_in (copy_apart_stack h ht) (by rw [hdt.1]; omega) (stk_noWrap h) hi'
      (stack_in h (below_in h (below_sub h hin)))]
    have := hcopyd i (by simpa [NativeRustcX64.bytesOf] using hi)
    simp only [hsrcb] at this
    exact this
  have hmem' := memInv_copy h hd.lo_le hhi hns hd.mem hcopy
    (fun p hp' ↦ hall p fun hin ↦ hp' (hin.elim .inl fun hin ↦ .inr (below_in h hin)))
    (fun p hp' ↦ hkept2 p (hkept1 p hp'))
  have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st2.data r = reg d0 r := by
    intro r hr
    have hcs : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    obtain ⟨v, hv⟩ : ∃ v, headS.reg r = some v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have e1 : reg st2.data r = reg st1.data r := hsaved.1 r hcs
    exact e1.trans ((hm1.regs r v ((hkeep r hr).trans hv)).trans (hm0.regs r v hv).symm)
  refine ⟨?_, hd.lo_le, hhi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq ↦ ?_, hmem', hdf2⟩
  · rw [hpc2, Nat.add_assoc, b3_next]
  · rw [hreg .r14 (by simp)]; exact hd.r14
  · rw [hreg .rbx (by simp)]; exact hd.rbx
  · rw [hreg .r15 (by simp)]; exact hd.r15
  · rw [hreg .r12 (by simp)]; exact hd.r12
  · rw [hreg .r13 (by simp)]; exact hd.r13
  · rw [hreg .rbp (by simp)]; exact hd.rbp
  · exact hrsp2.trans (by rw [hrsp1])
  · have := pushed_range q hq
    exact frame_word_kept h ht hall this.1 this.2 (hd.pushed q hq)

end

end Run

end ProverX64V3Clmul.Ntt.Replicate
