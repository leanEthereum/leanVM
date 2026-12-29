module

public import ProverAsm.Runtime.X64.OnceState
public import ProverAsm.Runtime.X64.OnceCallWalk
public import ProverAsm.Runtime.Hole
public import Elf.X64.Sym.Cfg.Frame
public import ProverX64V3Clmul.Runtime.Common
public import NativeRustcProverX64.Transcript.Proof.SampleInv
public import ProverAsm.Commit.X64.Twiddle

/-!
# The pinned `Once::call` meets its contract

`onceCallState_spec`: if a host places the pinned code (`Isa.OnceCall.code`), then `OnceCallStateSpec` holds on it: in the
sequential view (the word `3` or `0` at the entry), for every runtime and every set of states where the closure's run may end.
The closure's own run is a hypothesis of that contract. No contract of the C library is used: from these words the code calls
neither `syscall` nor `__errno_location`.
`onceCall_spec` is its case of a closure that leaves the state's word at `0`: `OnceCallSpec`, the call stopping only
where its closure does.

- From the word `0` the code returns: it writes its frame and nothing else.
- From the word `3` it sets the word to `1`, calls the closure with its data and the `OnceState`, whose word is `0`,
  in the frame (`callback`), and at the closure's return stores the state's word in the `Once` word and returns
  (`back_match`). What the closure must keep is what this run reads after it: the frame, the return address and the
  word (`OnceStateReturn`), and the callee-saved registers.

It uses every clause of `OncePre`: the runtime's precondition, the direction flag, RSP's alignment, the word's value,
place and apartness, the `call_mut` word's value, place and apartness from the frame and the word, and
`__errno_location`'s GOT slot (mapped, off the stack, apart from the word), which the prologue loads.

**What it does not cover.** That the futex wait (directive 62), the call of `__errno_location` (65) and the futex wake
(86) are not reached is proved, not assumed: the three walks list every exit from their entries, and no other call is
among them. It holds because this is the run of one thread, in which nobody else writes the word. Another thread can
find the word `1` while the closure runs; it then sets `QUEUED` (`4`), waits, and is woken by the initializer's
wake. It can also win the `lock cmpxchgl` from `3` first, after which this call is the one that waits. Those runs start
from, or pass through, words that `OncePre` excludes, and no theorem of this module is about them.

That a linked prover places this code, and that `OncePre` holds at the prover's calls, are not proved here.
-/

namespace ProverAsm.Runtime.OnceWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt stackOk_mapped)

public section

variable {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData}

/-- The state's address in the frame. -/
theorem state_at (m : MachineData) (i : Nat) :
    rspOf m - 112#64 + BitVec.ofNat 64 (40 + i) = onceStateAt m + BitVec.ofNat 64 i := by
  rw [← addr_add, show rspOf m - 112#64 + BitVec.ofNat 64 40 = onceStateAt m by unfold onceStateAt; bv_omega]

section
variable [Kraken.Labels]

/-- The return address, where a walk's environment holds the entry's. -/
theorem ret_of {env : Env} (hb : env.base 0 = rspOf m - 112#64)
    (hs : ∀ i < 8, env.mem0.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hrt : RtPre rt (S + onceFrame) σ m) : Int64.ofBitVec (env.load 0 112 8) = retOf m := by
  obtain ⟨-, hR, htop⟩ := frame_toNat hrt
  refine NativeRustcProverX64.Transcript.Sample.load_retOf (fun i ↦ ?_) hs fun i hi ↦
    stackOk_mapped hrt.1 ((scratchRet_iff hrt.1.1 htop).mpr ?_)
  · rw [hb, ← addr_add, BitVec.sub_add_cancel]
  · rw [toNat_add_of_lt (by omega)]
    omega

/-- A byte of the return address's slot is on the stack, neither in the frame nor in the word. -/
theorem slot_off (hpre : OncePre rt S σ f m) {i : Nat} (hi : i < 8) :
    ¬ (onceFrameAt m (rspOf m + BitVec.ofNat 64 i) ∨ InRange (reg m .rdi) 4 (rspOf m + BitVec.ofNat 64 i)) := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hq : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_of_lt (by omega)
  rintro (h | h)
  · have h' : InRange (rspOf m - 112#64) 112 (rspOf m + BitVec.ofNat 64 i) := h
    rw [inRange_iff (by omega)] at h'
    omega
  · refine (hpre.2.2.2.2.2.1 _ h).2 ((scratchRet_iff hpre.1.1.1 htop).mpr ?_)
    omega

/-- The frame and the word are data memory. -/
theorem written_mapped (hpre : OncePre rt S σ f m) {p : BitVec 64}
    (hp : onceFrameAt m p ∨ InRange (reg m .rdi) 4 p) : (m.dmem.get? p).isSome = true := by
  rcases hp with hp | hp
  · exact stackOk_mapped hpre.1.1 (frame_scratch hpre.1 hp).2
  · rcases hpre.2.2.2.1 with hw | hw <;> exact hw.1.isSome_of_inRange hp

/-- The frame and the word are not the runtime's memory. -/
theorem written_own (hpre : OncePre rt S σ f m) {p : BitVec 64}
    (hp : onceFrameAt m p ∨ InRange (reg m .rdi) 4 p) : ¬ σ.own p :=
  hp.elim (fun h ↦ hpre.1.2.2.2.1 p (frame_scratch hpre.1 h).2) fun h ↦ (hpre.2.2.2.2.2.1 p h).1

/-- **The closure's call**: what `Once::call` hands its closure, at the first walk's leaf. -/
theorem callback (hpre : OncePre rt S σ f m) (h3 : WordAt m.dmem (reg m .rdi) 4 3) {ret : BitVec 64}
    {t : MachineData} (hm : Match (envE m f.toBitVec ret) e3W.S0 t) :
    OnceStateCallback rt S σ m t := by
  obtain ⟨hwf, hm0⟩ := entry_match hpre h3 rfl ret
  obtain ⟨hrt, hdf, hal, -, hnw, hoff, hgot, -⟩ := hpre
  obtain ⟨h112, hR, htop⟩ := frame_toNat hrt
  obtain ⟨rsp, -, -, rdi, rsi, hin⟩ := e3_regs
  have hrsp : rspOf t = rspOf m - 112#64 := by
    show t.regs.get64 .rsp = _
    rw [hm.regs .rsp _ rsp]
    show rspOf m - 112#64 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hk : Kept m.dmem t.dmem := hm.kept_ro hwf
  have hs : SameOutside m.dmem t.dmem fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p := fun p hp ↦
    hm.sameOutside_ro hwf p fun h ↦ hp (written_in rfl rfl hin hrt hnw h)
  have hof : S + onceFrame = S + 112 := rfl
  have hR' := hrt.1.1
  have hsr : ∀ p, scratchRet t S p → scratchRet m (S + onceFrame) p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hrsp]; omega) (by rw [hrsp]; omega), hrsp] at hp
    rw [scratchRet_iff hR' htop]
    omega
  refine ⟨⟨⟨112, Nat.le_refl _, hrsp⟩, by rw [hrsp]; omega, ?_, (hm.df.trans hm0.df.symm).trans hdf, hk, hs, ?_⟩,
    ?_, ?_, hrsp⟩
  · show t.regs.get64 .rdi = _
    rw [hm.regs .rdi _ rdi]
    rfl
  · obtain ⟨hst, hinv, hla, hsc, hg, hgo⟩ := hrt
    refine ⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦ hk _ (stackOk_mapped hst ?_)⟩,
      rt.inv_frame σ _ _ hinv fun p hp ↦ hs p ?_, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
      fun p hp ↦ hsc p (hsr p hp),
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hs fun l hl i hi ↦ ?_,
      fun l hl i hi hp ↦ hgo l hl i hi (hsr _ hp)⟩
    · have hb : (rspOf t - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - 112 - S := by
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hrsp]; omega), hrsp, h112]
      rw [scratchRet_iff hR' htop, toNat_add_of_lt (by omega), hb]
      omega
    · rintro (h | h)
      · exact hsc p (frame_scratch ⟨hst, hinv, hla, hsc, hg, hgo⟩ h).2 hp
      · exact (hoff p h).1 hp
    · rintro (h | h)
      · exact hgo l hl i hi (frame_scratch ⟨hst, hinv, hla, hsc, hg, hgo⟩ h).2
      · exact hgot l hl i hi h
  · show t.regs.get64 .rsi = _
    rw [hm.regs .rsi _ rsi]
    show rspOf m - 112#64 + BitVec.ofInt 64 40 = rspOf m - 72#64
    bv_omega
  · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have hb := hm.bytesAt_write (r := 0) (o := 40) (n := 4) (b := rspOf m - 112#64) (sz := 120) rfl (by decide)
      e3_state i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at hb
    rw [addr_add, state_at] at hb
    rw [hb]
    simp [Sym.eval, byteOf]

/-- **What the closure leaves of `Once::call`'s stack**, from its entry `t` to the memory `d` at its return: the bytes
of the frame and of the return address, off the state's word. -/
@[expose] def FrameKept (m t : MachineData) (d : DataMem) : Prop :=
  ∀ p, InRange (rspOf t) ((rspOf m - rspOf t).toNat + 8) p → ¬ InRange (onceStateAt m) 4 p → d.get? p = t.dmem.get? p

/-- Byte `j` of the frame, off the state's word, is as at the closure's entry. -/
theorem FrameKept.at (hpre : OncePre rt S σ f m) {t : MachineData} {d : DataMem} (hrsp : rspOf t = rspOf m - 112#64)
    (hk : FrameKept m t d) {q : BitVec 64} {j : Nat} (hq : q.toNat = (rspOf m).toNat - 112 + j)
    (hj : j < 40 ∨ 44 ≤ j) (hj' : j < 120) : d.get? q = t.dmem.get? q := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hst : (onceStateAt m).toNat = (rspOf m).toNat - 72 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := rspOf m) (S := 72) (by omega)
  have hd : (rspOf m - rspOf t).toNat = 112 := by rw [hrsp]; bv_omega
  refine hk q ?_ ?_
  · rw [hd, hrsp, inRange_iff (by omega)]
    omega
  · rw [inRange_iff (by omega)]
    omega

/-- **The return address** is the entry's. -/
theorem FrameKept.ret (hpre : OncePre rt S σ f m) {t : MachineData} {d : DataMem} (hcb : OnceStateCallback rt S σ m t)
    (hk : FrameKept m t d) {i : Nat} (hi : i < 8) :
    d.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hq : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 112 + (112 + i) := by
    rw [toNat_add_of_lt (by omega)]
    omega
  rw [hk.at hpre hcb.2.2.2 hq (by omega) (by omega)]
  exact hcb.1.2.2.2.2.2.1 _ (slot_off hpre hi)

/-- **The six callee-saved registers of the entry `m` are in the frame**, in the memory `d`. -/
@[expose] def Pushed (m : MachineData) (d : DataMem) : Prop :=
  ∀ i < 8, d.get? (rspOf m - 112#64 + BitVec.ofNat 64 (64 + i)) = some (byteOf (reg m .rbx) i) ∧
    d.get? (rspOf m - 112#64 + BitVec.ofNat 64 (72 + i)) = some (byteOf (reg m .r12) i) ∧
    d.get? (rspOf m - 112#64 + BitVec.ofNat 64 (80 + i)) = some (byteOf (reg m .r13) i) ∧
    d.get? (rspOf m - 112#64 + BitVec.ofNat 64 (88 + i)) = some (byteOf (reg m .r14) i) ∧
    d.get? (rspOf m - 112#64 + BitVec.ofNat 64 (96 + i)) = some (byteOf (reg m .r15) i) ∧
    d.get? (rspOf m - 112#64 + BitVec.ofNat 64 (104 + i)) = some (byteOf (reg m .rbp) i)

/-- A register the entry pushed at `o` in the frame, at the closure's return. -/
theorem pushed_at (hpre : OncePre rt S σ f m) {ret : BitVec 64} {t : MachineData} {d : DataMem}
    (hm : Match (envE m f.toBitVec ret) e3W.S0 t) (hrsp : rspOf t = rspOf m - 112#64) (hk : FrameKept m t d) (o : Nat)
    (r : Reg64) (ho : 48 ≤ o) (ho' : o + 8 ≤ 112)
    (hv : ∀ i < 8, findWrite 0 (o + i) e3W.S0.mem = some (.reg r, i)) {i : Nat} (hi : i < 8) :
    d.get? (rspOf m - 112#64 + BitVec.ofNat 64 (o + i)) = some (byteOf (m.regs.get64 r) i) := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hq : (rspOf m - 112#64 + BitVec.ofNat 64 (o + i)).toNat = (rspOf m).toNat - 112 + (o + i) := by
    rw [toNat_add_of_lt (by omega), h112]
  rw [hk.at hpre hrsp hq (by omega) (by omega)]
  have hb := hm.bytesAt_write (r := 0) (o := o) (n := 8) (b := rspOf m - 112#64) (sz := 120) rfl (by omega)
    hv i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [addr_add] at hb
  exact hb

/-- The entry's pushes are there at the closure's return. -/
theorem FrameKept.pushed (hpre : OncePre rt S σ f m) {ret : BitVec 64} {t : MachineData} {d : DataMem}
    (hm : Match (envE m f.toBitVec ret) e3W.S0 t) (hrsp : rspOf t = rspOf m - 112#64) (hk : FrameKept m t d) :
    Pushed m d := fun _ hi ↦
  ⟨pushed_at hpre hm hrsp hk 64 .rbx (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).1) hi,
    pushed_at hpre hm hrsp hk 72 .r12 (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.1) hi,
    pushed_at hpre hm hrsp hk 80 .r13 (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.2.1) hi,
    pushed_at hpre hm hrsp hk 88 .r14 (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.2.2.1) hi,
    pushed_at hpre hm hrsp hk 96 .r15 (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.2.2.2.1) hi,
    pushed_at hpre hm hrsp hk 104 .rbp (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.2.2.2.2) hi⟩

/-- **A walk's state with the pushed registers known**, in an environment whose region 0 is the frame and whose
variables 0 to 5 are the entry's registers. -/
theorem Pushed.match {env : Env} {S₀ : SState} {v : MachineData} (hp : Pushed m env.mem0) (h0 : Match env S₀ v)
    (hb : env.base 0 = rspOf m - 112#64)
    (hv : (Sym.var 0).eval env = reg m .rbx ∧ (Sym.var 1).eval env = reg m .r12 ∧ (Sym.var 2).eval env = reg m .r13 ∧
      (Sym.var 3).eval env = reg m .r14 ∧ (Sym.var 4).eval env = reg m .r15 ∧ (Sym.var 5).eval env = reg m .rbp) :
    Match env (withSaves S₀) v := by
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hv
  exact (((((h0.withKnownBytes fun i hi ↦ by rw [hb, v0]; exact (hp i hi).1).withKnownBytes
    fun i hi ↦ by rw [hb, v1]; exact (hp i hi).2.1).withKnownBytes
    fun i hi ↦ by rw [hb, v2]; exact (hp i hi).2.2.1).withKnownBytes
    fun i hi ↦ by rw [hb, v3]; exact (hp i hi).2.2.2.1).withKnownBytes
    fun i hi ↦ by rw [hb, v4]; exact (hp i hi).2.2.2.2.1).withKnownBytes
    fun i hi ↦ by rw [hb, v5]; exact (hp i hi).2.2.2.2.2

/-- The registers of the entry at a return, from the return walk's. -/
theorem saved_of_vars {env : Env} {S₁ : SState} {v : MachineData} (hmv : Match env S₁ v)
    (h : S₁.reg .rbx = some (.var 0) ∧ S₁.reg .r12 = some (.var 1) ∧ S₁.reg .r13 = some (.var 2) ∧
      S₁.reg .r14 = some (.var 3) ∧ S₁.reg .r15 = some (.var 4) ∧ S₁.reg .rbp = some (.var 5))
    (hv : (Sym.var 0).eval env = reg m .rbx ∧ (Sym.var 1).eval env = reg m .r12 ∧ (Sym.var 2).eval env = reg m .r13 ∧
      (Sym.var 3).eval env = reg m .r14 ∧ (Sym.var 4).eval env = reg m .r15 ∧ (Sym.var 5).eval env = reg m .rbp) :
    ∀ r, calleeSaved r = true → v.regs.get64 r = m.regs.get64 r := by
  obtain ⟨rbx, r12, r13, r14, r15, rbp⟩ := h
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hv
  intro r hr
  have hr' := calleeSaved_mem hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hmv.regs _ _ rbx).trans v0
  · exact (hmv.regs _ _ rbp).trans v5
  · exact (hmv.regs _ _ r12).trans v1
  · exact (hmv.regs _ _ r13).trans v2
  · exact (hmv.regs _ _ r14).trans v3
  · exact (hmv.regs _ _ r15).trans v4

/-- **The `Once` word after the exchange** is the state's: a walk that wrote what the state holds there. -/
theorem word_of_state {env : Env} {S₁ : SState} {v : MachineData} (hmv : Match env S₁ v)
    (h1 : env.regions[1]? = some (reg m .rdi, 4)) (hb : env.base 0 = rspOf m - 112#64)
    (hf : ∀ i < 4, findWrite 1 (0 + i) S₁.mem = some (.load 0 40 4, i)) {w : Nat}
    (hw : WordAt env.mem0 (onceStateAt m) 4 w) : WordAt v.dmem (reg m .rdi) 4 w := by
  refine wordAt_of_digits (by rw [← hw.2]; exact wordOf_lt_pow _ _ _) fun i hi ↦ ?_
  have hb1 := hmv.bytesAt_write (r := 1) (o := 0) (n := 4) h1 (by decide) hf i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at hb1
  rw [addr_add, Nat.zero_add] at hb1
  have hl : byteOf (env.load 0 40 4) i = (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (40 + i))).getD 0 :=
    byteOf_load hi (by decide)
  rw [hb, state_at, hw.byte hi] at hl
  exact hb1.trans (congrArg some hl)

/-- The word at the closure's entry: `1`. -/
theorem word_one {ret : BitVec 64} {t : MachineData} (hm : Match (envE m f.toBitVec ret) e3W.S0 t) :
    WordAt t.dmem (reg m .rdi) 4 1 := by
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have hb := hm.bytesAt_write (r := 1) (o := 0) (n := 4) (b := reg m .rdi) (sz := 4) rfl (by decide)
    e3_word i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [addr_add, Nat.zero_add] at hb
  rw [hb]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

omit [Kraken.Labels] in
/-- A known word `w` of the walk's region 1. -/
theorem word_known {d : DataMem} {w : Nat} (hw : WordAt d (reg m .rdi) 4 w) (hwv : (BitVec.ofNat 64 w).toNat = w) :
    ∀ i < 4, d.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) = some (byteOf (BitVec.ofNat 64 w) i) := fun i hi ↦ by
  rw [Nat.zero_add, hw.byte hi, byteOf, hwv, Nat.pow_mul]

/-- **At the closure's return**, in its memory `m2`, the last walk's environment is well formed. -/
theorem back_wf (hpre : OncePre rt S σ f m) {m2 : MachineData} (hfm : Mapped m2.dmem (rspOf m - 112#64) 120)
    (hwm : Mapped m2.dmem (reg m .rdi) 4) : (envB m m2).WF :=
  Env.wf_of ⟨⟨hfm, (stack_region hpre.1).2⟩, ⟨hwm, hpre.2.2.2.2.1⟩, trivial⟩
    (List.pairwise_pair.mpr (frame_word hpre))

/-- The registers at the closure's return: RBP and RBX as `Once::call` left them. -/
theorem back_base {ret : BitVec 64} {t m2 : MachineData} (hm : Match (envE m f.toBitVec ret) e3W.S0 t)
    (hrsp : rspOf t = rspOf m - 112#64) (hsv : ∀ g, calleeSaved g = true → m2.regs.get64 g = t.regs.get64 g)
    (hrsp2 : rspOf m2 = rspOf t + 8#64) :
    Match (envB m m2) sBack0 m2 := by
  obtain ⟨-, eb, ex, -⟩ := e3_regs
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
  · show rspOf m2 = (rspOf m - 112#64) + BitVec.ofInt 64 8
    rw [hrsp2, hrsp, show BitVec.ofInt 64 8 = 8#64 by decide]
  · show m2.regs.get64 .rbp = (rspOf m - 112#64) + BitVec.ofInt 64 104
    rw [hsv .rbp rfl, hm.regs .rbp _ eb]
    rfl
  · show m2.regs.get64 .rbx = reg m .rdi + BitVec.ofInt 64 0
    rw [hsv .rbx rfl, hm.regs .rbx _ ex]
    rfl

/-- The variables of the return's walk are the entry's registers. -/
theorem vars_back {m2 : MachineData} : (Sym.var 0).eval (envB m m2) = reg m .rbx ∧
    (Sym.var 1).eval (envB m m2) = reg m .r12 ∧ (Sym.var 2).eval (envB m m2) = reg m .r13 ∧
    (Sym.var 3).eval (envB m m2) = reg m .r14 ∧ (Sym.var 4).eval (envB m m2) = reg m .r15 ∧
    (Sym.var 5).eval (envB m m2) = reg m .rbp := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end

section
variable [Host] {k : Nat}

/-- **`Once::call`'s return** from its entry `m`, from the state `u` at the closure's return to `v`: the registers and
memory of `u`, but for the callee-saved registers, which are `m`'s, the word, which is `w`, and bytes of `W`. -/
structure Returned (m : MachineData) (w : Nat) (W : BitVec 64 → Prop) (u v : MachineState) : Prop where
  pc : v.pc = retOf m
  rsp : rspOf v.data = rspOf m + 8#64
  saved : ∀ g, calleeSaved g = true → v.data.regs.get64 g = m.regs.get64 g
  df : v.data.df = u.data.df
  kept : Kept u.data.dmem v.data.dmem
  word : WordAt v.data.dmem (reg m .rdi) 4 w
  same : SameOutside u.data.dmem v.data.dmem fun p ↦ InRange (reg m .rdi) 4 p ∨ W p

/-- **From the closure's return to `Once::call`'s, no caller waiting**: at `u`, directive 77, with the callee-saved
registers and the frame off the state as at the closure's entry `t` and the word `1`, the run stores the state's word
`w` in the `Once` word and returns. -/
theorem back_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h3 : WordAt m.dmem (reg m .rdi) 4 3) {ret : BitVec 64} {t : MachineData}
    (hmt : Match (envE m f.toBitVec ret) e3W.S0 t) {u : MachineState} (hupc : u.pc = Host.addrOf (k + 77))
    (hursp : rspOf u.data = rspOf t + 8#64) (hsv : ∀ g, calleeSaved g = true → u.data.regs.get64 g = t.regs.get64 g)
    (hk : FrameKept m t u.data.dmem) (hfm : Mapped u.data.dmem (rspOf m - 112#64) 120)
    (h1 : WordAt u.data.dmem (reg m .rdi) 4 1) {w : Nat} (hw : WordAt u.data.dmem (onceStateAt m) 4 w) :
    Eventually (step1 Host.exe) (Returned m w (onceFrameAt m) u) u := by
  have hcb := callback hpre h3 hmt
  have hrsp : rspOf t = rspOf m - 112#64 := hcb.2.2.2
  have hwf2 := back_wf hpre hfm h1.1
  have hm2 : Match (envB m u.data) sBack u.data :=
    (Pushed.match (hk.pushed hpre hmt hrsp) (back_base hmt hrsp hsv hursp) rfl vars_back).withKnownBytes
      (r := 1) (off := 0) (n := 4) (v := .lit 1) (word_known h1 rfl)
  refine Eventually.mono (walk_then (st := u) (R := fun v ↦ Leaf.Holds (envB m u.data) k
    ⟨[], backW.S0, .ret (.load 0 112 8)⟩ v) hp back_eq hwf2.toWFRo ⟨trivial, trivial⟩ hupc hm2
    ⟨fun v hv ↦ .done _ hv, trivial⟩) fun v hv ↦ ?_
  obtain ⟨hmv, -, hvpc⟩ := hv
  obtain ⟨rsp, rbx, r12, r13, r14, r15, rbp, hin⟩ := back_regs
  refine ⟨hvpc.trans (ret_of (env := envB m u.data) rfl (fun i hi ↦ hk.ret hpre hcb hi) hpre.1), ?_,
    saved_of_vars hmv ⟨rbx, r12, r13, r14, r15, rbp⟩ vars_back, hmv.df.trans hm2.df.symm, hmv.kept hwf2,
    word_of_state hmv rfl rfl back_word hw, fun p hp' ↦ hmv.sameOutside hwf2 p fun h ↦
      hp' (written_in rfl rfl hin hpre.1 hpre.2.2.2.2.1 h).symm⟩
  show v.data.regs.get64 .rsp = _
  rw [hmv.regs .rsp _ rsp]
  show rspOf m - 112#64 + BitVec.ofInt 64 120 = _
  bv_omega

/-- **From the closure's return to `Once::call`'s**: at `u`, directive 77, in the closure's memory, the run stores the
state's word in the `Once` word and returns, with `OnceStatePost`. -/
theorem return_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h3 : WordAt m.dmem (reg m .rdi) 4 3) {ret : BitVec 64} {t : MachineData}
    (hmt : Match (envE m f.toBitVec ret) e3W.S0 t) {u : MachineState} (hupc : u.pc = Host.addrOf (k + 77))
    (hursp : rspOf u.data = rspOf t + 8#64) {w : Nat} (hret : OnceStateReturn σ w m t u.data)
    {Q : MachineData → MachineData → MachineData → Prop} (hQ : Q m t u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = retOf m ∧ rspOf v.data = rspOf m + 8#64 ∧
      OnceStatePost rt S σ Q m v.data) u := by
  have hcb := callback hpre h3 hmt
  have hst : SameOutside m.dmem t.dmem fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p :=
    hcb.1.2.2.2.2.2.1
  have hku : KeptOff σ.own m.dmem u.data.dmem := fun p ho h ↦ hret.1.2 p ho (hcb.1.2.2.2.2.1 p h)
  refine Eventually.mono (back_run hp hpre h3 hmt hupc hursp hret.1.1 (fun p h h' ↦ hret.2.2.1 p (.inl ⟨h, h'⟩))
    (fun i hi ↦ hku _ (hpre.1.2.2.2.1 _ (stack_in hpre.1 (inRange_add hi))) ((stack_region hpre.1).1 i hi))
    ((word_one hmt).of_agree fun i hi ↦ hret.2.2.1 _ (.inr (inRange_add hi))) hret.2.2.2.1) fun v hv ↦ ?_
  exact ⟨hv.pc, hv.rsp, ⟨hv.saved, fun p ho h ↦ hv.kept _ (hku p ho h)⟩, hv.df.trans hret.2.1, fun _ ↦
      ⟨t, u.data, w, hcb, hret, hQ, hv.kept, hv.word, fun p hp' ↦ hv.same p fun h ↦
        hp' (h.imp_right fun h ↦ (frame_scratch hpre.1 h).1)⟩,
    fun h0 ↦ absurd (h3.2.symm.trans h0.2) (by decide),
    (HoleKept.of_sameOutside hst fun _ ↦ written_mapped hpre).trans (hret.2.2.2.2.trans
      (HoleKept.of_sameOutside hv.same fun p h ↦ hku p (written_own hpre h.symm) (written_mapped hpre h.symm)))⟩

/-- **From the word `0`**: the run returns, with `OnceStatePost`. -/
theorem zero_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h0 : WordAt m.dmem (reg m .rdi) 4 0) {Q : MachineData → MachineData → MachineData → Prop} :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧
      OnceStatePost rt S σ Q m t.data) ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hwf, hm0⟩ := entry_match hpre h0 rfl 0
  refine Eventually.mono (entry0_reaches hp hpre h0) fun t ht ↦ ?_
  obtain ⟨hmt, -, hpc⟩ := ht
  obtain ⟨rsp, hkeeps, hin⟩ := e0_facts
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hs : SameOutside m.dmem t.data.dmem (onceFrameAt m) := fun p hp' ↦
    hmt.sameOutside_ro hwf p fun ⟨w, hw, b, sz, hb, hlo, hhi⟩ ↦ hp' (by
      have hw' := List.all_eq_true.mp hin w hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
      rw [hw'.1] at hb
      cases hb
      show InRange (rspOf m - 112#64) 112 p
      rw [inRange_iff (by omega)]
      omega)
  have hsv : Saved m t.data := ProverAsm.Commit.X64.Twiddle.saved_ro hm0 hmt hwf rfl hkeeps
  refine ⟨hpc.trans (ret_of (env := envE m f.toBitVec 0) rfl (fun _ _ ↦ rfl) hpre.1), ?_,
    ⟨hsv.1, fun p _ h ↦ hsv.2 p h⟩, (hmt.df.trans hm0.df.symm).trans hpre.2.1,
    fun h3 ↦ absurd (h3.2.symm.trans h0.2) (by decide),
    fun _ ↦ ⟨hmt.kept_ro hwf, fun p hp' ↦ hs p fun h ↦ hp' (frame_scratch hpre.1 h).1⟩,
    HoleKept.of_sameOutside hs fun p h ↦ written_mapped hpre (.inl h)⟩
  show t.data.regs.get64 .rsp = _
  rw [hmt.regs .rsp _ rsp]
  show rspOf m - 112#64 + BitVec.ofInt 64 120 = _
  bv_omega

/-- **`Once::call` meets `OnceCallStateSpec`** on a host that places its pinned code. -/
theorem onceCallState_spec (hp : NativeRustcX64.Placed OnceCall.code k) : OnceCallStateSpec rt S := by
  intro Stp σ f P Q hcl m ⟨hP, hpre⟩
  rcases hpre.2.2.2.1 with h3 | h0
  · -- From `3`: the closure's call, its run, the return.
    refine Eventually.bind (entry3_reaches hp hpre h3) fun t ht ↦ ?_
    obtain ⟨hmt, -, hpc, hra⟩ := ht
    have hpc' : t.pc = f := hpc.trans (Int64.ofBitVec_toBitVec f)
    have hrun := hcl m hP t.data (callback hpre h3 hmt)
    rw [← hpc'] at hrun
    refine Eventually.bind hrun fun u hu ↦ ?_
    rcases hu with ⟨hupc, hursp, ⟨w, hret⟩, hQ⟩ | hu
    · exact Eventually.mono (return_run hp hpre h3 hmt (hupc.trans hra) hursp hret hQ) fun _ h ↦ .inl h
    · exact .done _ (.inr hu)
  · exact Eventually.mono (zero_run hp hpre h0) fun _ h ↦ .inl h

/-- A closure that keeps `Once::call`'s frame leaves the state's word `0`. -/
theorem state_kept {m1 m2 : MachineData} (hcb : OnceStateCallback rt S σ m m1) (hret : OnceReturn σ m m1 m2) :
    WordAt m2.dmem (onceStateAt m) 4 0 :=
  hcb.2.2.1.of_agree fun i hi ↦ hret.2.2.1 _ (.inl (by
    have hrsp : rspOf m1 = rspOf m - 112#64 := hcb.2.2.2
    unfold InRange onceStateAt
    rw [hrsp]
    bv_omega))

/-- **`OnceCallSpec` from `OnceCallStateSpec`**: a closure that keeps `Once::call`'s frame leaves the state's word
`0`, which the `Once` word then holds. The closure's stops are the call's, no other. -/
theorem onceCall_of_state (h : OnceCallStateSpec rt S) : OnceCallSpec rt S := by
  intro Stp σ f P Q hcl m hPm
  have key := h (fun st ↦ AtStop st ∧ Stp st) σ f P (fun m m1 m2 ↦ OnceReturn σ m m1 m2 ∧ Q m m1 m2) (fun m hP m1 hcb ↦
    Eventually.mono (hcl m hP m1 hcb.1) fun st hst ↦ hst.imp_left fun ⟨h1, h2, hret, hQ⟩ ↦
      ⟨h1, h2, ⟨0, hret.1, hret.2.1, fun p hp ↦ hret.2.2.1 p (hp.imp_left (·.1)),
        state_kept hcb hret, hret.2.2.2⟩, hret, hQ⟩) m hPm
  refine Eventually.mono key fun st hst ↦ hst.imp_left fun ⟨h1, h2, hsv, hdf, hw3, hw0, hhk⟩ ↦
    ⟨h1, h2, hsv, hdf, fun h3 ↦ ?_, hw0, hhk⟩
  obtain ⟨m1, m2, w, hcb, hsr, ⟨hret, hQ⟩, hk, hw, hs⟩ := hw3 h3
  obtain rfl : w = 0 := hsr.2.2.2.1.2.symm.trans (state_kept hcb hret).2
  exact ⟨m1, m2, hcb.1, hret, hQ, hk, hw, hs⟩

/-- **`Once::call` meets `OnceCallSpec`**, a conjunct of `Contracts`, on a host that places its pinned code. -/
theorem onceCall_spec (hp : NativeRustcX64.Placed OnceCall.code k) : OnceCallSpec rt S :=
  onceCall_of_state (onceCallState_spec hp)

end

end

end ProverAsm.Runtime.OnceWalk

#guard_axioms ProverAsm.Runtime.OnceWalk.onceCallState_spec
#guard_axioms ProverAsm.Runtime.OnceWalk.onceCall_spec
