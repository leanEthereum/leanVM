module

public import NativeRustcVmX64.Bus.GkrStep.Exec
public import NativeRustcVmX64.Bus.GkrCommon
public import NativeRustcVmX64.Bus.GkrModel
public import NativeRustcVm.Arrays.ReadLemmas
public import Elf.X64.Got
public meta import NativeRustcVmX64.Bus.GkrStep.Exec

/-!
# `gkr_step`'s frame, its calls, its exits (x86-64)

The frame is 2096 bytes up from the sumcheck's call RSP: the body RSP is at 24,
ordinary calls at 16, and the sumcheck's two arguments are at 8 and 16. The
outputs are the transcript (RDI) and the GKR state (RDX).
-/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus

@[expose] public section

/-- The outputs: the `TState` (RDI), the `GkrStateW` (RCX). -/
def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
    NativeRustcVm.InRange (reg m0 .rdx) gkrStateBytes q

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 2096

/-- **`gkr_step`'s frame**, RSP at offset `o`. -/
abbrev FR (m0 : MachineData) (o : Nat) (d : MachineData) : Prop :=
  Fr m0 2096 gkrStepStack slots (outs m0) o d

/-- `gkrStep`'s run from the entry's arguments. -/
abbrev run0 (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) : Option (GkrStateW × TState) :=
  (gkrStep (reg m0 .rsi).toNat g0).run s0

end

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 2096 := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide
theorem slots_hi : ∀ p ∈ slots, 2048 ≤ p.1 ∧ p.1 + 8 ≤ 2096 := by native_decide
/-- The slots above every call and every frame output (`[lo, lo + len)` within `[0, 2048)`). -/
theorem slots_call {c lo len : Nat} (hc : c ≤ 2048) (hl : lo + len ≤ 2048) :
    ∀ p ∈ slots, c ≤ p.1 ∧ lo + len ≤ p.1 ∧ p.1 + 8 ≤ 2096 := by
  intro p hp
  have : 2048 ≤ p.1 ∧ p.1 + 8 ≤ 2096 := by revert p; native_decide
  omega

theorem N_ge : 2096 ≤ gkrStepStack := by
  unfold gkrStepStack
  exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right 16 sumcheckGkrStack)
    (Nat.le_max_right _ _)) 2080

/-- The stack of any ordinary callee (as opposed to the sumcheck with stack arguments). -/
theorem le16 {X : Nat}
    (hX : X ∈ [0, squeezeStack, polyEvalStack, readScalarsStack,
      prodEStack, sampleChallengesStack, mleStack]) : 2080 + X ≤ gkrStepStack := by
  unfold gkrStepStack
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  simp only [maxOf, List.foldr]
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem le0 : 2096 + sumcheckGkrStack ≤ gkrStepStack := by
  unfold gkrStepStack
  have h := Nat.le_max_right (maxOf [squeezeStack, polyEvalStack, readScalarsStack,
    prodEStack, sampleChallengesStack, mleStack]) (16 + sumcheckGkrStack)
  omega

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

theorem pre_stack (h : GkrStepPre a s0 g0 m0) : StackOk m0 gkrStepStack := h.1
theorem pre_rc (h : GkrStepPre a s0 g0 m0) : RcAt m0 gkrStepStack := h.2.1
theorem pre_ts (h : GkrStepPre a s0 g0 m0) : TStateAt m0.dmem (reg m0 .rdi) a s0 := h.2.2.1
theorem pre_tok (h : GkrStepPre a s0 g0 m0) : TStateOk m0 (reg m0 .rdi) a gkrStepStack := h.2.2.2.1
theorem pre_step (h : GkrStepPre a s0 g0 m0) :
    (reg m0 .rsi).toNat = 1 ∨ (reg m0 .rsi).toNat = 2 := h.2.2.2.2.1
theorem pre_size (h : GkrStepPre a s0 g0 m0) :
    g0.point.size + (reg m0 .rsi).toNat ≤ busPointCap := h.2.2.2.2.2.1
theorem pre_gk (h : GkrStepPre a s0 g0 m0) :
    OutOk m0 (reg m0 .rdi) a (reg m0 .rdx) gkrStateBytes gkrStepStack := h.2.2.2.2.2.2.1
theorem pre_gs (h : GkrStepPre a s0 g0 m0) : GkrStateWAt m0.dmem (reg m0 .rdx) g0 :=
  h.2.2.2.2.2.2.2.1

theorem pre_got (h : GkrStepPre a s0 g0 m0) :
    GotAt m0 gkrStepStack [(reg m0 .rdi, tstateBytes), (a.addr, a.size),
      (reg m0 .rdx, gkrStateBytes), (rcAddr, 192)] ["memcpy", "memset"] :=
  h.2.2.2.2.2.2.2.2

theorem FR.got_same (h : GkrStepPre a s0 g0 m0) {c : Nat} {d : MachineData}
    (fr : FR m0 c d) :
    ∀ l ∈ ["memcpy", "memset"], ∀ i < 8, d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  refine got_keep (pre_got h) h.1
    (writes := [(reg m0 .rdi, tstateBytes), (reg m0 .rdx, gkrStateBytes)])
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> simp)
    (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (pre_ts h).footprint.1.2
      · exact (pre_gk h).2.1)
    (NativeRustcVm.SameOutside.mono fr.same ?_)
  intro q hq
  rcases hq with hq | hq | hq
  · exact .inr hq
  · exact .inl ⟨(reg m0 .rdi, tstateBytes), by simp, hq⟩
  · exact .inl ⟨(reg m0 .rdx, gkrStateBytes), by simp, hq⟩

/-- The entry's context, a frame of `F' ≤ N` bytes. -/
theorem ctxF (h : GkrStepPre a s0 g0 m0) (F' : Nat) (hF : F' ≤ gkrStepStack) :
    Ctx m0 (reg m0 .rdi) a gkrStepStack F' :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1.footprint, hF⟩

theorem outs_not_rc (h : GkrStepPre a s0 g0 m0) :
    ∀ q, outs m0 q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
  intro q hq
  have c := ctxF h 2096 N_ge
  rcases hq with hq | hq
  · exact c.not_rc_tstate hq
  · exact c.out_not_rc (pre_gk h) hq

theorem outs_not_frame (h : GkrStepPre a s0 g0 m0) :
    ∀ q, outs m0 q → ¬ NativeRustcVm.InRange (stackBelow m0 2096) (2096 + 8) q := by
  intro q hq
  have c := ctxF h 2096 N_ge
  rcases hq with hq | hq
  · exact not_inRange_of_apart (apart_frame c.tok.1 c.spN N_ge) c.fp.1.2 c.noWrap_frame hq
  · exact not_inRange_of_apart (apart_frame (pre_gk h).2.2.2.2.1 c.spN N_ge) (pre_gk h).2.1
      c.noWrap_frame hq

theorem wf0 (h : GkrStepPre a s0 g0 m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (ret : BitVec 64) : (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret).WF := by
  have c := ctxF h 2096 N_ge
  exact frame_wf ⟨c.mapped_frame hk, c.noWrap_frame⟩ (by simp) (List.pairwise_singleton _ _)

theorem wfS (h : GkrStepPre a s0 g0 m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (ret : BitVec 64) : (frameEnv m0 d 2096 [(reg m0 .rdx, 1592)] (fun _ ↦ 0) ret).WF := by
  have c := ctxF h 2096 N_ge
  refine frame_wf ⟨c.mapped_frame hk, c.noWrap_frame⟩ (fun x hx ↦ ?_)
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame (pre_gk h).2.2.2.2.1 c.spN N_ge)))
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨Mapped.keeps (pre_gk h).1 hk, (pre_gk h).2.1⟩

omit [Labels] in
theorem match_head [Labels] {d : MachineData} (fr : FR m0 24 d) (ret : BitVec 64) :
    Match (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret) headS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨fr.frame.rsp_eval, trivial⟩ trivial trivial trivial

omit [Labels] in
theorem match_sS [Labels] {d : MachineData} (fr : FR m0 24 d) (hbx : reg d .rbx = reg m0 .rdx)
    (ret : BitVec 64) :
    Match (frameEnv m0 d 2096 [(reg m0 .rdx, 1592)] (fun _ ↦ 0) ret) sS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨fr.frame.rsp_eval, known_ptr rfl hbx, trivial⟩
    trivial trivial trivial

/-! ## The outputs kept -/

/-- The `TState` kept where the memory changed in the stack or the `GkrStateW`. -/
theorem tsKeep (h : GkrStepPre a s0 g0 m0) {d d' : Mem 64} {R : BitVec 64 → Prop}
    (hk : Kept d d') (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ q, R q → NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack q ∨
      NativeRustcVm.InRange (reg m0 .rdx) gkrStateBytes q)
    {s : TState} (ht : TStateAt d (reg m0 .rdi) a s) : TStateAt d' (reg m0 .rdi) a s := by
  have c := ctxF h 2096 N_ge
  refine ht.frame hk (fun q hq ↦ ?_) hs
  rcases hR q hq with hq | hq
  · exact c.stack_not_t hq
  · exact c.out_not_t (pre_gk h) hq

/-- The `GkrStateW` kept where the memory changed in the stack or the `TState`. -/
theorem gsKeep (h : GkrStepPre a s0 g0 m0) {d d' : Mem 64} {R : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ q, R q → NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack q ∨
      NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q)
    {g : GkrStateW} (hg : GkrStateWAt d (reg m0 .rdx) g) : GkrStateWAt d' (reg m0 .rdx) g := by
  have c := ctxF h 2096 N_ge
  refine gkrStateWAt_keep hg hs fun q hq hp ↦ ?_
  rcases hR q hq with hq | hq
  · exact c.out_not_stack (pre_gk h) hp hq
  · exact (c.out_not_t (pre_gk h) hp).1 hq

/-- A byte of the frame is no output's. -/
theorem fb_not_outs (h : GkrStepPre a s0 g0 m0) {j : Nat} (hj : j < 2104) :
    ¬ outs m0 (off (fb m0) j) := fun hq ↦
  outs_not_frame h _ hq (inRange_off_self hj (by
    have := (ctxF h 2096 N_ge).noWrap_frame; unfold NativeRustcVm.NoWrap at this; omega))

/-- The frame's bytes below the slots are the stack's. -/
theorem fb_stack (h : GkrStepPre a s0 g0 m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fb m0) 2096 q) :
    NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack q :=
  (ctxF h 2096 N_ge).inRange_frame hq

/-! ## Calls -/

/-- The frame's base `c` bytes up, as the stack below the entry's RSP. -/
theorem fb_shift (h : GkrStepPre a s0 g0 m0) {c j : Nat} (hc : c + j ≤ 2096) :
    off (stackBelow m0 (2096 - c)) j = off (fb m0) (c + j) := by
  have := (pre_stack h).1
  have := N_ge
  rw [← off_fb (pre_stack h) N_ge (show c ≤ 2096 by omega), off_off]

/-- A state at a call from offset `c`. -/
theorem atC (h : GkrStepPre a s0 g0 m0) {c : Nat} (hc : c ≤ 2096) {d : MachineData}
    (fr : FR m0 c d) : At m0 (2096 - c) d :=
  fr.at_ (ctxF h 2096 N_ge) hc (outs_not_rc h)

theorem got_atC_for (h : GkrStepPre a s0 g0 m0) {c : Nat} (hc : c ≤ 2096)
    {d : MachineData} (fr : FR m0 c d) {n : Nat} (hn : 2096 - c + n ≤ gkrStepStack)
    {areas : List (BitVec 64 × Nat)} {ls : List Label} (hs : ls.Sublist ["memcpy", "memset"])
    (ha : ∀ l ∈ ls, ∀ b ∈ areas, Apart (gotAddr l) 8 b.1 b.2) : GotAt d n areas ls :=
  got_callee ((pre_got h).symbols hs) (fun l hl ↦ fr.got_same h l (hs.subset hl))
    (atC h hc fr).sp h.1.1 hn ha

theorem got_atC (h : GkrStepPre a s0 g0 m0) {c : Nat} (hc : c ≤ 2096)
    {d : MachineData} (fr : FR m0 c d) {n : Nat} (hn : 2096 - c + n ≤ gkrStepStack)
    {areas : List (BitVec 64 × Nat)}
    (ha : ∀ l ∈ ["memcpy"], ∀ b ∈ areas, Apart (gotAddr l) 8 b.1 b.2) :
    GotAt d n areas ["memcpy"] := got_atC_for h hc fr hn (by native_decide) ha

/-- **A frame output** for a callee at offset `c`: `n` bytes at offset `o ≥ c + 8`. -/
theorem outFb (h : GkrStepPre a s0 g0 m0) {c : Nat} {d : MachineData} (fr : FR m0 c d)
    {Nc : Nat} (hle : 2096 - c + Nc ≤ gkrStepStack) {o n : Nat} (ho : c + 8 ≤ o)
    (hon : o + n ≤ 2096) : OutOk d (reg m0 .rdi) a (off (fb m0) o) n Nc := by
  have cx := ctxF h (2096 - c) (by omega)
  have := cx.outOk_frame (atC h (by omega) fr) hle (o := o - c) (n := n) (by omega) (by omega)
  rwa [fb_shift h (by omega), show c + (o - c) = o by omega] at this

/-- **Frame bytes above a call** kept by it, where its changes `X` miss them. -/
theorem keepCall (h : GkrStepPre a s0 g0 m0) {c : Nat} {d d' : MachineData} (fr : FR m0 c d)
    {Nc : Nat} (hle : 2096 - c + Nc ≤ gkrStepStack) {X : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow d Nc) Nc q ∨ X q))
    {o : Nat} {bs : List UInt8} (ho : c ≤ o) (hob : o + bs.length ≤ 2096)
    (hX : ∀ i < bs.length, ¬ X (off (fb m0) (o + i)))
    (hb : NativeRustcVm.BytesAt d.dmem (off (fb m0) o) bs) :
    NativeRustcVm.BytesAt d'.dmem (off (fb m0) o) bs := by
  have hS := pre_stack h
  have e1 := hS.1
  have e2 := hS.2.1
  have hN := N_ge
  have hsp : (rspOf d).toNat = (rspOf m0).toNat - 2096 + c := by
    rw [fr.frame.sp, fb_off_toNat hS hN (by omega)]
  have hcb : (stackBelow d Nc).toNat = (rspOf m0).toNat - 2096 + c - Nc := by
    rw [stackBelow_toNat (by omega), hsp]
  refine NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi hq ↦ ?_
  rw [off_add] at hq
  rcases hq with hq | hq
  · rw [inRange_toNat (by rw [hcb]; omega), hcb, fb_off_toNat hS hN (by omega)] at hq
    omega
  · exact hX i hi hq

/-- A word of the frame above a call, kept. -/
theorem keepCallW (h : GkrStepPre a s0 g0 m0) {c : Nat} {d d' : MachineData} (fr : FR m0 c d)
    {Nc : Nat} (hle : 2096 - c + Nc ≤ gkrStepStack) {X : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow d Nc) Nc q ∨ X q))
    {o : Nat} {w : UInt64} (ho : c ≤ o) (hob : o + 8 ≤ 2096)
    (hX : ∀ i < 8, ¬ X (off (fb m0) (o + i)))
    (hb : NativeRustcVm.WordAt d.dmem (off (fb m0) o) w) :
    NativeRustcVm.WordAt d'.dmem (off (fb m0) o) w :=
  keepCall h fr hle hs (bs := NativeRustcVm.wordBytes w) ho
    (by rw [NativeRustcVm.length_wordBytes]; exact hob)
    (fun i hi ↦ hX i (by rwa [NativeRustcVm.length_wordBytes] at hi)) hb

/-- Elements of the frame above a call, kept. -/
theorem keepCallE (h : GkrStepPre a s0 g0 m0) {c : Nat} {d d' : MachineData} (fr : FR m0 c d)
    {Nc : Nat} (hle : 2096 - c + Nc ≤ gkrStepStack) {X : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow d Nc) Nc q ∨ X q))
    {o : Nat} {xs : List EW} (ho : c ≤ o) (hob : o + 24 * xs.length ≤ 2096)
    (hX : ∀ i < 24 * xs.length, ¬ X (off (fb m0) (o + i)))
    (hb : NativeRustcVm.EWsAt d.dmem (off (fb m0) o) xs) :
    NativeRustcVm.EWsAt d'.dmem (off (fb m0) o) xs :=
  keepCall h fr hle hs (bs := xs.flatMap NativeRustcVm.ewBytes) ho
    (by rw [NativeRustcVm.length_ewsBytes]; exact hob)
    (fun i hi ↦ hX i (by rwa [NativeRustcVm.length_ewsBytes] at hi)) hb

/-- A callee's stack is in the entry's. -/
theorem calleeStack (h : GkrStepPre a s0 g0 m0) {c : Nat} (hc : c ≤ 2096) {d : MachineData}
    (fr : FR m0 c d) {Nc : Nat} (hle : 2096 - c + Nc ≤ gkrStepStack) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (stackBelow d Nc) Nc q) :
    NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack q :=
  ((ctxF h (2096 - c) (by omega)).inRange_callee (atC h hc fr) hle hq).1

/-- Bytes of the frame at `o` within the frame's bytes. -/
theorem fbo_fb (h : GkrStepPre a s0 g0 m0) {o n : Nat} (hon : o + n ≤ 2096) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (fb m0) o) n q) : NativeRustcVm.InRange (fb m0) 2096 q := by
  have hnw := (ctxF h 2096 N_ge).noWrap_frame
  unfold NativeRustcVm.NoWrap at hnw
  exact inRange_of_off (by show (stackBelow m0 2096).toNat + 2096 ≤ 2 ^ 64; omega) hon hq

/-- A frame byte at offset `o` is in the stack. -/
theorem fbo_stack (h : GkrStepPre a s0 g0 m0) {o n : Nat} (hon : o + n ≤ 2096) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (fb m0) o) n q) :
    NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack q :=
  fb_stack h (fbo_fb h hon hq)

/-- Two frame ranges apart. -/
theorem fbo_apart (h : GkrStepPre a s0 g0 m0) {o n o' n' : Nat} (hon : o + n ≤ 2096)
    (hon' : o' + n' ≤ 2096) (hd : o + n ≤ o' ∨ o' + n' ≤ o) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (fb m0) o) n q) :
    ¬ NativeRustcVm.InRange (off (fb m0) o') n' q := by
  have hS := pre_stack h
  have hN := N_ge
  have e1 := hS.1
  have e2 := hS.2.1
  have hb := stackBelow_toNat (m := m0) (n := 2096) (by omega)
  intro hq'
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact absurd hq (by unfold NativeRustcVm.InRange; omega)
  rcases Nat.eq_zero_or_pos n' with h0' | h0'
  · subst h0'; exact absurd hq' (by unfold NativeRustcVm.InRange; omega)
  rw [inRange_toNat (by rw [fb_off_toNat hS hN (by omega)]; omega),
    fb_off_toNat hS hN (by omega)] at hq hq'
  omega

end

/-! ## Blocks -/

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

omit [Labels] in
theorem keeps_reg {S : SState} {rs : List Reg64} (h : Keeps S rs = true) {r : Reg64}
    (hr : r ∈ rs) : S.reg r = some (.reg r) := by
  unfold Keeps at h
  rw [List.all_eq_true] at h
  simpa using h r hr

omit [Labels] in
theorem cs_mem {r : Reg64} (h : calleeSaved r = true) : r ∈ cs6 := by
  cases r <;> first | exact absurd h (by native_decide) | simp [cs6]

/-- A register a block kept. -/
theorem kr {d d' : MachineData} {rs' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine d rs' vars ret) S d')
    {rs : List Reg64} (hk : Keeps S rs = true) {r : Reg64} (hr : r ∈ rs) : reg d' r = reg d r :=
  hm.regs _ _ (keeps_reg hk hr)

/-- A register a block set. -/
theorem rv {d d' : MachineData} {rs' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine d rs' vars ret) S d') {r : Reg64}
    {v : Sym} (h : S.reg r = some v) : reg d' r = v.eval (Env.ofMachine d rs' vars ret) :=
  hm.regs _ _ h

omit [Labels] in
theorem W0_spec {S : SState} {ivs : List (Nat × Nat)} (h : W0 S ivs = true) :
    ∀ w ∈ S.mem, w.r = 0 ∧ ∃ p ∈ ivs, p.1 ≤ w.off ∧ w.off + w.n ≤ p.2 := by
  intro w hw
  unfold W0 at h
  rw [List.all_eq_true] at h
  have := h w hw
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at this
  exact this

omit [Labels] in
theorem W01_spec {S : SState} {ivs : List (Nat × Nat)} {lo hi : Nat} (h : W01 S ivs lo hi = true) :
    ∀ w ∈ S.mem, (w.r = 0 ∧ ∃ p ∈ ivs, p.1 ≤ w.off ∧ w.off + w.n ≤ p.2) ∨
      (w.r = 1 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) := by
  intro w hw
  unfold W01 at h
  rw [List.all_eq_true] at h
  have := h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact .inl h1
  · exact .inr ⟨h1.1.1, h1.1.2, h1.2⟩

/-- A block writing the frame below the slots (and region 1, the `GkrStateW`, within `[lo, hi)`):
the frame kept, the memory changed in the frame below `2048` and those bytes. -/
theorem FR.block (h : GkrStepPre a s0 g0 m0) {o o' : Nat} {d d' : MachineData}
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} (fr : FR m0 o d)
    (hwf : (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret) S d') (hmid : MidOk 2096 o' slots S = true)
    (hrest : rest = [] ∨ rest = [(reg m0 .rdx, 1592)]) {ivs : List (Nat × Nat)} {lo hi : Nat}
    (hW : W01 S ivs lo hi = true) (hivs : ∀ p ∈ ivs, p.2 ≤ 2048) (hhi : hi ≤ 1592) :
    FR m0 o' d' ∧ NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (fb m0) 2048 q ∨ NativeRustcVm.InRange (off (reg m0 .rdx) lo) (hi - lo) q) := by
  have hS := pre_stack h
  have hN := N_ge
  have e1 := hS.1
  have e2 := hS.2.1
  have hfb := stackBelow_toNat (m := m0) (n := 2096) (by omega)
  have hfb' : (fb m0).toNat = (rspOf m0).toNat - 2096 := hfb
  have hsN := stackBelow_toNat (m := m0) (n := gkrStepStack) (by omega)
  have hgb : gkrStateBytes = 1592 := rfl
  have hgnw : (reg m0 .rdx).toNat + 1592 ≤ 2 ^ 64 := (pre_gk h).2.1
  have hWr : ∀ q, Written (frameEnv m0 d 2096 rest (fun _ ↦ 0) ret) S q →
      NativeRustcVm.InRange (fb m0) 2048 q ∨
        NativeRustcVm.InRange (off (reg m0 .rdx) lo) (hi - lo) q := by
    intro q hq
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hq
    rcases W01_spec hW w hw with ⟨hr, p, hp, hp1, hp2⟩ | ⟨hr, hl, hh⟩
    · rw [hr] at hb
      cases hb
      have := hivs p hp
      left
      rw [inRange_toNat (by omega)]
      omega
    · rw [hr] at hb
      rcases hrest with rfl | rfl
      · cases hb
      · cases hb
        have hwn : 0 < w.n := by omega
        right
        rw [inRange_toNat (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
        omega
  have hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦
      NativeRustcVm.InRange (fb m0) 2048 q ∨ NativeRustcVm.InRange (off (reg m0 .rdx) lo) (hi - lo) q) :=
    fun q hq ↦ hm.get?_mem0 hwf fun hw ↦ hq (hWr q hw)
  refine ⟨(Fr.block fr hS hN hwf hm hmid slots_le fun q hw ↦ ?_).1, hs⟩
  rcases hWr q hw with hq | hq
  · left
    rw [inRange_toNat (by omega)] at hq ⊢
    omega
  · right; right
    rcases Nat.eq_zero_or_pos (hi - lo) with h0 | h0
    · rw [h0] at hq; exact absurd hq (by unfold NativeRustcVm.InRange; omega)
    rw [inRange_toNat (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)] at hq
    rw [hgb, inRange_toNat (by omega)]
    omega

/-- A block without writes keeps the frame and the memory. -/
theorem FR.block_nil (h : GkrStepPre a s0 g0 m0) {o o' : Nat} {d d' : MachineData}
    {ret : BitVec 64} {S : SState} (fr : FR m0 o d)
    (hwf : (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 2096 [] (fun _ ↦ 0) ret) S d') (hmid : MidOk 2096 o' slots S = true)
    (hmem : S.mem = []) : FR m0 o' d' ∧ d'.dmem = d.dmem :=
  ⟨(Fr.block0 fr (pre_stack h) N_ge hwf hm hmid slots_le (by simp [hmem])).1, hm.dmem_eq hwf hmem⟩

omit [Labels] in
/-- A stack argument a block wrote in the frame, RSP at offset `c`. -/
theorem stackArg_of {d : MachineData} {c : Nat} (hrsp : rspOf d = off (fb m0) c) {i : Nat}
    {w : UInt64} (hw : NativeRustcVm.WordAt d.dmem (off (fb m0) (c + 8 + 8 * i)) w) :
    stackArg d i = w.toBitVec := by
  unfold stackArg
  rw [hrsp, off_add, show c + (8 + 8 * i) = c + 8 + 8 * i by omega,
    NativeRustcVm.wordOf_of_wordAt hw]

end

section
variable [Labels]

/-- The registers kept through the sumcheck and reads of the three children. -/
structure Regs (m0 : MachineData) (xs : Array EW) (d : MachineData) : Prop where
  rbx : reg d .rbx = reg m0 .rdx
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = reg m0 .rdi
  rbp : (reg d .rbp).toNat = 2 ^ (reg m0 .rsi).toNat
  r12 : (reg d .r12).toNat = xs.size

omit [Labels] in
theorem Regs.call {m0 d d' : MachineData} {xs : Array EW} (h : Regs m0 xs d)
    (hs : ∀ r, calleeSaved r = true → reg d' r = reg d r) : Regs m0 xs d' :=
  ⟨(hs .rbx rfl).trans h.rbx, (hs .r14 rfl).trans h.r14, (hs .r15 rfl).trans h.r15,
    (congrArg BitVec.toNat (hs .rbp rfl)).trans h.rbp, (congrArg BitVec.toNat (hs .r12 rfl)).trans h.r12⟩

theorem Regs.block {m0 d d' : MachineData} {xs : Array EW} (h : Regs m0 xs d)
    {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d rs (fun _ ↦ 0) ret) S d')
    (hk : Keeps S [.rbx, .rbp, .r12, .r14, .r15] = true) : Regs m0 xs d' :=
  ⟨(kr hm hk (by simp : .rbx ∈ _)).trans h.rbx,
    (kr hm hk (by simp : .r14 ∈ _)).trans h.r14,
    (kr hm hk (by simp : .r15 ∈ _)).trans h.r15,
    (congrArg BitVec.toNat (kr hm hk (by simp : .rbp ∈ _))).trans h.rbp,
    (congrArg BitVec.toNat (kr hm hk (by simp : .r12 ∈ _))).trans h.r12⟩

/-- At the sumcheck call block, after evaluation of the current values. -/
structure AtPE (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 d : MachineData) : Prop where
  fr : FR m0 24 d
  rbx : reg d .rbx = reg m0 .rdx
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = reg m0 .rdi
  r13 : reg d .r13 = off (fb m0) 2024
  combiner : NativeRustcVm.EWAt d.dmem (off (fb m0) 1712) s0.sponge.squeeze.1
  claim : NativeRustcVm.EWAt d.dmem (off (fb m0) 2024) (polyEval g0.values s0.sponge.squeeze.1)
  ts : TStateAt d.dmem (reg m0 .rdi) a { s0 with sponge := s0.sponge.squeeze.2 }
  gs : GkrStateWAt d.dmem (reg m0 .rdx) g0

/-- At the first read, after the sumcheck claim was saved and the child buffers zeroed. -/
structure AtCh (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) (c cl : EW)
    (xs : Array EW) (s2 : TState) (d : MachineData) : Prop where
  fr : FR m0 24 d
  regs : Regs m0 xs d
  r13 : reg d .r13 = off (fb m0) 1736
  combiner : NativeRustcVm.EWAt d.dmem (off (fb m0) 1712) c
  cl120 : NativeRustcVm.WordAt d.dmem (off (fb m0) 120) cl.c0
  cl112 : NativeRustcVm.WordAt d.dmem (off (fb m0) 112) cl.c1
  cl104 : NativeRustcVm.WordAt d.dmem (off (fb m0) 104) cl.c2
  hxs : NativeRustcVm.EWsAt d.dmem (off (fb m0) 200) xs.toList
  size : xs.size + (reg m0 .rsi).toNat ≤ busPointCap
  ts : TStateAt d.dmem (reg m0 .rdi) a s2
  gs : GkrStateWAt d.dmem (reg m0 .rdx) g0
  run : run0 s0 g0 m0 = gkrChildren (reg m0 .rsi).toNat c cl xs s2

/-- At the products (b11), with the three children and the saved sumcheck data. -/
structure AtPr (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) (c cl : EW)
    (xs h0 h1 h2 : Array EW) (s3 : TState) (d : MachineData) : Prop where
  fr : FR m0 24 d
  regs : Regs m0 xs d
  combiner : NativeRustcVm.EWAt d.dmem (off (fb m0) 1712) c
  cl120 : NativeRustcVm.WordAt d.dmem (off (fb m0) 120) cl.c0
  cl112 : NativeRustcVm.WordAt d.dmem (off (fb m0) 112) cl.c1
  cl104 : NativeRustcVm.WordAt d.dmem (off (fb m0) 104) cl.c2
  hxs : NativeRustcVm.EWsAt d.dmem (off (fb m0) 200) xs.toList
  size : xs.size + (reg m0 .rsi).toNat ≤ busPointCap
  k0 : NativeRustcVm.EWsAt d.dmem (off (fb m0) 1736) h0.toList
  k1 : NativeRustcVm.EWsAt d.dmem (off (fb m0) 1832) h1.toList
  k2 : NativeRustcVm.EWsAt d.dmem (off (fb m0) 1928) h2.toList
  z0 : h0.size = 2 ^ (reg m0 .rsi).toNat
  z1 : h1.size = 2 ^ (reg m0 .rsi).toNat
  z2 : h2.size = 2 ^ (reg m0 .rsi).toNat
  ts : TStateAt d.dmem (reg m0 .rdi) a s3
  gs : GkrStateWAt d.dmem (reg m0 .rdx) g0
  run : run0 s0 g0 m0 = gkrFinish (reg m0 .rsi).toNat c cl xs h0 h1 h2 s3

end

/-- Advance from the end of one generated block to the next. -/
theorem next_pc [Host] {k a n b : Nat} (h : a + n = b) : Host.addrOf (k + a + n) = Host.addrOf (k + b) := by
  rw [Nat.add_assoc, h]

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

/-- What the machine must reach. -/
abbrev Goal (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ GkrStepPost a s0 g0 m0 st.data

/-- Return through the common epilogue, with AL set by the incoming branch. -/
theorem exit_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {d : MachineData}
    (fr : FR m0 24 d) (hal : OkAl d (run0 s0 g0 m0).isSome)
    (hok : ∀ g' s', run0 s0 g0 m0 = some (g', s') →
      TStateAt d.dmem (reg m0 .rdi) a s' ∧ GkrStateWAt d.dmem (reg m0 .rdx) g') :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b29Offset)⟩ := by
  have hwf := wf0 h fr.frame.kept 0
  obtain ⟨hepi, hmem, hrax⟩ := ok_b29
  refine fr.exit (pre_stack h) N_ge (infix_of b29_in_code (by simp [b29]) hp) exit_b29 hwf rfl
    (match_head fr 0) hepi (fun q hw ↦ ?_)
    fun st hm hpc hrsp hsame _ hsv ↦ .done _ ⟨hpc, hrsp, ?_, ?_, ?_, hsv⟩
  · obtain ⟨w, hw, -⟩ := hw
    rw [hmem] at hw
    cases hw
  · unfold OkAl boolRet at hal ⊢
    exact (congrArg (fun x : BitVec 64 ↦ x.toNat % 256) (hm.regs _ _ hrax)).trans hal
  · intro g' s' he
    rw [hm.dmem_eq hwf hmem]
    exact hok g' s' he
  · exact NativeRustcVm.SameOutside.mono hsame fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (.inr hq)
      · exact .inl hq
      · exact .inr (.inl hq)

/-- The failed branch clears EAX before entering the epilogue. -/
theorem fail_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {d : MachineData}
    (fr : FR m0 24 d) (hr : run0 s0 g0 m0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b28Offset)⟩ := by
  have hwf := wf0 h fr.frame.kept 0
  obtain ⟨hok, hmem, hax⟩ := ok_b28
  refine exec_then (infix_of b28_in_code (by simp [b28]) hp) exit_b28 hwf nofun
    (match_head fr 0) fun st hm hpc ↦ ?_
  have fr' := (Fr.block0 fr (pre_stack h) N_ge hwf hm hok slots_le (by simp [hmem])).1
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans (next_pc b28_next))
    (exit_spec hp h fr' ?_ fun g' s' he ↦ by rw [hr] at he; cases he)
  unfold OkAl boolRet
  rw [hr, show reg st.data .rax = 0#64 from hm.regs _ _ hax]
  rfl

end

end

end NativeRustcVmX64.Bus.GkrStep
