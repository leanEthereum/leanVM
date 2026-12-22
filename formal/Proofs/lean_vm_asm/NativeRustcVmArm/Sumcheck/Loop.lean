module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Bus.Common
public import NativeRustcVmArm.Sumcheck.Ctx
public import NativeRustcVm.Transcript.Update
public import NativeRustcVmArm.Spec.Sumcheck
public import NativeRustcVm.Sumcheck.RoundPoly
public import NativeRustcVm.Arrays.ReadLemmas

/-!
# The sumcheck loop: what its three instances share

`TState::sumcheck` keeps the message at frame + 8 (120 bytes), the equality option or
challenge at frame + 128 (32 bytes), and the saved registers from offset 160 (`Geo`).
The result option, challenge slots, mutable claim and transcript are its external outputs.
`Rounds` relates the challenge prefix and current claim to the model after `i` rounds.
-/

namespace NativeRustcVmArm.Sumcheck

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Sumcheck

set_option linter.concreteInstances false

@[expose] public section

/-- The outputs of a sumcheck: its result, challenges, mutable claim and transcript. -/
def outsOf (t out sl cp : BitVec 64) (n : Nat) (q : BitVec 64) : Prop :=
  InRange out 32 q ∨ InRange sl (24 * n) q ∨ InRange cp 24 q ∨ InRange t tstateBytes q

/-- After `i` rounds of `sumcheckFn claim count E` from `s`: the claim `c`, the challenges in the
first `i` slots at `sl`, the `TState` at `t` the state. -/
def Rounds (d : Mem 64) (t : BitVec 64) (a : NativeRustcVm.Region) (sl : BitVec 64) (claim : EW) (count : Nat)
    (E : Nat → Option EW) (s : TState) (i : Nat) (c : EW) : Prop :=
  ∃ xs si, (sumcheckFn claim count E i).run s = some ((xs, c), si) ∧ xs.size = i ∧
    NativeRustcVm.EWsAt d sl xs.toList ∧ TStateAt d t a si

/-- A sumcheck's frame: `F` bytes, the callees' stacks below it, the message and `eq` below the
saved registers' slots. -/
structure Geo [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (claim : EW)
    (m0 : MachineData) (t out sl : BitVec 64) (count n N F : Nat)
    (slots : List (Nat × XReg)) (outs : BitVec 64 → Prop) : Prop where
  ok : SumcheckOk a s claim m0 t out sl count n N
  osub : ∀ q, outs q → outsOf t out sl m0.regs.X2.toBitVec n q
  ot : ∀ q, InRange t tstateBytes q → outs q
  osl : ∀ q, InRange sl (24 * n) q → outs q
  ocp : ∀ q, InRange m0.regs.X2.toBitVec 24 q → outs q
  le : F + sumcheckCallStack ≤ N
  al : F % 16 = 0
  f160 : 160 ≤ F
  sl : ∀ p ∈ slots, 160 ≤ p.1 ∧ p.1 + 8 ≤ F

end

public section

private theorem le_roundPoly : roundPolyStack ≤ sumcheckCallStack :=
  Nat.le_max_left roundPolyStack _

private theorem le_squeeze : squeezeStack ≤ sumcheckCallStack :=
  Nat.le_trans (Nat.le_max_left squeezeStack polyEvalStack) (Nat.le_max_right roundPolyStack _)

private theorem le_polyEval : polyEvalStack ≤ sumcheckCallStack :=
  Nat.le_trans (Nat.le_max_right squeezeStack polyEvalStack) (Nat.le_max_right roundPolyStack _)

/-- **A call through the frame** that writes its stack, outputs among the frame's and `w` bytes
of the frame at `o`, below its slots. -/
theorem frCallLocal {m0 m m' : MachineData} {F N : Nat} {slots : List (Nat × XReg)}
    {keep : List XReg} {outs : BitVec 64 → Prop} (h : Fr m0 F N slots keep outs m) {N' o w : Nat}
    {outs' : BitVec 64 → Prop} (hN : N ≤ m0.regs.SP.toNat) (hle : F + N' ≤ N) (how : o + w ≤ F)
    (hkeep : ∀ r ∈ keep, calleeSaved r = true) (hsl : ∀ p ∈ slots, o + w ≤ p.1 ∧ p.1 + 8 ≤ F)
    (houts : ∀ q, outs' q → outs q) (hfr : ∀ q, outs q → ¬InRange (base m0 F) F q)
    (hS : Saved m m')
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (base m0 F + BitVec.ofNat 64 o) w q ∨
      outs' q ∨ InRange (stackBelow m N') N' q) :
    Fr m0 F N slots keep outs m' := by
  exact h.callIn hN hle how hkeep
    (fun p hp ↦ ⟨(hsl p hp).2, .inr (hsl p hp).1⟩) houts hfr hS
    (NativeRustcVm.SameOutside.mono hs fun _ hq ↦
      hq.elim (.inr ∘ .inl) (fun hq ↦ hq.elim (.inr ∘ .inr) .inl))


/-- **A block of the frame without writes**, run from `init [(F, true)] (.ptr 0 0)`: the frame
and the memory kept. -/
theorem frBlock [Kraken.Labels] {m0 m m' : MachineData} {F N : Nat} {slots : List (Nat × XReg)}
    {keep : List XReg} {outs : BitVec 64 → Prop} (h : Fr m0 F N slots keep outs m)
    (hS : StackOk m0 N) (hF : F ≤ N) (h16 : F % 16 = 0) {S' : SState}
    (hm' : Match (Env.ofMachine m [(base m0 F, F)]) S' m') (hmem : S'.mem = [])
    (hsp : S'.sp = .ptr 0 0)
    (hkeep0 : keep.all (fun r ↦ (init [(F, true)] (.ptr 0 0)).reg r == some (.reg r)) = true)
    (hkeep : keep.all (fun r ↦ S'.reg r == some (.reg r)) = true) :
    Fr m0 F N slots keep outs m' ∧ m'.dmem = m.dmem := by
  have hwf := Bus.wf_frame hS hF h.kept
  have hm := Bus.match_frame hS hF h16 h.sp
  exact ⟨Fr.ofBlock h hm hm' hwf rfl hmem (by rw [hsp]; rfl) fun r hr ↦
    ⟨.reg r, beq_iff_eq.mp (List.all_eq_true.mp hkeep0 r hr),
      beq_iff_eq.mp (List.all_eq_true.mp hkeep r hr)⟩, hm'.dmem_eq hwf hmem⟩

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {claim : EW}
  {m0 m m' : MachineData} {t out sl : BitVec 64} {count n N F : Nat}
  {slots : List (Nat × XReg)} {keep : List XReg} {outs : BitVec 64 → Prop}

namespace Geo

variable (g : Geo a s claim m0 t out sl count n N F slots outs)
include g

theorem ctx : Ctx m0 t a N F :=
  ⟨g.ok.1, g.ok.2.1, g.ok.2.2.2.1, g.ok.2.2.1.footprint, by have := g.le; omega, g.al⟩

theorem hN : N ≤ m0.regs.SP.toNat := g.ok.1.2.1

abbrev cp := m0.regs.X2.toBitVec

theorem outOk : OutOk m0 t a out 32 N := g.ok.2.2.2.2.2.2.1

theorem slOk : OutOk m0 t a sl (24 * n) N := g.ok.2.2.2.2.2.2.2.1

theorem claimAt : NativeRustcVm.EWAt m0.dmem (cp (m0 := m0)) claim :=
  g.ok.2.2.2.2.2.2.2.2.2.1

theorem claimOk : OutOk m0 t a (cp (m0 := m0)) 24 N :=
  g.ok.2.2.2.2.2.2.2.2.2.2.1

theorem stack_noWrap : NoWrap (stackBelow m0 N) N := Bus.stack_noWrap g.ok.1

theorem outs_not_rc {q : BitVec 64} (hq : outsOf t out sl (cp (m0 := m0)) n q) :
    ¬InRange rcAddr 192 q := by
  have c := g.ctx
  have out_not_rc {p : BitVec 64} {w : Nat} (h : OutOk m0 t a p w N) (hp : InRange p w q) :
      ¬InRange rcAddr 192 q :=
    NativeRustcVm.Apart.not_inRange h.2.2.2.2.2 h.2.1 c.rc.2.1 hp
  rcases hq with hq | hq | hq | hq
  · exact out_not_rc g.outOk hq
  · exact out_not_rc g.slOk hq
  · exact out_not_rc g.claimOk hq
  · exact c.not_rc_tstate hq

theorem outs_not_frame {q : BitVec 64} (hq : outsOf t out sl (cp (m0 := m0)) n q) :
    ¬InRange (base m0 F) F q := by
  have c := g.ctx
  have outside {p : BitVec 64} {w : Nat} (hnw : NoWrap p w)
      (ha : Apart p w (stackBelow m0 N) N) (hp : InRange p w q) :
      ¬InRange (base m0 F) F q :=
    NativeRustcVm.Apart.not_inRange (apart_frame c.spN c.le ha) hnw c.noWrap_fr hp
  rcases hq with hq | hq | hq | hq
  · exact outside g.outOk.2.1 g.outOk.2.2.2.2.1 hq
  · exact outside g.slOk.2.1 g.slOk.2.2.2.2.1 hq
  · exact outside g.claimOk.2.1 g.claimOk.2.2.2.2.1 hq
  · exact outside c.fp.1.2 c.tok.1 hq

theorem at_ (h : Fr m0 F N slots keep outs m) : At m0 F m :=
  ⟨h.sp, h.kept, fun q hq ↦ h.same q fun h' ↦
    h'.elim (fun hs ↦ g.ctx.not_rc_stack hs hq) (fun ho ↦ g.outs_not_rc (g.osub _ ho) hq)⟩

/-- A byte of the frame is in the stack. -/
theorem frame_stack {o w : Nat} (how : o + w ≤ F) {q : BitVec 64}
    (hq : InRange (base m0 F + BitVec.ofNat 64 o) w q) : InRange (stackBelow m0 N) N q := by
  have c := g.ctx
  have := c.spN; have := c.le
  have hl := m0.regs.SP.toNat_lt
  have hoff := c.frame_toNat (o := o) (by omega)
  have hnwo : NoWrap (base m0 F + BitVec.ofNat 64 o) w := by
    unfold NoWrap; rw [show base m0 F = frAt m0 F from rfl, hoff]; omega
  rw [Sym.inRange_iff hnwo, show base m0 F = frAt m0 F from rfl, hoff] at hq
  rw [Sym.inRange_iff g.stack_noWrap, c.stk]
  omega

/-- The slots are apart from the stack and the other outputs. -/
theorem not_sl {q : BitVec 64}
    (hq : InRange (stackBelow m0 N) N q ∨ InRange t tstateBytes q ∨
      InRange out 32 q ∨ InRange (cp (m0 := m0)) 24 q) :
    ¬InRange sl (24 * n) q := by
  have ho := g.slOk
  rcases hq with hq | hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.1.symm g.stack_noWrap ho.2.1 hq
  · exact NativeRustcVm.Apart.not_inRange ho.2.2.1.symm g.ctx.fp.1.2 ho.2.1 hq
  · exact NativeRustcVm.Apart.not_inRange g.ok.2.2.2.2.2.2.2.2.1 g.outOk.2.1 ho.2.1 hq
  · exact NativeRustcVm.Apart.not_inRange g.ok.2.2.2.2.2.2.2.2.2.2.2.2 g.claimOk.2.1 ho.2.1 hq

/-- The `TState` and its proof area are apart from the stack and the other outputs. -/
theorem not_t {q : BitVec 64}
    (hq : InRange (stackBelow m0 N) N q ∨ InRange sl (24 * n) q ∨
      InRange out 32 q ∨ InRange (cp (m0 := m0)) 24 q) :
    ¬InRange t tstateBytes q ∧ ¬InRange a.addr a.size q := by
  have c := g.ctx
  have outside {p : BitVec 64} {w : Nat} (h : OutOk m0 t a p w N) (hp : InRange p w q) :
      ¬InRange t tstateBytes q ∧ ¬InRange a.addr a.size q :=
    ⟨NativeRustcVm.Apart.not_inRange h.2.2.1 h.2.1 c.fp.1.2 hp,
     NativeRustcVm.Apart.not_inRange h.2.2.2.1 h.2.1 c.fp.2.1.2 hp⟩
  rcases hq with hq | hq | hq | hq
  · exact ⟨NativeRustcVm.Apart.not_inRange c.tok.1.symm g.stack_noWrap c.fp.1.2 hq,
      NativeRustcVm.Apart.not_inRange c.tok.2.1.symm g.stack_noWrap c.fp.2.1.2 hq⟩
  · exact outside g.slOk hq
  · exact outside g.outOk hq
  · exact outside g.claimOk hq

/-- **Slots kept** where the memory changed in the stack, the `TState` and the output only. -/
theorem sl_keep {d d' : Mem 64} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ q, R q → InRange (stackBelow m0 N) N q ∨ InRange t tstateBytes q ∨
      InRange out 32 q ∨ InRange (cp (m0 := m0)) 24 q)
    {xs : List EW} (hlen : xs.length ≤ n) (h : NativeRustcVm.EWsAt d sl xs) :
    NativeRustcVm.EWsAt d' sl xs := by
  have hnw := g.slOk.2.1
  refine NativeRustcVm.BytesAt.of_sameOutside h hs fun i hi hRq ↦ g.not_sl (hR _ hRq) ?_
  rw [NativeRustcVm.length_ewsBytes] at hi
  unfold NoWrap at hnw
  exact NativeRustcVm.inRange_add (by omega) (by omega)

/-- **The `TState` kept** where the memory changed in the stack, the slots and the output only. -/
theorem t_keep {d d' : Mem 64} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hk : Kept d d')
    (hR : ∀ q, R q → InRange (stackBelow m0 N) N q ∨ InRange sl (24 * n) q ∨
      InRange out 32 q ∨ InRange (cp (m0 := m0)) 24 q)
    {s' : TState} (h : TStateAt d t a s') : TStateAt d' t a s' :=
  h.frame (fun p hp ↦ hk p hp) (fun q hq ↦ g.not_t (hR q hq)) hs

/-- The mutable claim is preserved by writes to the other outputs or the stack. -/
theorem claim_keep {d d' : Mem 64} {R : BitVec 64 → Prop} {c : EW}
    (hs : SameOutside d d' R)
    (hR : ∀ q, R q → InRange (stackBelow m0 N) N q ∨ InRange t tstateBytes q ∨
      InRange out 32 q ∨ InRange sl (24 * n) q)
    (hc : NativeRustcVm.EWAt d (cp (m0 := m0)) c) :
    NativeRustcVm.EWAt d' (cp (m0 := m0)) c := by
  have ho := g.claimOk
  refine NativeRustcVm.BytesAt.of_sameOutside hc hs fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  have hin : InRange (cp (m0 := m0)) 24 (cp (m0 := m0) + BitVec.ofNat 64 i) :=
    NativeRustcVm.inRange_add hi (by decide)
  rcases hR _ hq with hq | hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.1 ho.2.1 g.stack_noWrap hin hq
  · exact NativeRustcVm.Apart.not_inRange ho.2.2.1 ho.2.1 g.ctx.fp.1.2 hin hq
  · exact NativeRustcVm.Apart.not_inRange g.ok.2.2.2.2.2.2.2.2.2.2.2.1 ho.2.1 g.outOk.2.1 hin hq
  · exact NativeRustcVm.Apart.not_inRange g.ok.2.2.2.2.2.2.2.2.2.2.2.2 ho.2.1 g.slOk.2.1 hin hq

/-- The entry initializes the full message buffer. -/
theorem memsetPre (h : Fr m0 F N slots keep outs m)
    (hx0 : m.regs.X0.toBitVec = base m0 F + BitVec.ofNat 64 8)
    (hx2 : m.regs.X2.toNat = 120) : MemsetPre m := by
  have hf : 8 + 120 ≤ F := by have := g.f160; omega
  unfold MemsetPre
  rw [hx0, hx2]
  exact ⟨g.ctx.mapped_frame (g.at_ h) hf, g.ctx.noWrap_frame hf⟩

/-- Initializing the message does not touch the transcript, claim, or challenge slots. -/
theorem afterMemset (h : Fr m0 F N slots keep outs m) (hpost : MemsetPost m m')
    (hx0 : m.regs.X0.toBitVec = base m0 F + BitVec.ofNat 64 8)
    (hx2 : m.regs.X2.toNat = 120) (hkeep : ∀ r ∈ keep, calleeSaved r = true) :
    Fr m0 F N slots keep outs m' ∧
      (∀ xs : List EW, xs.length ≤ n → NativeRustcVm.EWsAt m.dmem sl xs →
        NativeRustcVm.EWsAt m'.dmem sl xs) ∧
      (∀ si, TStateAt m.dmem t a si → TStateAt m'.dmem t a si) ∧
      (∀ c, NativeRustcVm.EWAt m.dmem (cp (m0 := m0)) c →
        NativeRustcVm.EWAt m'.dmem (cp (m0 := m0)) c) := by
  obtain ⟨-, -, hs, hsv⟩ := hpost
  rw [hx0, hx2] at hs
  have hf : 8 + 120 ≤ F := by have := g.f160; omega
  have hout {q} (hq : InRange (base m0 F + BitVec.ofNat 64 8) 120 q) :
      InRange (stackBelow m0 N) N q := g.frame_stack hf hq
  refine ⟨frCallLocal h g.hN (N' := 0) (by have := g.ctx.le; omega) hf hkeep
      (fun p hp ↦ ⟨by have := g.sl p hp; omega, (g.sl p hp).2⟩)
      (outs' := fun _ ↦ False) (fun _ hq ↦ hq.elim)
      (fun q hq ↦ g.outs_not_frame (g.osub q hq)) hsv
      (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ .inl hq),
    fun _ hlen hxs ↦ g.sl_keep hs (fun _ hq ↦ .inl (hout hq)) hlen hxs,
    fun _ hts ↦ g.t_keep hs hsv.2.2 (fun _ hq ↦ .inl (hout hq)) hts,
    fun _ hc ↦ g.claim_keep hs (fun _ hq ↦ .inl (hout hq)) hc⟩

/-- **Bytes of the frame kept** across a call whose changes are outputs and its stack. -/
theorem local_keep (h : Fr m0 F N slots keep outs m) {N' : Nat}
    (hle : F + N' ≤ N) {R : BitVec 64 → Prop} (hR : ∀ q, R q → outs q)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ R q ∨ InRange (stackBelow m N') N' q)
    {o : Nat} {bs : List UInt8} (hob : o + bs.length ≤ F)
    (hb : NativeRustcVm.BytesAt m.dmem (base m0 F + BitVec.ofNat 64 o) bs) :
    NativeRustcVm.BytesAt m'.dmem (base m0 F + BitVec.ofNat 64 o) bs := by
  have c := g.ctx
  have hat := g.at_ h
  have := c.spN; have := c.le
  have hl := m0.regs.SP.toNat_lt
  refine NativeRustcVm.BytesAt.of_sameOutside hb hs fun i hi hq ↦ ?_
  have hin : InRange (base m0 F) F (base m0 F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    rw [NativeRustcVm.addr_add_add]
    have hnw := c.noWrap_fr
    unfold NoWrap at hnw
    exact NativeRustcVm.inRange_add (by omega) (by omega)
  rcases hq with hq | hq
  · exact g.outs_not_frame (g.osub _ (hR _ hq)) hin
  · have := c.apart_frame (o := 0) (n := F) hat hle (by omega)
    rw [NativeRustcVm.addr_add_zero] at this
    exact NativeRustcVm.Apart.not_inRange this c.noWrap_fr (by
      unfold NativeRustcVm.NoWrap; have hs' := c.spN' hat
      rw [toNat_stackBelow (by rw [hs']; omega)]; omega) hin hq

/-! ## The calls of a round -/

/-- `sumcheck_round_poly`'s precondition from the frame. -/
theorem roundPolyPre (h : Fr m0 F N slots keep outs m) {si : TState} {c : EW}
    {e : Option EW} (hts : TStateAt m.dmem t a si)
    (hc : NativeRustcVm.EWAt m.dmem (cp (m0 := m0)) c)
    (he : OptEWAt m.dmem (base m0 F + BitVec.ofNat 64 128) e)
    (hx0 : m.regs.X0.toBitVec = t) (hx1 : m.regs.X1.toNat = count)
    (hx2 : m.regs.X2.toBitVec = cp (m0 := m0))
    (hx3 : m.regs.X3.toBitVec = base m0 F + BitVec.ofNat 64 128)
    (hx4 : m.regs.X4.toBitVec = base m0 F + BitVec.ofNat 64 8) :
    RoundPolyPre a si c e m := by
  have ctx := g.ctx
  have hat := g.at_ h
  have hle : F + roundPolyStack ≤ N := by have := g.le; have := le_roundPoly; omega
  have := g.f160
  have cpOk := g.claimOk
  unfold RoundPolyPre
  rw [hx0, hx1, hx2, hx3, hx4]
  refine ⟨ctx.stackOk hat hle, ctx.rcAt hat hle, hts, ctx.tstateOk hat hle, g.ok.2.2.2.2.1,
    g.ok.2.2.2.2.2.1, hc, cpOk.2.1, ctx.apart hat hle cpOk.2.2.2.2.1, cpOk.2.2.1,
    (ctx.apart_of_stack (by unfold maxCount; omega) cpOk.2.2.2.2.1).symm,
    he, ctx.noWrap_frame (by omega), ctx.apart_frame hat hle (by omega),
    ctx.apart_of_stack (by omega) ctx.tok.1, ?_,
    ctx.outOk hat hle (by unfold maxCount; omega)⟩
  unfold Apart
  rw [show base m0 F = frAt m0 F from rfl, ctx.frame_toNat (o := 128) (by omega),
    ctx.frame_toNat (o := 8) (by omega)]
  unfold maxCount
  omega

/-- After a round polynomial: the frame, message and next state, with claim and slots kept. -/
theorem afterRoundPoly (h : Fr m0 F N slots keep outs m) {si : TState} {c : EW}
    {e : Option EW} (hpost : RoundPolyPost a si c e m m') (hx0 : m.regs.X0.toBitVec = t)
    (hx4 : m.regs.X4.toBitVec = base m0 F + BitVec.ofNat 64 8)
    (hkeep : ∀ r ∈ keep, calleeSaved r = true) :
    Fr m0 F N slots keep outs m' ∧
      (∀ msg s1, (sumcheckRoundPoly m.regs.X1.toNat c e).run si =
        some (msg, s1) → NativeRustcVm.EWsAt m'.dmem (base m0 F + BitVec.ofNat 64 8) msg.toList ∧
          TStateAt m'.dmem t a s1) ∧
      (∀ xs : List EW, xs.length ≤ n → NativeRustcVm.EWsAt m.dmem sl xs →
        NativeRustcVm.EWsAt m'.dmem sl xs) ∧
      (NativeRustcVm.EWAt m.dmem (cp (m0 := m0)) c →
        NativeRustcVm.EWAt m'.dmem (cp (m0 := m0)) c) := by
  obtain ⟨-, hmsg, hnext, hs, hsv⟩ := hpost
  have ctx := g.ctx
  have hat := g.at_ h
  have hle : F + roundPolyStack ≤ N := by have := g.le; have := le_roundPoly; omega
  have hmf : 8 + 24 * maxCount ≤ F := by have := g.f160; unfold maxCount; omega
  rw [hx0, hx4] at hs
  rw [hx4] at hmsg
  rw [hx0] at hnext
  have hR : ∀ q, (InRange (base m0 F + BitVec.ofNat 64 8) (24 * maxCount) q ∨
      InRange t tstateBytes q ∨ InRange (stackBelow m roundPolyStack) roundPolyStack q) →
      InRange (stackBelow m0 N) N q ∨ InRange t tstateBytes q := by
    intro q hq
    rcases hq with hq | hq | hq
    · exact .inl (g.frame_stack hmf hq)
    · exact .inr hq
    · exact .inl (ctx.inRange_stack hat hle hq)
  refine ⟨frCallLocal h g.hN hle hmf hkeep
      (fun p hp ↦ ⟨by have := g.sl p hp; unfold maxCount; omega, (g.sl p hp).2⟩)
      g.ot (fun q hq ↦ g.outs_not_frame (g.osub q hq)) hsv hs,
    fun msg s1 hr ↦ ⟨hmsg msg s1 hr, hnext msg s1 hr⟩,
    fun xs hlen hxs ↦ g.sl_keep hs (fun q hq ↦ (hR q hq).elim .inl (.inr ∘ .inl)) hlen hxs, ?_⟩
  intro hc
  exact g.claim_keep hs (fun q hq ↦ (hR q hq).elim .inl (.inr ∘ .inl)) hc

/-- `squeeze` writes a challenge into the equality slot. -/
theorem squeezePre (h : Fr m0 F N slots keep outs m) {si : TState}
    (hts : TStateAt m.dmem t a si)
    (hx0 : m.regs.X0.toBitVec = base m0 F + BitVec.ofNat 64 128)
    (hx1 : m.regs.X1.toBitVec = t) : SqueezePre si.sponge m := by
  have ctx := g.ctx
  have hat := g.at_ h
  have hle : F + squeezeStack ≤ N := by have := g.le; have := le_squeeze; omega
  have hf : 128 + 24 ≤ F := by have := g.f160; omega
  have ho := ctx.outOk hat hle hf
  unfold SqueezePre
  rw [hx0, hx1]
  exact ⟨ctx.stackOk hat hle, ctx.rcAt hat hle, ctx.spongeOk hat hle, hts.sponge, ho.1, ho.2.1,
    NativeRustcVm.Apart.mono ho.2.2.1 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.add_le_add_left (show spongeBytes ≤ tstateBytes by decide) _),
    ho.2.2.2.2.1, ho.2.2.2.2.2⟩

/-- After squeezing: the challenge, updated transcript, slots and message. -/
theorem afterSqueeze (h : Fr m0 F N slots keep outs m) {si : TState}
    (hts : TStateAt m.dmem t a si) (hpost : SqueezePost si.sponge m m')
    (hx0 : m.regs.X0.toBitVec = base m0 F + BitVec.ofNat 64 128)
    (hx1 : m.regs.X1.toBitVec = t) (hkeep : ∀ r ∈ keep, calleeSaved r = true) :
    Fr m0 F N slots keep outs m' ∧
      NativeRustcVm.EWAt m'.dmem (base m0 F + BitVec.ofNat 64 128) si.sponge.squeeze.1 ∧
      TStateAt m'.dmem t a { si with sponge := si.sponge.squeeze.2 } ∧
      (∀ xs : List EW, xs.length ≤ n → NativeRustcVm.EWsAt m.dmem sl xs →
        NativeRustcVm.EWsAt m'.dmem sl xs) ∧
      (∀ bs : List UInt8, bs.length ≤ 120 →
        NativeRustcVm.BytesAt m.dmem (base m0 F + BitVec.ofNat 64 8) bs →
        NativeRustcVm.BytesAt m'.dmem (base m0 F + BitVec.ofNat 64 8) bs) := by
  obtain ⟨hw, hsp, hs, hsv⟩ := hpost
  have ctx := g.ctx
  have hat := g.at_ h
  have hle : F + squeezeStack ≤ N := by have := g.le; have := le_squeeze; omega
  have hf : 128 + 24 ≤ F := by have := g.f160; omega
  have hsz : spongeBytes ≤ tstateBytes := by decide
  have hnwt : NoWrap t spongeBytes := NativeRustcVm.NoWrap.mono ctx.fp.1.2 hsz
  rw [hx0] at hw
  rw [hx1] at hsp
  rw [hx0, hx1] at hs
  have hR {q} (hq : InRange t spongeBytes q) : InRange t tstateBytes q :=
    NativeRustcVm.InRange.mono hq hnwt ctx.fp.1.2 (Nat.le_refl _) (by omega)
  have hs' : SameOutside m.dmem m'.dmem fun q ↦
      InRange (base m0 F + BitVec.ofNat 64 128) 24 q ∨ InRange t tstateBytes q ∨
        InRange (stackBelow m squeezeStack) squeezeStack q :=
    NativeRustcVm.SameOutside.mono hs (fun _ hq ↦ hq.elim .inl
      (fun hq ↦ hq.elim (.inr ∘ .inl ∘ hR) (.inr ∘ .inr)))
  refine ⟨frCallLocal h g.hN hle hf hkeep
      (fun p hp ↦ ⟨by have := g.sl p hp; omega, (g.sl p hp).2⟩)
      g.ot (fun q hq ↦ g.outs_not_frame (g.osub q hq)) hsv hs',
    hw, ?_, ?_, ?_⟩
  · exact hts.with_sponge (R := fun q ↦
      InRange (base m0 F + BitVec.ofNat 64 128) 24 q ∨ InRange (stackBelow m squeezeStack) squeezeStack q)
      hsv.2.2 (fun _ hq ↦ g.not_t (.inl (hq.elim (g.frame_stack hf) (ctx.inRange_stack hat hle))))
      (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ by
        rcases hq with hq | hq | hq
        · exact .inr (.inl hq)
        · obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
          exact .inl ⟨i, Nat.lt_of_lt_of_le hi hsz, hi, rfl⟩
        · exact .inr (.inr hq)) hsp
  · refine fun xs hlen hxs ↦ g.sl_keep hs (fun _ hq ↦ ?_) hlen hxs
    rcases hq with hq | hq | hq
    · exact .inl (g.frame_stack hf hq)
    · exact .inr (.inl (hR hq))
    · exact .inl (ctx.inRange_stack hat hle hq)
  · intro bs hb hbytes
    refine NativeRustcVm.BytesAt.of_sameOutside hbytes hs fun i hi hq ↦ ?_
    have hin : InRange (base m0 F + BitVec.ofNat 64 8) 120
        (base m0 F + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) :=
      NativeRustcVm.inRange_add (by omega) (by
        have := ctx.noWrap_frame (o := 8) (n := 120) (by omega); unfold NoWrap at this; omega)
    have hfr : InRange (base m0 F) F (base m0 F + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
      rw [NativeRustcVm.addr_add_add]
      exact NativeRustcVm.inRange_add (by omega) (by have := ctx.noWrap_fr; unfold NoWrap at this; omega)
    rcases hq with hq | hq | hq
    · have h1 := ctx.noWrap_frame (o := 8) (n := 120) (by omega)
      have h2 := ctx.noWrap_frame hf
      change InRange (frAt m0 F + 8#64) 120 _ at hin
      change InRange (frAt m0 F + 128#64) 24 _ at hq
      rw [Sym.inRange_iff h1, ctx.frame_toNat (o := 8) (by omega)] at hin
      rw [Sym.inRange_iff h2, ctx.frame_toNat (o := 128) (by omega)] at hq
      omega
    · exact g.outs_not_frame (.inr (.inr (.inr (hR hq)))) hfr
    · have ha := ctx.apart_frame (o := 0) (n := F) hat hle (by omega)
      rw [NativeRustcVm.addr_add_zero] at ha
      exact NativeRustcVm.Apart.not_inRange ha ctx.noWrap_fr
        (Bus.stack_noWrap (ctx.stackOk hat hle)) hfr hq

/-- `poly_eval` takes the message and challenge from the frame and updates the claim. -/
theorem polyEvalPre (h : Fr m0 F N slots keep outs m)
    (hx0 : m.regs.X0.toBitVec = cp (m0 := m0))
    (hx1 : m.regs.X1.toBitVec = base m0 F + BitVec.ofNat 64 8)
    (hx2 : m.regs.X2.toNat = count)
    (hx3 : m.regs.X3.toBitVec = base m0 F + BitVec.ofNat 64 128) : PolyEvalPre m := by
  have ctx := g.ctx
  have hat := g.at_ h
  have hle : F + polyEvalStack ≤ N := by have := g.le; have := le_polyEval; omega
  have := g.f160
  have hc2 := g.ok.2.2.2.2.1
  have hc5 := g.ok.2.2.2.2.2.1
  have cpOk := g.claimOk
  unfold maxCount at hc5
  unfold PolyEvalPre SliceOk
  rw [hx0, hx1, hx2, hx3]
  exact ⟨ctx.stackOk hat hle, by omega,
    ⟨⟨ctx.mapped_frame hat (by omega), ctx.noWrap_frame (by omega)⟩,
      ctx.apart_frame hat hle (by omega)⟩,
    ⟨fun i hi ↦ h.kept _ (cpOk.1 i hi), cpOk.2.1⟩,
    ctx.apart hat hle cpOk.2.2.2.2.1,
    ⟨ctx.mapped_frame hat (by omega), ctx.noWrap_frame (by omega)⟩,
    ctx.apart_frame hat hle (by omega),
    (ctx.apart_of_stack (by omega) cpOk.2.2.2.2.1).symm,
    (ctx.apart_of_stack (by omega) cpOk.2.2.2.2.1).symm⟩

/-- After `poly_eval`: the updated claim, slots and transcript. -/
theorem afterPolyEval (h : Fr m0 F N slots keep outs m) (hpost : PolyEvalPost m m')
    (hx0 : m.regs.X0.toBitVec = cp (m0 := m0))
    (hkeep : ∀ r ∈ keep, calleeSaved r = true) :
    Fr m0 F N slots keep outs m' ∧
      NativeRustcVm.EWAt m'.dmem (cp (m0 := m0))
        (polyEval (slice m m.regs.X1 m.regs.X2) (NativeRustcVm.ewOf m.dmem m.regs.X3.toBitVec)) ∧
      (∀ xs : List EW, xs.length ≤ n → NativeRustcVm.EWsAt m.dmem sl xs →
        NativeRustcVm.EWsAt m'.dmem sl xs) ∧
      (∀ s' : TState, TStateAt m.dmem t a s' → TStateAt m'.dmem t a s') := by
  obtain ⟨hc, hs, hsv⟩ := hpost
  have ctx := g.ctx
  have hat := g.at_ h
  have hle : F + polyEvalStack ≤ N := by have := g.le; have := le_polyEval; omega
  rw [hx0] at hc
  change SameOutside _ _ (fun q ↦ InRange m.regs.X0.toBitVec 24 q ∨
    InRange (stackBelow m polyEvalStack) polyEvalStack q) at hs
  rw [hx0] at hs
  have hR : ∀ q, (InRange (cp (m0 := m0)) 24 q ∨
      InRange (stackBelow m polyEvalStack) polyEvalStack q) →
      InRange (stackBelow m0 N) N q ∨ InRange (cp (m0 := m0)) 24 q :=
    fun _ hq ↦ hq.elim .inr (.inl ∘ ctx.inRange_stack hat hle)
  refine ⟨h.call g.hN hle hkeep (fun p hp ↦ (g.sl p hp).2) g.ocp
      (fun q hq ↦ g.outs_not_frame (g.osub q hq)) hsv
      (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim .inr .inl), hc,
    fun xs hlen hxs ↦ g.sl_keep hs (fun q hq ↦ (hR q hq).elim .inl (.inr ∘ .inr ∘ .inr)) hlen hxs,
    fun s' hts ↦ g.t_keep hs hsv.2.2 (fun q hq ↦ (hR q hq).elim .inl (.inr ∘ .inr ∘ .inr)) hts⟩


/-! ## The slots -/

/-- Slot `i`'s address as a number. -/
theorem slot_toNat {i : Nat} (hi : i < n) :
    (sl + BitVec.ofNat 64 (24 * i)).toNat = sl.toNat + 24 * i := by
  have hnw := g.slOk.2.1
  unfold NoWrap at hnw
  exact NativeRustcVm.toNat_add_ofNat (by omega)

/-- Slot `i`: readable and apart from the stack. -/
theorem slot_ok {i : Nat} (hi : i < n) :
    Readable m0 (sl + BitVec.ofNat 64 (24 * i)) 24 ∧
      OffStack m0 (sl + BitVec.ofNat 64 (24 * i)) 24 N := by
  have ho := g.slOk
  refine ⟨⟨NativeRustcVm.Mapped.sub ho.1 (by omega), NativeRustcVm.NoWrap.sub ho.2.1 (by omega)⟩,
    ?_⟩
  unfold OffStack
  exact NativeRustcVm.Apart.mono ho.2.2.2.2.1 (by rw [g.slot_toNat hi]; omega)
    (by rw [g.slot_toNat hi]; omega) (Nat.le_refl _) (Nat.le_refl _)

/-- A byte of slot `i` is one of the slots'. -/
theorem slot_in {i j : Nat} (hi : i < n) (hj : j < 24) :
    InRange sl (24 * n) (sl + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := by
  have hnw := g.slOk.2.1
  unfold NoWrap at hnw
  rw [NativeRustcVm.addr_add_add]
  exact NativeRustcVm.inRange_add (by omega) (by omega)

/-- **The first `i` slots kept** where only slot `i` changed. -/
theorem prefix_keep {d d' : Mem 64} {i : Nat} (hi : i < n)
    (hs : SameOutside d d' (InRange (sl + BitVec.ofNat 64 (24 * i)) 24)) {xs : List EW}
    (hlen : xs.length = i) (h : NativeRustcVm.EWsAt d sl xs) : NativeRustcVm.EWsAt d' sl xs := by
  have hnw := g.slOk.2.1
  unfold NoWrap at hnw
  refine NativeRustcVm.BytesAt.of_sameOutside h hs fun j hj hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes] at hj
  have hnw' : NoWrap (sl + BitVec.ofNat 64 (24 * i)) 24 := by
    unfold NoWrap; rw [g.slot_toNat hi]; omega
  rw [Sym.inRange_iff hnw', g.slot_toNat hi, NativeRustcVm.toNat_add_ofNat (by omega)] at hq
  omega

omit [Kraken.Labels] g in
/-- Advancing a cubic array pointer by one element. -/
theorem add24_off (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 (24 * i) + 24#64 = p + BitVec.ofNat 64 (24 * (i + 1)) := by
  rw [show 24#64 = BitVec.ofNat 64 24 from rfl, NativeRustcVm.addr_add_add]
  congr 1

/-- The byte countdown is zero exactly when all slots are filled. -/
theorem remaining_zero {i : Nat} (hi : i ≤ n) :
    (BitVec.ofNat 64 (24 * (n - i)) == 0#64) = (i == n) := by
  have hlt : 24 * n ≤ 2 ^ 64 := by have := g.slOk.2.1; unfold NoWrap at this; omega
  have hmod : 24 * (n - i) < 2 ^ 64 := by omega
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod]
  omega

end Geo

end

/-- The entry multiplies its slot count by the 24-byte element stride. -/
theorem slot_count_bytes (x : BitVec 64) :
    UnOp.apply (.ubfm 61 60) .W64 (x + UnOp.apply (.shift .LSL 1) .W64 x) =
      BitVec.ofNat 64 (24 * x.toNat) := by
  have hshift : UnOp.apply (.shift .LSL 1) .W64 x = x <<< (1 : Nat) := by
    simp only [UnOp.apply, shiftW, low_W64, ext_W64]
  rw [hshift, Arrays.lsl3, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_mul, BitVec.ofNat_toNat]
  bv_omega

/-- The byte countdown decreases by precisely one cubic element. -/
theorem countdown_sub {i n : Nat} (hi : i < n) :
    BitVec.ofNat 64 (24 * (n - i)) - 24#64 = BitVec.ofNat 64 (24 * (n - (i + 1))) := by
  rw [show 24 * (n - i) = 24 * (n - (i + 1)) + 24 by omega, BitVec.ofNat_add]
  bv_omega

/-! ## The model -/

theorem rounds_zero {d : Mem 64} {t : BitVec 64} {a : NativeRustcVm.Region} {sl : BitVec 64} {claim : EW}
    {count : Nat} {E : Nat → Option EW} {s : TState} (h : TStateAt d t a s) :
    Rounds d t a sl claim count E s 0 claim :=
  ⟨#[], s, sumcheckFn_zero claim count E s, rfl, NativeRustcVm.ewsAt_nil d sl, h⟩

/-- `n` slots after `i` of them hold the first `i` challenges, and the challenge at slot `i`. -/
theorem ewsAt_push {d : Mem 64} {sl : BitVec 64} {xs : Array EW} {x : EW}
    (h : NativeRustcVm.EWsAt d sl xs.toList)
    (hx : NativeRustcVm.EWAt d (sl + BitVec.ofNat 64 (24 * xs.size)) x) :
    NativeRustcVm.EWsAt d sl (xs.push x).toList := by
  rw [Array.toList_push, NativeRustcVm.ewsAt_append_iff, NativeRustcVm.ewsAt_singleton_iff]
  exact ⟨h, by simpa using hx⟩

/-- What a sumcheck leaves on a rejection. -/
theorem sumcheckOut_none {d : Mem 64} {t : BitVec 64} {a : NativeRustcVm.Region} {out sl : BitVec 64}
    (h : NativeRustcVm.WordAt d out 0) : SumcheckOut d t a out sl none :=
  ⟨h, ⟨fun _ _ _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h)⟩⟩

/-- What a sumcheck leaves on a success. -/
theorem sumcheckOut_some {d : Mem 64} {t : BitVec 64} {a : NativeRustcVm.Region} {out sl : BitVec 64}
    {xs : Array EW} {c : EW} {s' : TState} (ho : OptEWAt d out (some c))
    (hxs : NativeRustcVm.EWsAt d sl xs.toList) (hts : TStateAt d t a s') :
    SumcheckOut d t a out sl (some ((xs, c), s')) :=
  ⟨ho, ⟨fun xs' c' s'' h ↦ by cases h; exact hxs, fun x s'' h ↦ by cases h; exact hts⟩⟩

end

end NativeRustcVmArm.Sumcheck
