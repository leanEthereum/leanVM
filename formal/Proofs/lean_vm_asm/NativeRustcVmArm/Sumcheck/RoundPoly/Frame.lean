module

public import NativeRustcVmArm.Sumcheck.RoundPoly.Exec
public import NativeRustcVmArm.Sumcheck.Loop
public meta import NativeRustcVmArm.Spec.Sumcheck

/-! The 144-byte frame, its read-only inputs, and the regions used by the round's blocks. -/
namespace NativeRustcVmArm.Sumcheck.RoundPoly

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model

set_option linter.concreteInstances false

@[expose] public section

abbrev fr (m0 : MachineData) := base m0 144
abbrev tAt (m0 : MachineData) := m0.regs.X0.toBitVec
abbrev msgAt (m0 : MachineData) := m0.regs.X4.toBitVec
abbrev cpAt (m0 : MachineData) := m0.regs.X2.toBitVec
abbrev eqAt (m0 : MachineData) := m0.regs.X3.toBitVec
abbrev cnt (m0 : MachineData) := m0.regs.X1.toNat

/-- The prologue's saved registers and offsets. -/
def slots : List (Nat × XReg) :=
  [(80, .X30), (96, .X24), (104, .X23), (112, .X22), (120, .X21), (128, .X20), (136, .X19)]

def keep : List XReg := [.X25, .X26, .X27, .X28, .X29]

def Outs (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (msgAt m0) 120 p ∨ InRange (tAt m0) tstateBytes p

abbrev RFrame (m0 m : MachineData) := Fr m0 144 roundPolyStack slots keep (Outs m0) m

def envB (m0 m : MachineData) : Env := Env.ofMachine m [(fr m0, 144), (msgAt m0, 120)]
def envC (m0 m : MachineData) : Env := Env.ofMachine m [(fr m0, 144), (msgAt m0, 120), (cpAt m0, 24)]

end

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {c : EW} {e : Option EW}
  {m0 m m' : MachineData}

theorem ctx_of (h : RoundPolyPre a s c e m0) : Ctx m0 (tAt m0) a roundPolyStack 144 :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1.footprint, by native_decide, by decide⟩

theorem msgOk (h : RoundPolyPre a s c e m0) : OutOk m0 (tAt m0) a (msgAt m0) 120 roundPolyStack := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmsg⟩ := h
  exact hmsg

/-- The read-only inputs are apart from the stack, transcript and message. -/
structure InputOk (m0 : MachineData) (p : BitVec 64) (n : Nat) : Prop where
  nowrap : NoWrap p n
  stack : Apart p n (stackBelow m0 roundPolyStack) roundPolyStack
  transcript : Apart p n (tAt m0) tstateBytes
  message : Apart p n (msgAt m0) 120

theorem claimOk (h : RoundPolyPre a s c e m0) : InputOk m0 (cpAt m0) 24 :=
  ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1⟩

theorem eqOk (h : RoundPolyPre a s c e m0) : InputOk m0 (eqAt m0) 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hn, hs, ht, hm, _⟩ := h
  exact ⟨hn, hs, ht, hm⟩

theorem claimAt (h : RoundPolyPre a s c e m0) : NativeRustcVm.EWAt m0.dmem (cpAt m0) c :=
  h.2.2.2.2.2.2.1

theorem optionAt (h : RoundPolyPre a s c e m0) : OptEWAt m0.dmem (eqAt m0) e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hopt, _⟩ := h
  exact hopt

theorem outs_not_frame (h : RoundPolyPre a s c e m0) {q} (hq : Outs m0 q) :
    ¬InRange (fr m0) 144 q := by
  have ctx := ctx_of h
  have outside {p : BitVec 64} {n : Nat} (hn : NoWrap p n)
      (ha : Apart p n (stackBelow m0 roundPolyStack) roundPolyStack) (hp : InRange p n q) :=
    NativeRustcVm.Apart.not_inRange (apart_frame ctx.spN ctx.le ha) hn ctx.noWrap_fr hp
  exact hq.elim (outside (msgOk h).2.1 (msgOk h).2.2.2.2.1) (outside ctx.fp.1.2 ctx.tok.1)

theorem RFrame.at_ (hf : RFrame m0 m) (h : RoundPolyPre a s c e m0) : At m0 144 m := by
  have ctx := ctx_of h
  have ho := msgOk h
  refine ⟨hf.sp, hf.kept, fun q hq ↦ hf.same q ?_⟩
  rintro (hs | hm | ht)
  · exact ctx.not_rc_stack hs hq
  · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.2 ho.2.1 ctx.rc.2.1 hm hq
  · exact ctx.not_rc_tstate ht hq

theorem InputOk.kept {p : BitVec 64} {n : Nat} (hi : InputOk m0 p n)
    (h : RoundPolyPre a s c e m0) (hf : RFrame m0 m)
    {o : Nat} {bs : List UInt8} (hol : o + bs.length ≤ n)
    (hb : NativeRustcVm.BytesAt m0.dmem (p + BitVec.ofNat 64 o) bs) :
    NativeRustcVm.BytesAt m.dmem (p + BitVec.ofNat 64 o) bs := by
  have ctx := ctx_of h
  refine NativeRustcVm.BytesAt.of_sameOutside hb hf.same fun j hj hq ↦ ?_
  rw [NativeRustcVm.addr_add_add] at hq
  have hin : InRange p n (p + BitVec.ofNat 64 (o + j)) :=
    NativeRustcVm.inRange_add (by omega) (by have := hi.nowrap; unfold NoWrap at this; omega)
  rcases hq with hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange hi.stack hi.nowrap (Bus.stack_noWrap h.1) hin hq
  · exact NativeRustcVm.Apart.not_inRange hi.message hi.nowrap (msgOk h).2.1 hin hq
  · exact NativeRustcVm.Apart.not_inRange hi.transcript hi.nowrap ctx.fp.1.2 hin hq

theorem RFrame.claim (hf : RFrame m0 m) (h : RoundPolyPre a s c e m0) :
    NativeRustcVm.EWAt m.dmem (cpAt m0) c := by
  have hc := claimAt h
  rw [← NativeRustcVm.addr_add_zero (cpAt m0)] at hc ⊢
  exact (claimOk h).kept h hf (by rw [NativeRustcVm.length_ewBytes]) hc

theorem RFrame.eqValue {v : EW} (hf : RFrame m0 m) (h : RoundPolyPre a s c (some v) m0) :
    NativeRustcVm.EWAt m.dmem (eqAt m0 + 8#64) v :=
  (eqOk h).kept h hf (by rw [NativeRustcVm.length_ewBytes]) (optionAt h).2

theorem wf_envB (h : RoundPolyPre a s c e m0) (hf : RFrame m0 m) : (envB m0 m).WF :=
  Bus.wf_frame2 h.1 (by native_decide) hf.kept ⟨(msgOk h).1, (msgOk h).2.1⟩ (msgOk h).2.2.2.2.1

theorem match_bodyS (h : RoundPolyPre a s c e m0) (hf : RFrame m0 m)
    (hx19 : (m.regs.getXReg .X19).toBitVec = msgAt m0) : Match (envB m0 m) bodyS m := by
  have hm := Bus.match_frame2 (r := .X19) (n := 120) h.1 (by native_decide) (by native_decide) hf.sp
  rwa [hx19] at hm

theorem wf_envC (h : RoundPolyPre a s c e m0) (hf : RFrame m0 m) : (envC m0 m).WF := by
  have ctx := ctx_of h
  have ho := msgOk h
  have hc := claimOk h
  have ha := ctx.apart_of_stack (o := 0) (k := 144) (by native_decide) ho.2.2.2.2.1
  have hb := ctx.apart_of_stack (o := 0) (k := 144) (by native_decide) hc.stack
  rw [NativeRustcVm.addr_add_zero] at ha hb
  refine Env.wf_of ⟨⟨ctx.mapped_fr (hf.at_ h), ctx.noWrap_fr⟩,
    ⟨fun i hi ↦ hf.kept _ (ho.1 i hi), ho.2.1⟩, ⟨(hf.claim h).mapped, hc.nowrap⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact hc.message.symm

theorem match_claimS (h : RoundPolyPre a s c e m0) (hf : RFrame m0 m)
    (hx19 : (m.regs.getXReg .X19).toBitVec = msgAt m0)
    (hx20 : (m.regs.getXReg .X20).toBitVec = cpAt m0) : Match (envC m0 m) claimS m := by
  have hal := Bus.base_aligned h.1 (by decide : 144 ≤ roundPolyStack) (by decide : 144 % 16 = 0)
  refine match_ofMachine ⟨rfl, fun _ ↦ hal, rfl, nofun, rfl, nofun, trivial⟩ ?_ ?_ trivial trivial trivial
  · simp [Sym.eval, hf.sp]
  · exact ⟨by simpa [Sym.eval, envC, Env.base, Env.ofMachine] using hx19,
      by simpa [Sym.eval, envC, Env.base, Env.ofMachine] using hx20, trivial⟩

/-- Calls change only their local result, the transcript or message when appropriate, and stack. -/
theorem RFrame.localCall (hf : RFrame m0 m) (h : RoundPolyPre a s c e m0)
    {N o n : Nat} (hle : 144 + N ≤ roundPolyStack) (hon : o + n ≤ 80)
    {R : BitVec 64 → Prop} (hR : ∀ q, R q → Outs m0 q)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (fr m0 + BitVec.ofNat 64 o) n q ∨
      R q ∨ InRange (stackBelow m N) N q) (hsv : Saved m m') : RFrame m0 m' := by
  have hslo : ∀ p ∈ slots, 80 ≤ p.1 := by native_decide
  have hshi : ∀ p ∈ slots, p.1 + 8 ≤ 144 := by native_decide
  exact frCallLocal hf h.1.2.1 hle (by omega) (by native_decide)
    (fun p hp ↦ ⟨Nat.le_trans hon (hslo p hp), hshi p hp⟩)
    hR (fun _ hq ↦ outs_not_frame h hq) hsv hs

theorem RFrame.callExt (hf : RFrame m0 m) (h : RoundPolyPre a s c e m0)
    {N : Nat} (hle : 144 + N ≤ roundPolyStack) {R : BitVec 64 → Prop}
    (hR : ∀ q, R q → Outs m0 q)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ R q ∨ InRange (stackBelow m N) N q)
    (hsv : Saved m m') : RFrame m0 m' :=
  hf.call h.1.2.1 hle (by native_decide) (by native_decide) hR (fun _ hq ↦ outs_not_frame h hq)
    hsv (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim .inr .inl)

/-- Apartness from the message and complete stack preserves the transcript and proof area. -/
theorem keep_t (h : RoundPolyPre a s c e m0) {R : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem R) (hk : Kept m.dmem m'.dmem)
    (hR : ∀ q, R q → InRange (msgAt m0) 120 q ∨ InRange (stackBelow m0 roundPolyStack) roundPolyStack q)
    {si : TState} (ht : TStateAt m.dmem (tAt m0) a si) : TStateAt m'.dmem (tAt m0) a si := by
  have ctx := ctx_of h
  have ho := msgOk h
  refine ht.frame hk (fun q hq ↦ ?_) hs
  rcases hR q hq with hq | hq
  · exact ⟨NativeRustcVm.Apart.not_inRange ho.2.2.1 ho.2.1 ctx.fp.1.2 hq,
      NativeRustcVm.Apart.not_inRange ho.2.2.2.1 ho.2.1 ctx.fp.2.1.2 hq⟩
  · have hn := Bus.stack_noWrap h.1
    exact ⟨NativeRustcVm.Apart.not_inRange ctx.tok.1.symm hn ctx.fp.1.2 hq,
      NativeRustcVm.Apart.not_inRange ctx.tok.2.1.symm hn ctx.fp.2.1.2 hq⟩

/-- A slice of the message is a valid read destination. -/
theorem msgOut (h : RoundPolyPre a s c e m0) (hf : RFrame m0 m)
    {N o n : Nat} (hle : 144 + N ≤ roundPolyStack) (ho : o + n ≤ 120) (hlt : o < 120) :
    OutOk m (tAt m0) a (msgAt m0 + BitVec.ofNat 64 o) n N := by
  have ctx := ctx_of h
  have hmsg := msgOk h
  have hn := hmsg.2.1
  unfold NoWrap at hn
  have hoff := NativeRustcVm.toNat_add_ofNat (a := msgAt m0) (i := o) (by omega)
  have sub {p : BitVec 64} {w : Nat} (ha : Apart (msgAt m0) 120 p w) :
      Apart (msgAt m0 + BitVec.ofNat 64 o) n p w :=
    NativeRustcVm.Apart.mono ha (by rw [hoff]; omega) (by rw [hoff]; omega) (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨NativeRustcVm.Mapped.sub (fun i hi ↦ hf.kept _ (hmsg.1 i hi)) ho,
    NativeRustcVm.NoWrap.sub hmsg.2.1 ho, sub hmsg.2.2.1, sub hmsg.2.2.2.1,
    ctx.apart (hf.at_ h) hle (sub hmsg.2.2.2.2.1), sub hmsg.2.2.2.2.2⟩

theorem msgRange (_h : RoundPolyPre a s c e m0) {o n : Nat} (ho : o + n ≤ 120)
    {q : BitVec 64} (hq : InRange (msgAt m0 + BitVec.ofNat 64 o) n q) : InRange (msgAt m0) 120 q := by
  obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
  rw [NativeRustcVm.addr_add_add]
  exact NativeRustcVm.inRange_add (by omega) (by native_decide)

theorem msgKeep (h : RoundPolyPre a s c e m0) {R : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem R) (hR : ∀ q, R q → ¬InRange (msgAt m0) 120 q)
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 120)
    (hb : NativeRustcVm.BytesAt m.dmem (msgAt m0 + BitVec.ofNat 64 o) bs) :
    NativeRustcVm.BytesAt m'.dmem (msgAt m0 + BitVec.ofNat 64 o) bs :=
  NativeRustcVm.BytesAt.of_sameOutside hb hs fun j hj hq ↦
    hR _ hq (msgRange h ho (NativeRustcVm.inRange_add hj (by omega)))

theorem stack_not_msg (h : RoundPolyPre a s c e m0) {q}
    (hq : InRange (stackBelow m0 roundPolyStack) roundPolyStack q) : ¬InRange (msgAt m0) 120 q :=
  NativeRustcVm.Apart.not_inRange (msgOk h).2.2.2.2.1.symm (Bus.stack_noWrap h.1) (msgOk h).2.1 hq

theorem t_not_msg (h : RoundPolyPre a s c e m0) {q} (hq : InRange (tAt m0) tstateBytes q) :
    ¬InRange (msgAt m0) 120 q :=
  NativeRustcVm.Apart.not_inRange (msgOk h).2.2.1.symm (ctx_of h).fp.1.2 (msgOk h).2.1 hq

/-- The frame survives blocks that only load or compute arguments. -/
theorem RFrame.noWrite {env : Env} {S S' : SState} (hf : RFrame m0 m)
    (hm : Match env S m) (hm' : Match env S' m') (hwf : env.WF) (hd : m.dmem = env.mem0)
    (hmem : S'.mem = []) (hsp : S'.sp = S.sp)
    (hk : ∀ r ∈ keep, S.reg r = some (.reg r) ∧ S'.reg r = some (.reg r)) :
    RFrame m0 m' := hf.ofBlock hm hm' hwf hd hmem hsp fun r hr ↦ ⟨.reg r, (hk r hr).1, (hk r hr).2⟩

/-- The value of a register pointing to the start of a symbolic region. -/
theorem valPtr {env : Env} {S : SState} {r : XReg} {j : Nat} (hm : Match env S m)
    (hr : S.reg r = some (.ptr j 0)) : (m.regs.getXReg r).toBitVec = env.base j := by
  rw [hm.regs _ _ hr]
  simp [Sym.eval]

theorem count_max (h : RoundPolyPre a s c e m0) : cnt m0 ≤ 5 :=
  h.2.2.2.2.2.1

omit [Labels] in
/-- Load the three limbs of an element from a region. -/
theorem loadElem {env : Env} {d : Mem 64} {r o : Nat} {b : BitVec 64} {v : EW}
    (hd : env.mem0 = d) (hb : env.base r = b)
    (he : NativeRustcVm.EWAt d (b + BitVec.ofNat 64 o) v) :
    env.load r o 8 = v.c0.toBitVec ∧ env.load r (o + 8) 8 = v.c1.toBitVec ∧
      env.load r (o + 16) 8 = v.c2.toBitVec := by
  refine ⟨load_word (by rw [hd, hb]; exact he.limb0), ?_, ?_⟩
  · apply load_word
    rw [hd, hb, ← NativeRustcVm.addr_add_add]
    exact he.limb1
  · apply load_word
    rw [hd, hb, ← NativeRustcVm.addr_add_add]
    exact he.limb2

/-- A block's three word stores form an element. -/
theorem writeElem {env : Env} {S : SState} {r o N : Nat} {b : BitVec 64}
    {v : EW} {x y z : Sym} (hm : Match env S m)
    (hb : env.regions[r]? = some (b, N)) (ho : o + 24 ≤ N)
    (hx : x.eval env = v.c0.toBitVec) (hy : y.eval env = v.c1.toBitVec)
    (hz : z.eval env = v.c2.toBitVec)
    (hxw : ∀ i < 8, findWrite r (o + i) S.mem = some (x, i))
    (hyw : ∀ i < 8, findWrite r (o + 8 + i) S.mem = some (y, i))
    (hzw : ∀ i < 8, findWrite r (o + 16 + i) S.mem = some (z, i)) :
    NativeRustcVm.EWAt m.dmem (b + BitVec.ofNat 64 o) v := by
  have h0 := Match.wordAt_write hm hb (by omega) hxw
  have h1 := Match.wordAt_write hm hb (by omega) hyw
  have h2 := Match.wordAt_write hm hb (by omega) hzw
  rw [hx] at h0
  rw [hy] at h1
  rw [hz] at h2
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
  exact ⟨h0, h1, h2⟩

end
end NativeRustcVmArm.Sumcheck.RoundPoly

