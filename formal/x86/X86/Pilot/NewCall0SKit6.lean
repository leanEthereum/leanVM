module

public import X86.Pilot.NewCall0SSteps9
public import X86.Pilot.NewCall0SKit2
public import X86.Pilot.NewCall0XKit9
public import X86.Pilot.MallocKit

/-!
# `__aggregate_with`'s witness task (`New_call`): `malloc` in a leanSPHINCS slot's frame

`FZ` without its registers and back (`FZ.toM`, `FZm.toFZ`). `mal_call`: a call of `malloc(n)` from the frame (RSP at
`R m + 8`) after a change of stack bytes: `SH` kept, a block fresh since the head at RAX, the frame from offset 8 as
before the call.
-/

namespace X86.Pilot.NewCall0SKit6

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2
  X86.Pilot.NewCall0XKit9 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit
  X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SSteps9

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] in
theorem FZ.toM {c z : Nat} {d : MachineData} (h : FZ m i c z d) : FZm m i c z d :=
  ⟨⟨h.ft.fk.ws, h.ft.fk.lv, h.ft.lt, h.ft.tr, h.ft.lf, h.ft.rt⟩, h.lo, h.hi, h.ws, h.r14, h.r12⟩

omit [AllocModel] in
theorem FZm.toFZ {c z : Nat} {d : MachineData} (h : FZm m i c z d) (rbp : d.regs.get64 .rbp = sT m i)
    (r13 : d.regs.get64 .r13 = SP m + BitVec.ofNat 64 896) (rbx : d.regs.get64 .rbx = SP m + BitVec.ofNat 64 2240)
    (r15 : d.regs.get64 .r15 = SP m + BitVec.ofNat 64 256) : FZ m i c z d :=
  ⟨⟨⟨h.ft.ws, h.ft.lv, rbp, r13⟩, h.ft.lt, h.ft.tr, h.ft.lf, h.ft.rt, rbx, r15⟩, h.lo, h.hi, h.ws, h.r14, h.r12⟩

/-- A byte of the stack window is data memory at the head. -/
theorem z_get (hpre : Pre m) {st : MachineState} (h : SB m i d0 st) {q : BitVec 64}
    (hq : InRange (Z m) (stack + KS + 8) q) : (d0.get? q).isSome := by
  rw [← inRange_at (Z m) q]
  exact z_d0 hpre h _ hq

variable [XHostV]

/-- **A call of `malloc(n)`** from the frame, RSP at `R m + 8`, from a machine whose bytes are `st`'s but the stack's
(`StkY`): `SH` kept, a block of `n` bytes fresh since the head at RAX, the callee-saved registers, and the frame from
offset 8 as at the call. -/
theorem mal_call {k p' : Nat} {env : Env} (hpre : Pre m) {st st1 : MachineState} {hs : List Strm}
    (hsh : SH m i d0 hs st) {Y1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem Y1)
    (hY1 : ∀ q, Y1 q → StkY m q) (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {n : Nat} (hn : 0 < n)
    (hrdi : (st1.data.regs.get64 .rdi).toNat = n)
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost))
    (hpc1 : Stop.Ok env k st1 (.call "malloc" p')) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + p') → rspOf st2.data = SP m →
      SH m i d0 hs st2 → Fresh0 d0 st2.data.dmem (st2.data.regs.get64 .rax) n →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      (∀ q, (R m).toNat + 8 ≤ q.toNat → q.toNat < (R m).toNat + 3392 →
        st2.data.dmem.get? q = st1.data.dmem.get? q) →
      (∀ q, (st1.data.dmem.get? q).isSome → ¬InRange base size q → d0.get? q = none →
        st2.data.dmem.get? q = st1.data.dmem.get? q) →
      (∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q) →
      (∀ x ∈ hBlksOf st2.data.dmem (SP m + BitVec.ofNat 64 96) hs, x.2 ≠ 0 →
        Apart (st2.data.regs.get64 .rax) n x.1 x.2) →
      hBlksOf st2.data.dmem (SP m + BitVec.ofNat 64 96) hs = hBlksOf st.data.dmem (SP m + BitVec.ofNat 64 96) hs →
      (∀ j < n, st1.data.dmem.get? (st2.data.regs.get64 .rax + BitVec.ofNat 64 j) = none) →
      Eventually (stepX) Q st2) :
    Eventually (stepX) Q st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have kG := hpre.kG
  have bnw := base_nw (self := ‹AllocModel›)
  unfold Apart at kG
  unfold NoWrap at bnw
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hkm : Kept m.dmem st1.data.dmem := hsh.sb.cf.kept.trans hk1
  have hwin : (win st1.data).toNat = (R m).toNat + 8 - stack := by
    unfold win
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hpre1 : MallocPre st1.data := by
    refine ⟨by rw [hsp1, hR8]; omega, (part_ok hpre.kMap hpre.kNw hkm (by rw [hwin]; omega)
      (by rw [hwin]; omega)).1, by unfold NoWrap; rw [hwin]; omega, by unfold Apart; rw [hwin]; omega,
      hdf1.trans (hsh.sb.cf.df.trans hpre.df)⟩
  refine call_leaf hpc1 hmal hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  have hrdi' : (reg st1.data .rdi).toNat = n := hrdi
  rw [hrdi'] at hF hadd hfr
  have hsp : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hnw := hF.1
  unfold NoWrap at hnw
  have hd0 : ∀ j < n, d0.get? (reg st2.data .rax + BitVec.ofNat 64 j) = none := fun j hj => by
    rcases h : d0.get? (reg st2.data .rax + BitVec.ofNat 64 j) with _ | x
    · rfl
    · have := (hsh.sb.kp.trans hk1) _ (by rw [h]; rfl)
      rw [hF.2.1 j hj] at this
      exact absurd this (by decide)
  have hmR := (mapR hpre hkm).1
  have frM : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → ¬InRange (reg st2.data .rax) n q :=
    fun q h1 h2 hq => by
      have e := fresh_at hF.2.1 hq
      have hm := hmR (q - R m).toNat (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]; omega)
      rw [inRange_at, e] at hm
      exact absurd hm (by decide)
  have winB : ∀ q, InRange (win st1.data) stack q → (R m).toNat + 8 - stack ≤ q.toNat ∧ q.toNat < (R m).toNat + 8 :=
    fun q hq => by
      rw [inRange_iff (by rw [hwin]; omega), hwin] at hq
      omega
  have regB : ∀ q, InRange base size q → base.toNat ≤ q.toNat ∧ q.toNat < base.toNat + size := fun q hq => by
    rwa [inRange_iff bnw] at hq
  have hf := hf1.trans hfr
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hy => by
    have := hY1 _ hy
    exact z_not_reg hpre this.1 this.2.1 j hj rfl
  have hne : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ reg st2.data .rax := fun q hq e => by
    have := hF.2.1 0 hn
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hq
    exact absurd hq (by decide)
  have hvY : ∀ j < 24, ¬(Y1 (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 j) ∨
      (InRange (reg st2.data .rax) n (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 j) ∨
        InRange base size (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 j) ∨
        InRange (win st1.data) stack (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 j))) := fun j hj hy => by
    have e : SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 j = R m + BitVec.ofNat 64 (112 + j) := by
      rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at hy
    have ht : (R m + BitVec.ofNat 64 (112 + j)).toNat = (R m).toNat + 112 + j := by
      rw [r_off hpre (by omega)]
      omega
    rcases hy with hy | hy | hy | hy
    · have := (hY1 _ hy).2.2.1
      omega
    · exact frM _ (by omega) (by omega) hy
    · exact z_not_reg hpre (q := R m + BitVec.ofNat 64 (112 + j)) (by omega) (by omega) _ hy
        (inRange_at base _).symm
    · have := winB _ hy
      omega
  have hBY : ∀ r ∈ hBlksOf st.data.dmem (SP m + BitVec.ofNat 64 96) hs, r.2 ≠ 0 → ∀ j < r.2,
      ¬(Y1 (r.1 + BitVec.ofNat 64 j) ∨ (InRange (reg st2.data .rax) n (r.1 + BitVec.ofNat 64 j) ∨
        InRange base size (r.1 + BitVec.ofNat 64 j) ∨ InRange (win st1.data) stack (r.1 + BitVec.ofNat 64 j))) :=
      fun r hr hr0 j hj hy => by
    have fb := hsh.h.2.2 r hr hr0
    have hz := fb.fresh j hj
    have hm1 : (st1.data.dmem.get? (r.1 + BitVec.ofNat 64 j)).isSome := hk1 _ (fb.map j hj)
    rcases hy with hy | hy | hy | hy
    · obtain ⟨y1, y2, -, -⟩ := hY1 _ hy
      have := z_get hpre hsh.sb (q := r.1 + BitVec.ofNat 64 j) (by rw [inRange_iff g4]; omega)
      rw [hz] at this
      exact absurd this (by decide)
    · rw [fresh_at hF.2.1 hy] at hm1
      exact absurd hm1 (by decide)
    · exact not_in_of_apart fb.nw base_nw fb.rg hj hy
    · have := winB _ hy
      have := z_get hpre hsh.sb (q := r.1 + BitVec.ofNat 64 j) (by rw [inRange_iff g4]; omega)
      rw [hz] at this
      exact absurd this (by decide)
  have hlvB : ∀ r ∈ hBlksOf st.data.dmem (SP m + BitVec.ofNat 64 96) hs, r.2 ≠ 0 →
      live st2.data.dmem r.1 = live st.data.dmem r.1 := fun r hr hr0 => by
    have fb := hsh.h.2.2 r hr hr0
    have hm1 : (st1.data.dmem.get? r.1).isSome := by
      have := hk1 _ (fb.map 0 fb.pos)
      rwa [BitVec.add_zero] at this
    rw [hadd.2 _ (hne _ hm1), hlv1]
  have hH2 := hat_move2 hsh.h hf hvY hBY hlvB
  refine cont st2 hpc2 hsp ⟨sb_move hpre hsh.sb hf (fun q hq => ?_) (fun q hq => ?_)
    (hsh.sb.kp.trans (hk1.trans hsv.2.1)) (hsv.2.2.trans hdf1) hsp (fun q hq => ?_), hH2.1⟩
    ⟨h0, hn, hF.1, hF.2.2.1, hF.2.2.2, hd0, hadd.1⟩ hsv.1 (fun q h1 h2 => hfr q fun hy => ?_)
    (fun q hq hb hz => hfr q fun hy => ?_) (fun q hq => hadd.2 q (hne q hq)) (fun x hx hx0 => ?_) hH2.2 hF.2.1
  · rcases hq with hq | hq | hq | hq
    · obtain ⟨y1, y2, -, -⟩ := hY1 q hq
      exact .inl (by rw [inRange_iff g4]; omega)
    · exact .inr (.inr (fresh_at hd0 hq))
    · exact .inr (.inl hq)
    · have := winB q hq
      exact .inl (by rw [inRange_iff g4]; omega)
  · rcases hq with hq | hq | hq | hq
    · exact (hY1 q hq).2.2.2
    · exact fresh_sbO hpre hsh.sb hn hF.1 hd0 hq
    · intro o ho
      have hlt : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      have := regB q hq
      omega
    · intro o ho
      have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      have := winB q hq
      omega
  · rw [← hlv1]
    refine hadd.2 q fun e => ?_
    have := hd0 0 hn
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hq
    exact absurd hq (by decide)
  · rcases hy with hy | hy | hy
    · exact frM q (by omega) h2 hy
    · exact z_not_reg hpre (q := q) (by omega) h2 _ hy (inRange_at base q).symm
    · have := winB q hy
      omega
  · rcases hy with hy | hy | hy
    · rw [fresh_at hF.2.1 hy] at hq
      exact absurd hq (by decide)
    · exact hb hy
    · have := winB q hy
      have := z_get hpre hsh.sb (q := q) (by rw [inRange_iff g4]; omega)
      rw [hz] at this
      exact absurd this (by decide)
  · rw [hH2.2] at hx
    exact apart_fresh hn (Nat.pos_of_ne_zero hx0) hF.1 hF.2.1 ((hsh.h.2.2 x hx hx0).map.of_kept hk1)

end

end X86.Pilot.NewCall0SKit6
