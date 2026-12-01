module

public import X86.Pilot.AHxDgMem

/-!
# `apply_hint`, arm 11: a `dlog_at` call, and the point before `bits_base`

`dlCall`: at a call leaf of `dlog_at` with RSP `R 240` (out at 104, the `GPow` the entry's), its precondition given:
back from it with its postcondition, the frame's words (`ws32`) and the bytes of `R 240` from 40 outside the result
kept. `H101`: the point 101 (`.L_58`), memory `e` after the `dlog_at` calls the reference (`RefOk`), with the word,
`start` and the path to it (`Reach`), and how a postcondition from there gives `Q`.
-/

namespace X86.Pilot.AHxDg

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBe (DCall dlL)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **A `dlog_at` call**: see the module doc. -/
theorem dlCall {k i : Nat} (hdl : Spec (Labels.label dlL) ExecDlogAt.Pre ExecDlogAt.Post) {env : Env}
    {m : MachineData} (hb : BP m) {st : MachineState} (hpc : Stop.Ok env k st (.call dlL i))
    (hrsp : rspOf st.data = R 240 m) (hdi : reg st.data .rdi = R 240 m + BitVec.ofNat 64 104)
    (hcx : reg st.data .rcx = reg m .rcx) (hcf : CallFrame m (R 240 m) (ws32 m) st.data)
    (hP : ExecDlogAt.Pre st.data) {Rt : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → rspOf st2.data = R 240 m + BitVec.ofNat 64 8 →
      ExecDlogAt.Post st.data st2.data → CallFrame m (R 240 m) (ws32 m) st2.data →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      (∀ t, 40 ≤ t → t < 248 → (t < 104 ∨ 136 ≤ t) →
        st2.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) = st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t)) →
      Eventually (stepX) Rt st2) :
    Eventually (stepX) Rt st := by
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF := fr240 hb.mem hra hcf.kept
  have hFn := hF.2
  unfold NoWrap at hFn
  have l400 : (W 400 st.data).toNat = (rspOf m).toNat - 240 - (stack + 400) := by
    unfold W; rw [hrsp, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]
  have wGa := hb.mem.stk.wG
  unfold Apart at wGa
  have gA := hb.gA
  unfold Apart at gA
  have nChg : ∀ t, 40 ≤ t → t < 248 → (t < 104 ∨ 136 ≤ t) →
      ¬ExecDlogAt.Chg st.data (R 240 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 h3 hx => by
      have e : (R 240 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 240 + t := by
        rw [X86.Sym.toNat_add_ofNat _ _ (by omega), g1]
      rcases hx with (hx | hx | hx | hx) | hx
      · rw [X86.Sym.inRange_iff (by rw [l400]; omega_only [g3, g4, g2, hc]), l400, e] at hx
        omega_only [hx, h1, g3, hc]
      · unfold ExecDlogAt.outOf at hx
        rw [hdi, X86.Sym.inRange_iff (by rw [frame_nat hF.2 (by decide)]; omega), frame_nat hF.2 (by decide),
          e] at hx
        omega_only [hx, h1, h2, h3, g1, g3, hc, hFn]
      · have b0 := base_nw (self := ‹AllocModel›)
        unfold NoWrap at b0
        rw [X86.Sym.inRange_iff b0, e] at hx
        omega_only [hx, wGa, g2, g3, g4, h2, hc]
      · have := hF.1 t h2
        rw [hx] at this
        exact absurd this (by decide)
      · unfold ExecDlogAt.gOf at hx
        rw [hcx] at hx
        have gn := hP.gNw
        unfold NoWrap ExecDlogAt.gOf at gn
        rw [hcx] at gn
        have hgn : (reg m .rcx + BitVec.ofNat 64 88).toNat + 8 ≤ 2 ^ 64 := by
          rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega
        rw [X86.Sym.inRange_iff hgn, e] at hx
        rw [g1] at gA
        omega_only [hx, gA, g3, h2, hc]
  refine CallFrame.step hcf hpc hdl hP (X := ExecDlogAt.Chg st.data) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2.2⟩)
    (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 =>
      cont st2 hpc2 (hsp2.trans (by rw [hrsp])) hq2 hcf2 hcs2 fun t h1 h2 h3 => hq2.2.2.1 _ (nChg t h1 h2 h3)
  have hp1 : 192 ≤ p.1 ∧ p.1 ≤ 240 := by
    simp only [ws32, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  exact nChg (p.1 + j) (by omega) (by omega) (.inr (by omega)) hx

/-- **The point before `bits_base`**: see the module doc. -/
structure H101 (k : Nat) (m : MachineData) (e : DataMem) (lo hi : BitVec 64) (sv : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 101)
  rsp : rspOf st.data = R 240 m + BitVec.ofNat 64 40
  rbx : reg st.data .rbx = ndW m
  r12 : reg st.data .r12 = BitVec.ofNat 64 sv
  r13 : reg st.data .r13 = hi
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  r15 : reg st.data .r15 = word m.dmem (MOf m + BitVec.ofNat 64 8)
  cf : CallFrame m (R 240 m) (ws32 m) st.data
  w48 : word st.data.dmem (R 240 m + BitVec.ofNat 64 48) = lo
  w56 : word st.data.dmem (R 240 m + BitVec.ofNat 64 56) = MOf m
  w64 : word st.data.dmem (R 240 m + BitVec.ofNat 64 64) = word m.dmem (MOf m + BitVec.ofNat 64 16)
  w72 : word st.data.dmem (R 240 m + BitVec.ofNat 64 72) = reg m .rcx
  w84 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 84) 4 = tgW m
  w88 : word st.data.dmem (R 240 m + BitVec.ofNat 64 88) = dbW m
  w160 : word st.data.dmem (R 240 m + BitVec.ofNat 64 160) = ofW m
  ref : RefOk m e
  fa : SameOutside e st.data.dmem (WinN N m)
  ka : Kept e st.data.dmem
  sv32 : sv < 2 ^ 32
  reach : Reach m e lo hi sv
  q : ∀ m', Regs m m' → QB m e lo hi sv m' → Q m m'

end

end X86.Pilot.AHxDg
