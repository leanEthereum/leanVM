module

public import X86.Pilot.SOCKit
public import X86.Pilot.SOCWalks
public import X86.Pilot.SOCArith
public meta import X86.Pilot.SOCWalks

/-!
# `stack_open::commit`: the entry to `commit_words`' call (`w0`)

The pushes, the frame, `whir::commit`'s four assertions (each a `ud2` the precondition excludes), the spill of the
stack's pointer at frame 32, `commit_words`' arguments and its two stack arguments: `C0`, the machine at the call.
-/

namespace X86.Pilot.SOCS0

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.SOCModel X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCArith X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- `commit_words`' label. -/
def cwL : Label := "_RNvNtCs0YqWd25m9hN_10stable_pcs4whir12commit_words"

section
variable [XHost] [AllocModel]

/-- **The machine at `commit_words`' call**: its arguments (the result at frame 96, the stack, `n_lanes`, 64,
`log_domain`, `log_inv_rate` and `true` at frame 8 and 16), the registers the body keeps, the stack's pointer at
frame 32, the caller's words; nothing written but the frame below the return address, the registry as at the entry. -/
structure C0 (m d : MachineData) : Prop where
  rsp : rspOf d = B m
  rdi : reg d .rdi = at' (B m) 96
  rsi : reg d .rsi = stP m
  rdx : reg d .rdx = reg m .rcx
  rcx : reg d .rcx = BitVec.ofNat 64 (nLanes m)
  r8 : reg d .r8 = BitVec.ofNat 64 64
  r9 : reg d .r9 = BitVec.ofNat 64 (lnOf m - 6 + rtOf m)
  r12 : reg d .r12 = psA m
  r13 : reg d .r13 = reg m .rcx
  r14 : reg d .r14 = reg m .r8
  r15 : reg d .r15 = outP m
  rbx : reg d .rbx = reg m .r9
  w8 : word d.dmem (at' (B m) 8) = reg m .r9
  w16 : word d.dmem (at' (B m) 16) = BitVec.ofNat 64 1
  w32 : word d.dmem (at' (B m) 32) = stP m
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem (InRange (B m) 224)
  lv : ∀ q, live d.dmem q = live m.dmem q
  rbp : reg d .rbp = at' (B m) 96

/-- **The entry to the call**: the assertions' traps refuted, the machine at the call. -/
theorem walk0 {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre K m)
    {R : MachineState → Prop}
    (cont : ∀ st, C0 m st.data → Stop.Ok (Env.ofMachine m [(B m, 232)] (fun _ => 0) (Host.addrOf (k + 35)).toBitVec)
      k st (.call cwL 35) → Eventually stepX R st) : Eventually stepX R ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨bM, bN, bG⟩ := stackPart hpre (b := B m) (n := 232) (by omega) (by omega)
  let E := Env.ofMachine m [(B m, 232)] (fun _ => 0) (Host.addrOf (k + 35)).toBitVec
  have hwf : E.WF := by env_with [⟨bM, bN⟩] [hB, h0, h8]
  have hrsp : m.regs.get64 .rsp = B m + BitVec.ofNat 64 224 := (r_add 224 m).symm
  have hm : Match E SOCWalks.S0 m := by match_with using [SOCWalks.S0] [hrsp] [hB, h0, h8]
  have c7 : (SBool.cmp .ult .W64 (.reg .r8) (.lit 7)).eval E = false := ult7_cond hpre.ln7
  have c9 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r9) (.reg .r9)) (.lit 0)).eval E = false :=
    r9_cond hpre.rt1
  have cs : (SBool.not (SBool.cmp .eq .W64 (.reg .rcx) shlS)).eval E = false :=
    shl_cond hpre.ln7 hpre.ln40 hpre.lanes
  have cl : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 shrS (.lit 18446744073709551615)) (.lit 64))).eval E =
      false := lanes_cond hpre.ln7 hpre.ln40 hpre.nl1 hpre.nl64
  refine walk_then hp SOCWalks.w0 hwf (by walk_ret) rfl hm ⟨fun st ⟨_, hc, _⟩ => absurd (c7.symm.trans hc.1)
    (by decide), fun st ⟨_, hc, _⟩ => absurd (c9.symm.trans hc.1) (by decide), fun st ⟨_, hc, _⟩ =>
    absurd (cs.symm.trans hc.1) (by decide), fun st ⟨_, hc, _⟩ => absurd (cl.symm.trans hc.1) (by decide),
    fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_ hpc1, trivial⟩
  ok_split SOCWalks.w0_4 with kp cx bx dx si di sp r8 r9 r12 r13 r14 r15 l8 l16 l32 p176 p184 p192 p200 p208 p216 ww
    rg bp
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  obtain ⟨-, bN', bG'⟩ := stackPart hpre (b := B m) (n := 224) (by omega) (by omega)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (B m) 224) := by
    have h := hm1.sameOutside_range hwf ww (r := 0) (sz := 232) (lo := 0) (hi := 224) rfl (bN.mono (by decide))
      (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have hw1 : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym SOCWalks.w0.S4.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 232) (by rw [rg]; rfl) rfl ho
  have hret : word st1.data.dmem (at' (B m) 224) = word m.dmem (rspOf m) := by
    rw [b224]
    refine hf1.word fun j hj h => ?_
    rw [inRange_iff (bN.mono (by decide)), toNat_add_ofNat _ _ (by omega), hB] at h
    omega
  refine ⟨(reg_of hm1 sp).trans (ptr0 rfl), (reg_of hm1 di).trans (eval_ptr rfl 96), reg_of hm1 si,
    reg_of hm1 dx, (reg_of hm1 cx).trans (shr_eval hpre.ln7 hpre.ln40), reg_of hm1 r8,
    (reg_of hm1 r9).trans (ld_eval hpre.ln7), reg_of hm1 r12, reg_of hm1 r13, reg_of hm1 r14,
    reg_of hm1 r15, reg_of hm1 bx, by rw [at', hw1 8 (by decide), l8]; rfl, by rw [at', hw1 16 (by decide), l16]; rfl,
    by rw [at', hw1 32 (by decide), l32]; rfl, ⟨fun p hp => ?_, hm1.df, hk1⟩, hf1,
    live_eq hf1 fun i hi h => not_inRange_of_apart bG'.symm base_nw bN' hi h,
    (reg_of hm1 bp).trans (eval_ptr rfl 96)⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · rw [hw1 176 (by decide), p176]; rfl
  · rw [hw1 184 (by decide), p184]; rfl
  · rw [hw1 192 (by decide), p192]; rfl
  · rw [hw1 200 (by decide), p200]; rfl
  · rw [hw1 208 (by decide), p208]; rfl
  · rw [hw1 216 (by decide), p216]; rfl
  · exact hret

end

end

end X86.Pilot.SOCS0
