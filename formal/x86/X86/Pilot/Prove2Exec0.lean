module

public import X86.Pilot.Prove2Kit
public import X86.Pilot.Prove2WalksA
public import X86.Sym.Gf2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: the entry to `execute_scalars`' call, or `InvalidRate`

Walk `w0` (the pushes, the frame, the statement copied to frame 856, the rate check): a rate outside `1..=4` returns
`Err(InvalidRate(log_inv_rate))` (`Ret`, the model's `whole_rate`); a valid one reaches `execute_scalars`' entry with
its arguments (`Call0`). The walk's paths that leave the copy loop after one turn are spurious (`loopBit`). `execOk_of`:
`ExecOk` from the call's step `ExecCallOk` (`execute_scalars`' contract, for an instantiation of its meaning).
-/

namespace X86.Pilot.Prove2Exec0

open X86 X86.Sym X86.Sym.Gf2 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.Prove2Model X86.Pilot.Prove2Defs X86.Pilot.Prove2Cuts X86.Pilot.Prove2Spec X86.Pilot.Prove2Kit
  X86.Pilot.Prove2WalksA X86.Code.F.Prove_2
open X86.Pilot.StackOpenDefs (at' wsAt)
open X86.Pilot.StackOpenModel hiding Callees

@[expose] public section

/-- `execute_scalars`' label. -/
def esL : Label := "_RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7execute15execute_scalars"

/-- The copy loop's flag after its first turn (`movb $1, %sil`, `movl %esi, %r9d`, `testb $1, %r9b`) is set. -/
theorem loopBit (x : BitVec 64) :
    BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 1 := by
  have h := low8_replaceLow x (low .W8 (BitVec.ofNat 64 1))
  simp only [BinOp.apply, UnOp.apply, ext, low] at h ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and] at hb ⊢
  by_cases h8 : i < 8
  · simp_all [Width.bits]
  · simp [show ¬i < 8 from h8, show i ≠ 0 by omega]

/-- The spurious exit of the copy loop: its condition is never false. -/
theorem loopC [Labels] {E : Env}
    (h : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rsi) (.lit 1))) (.lit 1))
      (.lit 0))).eval E = false) : False := by
  change (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rsi)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = false at h
  rw [loopBit] at h
  exact absurd h (by decide)

/-- `log_inv_rate - 1 < 4` as numbers. -/
theorem subOne (x : Nat) (hx : x < 18446744073709551616) :
    (x + 18446744073709551615) % 18446744073709551616 < 4 ↔ 1 ≤ x ∧ x ≤ 4 := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0
    exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩
  · rw [show x + 18446744073709551615 = x - 1 + 18446744073709551616 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The rate check (`leaq -1(%r14), %rax`, `cmpq $4, %rax`, `jae`): not taken exactly for a rate in `1..=4`. -/
theorem rateC [Labels] {E : Env} {b : Bool}
    (h : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551615)) (.lit 4))).eval E =
      b) :
    b = false ↔ 1 ≤ (E.regs .r9).toNat ∧ (E.regs .r9).toNat ≤ 4 := by
  change (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.regs .r9) (BitVec.ofNat 64 18446744073709551615))
    (BitVec.ofNat 64 4))) = b at h
  subst h
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.not_eq_false', BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact subOne _ (E.regs .r9).isLt

section
variable [XHost] [AllocModel]

/-- **At `execute_scalars`' entry** (directive 30's call): the rate valid; RSP 8 below the body's (the return
address pushed); the caller's words; only region 0 written; the arguments (the `Execution`'s slot at frame 1176, the
program, the witness, the statement's copy at 856); the result in R12, the program in RBP, the rate in R14, the slot
in RBX. -/
structure Call0 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label esL
  ret : retOf st.data = Host.addrOf (k + 31)
  rate : 1 ≤ rateOf m ∧ rateOf m ≤ 4
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (svWs m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (G m) 2464)
  rdi : reg st.data .rdi = at' (B m) 1176
  rsi : reg st.data .rsi = progP m
  rdx : reg st.data .rdx = witP m
  rcx : reg st.data .rcx = reg m .rcx
  r8 : reg st.data .r8 = at' (B m) 856
  rbx : reg st.data .rbx = at' (B m) 1176
  rbp : reg st.data .rbp = progP m
  r12 : reg st.data .r12 = outP m
  r14 : reg st.data .r14 = reg m .r9
  pw : wsAt st.data.dmem (at' (B m) 856) 4 = pwOf m

/-- **Walk `w0`**: `InvalidRate`'s return, or `execute_scalars`' entry. -/
theorem w0Step {C : Callees} {Rp : Rep C} {K k : Nat} (hp : Placed code k) (hK : 16 ≤ K) {m : MachineData}
    (hpre : Pre C Rp K m) :
    Eventually stepX (fun st => Ret C Rp K m st ∨ Call0 K k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre hK
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 2464) (by omega) (by omega)
  obtain ⟨pM, pN, pS, -, pO⟩ := hpre.pi
  have oM := hpre.oM
  have oN := hpre.oN
  have oS := hpre.oS
  have oG := hpre.oG
  have pN' := pN
  unfold NoWrap at pN'
  have oN' := oN
  unfold NoWrap at oN'
  have gN' := gN
  unfold NoWrap at gN'
  have pS' := pS
  unfold Apart at pS'
  rw [hS1, hS2] at pS'
  have oS' := oS
  unfold Apart at oS'
  rw [hS1, hS2] at oS'
  have pO' := pO
  unfold Apart at pO'
  have e16 : (piP m + BitVec.ofNat 64 16).toNat = (piP m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨p1M, p1N⟩ := part_ok pM pN (Kept.refl _) (b := piP m) (n := 16) (Nat.le_refl _) (by omega)
  obtain ⟨p2M, p2N⟩ := part_ok pM pN (Kept.refl _) (b := piP m + BitVec.ofNat 64 16) (n := 16) (by omega)
    (by omega)
  obtain ⟨o3M, o3N⟩ := part_ok oM oN (Kept.refl _) (b := outP m) (n := 24) (Nat.le_refl _) (by omega)
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine m [(G m, 2464), (piP m, 16), (piP m + BitVec.ofNat 64 16, 16), (outP m, 24)] (fun _ => 0)
    (Host.addrOf (k + 31)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM, gN⟩, ⟨p1M, p1N⟩, ⟨p2M, p2N⟩, ⟨o3M, o3N⟩]
      [hG, h0, h8, hK, e16, pS', oS', pO', pN', oN']
  have hrsp : m.regs.get64 .rsp = G m + BitVec.ofNat 64 2456 := (G_ret m).symm
  have hm : Match E S0 m := by
    match_with using [S0] [hrsp] [hG, hal, h0, h8, hGa, e16]
    · rw [Env.base_eq (b := piP m) (n := 16) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = BitVec.ofNat 64 0 by decide,
        add_ofNat_zero]
      rfl
    · rw [Env.base_eq (b := piP m + BitVec.ofNat 64 16) (n := 16) rfl,
        show (BitVec.ofInt 64 0 : BitVec 64) = BitVec.ofNat 64 0 by decide, add_ofNat_zero]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (m.regs.get64 .r8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · rw [Env.base_eq (b := outP m) (n := 24) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = BitVec.ofNat 64 0 by decide,
        add_ofNat_zero]
      rfl
  have gN0 : (G m).toNat + 2456 ≤ 2 ^ 64 := by omega_only [gN']
  have hrd : (rspOf m).toNat - (stack + 2440 + K) ≤ (G m).toNat := by omega_only [hG, hK, h0]
  have hre : (G m).toNat + 2464 ≤ (rspOf m).toNat + 8 := by omega_only [hG, h0, hK]
  -- `walk_open` without its refutation pass (each leaf stays a goal, in walk order)
  refine walk_then hp w0 hwf ?_ rfl hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · -- `InvalidRate`
    ok_split w0_ok0_0 with cs kp ax si di sp lr8 lr9 l30 l316 l38 l896
    ok_split w0_ok0_1 with l888 l880 l872 l2408 l2416 l2424 l2432 l2440 l2448 ww rg
    have hr : ¬(1 ≤ rateOf m ∧ rateOf m ≤ 4) := fun h => Bool.noConfusion ((rateC hc1.1).mpr h)
    have w3 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outP m + BitVec.ofNat 64 o) =
        (loadSym w0.S0.mem 3 o 8).eval E := fun o ho => hm1.word hwf (r := 3) (sz := 24) (by rw [rg]; rfl) rfl ho
    have hf1 : SameOutside m.dmem st1.data.dmem (fun q => InRange (G m) 2464 q ∨ InRange (outP m) 24 q) :=
      (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · change some (G m, 2464) = some (b, sz) at hb
          cases hb
          dsimp only at h1 h2
          exact .inl ((inRange_iff gN').mpr ⟨by omega_only [h1], by omega_only [h2]⟩)
        · change some (G m, 2464) = some (b, sz) at hb
          cases hb
          dsimp only at h1 h2
          exact .inl ((inRange_iff gN').mpr ⟨by omega_only [h1], by omega_only [h2]⟩)
        · change some (outP m, 24) = some (b, sz) at hb
          cases hb
          dsimp only at h1 h2
          exact .inr ((inRange_iff (by omega_only [oN'])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩)
    have hX : ∀ q, (InRange (G m) 2464 q ∨ InRange (outP m) 24 q) → Wr K m q := fun q h => h.elim
      (fun h => .inr (.inl (stack_in hpre hK hrd hre h)))
      (fun h => .inl ((inRange_iff oN').mpr (by rw [inRange_iff (by omega_only [oN'])] at h; omega_only [h])))
    have gA' : Apart base size (G m) 2464 := by unfold Apart at gA ⊢; omega_only [gA]
    have oA : Apart base size (outP m) 24 := by unfold Apart at oG ⊢; omega_only [oG]
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl gM (o := 2456) (by decide) (by rw [G_ret]) hpc1,
      exit_rsp hm1 rfl sp (k := 2464) (G_end m), ⟨⟨.invalidRate (rateOf m), ps0 m,
        by rw [whole_rate hr]; exact .ret, ?_, ?_, ?_⟩, hf1.mono hX,
        fun q _ => live_eq hf1 (fun i hi h => h.elim (not_inRange_of_apart gA' base_nw gN hi)
          (not_inRange_of_apart oA base_nw o3N hi)) q, fun r hr' => reg_cs hm1 cs hr', hm1.kept hwf, hm1.df⟩⟩)
    · have h := w3 0 (by decide)
      rw [add_ofNat_zero, l30] at h
      exact h.trans (show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide)
    · refine (w3 8 (by decide)).trans ?_
      rw [l38]
      show BitVec.ofNat 64 9223372036854775808 = BitVec.ofNat 64 (2 ^ 63 + 0)
      decide
    · rw [w3 16 (by decide), l316]
      rfl
  · -- `execute_scalars`' entry
    ok_split w0_ok1_0 with kp ax bx di bp sp lr8 lr9 r12 r14 l8 l896
    ok_split w0_ok1_1 with l888 l880 l872 l2408 l2416 l2424 l2432 l2440 l2448 ww rg
    have hw1 : ∀ o, o + 8 ≤ 2464 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w0.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 2464) (by rw [rg]; rfl) rfl ho
    have hf0 : SameOutside m.dmem st1.data.dmem (InRange (G m) 2456) :=
      (hm1.sameOutside_range hwf ww (r := 0) (sz := 2464) (lo := 0) (hi := 2456) rfl gN0 (by decide)).mono
        fun q h => by rwa [add_ofNat_zero] at h
    have widen : ∀ q, InRange (G m) 2456 q → InRange (G m) 2464 q := fun q h => by
      rw [inRange_iff gN0] at h
      rw [inRange_iff gN']
      omega_only [h]
    have hret : word st1.data.dmem (G m + BitVec.ofNat 64 2456) = word m.dmem (rspOf m) := by
      rw [hf0.word fun j hj h => ?_, G_ret]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff gN0, toNat_add_ofNat _ _ (by omega_only [gN', hj])] at h
      omega_only [h, hj]
    have hcf : CallFrame m (B m) (svWs m) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df, hm1.kept hwf⟩
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · rw [show B m + BitVec.ofNat 64 2392 = G m + BitVec.ofNat 64 2408 from aG hpre hK _, hw1 _ (by decide), l2408]
        rfl
      · rw [show B m + BitVec.ofNat 64 2400 = G m + BitVec.ofNat 64 2416 from aG hpre hK _, hw1 _ (by decide), l2416]
        rfl
      · rw [show B m + BitVec.ofNat 64 2408 = G m + BitVec.ofNat 64 2424 from aG hpre hK _, hw1 _ (by decide), l2424]
        rfl
      · rw [show B m + BitVec.ofNat 64 2416 = G m + BitVec.ofNat 64 2432 from aG hpre hK _, hw1 _ (by decide), l2432]
        rfl
      · rw [show B m + BitVec.ofNat 64 2424 = G m + BitVec.ofNat 64 2440 from aG hpre hK _, hw1 _ (by decide), l2440]
        rfl
      · rw [show B m + BitVec.ofNat 64 2432 = G m + BitVec.ofNat 64 2448 from aG hpre hK _, hw1 _ (by decide), l2448]
        rfl
      · rw [show B m + BitVec.ofNat 64 2440 = G m + BitVec.ofNat 64 2456 from aG hpre hK _]
        exact hret
    have ld1 : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = word m.dmem (piP m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq rfl p1M ho
    have ld2 : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (piP m + BitVec.ofNat 64 16 + BitVec.ofNat 64 o) :=
      fun o ho => load_eq rfl p2M ho
    have eB : ∀ o o', 16 + 856 + o = o' → at' (B m) 856 + BitVec.ofNat 64 o = G m + BitVec.ofNat 64 o' :=
      fun o o' h => by rw [aG hpre hK, BitVec.add_assoc, ← BitVec.ofNat_add, h]
    have pAdd : ∀ a b c, a + b = c → piP m + BitVec.ofNat 64 a + BitVec.ofNat 64 b = piP m + BitVec.ofNat 64 c :=
      fun a b c h => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]
    have pw : wsAt st1.data.dmem (at' (B m) 856) 4 = pwOf m := by
      unfold pwOf wsAt
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · rw [eB (8 * 0) 872 rfl, hw1 872 (by decide), l872]
        exact ld1 0 (by decide)
      · rw [eB (8 * 1) 880 rfl, hw1 880 (by decide), l880]
        exact ld1 8 (by decide)
      · rw [eB (8 * 2) 888 rfl, hw1 888 (by decide), l888]
        exact (ld2 0 (by decide)).trans (congrArg (word m.dmem) (pAdd 16 0 (8 * 2) rfl))
      · rw [eB (8 * 3) 896 rfl, hw1 896 (by decide), l896]
        exact (ld2 8 (by decide)).trans (congrArg (word m.dmem) (pAdd 16 8 (8 * 3) rfl))
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
    have hptr : ∀ o, (Sym.ptr 0 ((16 + o : Nat) : Int)).eval E = at' (B m) o := fun o =>
      (eval_ptr rfl (16 + o)).trans (aG hpre hK o).symm
    exact .done _ (.inr ⟨hpc1.1, hpc1.2, (rateC hc1.1).mp rfl, hsp1, hcf, hf0.mono widen,
      (reg_of hm1 di).trans (hptr 1176), reg_all hm1 kp (by simp), reg_all hm1 kp (by simp),
      reg_all hm1 kp (by simp), (reg_of hm1 lr8).trans (hptr 856), (reg_of hm1 bx).trans (hptr 1176), reg_of hm1 bp,
      reg_of hm1 r12, reg_of hm1 r14, pw⟩)
  · exact (loopC hc1.2.1).elim
  · exact (loopC hc1.2.1).elim

/-- The step from `execute_scalars`' entry to cut 31: its contract, for an instantiation of `exec` and `exAt`. -/
def ExecCallOk (C : Callees) (Rp : Rep C) (K k : Nat) : Prop :=
  ∀ m, Pre C Rp K m → ∀ st, Call0 K k m st → Eventually stepX (fun st' => ∃ e, At31 C Rp K k m e st') st

/-- **`ExecOk` from the call's step.** -/
theorem execOk_of {C : Callees} {Rp : Rep C} {K k : Nat} (hp : Placed code k) (hK : 16 ≤ K)
    (hc : ExecCallOk C Rp K k) : ExecOk C Rp K k := fun m hpre =>
  Eventually.bind (w0Step hp hK hpre) fun st h =>
    h.elim (fun h => .done _ (.inr h)) fun h => (hc m hpre st h).mono fun _ h => .inl h

end

end

end X86.Pilot.Prove2Exec0
