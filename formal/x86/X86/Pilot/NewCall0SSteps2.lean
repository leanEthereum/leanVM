module

public import X86.Pilot.NewCall0SKit
public import X86.Pilot.Memset
import all X86.Pilot.NewCall0W1
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `H_msg`'s hasher's `memset`

`s520`: R12 the root, the hasher at 2240 zeroed (`memset`), a hasher that has absorbed nothing.
-/

namespace X86.Pilot.NewCall0SSteps2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0W1

@[expose] public section

theorem add16 (x y : BitVec 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 x y) = x + y + BitVec.ofNat 64 16 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm]

variable [AllocModel] [XHost]

/-- **`memset` of `H_msg`'s hasher** (520 to 527). -/
theorem s520 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) :
    S520 k := by
  intro m hpre _ i d0 _ st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 527)).toBitVec
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept _
  have hm : Match E S520 st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 912), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w520_ok with kp bx dx si di sp r12 r13 ra ww rg
  walk_open hp w520 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hdst : Memset.dst st1.data = SP m + BitVec.ofNat 64 2240 :=
    (reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)
  have hlen : Memset.len st1.data = 344 := by
    show (st1.data.regs.get64 .rdx).toNat = 344
    rw [reg_of hm1 dx]
    rfl
  have hbyte : Memset.byte st1.data = 0 := by
    show byteOf (st1.data.regs.get64 .rsi) 0 = 0
    rw [reg_of hm1 si]
    show byteOf (BitVec.ofNat 64 0) 0 = 0
    decide
  have hD : (SP m + BitVec.ofNat 64 2240).toNat = (R m).toNat + 2256 := by rw [sp_r]; exact r_off hpre (by decide)
  have hzone : (Memset.zone st1.data).toNat = (R m).toNat - 32 := by
    unfold Memset.zone
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hkm := hX.sh.sb.cf.kept.trans hk1
  have hpre1 : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans (hX.sh.sb.cf.df.trans hpre.df)⟩
    · rw [hdst, hlen]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hdst, hlen]
      unfold NoWrap
      omega
    · exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · unfold NoWrap
      omega
    · rw [hdst, hlen]
      unfold Apart
      omega
    · rw [hsp1, hR8]
      omega
  refine call_leaf hpc1 hms hpre1 fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hb, -, hf2, hsv⟩ := hQ
  rw [hdst, hlen, hbyte] at hb
  rw [hdst, hlen] at hf2
  have hsp : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hf := hf1.trans hf2
  have hY : ∀ q, (WY m [(0, 8, 16)] q ∨ InRange (SP m + BitVec.ofNat 64 2240) 344 q ∨
      InRange (Memset.zone st1.data) 40 q) → (R m).toNat - 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 ∨
        (R m).toNat + 2256 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2600 := by
    intro q hq
    rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      omega
    · rw [inRange_iff (by omega), hD] at hq
      omega
    · rw [inRange_iff (by omega), hzone] at hq
      omega
  have hkeep : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hws : WordsAt st.data.dmem (SP m) [(24, tO m i 32)] := hX.ws
  refine ⟨hpc2, sh_stack hpre hX.sh hf (fun q hq => ?_) hkeep (hsv.2.2.trans hm1.df) hsp,
    ws_stack hpre hws hf (by simp) (fun q hq p hp => ?_), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hY q hq
    refine ⟨by omega, by omega, by omega, fun o ho => ?_⟩
    have : 832 ≤ o ∧ (o + 8 ≤ 1184 ∨ 3336 ≤ o) := by
      simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
    omega
  · have := hY q hq
    rw [List.mem_cons] at hp
    refine hp.elim (fun hp => ?_) fun hp => by simp at hp
    subst hp
    dsimp only
    omega
  · show HVs st2.data.dmem (SP m + BitVec.ofNat 64 2240) ((zB m.dmem (sT m i)).take 0)
    rw [List.take_zero]
    exact HasherModel.HasherVal.zero hb (fun j hj => by
      have := (part_ok hpre.kMap hpre.kNw (hkm.trans hsv.2.1) (b := SP m + BitVec.ofNat 64 2240) (n := 344)
        (by omega) (by omega)).1
      exact this j hj)
  · rw [hsv.1 .rbx rfl, reg_of hm1 bx]
    exact (eval_ptr rfl 2256).trans (sp_r m 2240).symm
  · rw [hsv.1 .r12 rfl, reg_of hm1 r12]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (st.data.regs.get64 .rbx)
      (st.data.regs.get64 .r12)) = _
    rw [add16, hX.t]
    rfl
  · rw [hsv.1 .rbp rfl, reg_all hm1 kp (q := .rbp) (by simp)]
    exact hX.rbp
  · rw [hsv.1 .r15 rfl, reg_all hm1 kp (q := .r15) (by simp)]
    exact hX.r15
  · rw [hsv.1 .r13 rfl, reg_of hm1 r13]
    exact (eval_ptr rfl 912).trans (sp_r m 896).symm
  · rw [hsv.1 .r14 rfl, reg_all hm1 kp (q := .r14) (by simp)]
    exact hX.r14

end

end X86.Pilot.NewCall0SSteps2
