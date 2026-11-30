module

public import X86.Pilot.NewCall0SKit2
public import X86.Pilot.Memcpy
import all X86.Pilot.NewCall0W2
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `memcpy` in the frame, `H_msg`'s clone

`cpy_call`: a `memcpy` between two ranges of the frame (apart from the hints' header and the frame's words), from a
machine at the call whose bytes are a cut's but the stack's. `s549`: the hasher at 2240 cloned to 1216.
-/

namespace X86.Pilot.NewCall0SSteps4

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.HasherModel X86.Pilot.NewCall0W2 X86.Pilot.ADCallees

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `memcpy` of `n` bytes from `SP m + os` to `SP m + od`**, both in the frame, the destination apart from the
hints' header and the frame's words. -/
theorem cpy_call {k p' : Nat} {env : Env} (hpre : Pre m) {st st1 : MachineState} {hs : List Strm}
    (hsh : SH m i d0 hs st) {Y1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem Y1)
    (hY1 : ∀ q, Y1 q → StkY m q) (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {od os n : Nat} (hod : 120 ≤ od) (hod' : od + n + 16 ≤ 3392)
    (hos' : os + n + 16 ≤ 3392) (hn : 0 < n) (hds : od + n ≤ os ∨ os + n ≤ od)
    (hxo : ∀ o' ∈ xbO, 16 + od + n ≤ o' ∨ o' + 8 ≤ 16 + od)
    (hrdi : st1.data.regs.get64 .rdi = SP m + BitVec.ofNat 64 od)
    (hrsi : st1.data.regs.get64 .rsi = SP m + BitVec.ofNat 64 os) (hrdx : (st1.data.regs.get64 .rdx).toNat = n)
    (hspec : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) (hpc1 : Stop.Ok env k st1 (.call "memcpy" p'))
    {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + p') → rspOf st2.data = SP m → SH m i d0 hs st2 →
      bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 od) n = bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 os) n →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + od ≤ q.toNat ∧
        q.toNat < (R m).toNat + 16 + od + n ∨ (R m).toNat - 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      Kept st1.data.dmem st2.data.dmem → Eventually (stepX) Q st2) :
    Eventually (stepX) Q st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hD : (SP m + BitVec.ofNat 64 od).toNat = (R m).toNat + 16 + od := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hS : (SP m + BitVec.ofNat 64 os).toNat = (R m).toNat + 16 + os := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hzone : (Memcpy.zone st1.data).toNat = (R m).toNat - 32 := by
    unfold Memcpy.zone
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hkm : Kept m.dmem st1.data.dmem := hsh.sb.cf.kept.trans hk1
  have hdst : Memcpy.dst st1.data = SP m + BitVec.ofNat 64 od := hrdi
  have hsrc : Memcpy.src st1.data = SP m + BitVec.ofNat 64 os := hrsi
  have hlen : Memcpy.len st1.data = n := hrdx
  have hpre1 : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf1.trans (hsh.sb.cf.df.trans hpre.df)⟩
    · rw [hdst, hlen]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hdst, hlen]
      unfold NoWrap
      omega
    · rw [hsrc, hlen]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hsrc, hlen]
      unfold NoWrap
      omega
    · rw [hdst, hsrc, hlen]
      unfold Apart
      omega
    · exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · unfold NoWrap
      omega
    · rw [hdst, hlen]
      unfold Apart
      omega
    · rw [hsrc, hlen]
      unfold Apart
      omega
    · rw [hsp1, hR8]
      omega
  refine call_leaf hpc1 hspec hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hb, -, hf2, hsv⟩ := hQ
  rw [hdst, hsrc, hlen] at hb
  rw [hdst, hlen] at hf2
  have hsp : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hfn : SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + od ≤ q.toNat ∧
      q.toNat < (R m).toNat + 16 + od + n ∨ (R m).toNat - 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :=
    hf2.mono fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff (by omega), hD] at hq
        exact .inl hq
      · rw [inRange_iff (by omega), hzone] at hq
        exact .inr (by omega)
  refine cont st2 hpc2 hsp (sh_stack hpre hsh (hf1.trans hfn) (fun q hq => ?_) (hk1.trans hsv.2.1)
    (hsv.2.2.trans hdf1) hsp) hb hsv.1 hfn hsv.2.1
  rcases hq with hq | hq
  · exact hY1 q hq
  · refine ⟨by omega, by omega, by omega, fun o' ho' => ?_⟩
    have := hxo o' ho'
    have : 832 ≤ o' := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
    omega

/-- **`H_msg`'s hasher cloned** (549 to 557): the hasher at 2240 copied to 1216 (`memcpy`). -/
theorem s549 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    S549 k := by
  intro m hpre _ i d0 j st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 557)).toBitVec
  have hwf : E.WF := env0 hpre hX.xj.sh.sb.cf.kept _
  have hm : Match E S549 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.xj.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.xj.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        hX.xj.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w549_ok with kp dx si di bp sp r12 r13 r15 ra ww rg
  walk_open hp w549 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hv1 := hv_walk hpre hf1 hX.xj.hv (by decide)
  have hws1 := ws_walk hpre hX.xj.ws hf1 (by simp [tblLim])
  have hj := hX.xj.lt
  refine cpy_call (od := 1216) (os := 2240) (n := 344) hpre hX.xj.sh hf1 (fun q ⟨r, hr, h1, h2⟩ => ?_) hk1 hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) (by rw [reg_of hm1 dx]; rfl) hmc hpc1
    fun st2 hpc2 hsp hsh hb hcs hfn hk2 => .done _ ⟨hpc2, ⟨hsh, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    dsimp only at h1 h2
    refine ⟨by omega, by omega, by omega, fun o ho => ?_⟩
    have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    omega
  · exact ws_stack hpre hws1 hfn (by simp) fun q hq p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only
      omega
  · refine HasherVal.congr hv1 hfn fun j' hj' hq => ?_
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at hq
    omega
  · intro j' hj'
    rw [← hX.xj.out j' hj']
    refine List.map_congr_left fun u hu => ?_
    have hu' := List.mem_range.mp hu
    have e : (SP m + BitVec.ofNat 64 (320 + 32 * j') + BitVec.ofNat 64 u).toNat = (R m).toNat + 336 + 32 * j' + u := by
      rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)]
      omega
    rw [hfn _ fun hq => by dsimp only at hq; rw [e] at hq; omega, hf1 _ fun ⟨r, hr, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      dsimp only at h1 h2
      rw [e] at h1 h2
      omega]
  · rw [hcs .r12 rfl, reg_of hm1 r12]
    exact (eval_ptr rfl 1232).trans (sp_r m 1216).symm
  · rw [hcs .r13 rfl, reg_of hm1 r13]
    exact (eval_ptr rfl 912).trans (sp_r m 896).symm
  · rw [hcs .rbx rfl, reg_all hm1 kp (q := .rbx) (by simp)]
    exact hX.xj.rbx
  · show HVs st2.data.dmem (SP m + BitVec.ofNat 64 1216) (zB m.dmem (sT m i) ++ [])
    rw [List.append_nil]
    have hM := mapR hpre (hX.xj.sh.sb.cf.kept.trans hk1)
    have hM2 := mapR hpre ((hX.xj.sh.sb.cf.kept.trans hk1).trans hk2)
    exact HasherVal.ofBytes hv1 hb (fun u hu => by
        have := (part_ok hM.1 hM.2 (Kept.refl _) (b := SP m + BitVec.ofNat 64 2240) (n := 344)
          (by rw [sp_r, r_off hpre (by omega)]; omega) (by rw [sp_r, r_off hpre (by omega)]; omega)).1
        exact this u hu)
      (fun u hu => by
        have := (part_ok hM2.1 hM2.2 (Kept.refl _) (b := SP m + BitVec.ofNat 64 1216) (n := 344)
          (by rw [sp_r, r_off hpre (by omega)]; omega) (by rw [sp_r, r_off hpre (by omega)]; omega)).1
        exact this u hu)
  · rw [hcs .r14 rfl, reg_all hm1 kp (q := .r14) (by simp)]
    exact hX.r14
  · rw [hcs .r15 rfl, reg_of hm1 r15]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 32) = _
    rw [hX.xj.rbx, addN]
  · rw [hcs .rbp rfl, reg_of hm1 bp]
    show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1)) = _
    rw [hX.r14, addN]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide

end

end X86.Pilot.NewCall0SSteps4
