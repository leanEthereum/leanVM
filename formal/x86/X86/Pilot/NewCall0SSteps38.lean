module

public import X86.Pilot.NewCall0SDig
public import X86.Pilot.NewCall0SKit21
public import X86.Pilot.NewCall0SSteps13
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the codeword's digits

`s861`: from `Enc`'s digest at 2240, the unrolled walk `w861` stores its 64 two-bit digits (big endian, `dgt`) at
2240, sums them, and on a sum of 128 copies them to 320 and stores the sum at 64 (the chains' head, 895), else drops
the streams (`drop_callS`, 1233). The walk's forms are read by `NewCall0SDig`: `dg861` the copied digits,
`sum861` the stored sum, the leaves' test by `condDg` on the walk's literal leaves.
-/

namespace X86.Pilot.NewCall0SSteps38

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.PushKit X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit3 X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SDig
  X86.Pilot.NewCall0SKit21 X86.Pilot.NewCall0SSteps13 X86.Pilot.NewCall0W3

theorem dg861 : ∀ j < 64, dgW w861.S1.mem (336 + j) = some (126 - 2 * j) := by decide +kernel

theorem sum861 : sumDg (loadSym w861.S1.mem 0 80 8) = some L861 := by decide +kernel

@[expose] public section

/-- The test's value from a leaf's condition `condDg` reads. -/
theorem cond_of [Labels] {env : Env} {b : SBool} {v : Bool} (h : condDg b = some L861) (hc : b.eval env = v) :
    (!decide ((L861.map (dv env)).sum = 128)) = v :=
  (condDg_eval h (Nat.le_of_eq L861_length)).symm.trans hc

/-- `Enc`'s digest: the first 16 bytes of the whole Keccak output. -/
theorem enL_k32 [XHost] (m : MachineData) (i l : Nat) : enL m i l = (k32 (encI m i l)).take 16 := by
  have e : ∀ x : List UInt8, k32 x = thB x ++ ((List.range 2).flatMap fun w =>
      lo8 (X86.Model.Keccak.lane (HasherModel.keccak256L x) (w + 2)).toBitVec) := fun x => by
    simp only [k32, thB, show List.range 4 = [0, 1, 2, 3] from rfl, show List.range 2 = [0, 1] from rfl,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [e, List.take_left' (by simp [thB, lo8])]
  simp only [enL, encD, thS, encI, trS, lfS, ctS, List.append_assoc]

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The codeword's digits** (861 to 895, or the streams' drop to 1233). -/
theorem s861 {k : Nat} (hp : Placed code k)
    (hdv : Spec (Labels.label X86.Code.F.Drop_5.sym) Drop5.Pre Drop5.Post) : S861 k := by
  intro m hpre hP i d0 l st hX
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, -⟩ := mapR hpre hkm
  obtain ⟨hwf, hm⟩ := ematch hpre hX.sh hX.ek (Host.addrOf (k + 1233)).toBitVec
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1233)).toBitVec
  have hb0 : E.regions[0]? = some (R m, 3392) := rfl
  -- The digest's bytes.
  have he : ∀ q < 16, (E.mem0.get? (E.base 0 + BitVec.ofNat 64 (2256 + q))).getD 0 = (enL m i l).getD q 0 :=
    fun q hq => by
      have h1 := congrArg (fun x : List UInt8 => x.getD q 0) hX.o
      simp only [X86.bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show q < 32 by omega), Option.map_some, Option.getD_some] at h1
      rw [enL_k32, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hq, ← h1,
        Env.base_eq hb0, sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
  have hsum : (L861.map (dv E)).sum = dsum (enL m i l) := sum_L861 he
  ok_split w861_ok with kp0 ax0 bx0 si0 di0 sp0 r80 r120 r130 r140 ra0 ww0 rg0 kp1 ax1 bx1 cx1 di1 sp1 r81 r121 r141
    m440 ww1 rg1
  refine walk_then hp w861 hwf (by walk_ret) hX.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- Not a codeword: the streams' drop.
    have hc := cond_of (by decide +kernel) hc1.1
    rw [hsum, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 2256, 2320)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hmR ho
    have hptr : (Sym.load 0 120 8).eval E = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96) := by
      show E.load 0 120 8 = _
      rw [L 120 (by decide)]
      unfold ptrAt
      rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine drop_callS hdv hpre hX.sh.sb hX.sh.h (hsOf_pos hX.ek.lf.ok) hf1 (by decide) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans hptr) ?_ hpc1
      fun st2 hpc2 hsb hcs _ hp2 hc2 hfb => .done _ (.inr ⟨hpc2, hsb,
        NewCall0SLemmas.lsHs_none hX.ek.lf.lt hX.ek.lf.ok hc,
        ((hcs .rbx rfl).trans ((reg_of hm1 bx0).trans hptr)).trans hp2.symm,
        fun _ => by rw [hp2, hc2]; exact hfb,
        (hcs .rbp rfl).trans ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.ek.rbp),
        (hcs .r12 rfl).trans ((reg_of hm1 r120).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
        (hcs .r13 rfl).trans ((reg_of hm1 r130).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm))⟩)
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [reg_of hm1 si0]
    show (E.load 0 128 8).toNat = _
    rw [L 128 (by decide)]
    unfold lenAt
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  · -- A codeword: the digits at 320, the sum at 64, the chains' head.
    have hc := cond_of (by decide +kernel) hc1.1
    rw [hsum, Bool.not_eq_false', decide_eq_true_eq] at hc
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (WY m [(0, 80, 88), (0, 336, 400), (0, 440, 448), (0, 2256, 2320)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hfz : SameOutside st.data.dmem st1.data.dmem
        (WZ m [(0, 80, 88), (0, 336, 400), (0, 440, 448), (0, 2256, 2320)]) := hf1.mono fun _ h => .inl h
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have W : ∀ o, o + 8 ≤ 3392 →
        word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w861.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg1]; rfl) rfl ho
    have hdg : DgAt st1.data.dmem (SP m + BitVec.ofNat 64 320) (enL m i l) := fun j hj => by
      rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, match_dg hm1 (dg861 j hj) hb0 (by omega), dv_dgt he hj]
    have hws : WordsAt st1.data.dmem (SP m) [(64, 128), (424, BitVec.ofNat 64 (4656 + 1028 * (l + 1)))] := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show word st1.data.dmem (SP m + BitVec.ofNat 64 64) = BitVec.ofNat 64 128
        rw [sp_r, W 80 (by decide)]
        apply BitVec.eq_of_toNat_eq
        rw [sumDg_eval sum861 (Nat.le_of_eq L861_length), hsum, hc]
        rfl
      · show word st1.data.dmem (SP m + BitVec.ofNat 64 424) = _
        rw [sp_r, W 440 (by decide), m440]
        exact hX.ek.r15
    refine .done _ (.inl ⟨hpc1, sh_walk hpre hX.sh hm1 hwf ww1 (by decide) hsp,
      ⟨lf_wz hpre hfz hX.ek.lf (by decide) (by decide), kf_wz hpre hfz hX.ek.kf (by decide) (by decide) (by decide),
        hc, hdg, hws, by rw [bytes_wz hpre hfz (by decide)]; exact hX.cb⟩,
      by decide, fun _ h => absurd h (Nat.not_lt_zero _), reg_of hm1 cx1⟩)

end

end X86.Pilot.NewCall0SSteps38
