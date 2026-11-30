module

public import X86.Pilot.NewCall0SKit18
public import X86.Pilot.NewCall0SKit7
import all X86.Pilot.NewCall0W2
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `sp_unused`'s `exponent_bytes`

Given `exponent_bytes`' `from_iter` contract (`FromIterGp`): `s624`, the digest's bytes 34 to 39 (at 498) mapped by
`g_pow` into the vector at frame 1216 (`fi_callS`). `fko_wz`: `FKo` as a frame.
-/

namespace X86.Pilot.NewCall0SSteps30

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit18 X86.Pilot.NewCall0W2

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- `FKo` as a frame: the return address, the header at `o`, outside the frame from 8. -/
theorem fko_wz (hpre : Pre m) {o : Nat} {d d' : DataMem} (h : FKo m o d d') :
    SameOutside d d' (WZ m [(0, 8, 16), (0, 16 + o, 16 + o + 24)]) := fun q hq => by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  simp only [WZ, WY, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_or,
    not_and, Nat.not_lt, Nat.not_le] at hq
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hq
  have e := inRange_at (R m) q
  have hq' : (q - R m).toNat = q.toNat - (R m).toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  rw [← e]
  refine h _ ?_ ?_ ?_ <;> rw [hq'] <;> omega

omit [AllocModel] in
theorem bytes_sub (d : DataMem) (a : BitVec 64) {L : List UInt8} (h : bytesOf d a 64 = L) :
    bytesOf d (a + BitVec.ofNat 64 34) 6 = (L.drop 34).take 6 := by
  rw [← h, show bytesOf d a 64 = bytesOf d a (34 + (6 + 24)) from rfl, NewCall0SBytes.bytesOf_add,
    NewCall0SBytes.bytesOf_add,
    List.drop_left' (HasherModel.bytesOf_length _ _ _), List.take_left' (HasherModel.bytesOf_length _ _ _)]

variable [XHost]

/-- **`exponent_bytes` of the unused bytes** (624 to 628). -/
theorem s624 {k : Nat} (hp : Placed code k)
    (hfi : Spec (Labels.label X86.Code.F.From_iter.sym) FromIterGp.Pre FromIterGp.Post) : S624 k := by
  intro m hpre hP i d0 _ st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hkm := hX.sh.sb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 628)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S624 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.r15, .ptr 0 272),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w624_ok with kp dx si di sp r12 r13 r15 ra ww rg
  walk_open hp w624 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  refine fi_callS (o := 1216) (s := 498) (n := 6) hfi hpre hP hX.sh (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 514).trans (sp_r m 498).symm))
    ((reg_of hm1 dx).trans ((eval_ptr rfl 520).trans (sp_r m (498 + 6)).symm)) hpc1
    fun st2 hpc2 hsh2 hV hD hcs hfk => .done _ ?_
  have hfA := fko_wz hpre hfk
  have e498 : SP m + BitVec.ofNat 64 498 = SP m + BitVec.ofNat 64 464 + BitVec.ofNat 64 34 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e498, bytes_sub _ _ hX.dg] at hV
  have R : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := fun q hq => hcs q hq
  refine ⟨hpc2, hsh2, ⟨ws_wz hpre hfA hX.fk.ws
    (by simp only [tF, List.all_cons, List.all_nil, Bool.and_true]; decide), lv_wz hpre hfA (by decide) hX.fk.lv,
    (R .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.fk.rbp),
    (R .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm))⟩, hV, hD,
    ws_wz hpre hfA hX.w32 (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    (R .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
    (R .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm))⟩

end

end X86.Pilot.NewCall0SSteps30
