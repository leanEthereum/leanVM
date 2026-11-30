module

public import X86.Pilot.NewCall0XKit5
public import X86.Pilot.NewCall0XSteps1
import all X86.Pilot.NewCall0W5
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `push_packed` pushes

Given `push_packed` on the streams (`NewCall0XPacked.PPk`): `s1496`, a path node's push (`lx_path`); `s1504`, the next
node or the randomizer's push (`randomizer`); `s1524`, a chain value's push (`chain_starts`). The streams' counts stay
far below `2 ^ 32` (`fit_hsL`).
-/

namespace X86.Pilot.NewCall0XSteps5

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.ADCallees X86.Code.F.New_call
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit5
  X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0W5

@[expose] public section

/-! ## The streams' counts -/

theorem fit_hs0 [XHost] (d : DataMem) (T : BitVec 64) : Fit 1000 (hs0 d T) :=
  fit_push (n := 1000) (fit_push (n := 1001) (fit_nil (by decide)) _ _) _ _

theorem fit_pathP (d : DataMem) (T : BitVec 64) (l : Nat) {n k : Nat} {hs : List Strm} (h : Fit (n + k) hs) :
    Fit n (pathP d T l hs k) := fit_fold (fun _ => nm "lx_path") (fun k => [word128 d (sibA T l k)]) k h

theorem fit_chP (d : DataMem) (T : BitVec 64) (l : Nat) {n c : Nat} {hs : List Strm} (h : Fit (n + c) hs) :
    Fit n (chP d T l hs c) := fit_fold (fun _ => nm "chain_starts") (fun c => [word128 d (cvA T l c)]) c h

theorem fit_midH [XHost] (d : DataMem) (T : BitVec 64) (l : Nat) (x : BitVec 128) {n : Nat} {hs : List Strm}
    (h : Fit (n + 18) hs) : Fit n (midH d T l x hs) :=
  fit_push (fit_push (fit_pathP d T l (n := n + 1 + 1) (k := 16)
    (by rw [show n + 1 + 1 + 16 = n + 18 by omega]; exact h)) _ _) _ _

theorem fit_hsL [XHost] (d : DataMem) (T : BitVec 64) (l : Nat) : Fit 900 (hsL d T l) := by
  unfold hsL
  split
  · exact fit_mono (fit_hs0 d T) (by decide)
  · rw [layerHs_eq]
    exact fit_chP d T 0 (n := 900) (c := 58) (fit_midH d T 0 _ (n := 958) (fit_mono (fit_hs0 d T) (by decide)))

theorem pathP_succ (d : DataMem) (T : BitVec 64) (l : Nat) (hs : List Strm) (k : Nat) :
    pathP d T l hs (k + 1) = hPush (pathP d T l hs k) (nm "lx_path") [word128 d (sibA T l k)] := by
  simp only [pathP, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem chP_succ (d : DataMem) (T : BitVec 64) (l : Nat) (hs : List Strm) (c : Nat) :
    chP d T l hs (c + 1) = hPush (chP d T l hs c) (nm "chain_starts") [word128 d (cvA T l c)] := by
  simp only [chP, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem add_off (T : BitVec 64) (a b : Nat) :
    BinOp.apply .add .W64 (T + BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = T + BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_lit (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

theorem lab_lt [AllocModel] [XHost] {m : MachineData} (hx : PX m) {j : Nat} (hj : j ∈ [15, 16, 17, 18, 19, 20]) :
    (Labels.label (anonL j)).toBitVec.toNat < 2 ^ 32 := hx.lab j hj

theorem trunc_lab (x : BitVec 64) (h : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

variable [AllocModel] [XHost]

/-- **A chain value's push** (1524 to 1530). -/
theorem s1524 {k : Nat} (hp : Placed code k) (hpp : PPk) : S1524 k := by
  intro m hpre hx i d0 ⟨l, c⟩ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1530)).toBitVec
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept _
  have hm : Match E S1524 st.data := by
    have h0' : Match E (init [3392] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1524_ok with kp bx cx dx si di sp ra ww rg
  walk_open hp w1524 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hl := hX.xl.lt
  have hc := hX.lt
  refine pp_call (o := lsO l + 256 + 16 * c) hpp hpre hx h0 hX.xh.xb hX.xh.h
    (fit_chP _ _ _ (n := 1) (fit_mono (fit_midH _ _ _ _ (n := 800) (fit_mono (fit_hsL _ _ _) (by decide)))
      (by omega)))
    (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)) size19 (name19 hx.img)
    (by decide +kernel) (by decide) (by decide) (lab_lt hx (j := 19) (by simp))
    ((reg_of hm1 si).trans (trunc_lab _ (lab_lt hx (j := 19) (by simp))))
    (reg_of hm1 dx) (by simp only [lsO]; omega) ?_ hpc1 fun st2 hpc2 hB2 hH2 hcs hfk => .done _ ?_
  · refine (reg_of hm1 cx).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r15) = _
    rw [hX.r14, hX.r15, cvA, add_off, Nat.mul_zero, Nat.add_zero]
  · have e : xT m i + BitVec.ofNat 64 (lsO l + 256 + 16 * c) = cvA (xT m i) l c := rfl
    rw [e, ← chP_succ] at hH2
    exact ⟨hpc2, ⟨hB2, hH2⟩, xl_fk hX.xl hfk, hc,
      (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14),
      (hcs .r15 rfl).trans ((reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15),
      (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
      (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12),
      (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13),
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp)⟩

/-- **A path node's push** (1496 to 1504). -/
theorem s1496 {k : Nat} (hp : Placed code k) (hpp : PPk) : S1496 k := by
  intro m hpre hx i d0 ⟨l, k'⟩ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1504)).toBitVec
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept _
  have hm : Match E S1496 st.data := by
    have h0' : Match E (init [3392] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1496_ok with kp bx cx dx si di sp r15 ra ww rg
  walk_open hp w1496 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hl := hX.xl.lt
  have hk := hX.lt
  refine pp_call (o := lsO l + 16 * k') hpp hpre hx h0 hX.xh.xb hX.xh.h
    (fit_pathP _ _ _ (n := 1) (fit_mono (fit_hsL _ _ _) (by omega)))
    (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)) size20 (name20 hx.img)
    (by decide +kernel) (by decide) (by decide) (lab_lt hx (j := 20) (by simp))
    ((reg_of hm1 si).trans (trunc_lab _ (lab_lt hx (j := 20) (by simp))))
    (reg_of hm1 dx) (by simp only [lsO]; omega) ?_ hpc1 fun st2 hpc2 hB2 hH2 hcs hfk => .done _ ?_
  · refine (reg_of hm1 cx).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r15) = _
    rw [hX.r14, hX.r15, sibA, add_off, Nat.mul_zero, Nat.add_zero]
  · have e : xT m i + BitVec.ofNat 64 (lsO l + 16 * k') = sibA (xT m i) l k' := rfl
    rw [e, ← pathP_succ] at hH2
    refine ⟨hpc2, ⟨hB2, hH2⟩, xl_fk hX.xl hfk, hk,
      (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14), ?_,
      (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
      (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12),
      (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13),
      (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp)⟩
    refine (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ?_)
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r15) = _
    rw [hX.r15, add_lit]
    congr 1
    omega

/-- **The next node, or the randomizer's push** (1504 to 1496 or 1511). -/
theorem s1504 {k : Nat} (hp : Placed code k) (hpp : PPk) : S1504 k := by
  intro m hpre hx i d0 ⟨l, k'⟩ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1511)).toBitVec
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept _
  have hm : Match E S1504 st.data := by
    have h0' : Match E (init [3392] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1504_ok with kp0 bx0 sp0 mem0 rg0 kp bx cx dx si di sp ra ww rg
  have hl := hX.xl.lt
  have hk := hX.lt
  have h16 : (16 * (k' + 1)) < 2 ^ 64 := by omega
  walk_open hp w1504 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- The next node.
    have hk1 : k' + 1 < 16 := by
      refine Classical.byContradiction fun hc => hc ?_
      have e : k' = 15 := by omega
      subst e
      exfalso
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      have hr : E.regs .r15 = BitVec.ofNat 64 (16 * (15 + 1)) := hX.r15
      rw [hr] at hc1
      exact absurd hc1 (by decide)
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    refine .done _ (.inl ⟨hpc1, ⟨xb_dmem hX.xh.xb he hm1.df hsp, by rw [he]; exact hX.xh.h⟩,
      by rw [he]; exact hX.xl, hk1, (reg_all hm1 kp0 (q := .r14) (by simp)).trans hX.r14,
      (reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15,
      (reg_of hm1 bx0).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm),
      (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12, (reg_all hm1 kp0 (q := .r13) (by simp)).trans hX.r13,
      (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp⟩)
  · -- The randomizer.
    have e : k' = 15 := by
      refine Classical.byContradiction fun hc => ?_
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      have hr : E.regs .r15 = BitVec.ofNat 64 (16 * (k' + 1)) := hX.r15
      rw [hr] at hc1
      simp only [CmpOp.apply, low_W64, Bool.not_eq_eq_eq_not, Bool.not_false, beq_iff_eq] at hc1
      have := congrArg BitVec.toNat hc1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    subst e
    refine pp_call (o := lsO l + 1184) hpp hpre hx h0 hX.xh.xb hX.xh.h
      (fit_pathP _ _ _ (n := 1) (fit_mono (fit_hsL _ _ _) (by omega)))
      (frR hm1 hwf ww (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
      ((reg_of hm1 di).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)) size17 (name17 hx.img)
      (by decide +kernel) (by decide) (by decide) (lab_lt hx (j := 17) (by simp))
      ((reg_of hm1 si).trans (trunc_lab _ (lab_lt hx (j := 17) (by simp))))
      (reg_of hm1 dx) (by simp only [lsO]; omega) ?_ hpc1 fun st2 hpc2 hB2 hH2 hcs hfk => .done _ (.inr ?_)
    · refine (reg_of hm1 cx).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1184) = _
      rw [hX.r14, sibA, add_off, Nat.mul_zero, Nat.add_zero]
    · exact ⟨hpc2, ⟨hB2, hH2⟩, xl_fk hX.xl hfk,
        (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14),
        (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
        (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12),
        (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13),
        (hcs .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp)⟩

end

end X86.Pilot.NewCall0XSteps5
