module

public import X86.Pilot.GrpOrdSortKit

/-!
# `child::group_order`: the sort's head

From 33 (`At33 i`): member `i`'s entry pushed at `i` (`order` never grows: `i < n`), then 88 for `i = 0` or the
insertion's head at `j = i` (`outer`). `post33`: what both leaves past the push hold.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The head's environment: the frame, member `i`, entry `i`. -/
abbrev E33 (k : Nat) (m : MachineData) (ob : BitVec 64) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 160), (sOf m + BitVec.ofNat 64 (24 * i), 24), (ob + BitVec.ofNat 64 (24 * i), 24)]
    (fun _ => 0) (Host.addrOf (k + 45)).toBitVec

/-- The numbers of member `i` and entry `i`. -/
structure N33 (m : MachineData) (ob : BitVec 64) (i : Nat) : Prop where
  ei : (sOf m + BitVec.ofNat 64 (24 * i)).toNat = (sOf m).toNat + 24 * i
  eo : (ob + BitVec.ofNat 64 (24 * i)).toNat = ob.toNat + 24 * i
  sn : (sOf m).toNat + 24 * nOf m ≤ 2 ^ 64
  on : ob.toNat + 24 * nOf m ≤ 2 ^ 64
  fn : (B m).toNat + 160 ≤ 2 ^ 64
  fs : (B m).toNat + 160 ≤ (sOf m).toNat ∨ (sOf m).toNat + 24 * nOf m ≤ (B m).toNat
  fo : (B m).toNat + 160 ≤ ob.toNat ∨ ob.toNat + 24 * nOf m ≤ (B m).toNat
  so : ob.toNat + 24 * nOf m ≤ (sOf m).toNat ∨ (sOf m).toNat + 24 * nOf m ≤ ob.toNat

theorem N33.of {m : MachineData} (h : Pre m) {ob : BitVec 64} {d : DataMem} (hF : Fresh m.dmem d ob (24 * nOf m))
    (hn : nOf m ≠ 0) {i : Nat} (hi : i < nOf m) : N33 m ob i := by
  have sn := h.sNw
  have on := hF.1
  have fn := h.frame.2.1
  have fs := h.frame.2.2.2.1
  have fo := (ob_apart h hF hn).symm
  have so := AllocZeroed.fresh_apart hF (by omega) h.sMap (by omega) h.sNw
  unfold NoWrap at sn on fn
  unfold Apart at fs fo so
  exact ⟨toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), sn, on, fn, fs, fo, so⟩

theorem wf33 {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {i : Nat} {st : MachineState}
    (hA : At33 k m ob i st) : (E33 k m ob i st.data).WF := by
  have hn : nOf m ≠ 0 := by have := hA.lt; omega
  obtain ⟨-, hF, -, -⟩ := hA.mem.blk.nz hn
  have hk := hA.mem.cf.kept
  have hi := hA.lt
  have N := N33.of h hF hn hi
  have ei := N.ei
  have eo := N.eo
  have sn := N.sn
  have on := N.on
  have fn := N.fn
  have fs := N.fs
  have fo := N.fo
  have so := N.so
  have m1 : Mapped st.data.dmem (sOf m + BitVec.ofNat 64 (24 * i)) 24 := (h.sMap.shift (by omega)).of_kept hk
  have m2 : Mapped st.data.dmem (ob + BitVec.ofNat 64 (24 * i)) 24 := hF.2.2.1.shift (by omega)
  have n1 : NoWrap (sOf m + BitVec.ofNat 64 (24 * i)) 24 := by unfold NoWrap; rw [ei]; omega_only [sn, hi]
  have n2 : NoWrap (ob + BitVec.ofNat 64 (24 * i)) 24 := by unfold NoWrap; rw [eo]; omega_only [on, hi]
  env_with [⟨h.frame.1.of_kept hk, h.frame.2.1⟩, ⟨m1, n1⟩, ⟨m2, n2⟩] [ei, eo, sn, on, fn, fs, fo, so, hi]

theorem match33 {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {i : Nat} {st : MachineState}
    (hA : At33 k m ob i st) : Match (E33 k m ob i st.data) S33 st.data := by
  have h0 : Match (E33 k m ob i st.data) (init [160, 24, 24] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  refine ((h0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F h)).withAlias ?_).withAlias ?_
  · show reg st.data .r14 = (E33 k m ob i st.data).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (E33 k m ob i st.data).regions[1]? = some (sOf m + BitVec.ofNat 64 (24 * i), 24) from rfl),
      show BitVec.ofInt 64 0 = 0 from rfl]
    exact hA.r14.trans (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 (reg st.data .rax) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .r9)
      (BinOp.apply .mul .W64 (reg st.data .r9) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      (E33 k m ob i st.data).base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (E33 k m ob i st.data).regions[2]? = some (ob + BitVec.ofNat 64 (24 * i), 24) from rfl),
      show BitVec.ofInt 64 0 = 0 from rfl, hA.rax, hA.r9]
    exact (el_eval ob i).trans (BitVec.add_zero _).symm

/-- What `w33`'s leaves past the push hold. -/
structure P33 (m : MachineData) (ob : BitVec 64) (i : Nat) (d d' : MachineData) : Prop where
  mem : MemS m ob d'
  rsp : rspOf d' = B m + BitVec.ofNat 64 16
  e24 : word d'.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (stB m i)
  len : word d'.dmem (B m + BitVec.ofNat 64 72) = BitVec.ofNat 64 (i + 1)
  e88 : word d'.dmem (B m + BitVec.ofNat 64 88) = word d.dmem (B m + BitVec.ofNat 64 88)
  srtd : OrdAt d'.dmem ob (insAt (srt (elOf m) i) i (elOf m i)) (i + 1)
  rbx : reg d' .rbx = (elOf m i).1
  rbp : reg d' .rbp = (elOf m i).2.1
  r9 : reg d' .r9 = BitVec.ofNat 64 (i + 1)
  ks : ∀ r ∈ [Reg64.rdi, .r8, .r10, .r11, .r12, .r13, .r14], reg d' r = reg d r

theorem post33 {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {i : Nat} {st : MachineState}
    (hA : At33 k m ob i st) {S : SState} (hS : w33W S = true) {d' : MachineData}
    (hm : Match (E33 k m ob i st.data) S d') : P33 m ob i st.data d' := by
  have hn : nOf m ≠ 0 := by have := hA.lt; omega
  obtain ⟨-, hF, -, -⟩ := hA.mem.blk.nz hn
  have hi := hA.lt
  have N := N33.of h hF hn hi
  have hwf := wf33 h hA
  let E := E33 k m ob i st.data
  unfold w33W at hS
  ok_split hS with s24 s72 s20 s28 s216 hww hr hsp hbx hbp h9 hks
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨kdi, k8, k10, k11, k12, k13, k14⟩ := hks
  have hreg : ∀ q s, S.reg q = some s → reg d' q = s.eval E := fun q s hq => hm.regs q s hq
  -- the frame of the walk
  have ei := N.ei
  have eo := N.eo
  have on := N.on
  have hX' : SameOutside st.data.dmem d'.dmem (fun q => InRange (B m + BitVec.ofNat 64 16) 40 q ∨
      InRange (B m + BitVec.ofNat 64 72) 8 q ∨ InRange (ob + BitVec.ofNat 64 (24 * i)) 24 q) := by
    refine (hm.sameOutside_within hwf hww).mono fun q ⟨pr, hpr, b, sz, hb, q1, q2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ((inRange_iff ((h.frame.2.1.shift (o := 16) (n' := 40) (by decide) (by decide)))).mpr
        (by rw [toNat_add_ofNat _ _ (by have := N.fn; omega_only [this])]; dsimp only at q1 q2; omega_only [q1, q2]))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr (.inl ((inRange_iff ((h.frame.2.1.shift (o := 72) (n' := 8) (by decide) (by decide)))).mpr
        (by rw [toNat_add_ofNat _ _ (by have := N.fn; omega_only [this])]; dsimp only at q1 q2; omega_only [q1, q2])))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only at q1 q2
      rw [eo] at q1 q2
      exact .inr (.inr ((inRange_iff (by rw [eo]; omega_only [on, hi])).mpr (by rw [eo]; omega_only [q1, q2])))
  have hX : SameOutside st.data.dmem d'.dmem (SW m ob) := hX'.mono fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · rw [inRange_iff (by rw [eo]; omega_only [on, hi]), eo] at hq
      exact .inr (.inr ((inRange_iff hF.1).mpr (by omega_only [hq, hi])))
  obtain ⟨hM, hw⟩ := MemS.keep h hn hA.mem hX (fun _ h => h) hm.df (hm.kept hwf)
  have hfw : ∀ o, o + 8 ≤ 160 → word d'.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E :=
    fun o ho => hm.word hwf (r := 0) (sz := 160) (by rw [hr]; rfl) rfl ho
  have hew : ∀ o, o + 8 ≤ 24 → word d'.dmem (ob + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) =
      (loadSym S.mem 2 o 8).eval E := fun o ho => hm.word hwf (r := 2) (sz := 24) (by rw [hr]; rfl) rfl ho
  have hf0 := hA.mem.f
  have hl1 : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (sOf m + BitVec.ofNat 64 (24 * i + o)) := fun o ho => by
    rw [load_eq (r := 1) rfl (hwf.mapped 1 _ _ rfl) ho, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact memb_word h hf0 (by omega)
  have hst : stS.eval E = BitVec.ofNat 64 (stB m i) := by
    have hb : wordN st.data.dmem (sOf m + BitVec.ofNat 64 (24 * i + 16)) 1 =
        wordN m.dmem (sOf m + BitVec.ofNat 64 (24 * i + 16)) 1 := wordN_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact memb h hf0 (by omega)
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply (.zext .W8) .W32 (E.load 1 16 1)).toNat = _
    rw [zext8, load_eqN (r := 1) rfl (hwf.mapped 1 _ _ rfl) (by decide), BitVec.add_assoc, ← BitVec.ofNat_add, hb,
      BitVec.toNat_ofNat]
    unfold stB
    omega
  refine ⟨hM, (hreg _ _ hsp).trans (eval_ptr rfl 16), (hfw 24 (by decide)).trans (by rw [s24]; exact hst),
    (hfw 72 (by decide)).trans ?_,
    hw 88 (by decide) (by decide), fun q hq => ?_, (hreg _ _ hbx).trans (hl1 0 (by decide)),
    (hreg _ _ hbp).trans (hl1 8 (by decide)), (hreg _ _ h9).trans ?_, fun r hr' => ?_⟩
  · rw [s72]
    show BinOp.apply .add .W64 (reg st.data .r9) (BitVec.ofNat 64 1) = _
    rw [hA.r9]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  · have hE : ∀ o, o + 8 ≤ 24 → word d'.dmem (ob + BitVec.ofNat 64 (24 * i + o)) = (loadSym S.mem 2 o 8).eval E :=
      fun o ho => by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact hew o ho
    by_cases hqi : q = i
    · subst hqi
      rw [insAt_eq]
      refine ⟨(hE 0 (by decide)).trans (by rw [s20]; exact hl1 0 (by decide)),
        (hE 8 (by decide)).trans (by rw [s28]; exact hl1 8 (by decide)), (hE 16 (by decide)).trans ?_⟩
      rw [s216]
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (reg st.data .r8) (stS.eval E)) (BitVec.ofNat 64 1) = _
      rw [hA.r8, hst]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
      rfl
    · have hq' : q < i := by omega
      rw [insAt_lt _ hq']
      have hk : ∀ o, o + 8 ≤ 24 → word d'.dmem (ob + BitVec.ofNat 64 (24 * q + o)) =
          word st.data.dmem (ob + BitVec.ofNat 64 (24 * q + o)) := fun o ho => hX'.word fun j hj hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have e : (ob + BitVec.ofNat 64 (24 * q + o + j)).toNat = ob.toNat + (24 * q + o + j) :=
          toNat_add_ofNat _ _ (by omega_only [on, hi, hq', ho, hj])
        rcases hx with hx | hx | hx
        · have := ob_apart h hF hn
          unfold Apart at this
          rw [inRange_iff ((h.frame.2.1.shift (o := 16) (n' := 40) (by decide) (by decide))), e,
            toNat_add_ofNat _ _ (by have := N.fn; omega_only [this])] at hx
          omega_only [hx, this, hi, hq', ho, hj]
        · have := ob_apart h hF hn
          unfold Apart at this
          rw [inRange_iff ((h.frame.2.1.shift (o := 72) (n' := 8) (by decide) (by decide))), e,
            toNat_add_ofNat _ _ (by have := N.fn; omega_only [this])] at hx
          omega_only [hx, this, hi, hq', ho, hj]
        · rw [inRange_iff (by rw [eo]; omega_only [on, hi]), e, eo] at hx
          omega_only [hx, hq', ho, hj]
      obtain ⟨a0, a8, a16⟩ := hA.srtd q hq'
      exact ⟨(hk 0 (by decide)).trans a0, (hk 8 (by decide)).trans a8, (hk 16 (by decide)).trans a16⟩
  · show BinOp.apply .add .W64 (reg st.data .r9) (BitVec.ofNat 64 1) = _
    rw [hA.r9]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm.regs _ _ kdi
    · exact hm.regs _ _ k8
    · exact hm.regs _ _ k10
    · exact hm.regs _ _ k11
    · exact hm.regs _ _ k12
    · exact hm.regs _ _ k13
    · exact hm.regs _ _ k14

omit [AllocModel] [XHostV] in
theorem sub_one {i : Nat} (h : 1 ≤ i) : BitVec.ofNat 64 i - 1 = BitVec.ofNat 64 (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [BitVec.ofNat_add, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_sub_cancel]
  rfl

omit [AllocModel] [XHostV] in
theorem ofNat_inj64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **The sort's head**: member `i` pushed, then 88 (`i = 0`) or the insertion's head. -/
theorem outer {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {ob : BitVec 64} {i : Nat}
    {st : MachineState} (hA : At33 k m ob i st) :
    Eventually (stepX) (fun st' => At88 k m ob i st' ∨ At64 k m ob i i st') st := by
  have hwf := wf33 h hA
  have hm := match33 h hA
  have hi := hA.lt
  have hn24 := h.n24
  have hil : i < 2 ^ 64 := by omega_only [hi, hn24]
  ok_split w33_ok with o0 k0 o1 a1 c1
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at k0
  refine walk_then hp w33 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), fun st1 ⟨_, hc1, _⟩ => ?_, trivial⟩
  · have P := post33 h hA o0 hm1
    have h0 : i = 0 := by
      have e := (X86.Pilot.FromElemUsize.zero_test .r9 true hc1.1).mp rfl
      have e' : BitVec.ofNat 64 i = BitVec.ofNat 64 0 := hA.r9.symm.trans e
      exact ofNat_inj64 hil (by decide) e'
    subst h0
    have hk := P.ks
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
    obtain ⟨kdi, k8, k10, k11, k12, k13, k14⟩ := hk
    exact ⟨hpc1, hi, P.rsp, (hm1.regs _ _ k0).trans hA.rax, kdi.trans hA.rdi, k8.trans hA.r8, P.r9,
      k10.trans hA.r10, k11.trans hA.r11, k12.trans hA.r12, k13.trans hA.r13, k14.trans hA.r14, P.e24,
      P.e88.trans hA.e88, P.len, P.mem, P.srtd⟩
  · have P := post33 h hA o1 hm1
    have h0 : i ≠ 0 := by
      intro e
      have e' : (Sym.reg .r9).eval (E33 k m ob i st.data) = 0 := hA.r9.trans (by rw [e]; rfl)
      exact absurd ((X86.Pilot.FromElemUsize.zero_test .r9 false hc1.1).mpr e') (by decide)
    have hk := P.ks
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
    obtain ⟨kdi, k8, k10, k11, k12, k13, k14⟩ := hk
    have hwf' := hwf
    refine ⟨hpc1, hi, by omega, Nat.le_refl _, P.rsp, (hm1.regs _ _ a1).trans ?_, P.rbx, P.rbp,
      (hm1.regs _ _ c1).trans hA.r11, kdi.trans hA.rdi, k8.trans hA.r8, P.r9, k10.trans hA.r10, k11.trans hA.r11,
      k12.trans hA.r12, k13.trans (hA.r13.trans (sub_one (by omega))), k14.trans hA.r14, P.e24, P.e88.trans hA.e88,
      P.len, P.mem, P.srtd, rfl⟩
    show (E33 k m ob i st.data).load 0 64 8 = ob
    rw [load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) (by decide)]
    exact hA.mem.vec (64, ob) (by simp)
  · exfalso
    have e := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_false', beq_iff_eq] at e
    have e' : BitVec.ofNat 64 i = BitVec.ofNat 64 (nOf m) := hA.r9.symm.trans (e.trans hA.rdi)
    exact absurd (ofNat_inj64 hil (by omega_only [hn24]) e') (by omega)

end

end

end X86.Pilot.GrpOrd
