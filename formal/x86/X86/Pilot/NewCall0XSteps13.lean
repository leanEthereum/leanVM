module

public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XKit14
public import X86.Pilot.NewCall0XSteps1
import all X86.Pilot.NewCall0W0

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's bottom digest

`s204`: `message_digest(pp, 0, index, randomizer, message)` of layer 0 into frame 2240 (`dgB`).
-/

namespace X86.Pilot.NewCall0XSteps13

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XKit14 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0W0

@[expose] public section

variable [AllocModel] [XHost]

/-- **The bottom digest** (204 to 212). -/
theorem s204 {k : Nat} (hp : Placed code k)
    (hmd : Spec (Labels.label X86.Code.F.Wots_message_digest.sym) WotsMessageDigest.Pre WotsMessageDigest.Post) :
    S204 k := by
  intro m hpre hx i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, -, g5, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.xh.xb
  have hi := hB.rng
  obtain ⟨tM, tN, tZ, -, -⟩ := hx.tM i hi.1 hi.2
  have tN' := tN
  unfold NoWrap at tN'
  unfold Apart at tZ
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 212)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E NewCall0W0.S204 st.data := by
    have h0' : Match E (init [3392] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w204_ok with kp bx cx dx si di sp r8 r9 ra a16 ww rg
  walk_open hp w204 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans (hB.kp.trans hk1)
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq => by
    rcases hq with hq | ⟨p, hp, h1, h2⟩
    · exact hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
  have hml : word st1.data.dmem (R m + BitVec.ofNat 64 16) = BitVec.ofNat 64 32 := by
    rw [hm1.word hwf (r := 0) (o := 16) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), a16]
    rfl
  have hx32 : (xT m i + BitVec.ofNat 64 32).toNat = (xT m i).toNat + 32 := toNat_add_ofNat _ _ (by omega_only [tN'])
  have he32 : idxN m.dmem (xT m i) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 (idxN m.dmem (xT m i)) := by
    refine (reg_of hm1 cx).trans ?_
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rbp) = _
    rw [hX.rbp]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le he32 (by decide)), Nat.mod_eq_of_lt he32,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le he32 (by decide))]
  have hr8 : reg st1.data .r8 = xT m i + BitVec.ofNat 64 1248 := by
    refine (reg_of hm1 r8).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1248) = _
    rw [hX.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hmsg : bytesOf st1.data.dmem (xT m i + BitVec.ofNat 64 32) 32 = msgB m.dmem (xT m i) := by
    unfold msgB bytesOf
    refine List.map_congr_left fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      tup_st hpre hx hi hfr1 h0 (by have := List.mem_range.mp hj; omega_only [this])]
  refine md_call hmd hpre hx h0 hB hX.xh.h hf1 (by decide) (by decide) hk1 hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (oo := 2240) (ord := 1248) (n := 32) (by decide) (by decide)
    (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
    ((reg_of hm1 si).trans hX.r15) hr8 ((reg_of hm1 r9).trans hX.r13) hml (by decide)
    ((part_ok tM tN hkm1 (by rw [hx32]; omega_only []) (by rw [hx32]; omega_only [])).1)
    (by rw [hx32]; omega_only [tN'])
    (by rw [hx32]; omega_only [tZ, g0, g2, g3, hK]) hpc1 fun st2 hpc2 hB2 H2 hcs hkf hb2 => ?_
  refine .done _ ⟨hpc2, ⟨hB2, H2⟩, fun p hp' => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hX.ws p hp']
    refine word_congr fun j hj => ?_
    have hp1 : p.1 = 16 ∨ p.1 = 24 := by
      simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> simp
    rw [sp_add]
    refine (hkf _ (by omega) (by omega) (by omega)).trans (hf1 _ ?_)
    rintro ⟨q, hq, q1, q2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rw [r_off hpre (by omega)] at q1 q2
    dsimp only at q1 q2
    omega
  · rw [hb2, show reg st1.data .rdx = BitVec.ofNat 64 0 from reg_of hm1 dx, hrcx, hmsg]
    rfl
  · exact (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13)
  · exact (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14)
  · exact (hcs .r15 rfl).trans ((reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15)
  · exact (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm))

end

end X86.Pilot.NewCall0XSteps13
