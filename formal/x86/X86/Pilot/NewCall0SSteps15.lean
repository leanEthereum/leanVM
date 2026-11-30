module

public import X86.Pilot.NewCall0SKit9
public import X86.Pilot.NewCall0SSteps12
public import X86.Pilot.NewCall0XSteps5
import all X86.Pilot.NewCall0W2
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a FORS node's push

Given `Hints::push` on the streams with liveness (`STHLv.PH 328`, from a nonempty registry): `s704`, the children
stored in the fresh block, the vector `[block, 2, 2]` at 2240, pushed as stream `sp_fors_nodes`'s entry (`ph_callS`).
-/

namespace X86.Pilot.NewCall0SSteps15

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit8 X86.Pilot.NewCall0SKit9 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7
  X86.Pilot.NewCall0SSteps12 X86.Pilot.NewCall0W2

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] [XHost] in
/-- The children's words as the push's entry. -/
theorem kids_es {d d' : DataMem} {c z : Nat} (hM : Mapped d (SP m + BitVec.ofNat 64 320) 32)
    (hch : bytesOf d (SP m + BitVec.ofNat 64 320) 32 = (fch m i c z).1 ++ (fch m i c z).2) {p : BitVec 64}
    (h0 : word d' (p + BitVec.ofNat 64 0) = word d (SP m + BitVec.ofNat 64 320))
    (h8 : word d' (p + BitVec.ofNat 64 8) = word d (SP m + BitVec.ofNat 64 328))
    (h16 : word d' (p + BitVec.ofNat 64 16) = word d (SP m + BitVec.ofNat 64 336))
    (h24 : word d' (p + BitVec.ofNat 64 24) = word d (SP m + BitVec.ofNat 64 344)) :
    [word128 d' (p + BitVec.ofNat 64 0), word128 d' (p + BitVec.ofNat 64 16)] =
      [v16 (fch m i c z).1, v16 (fch m i c z).2] := by
  have hl := fkids_len (d := m.dmem) (T := sT m i) (c := c) (z := z - 1) (fcur_length m.dmem (sT m i) c (z - 1))
  rw [bytes32 hM, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
    ← BitVec.ofNat_add] at hch
  obtain ⟨e1, e2⟩ := List.append_inj hch.symm (by rw [fch, hl.1]; simp [lo8])
  have a8 : p + BitVec.ofNat 64 0 + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have a24 : p + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e1, e2, v16_lo8, v16_lo8, word128, word128, a8, a24, h0, h8, h16, h24]

/-- **A FORS node's push** (704 to 720). -/
theorem s704 {k : Nat} (hp : Placed code k) (hph : 0 < size → STHLv.PH 328) : S704 k := by
  intro m hpre hP i d0 ⟨c, z⟩ st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hc24 := hX.fz.ft.lt
  have hz1 := hX.fz.lo
  have hz10 := hX.fz.hi
  have hb := hX.blk
  obtain ⟨hp0, fb⟩ := hb
  have hmR0 : Mapped d0 (R m) 3392 :=
    (part_ok (z_d0 hpre hX.sh.sb) hpre.kNw (Kept.refl _) (b := R m) (n := 3392) (by omega) (by omega)).1
  have aRB : Apart (R m) 3392 (st.data.regs.get64 .rax) 32 := by
    have := apart_fresh fb.pos (by decide) fb.nw fb.fresh hmR0
    unfold Apart at this ⊢
    omega
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rax, 32)] (fun _ => 0)
    (Host.addrOf (k + 720)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, ⟨fb.map, fb.nw⟩, trivial⟩ (List.pairwise_pair.mpr aRB)
  have hal : (Sym.reg .rax).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [Env.base_eq (b := st.data.regs.get64 .rax) (n := 32) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    rfl
  have hm : Match E S704 st.data := by
    have h0 : Match E (init [3392, 32] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      hal
  obtain ⟨N, hN, hN0, hNl⟩ : ∃ N, st.data.regs.get64 .rax = BitVec.ofNat 64 N ∧ N ≠ 0 ∧ N < 2 ^ 64 :=
    ⟨(st.data.regs.get64 .rax).toNat, by simp, fun h => hp0 (BitVec.eq_of_toNat_eq (by simp [h])), BitVec.isLt _⟩
  ok_split w704_ok with cs0 kp0 sp0 mem0 rg0 kp bx cx dx si di sp ra l72 l64 l56 b24 b16 b8 b0 ww rg
  walk_open hp w704 hwf hX.pc hm [hN] [hN0, hNl] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem fun q =>
      WY m ([(0, 8, 16), (0, 2256, 2280), (1, 0, 32)].filter fun p => p.1 == 0) q ∨
        InRange (st.data.regs.get64 .rax) 32 q :=
    fr2 hm1 hwf ww (by decide) fb.nw
  let stv : MachineState := { st with data := { st.data with dmem := st1.data.dmem } }
  obtain ⟨hshv, hbv, hsepv, -⟩ := sh_blk (st' := stv) hpre hX.sh ⟨hp0, fb⟩ hX.sep hf (fun q hq => by
    rcases hq with hq | hq
    · exact .inl (stk_wy hpre (by decide) (by decide) hq)
    · exact .inr hq) (hm1.kept hwf) rfl hX.sh.sb.rsp
  have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w704.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho
  have Wb : ∀ o, o + 8 ≤ 32 →
      word st1.data.dmem (st.data.regs.get64 .rax + BitVec.ofNat 64 o) = (loadSym w704.S1.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (o := o) (sz := 32) (by rw [rg]; rfl) rfl ho
  have w56 := W 2256 (by decide)
  have w64 := W 2264 (by decide)
  have w72 := W 2272 (by decide)
  rw [l56] at w56
  rw [l64] at w64
  rw [l72] at w72
  have wb0 := Wb 0 (by decide)
  have wb8 := Wb 8 (by decide)
  have wb16 := Wb 16 (by decide)
  have wb24 := Wb 24 (by decide)
  rw [b0] at wb0
  rw [b8] at wb8
  rw [b16] at wb16
  rw [b24] at wb24
  have e2240 : ∀ o, SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (2256 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hv0 : Mapped d0 (SP m + BitVec.ofNat 64 2240) 24 := by
    rw [sp_r]
    exact mapped_shift hmR0 (by decide)
  have hV := vat2 hbv hv0 (by rw [sp_r]; exact w56) (by rw [e2240]; exact w64) (by rw [e2240]; exact w72)
  have hcap : capAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = 2 := by unfold capAt; rw [sp_r, w56]; rfl
  have hptr : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = st.data.regs.get64 .rax := by
    unfold ptrAt; rw [e2240]; exact w64
  have hD : DSep st1.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 2240)
      (hsNode m.dmem (sT m i) c (z - 1) (hsF m.dmem (sT m i) c)) := fun x hx hne _ => by
    rw [hptr, hcap]
    exact hsepv x hx hne
  -- The children's words: in RBP, R15, R13, RBX at 704 and at 320.
  have hw := hX.w
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.cons.injEq,
    Nat.reduceMul, Nat.reduceAdd, and_true] at hw
  obtain ⟨w0, w1, w2, w3⟩ := hw
  have hM320 : Mapped st.data.dmem (SP m + BitVec.ofNat 64 320) 32 := by
    rw [sp_r]
    exact mapped_shift hmR (by decide)
  have hes := kids_es (d' := st1.data.dmem) hM320 hX.ch (p := st.data.regs.get64 .rax)
    (wb0.trans w0) (wb8.trans w1) (wb16.trans w2) (wb24.trans w3)
  rw [hes] at hV
  have hlab := hP.lab 4 (by simp)
  refine ph_callS (hph hP.sz) hpre hP hshv (fit_node m.dmem (sT m i) hc24 hz10) (by decide) (by decide) hV hD
    (st1 := st1) (fun _ _ => rfl) (Kept.refl _) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) sizeS4
    (nameS 4 "sp_fors_nodes" (by simp) hP.img)
    (by decide +kernel) (by decide) (by decide) hlab
    ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ hlab)) (reg_of hm1 dx)
    ((reg_of hm1 cx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) hpc1
    fun st2 hpc2 hsh2 hcs hfk _ _ => .done _ ?_
  have eN : hsNode m.dmem (sT m i) c z (hsF m.dmem (sT m i) c) = hPush (hsNode m.dmem (sT m i) c (z - 1)
      (hsF m.dmem (sT m i) c)) (nm "sp_fors_nodes") [v16 (fch m i c z).1, v16 (fch m i c z).2] := by
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    rw [hsNode_succ]
    simp only [fch, Nat.add_sub_cancel]
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 2256, 2280), (0, 112, 136)]) :=
    (hf.trans (fks_wz hpre hfk)).mono fun q hq => by
      rcases hq with (hq | hq) | hq
      · exact wz_of_wy (by decide) hq
      · rw [inRange_iff fb.nw] at hq
        unfold Apart at aRB
        exact .inr (by omega)
      · rcases hq with hq | hq
        · exact wz_of_wy (by decide) hq
        · exact .inr hq
  refine ⟨hpc2, by rw [eN]; exact hsh2, ⟨ftm_wz hpre hfA hX.fz.ft (by decide) (by decide) (by decide) (by decide),
    hX.fz.lo, hX.fz.hi, ws_wz hpre hfA hX.fz.ws
      (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.fz.r14),
    (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.fz.r12)⟩,
    by rw [bytes_wz hpre hfA (by decide)]; exact hX.ch,
    (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))⟩

end

end X86.Pilot.NewCall0SSteps15
