module

public import X86.Pilot.NewCall0SS42b
public import X86.Pilot.NewCall0SKit11
public import X86.Pilot.NewCall0SKit7
public import X86.Pilot.NewCall0SKit9
public import X86.Pilot.NewCall0XKit22
public import X86.Pilot.NewCall0XKit21
public import X86.Pilot.NewCall0XSteps5

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's head, part 3

`h501`: the signature's index checked against the signatures' length (the panic refuted, `PS.jLt`), the tuple, the
message's address at 24, the empty hints' header at 96, then `push_packed("sp_rand")` of the randomizer (520).
`s42`: the head's six walks.
-/

namespace X86.Pilot.NewCall0SS42c

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2
  X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit21 X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0XW42
  X86.Pilot.NewCall0XS42a X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit9 X86.Pilot.NewCall0SW42
  X86.Pilot.NewCall0SS42a X86.Pilot.NewCall0SS42b

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **501 to 520**: the signature's index checked, the tuple, the empty hints, `push_packed("sp_rand")`. -/
theorem h501 {k : Nat} (hp : Placed code k) (hpp : 0 < size → PPk) (hpre : Pre m) (hP : PS m) {st : MachineState}
    (hY : Z501 k m i d0 st) : Eventually (stepX) (X520 k m i d0) st := by
  have hB := hY.sb
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have h0 : M0 m i d0 := ⟨hB.rng.2, hB.m0⟩
  have hro := hP.rsR
  have hl := hP.jLt i hB.rng.1 hB.rng.2
  let E := Env.ofMachine st.data [(R m, 3392), (rsV m, 24)] (fun _ => 0) (Host.addrOf (k + 520)).toBitVec
  have hwf : E.WF := env_ro hpre hkm hro _ _
  have hm : Match E (J 24 (.reg .rcx)) st.data := match_J hpre hB.rsp hY.rcx
  have hw : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (rsV m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl (hro.1.of_kept hkm) ho, ro_word hpre hro hB.fr h0 ho]
  have hlen : E.load 1 16 8 = BitVec.ofNat 64 (lenAt m.dmem (rsV m)) := (hw 16 (by decide)).trans (toN _)
  have hll : lenAt m.dmem (rsV m) < 2 ^ 64 := BitVec.isLt _
  have hsj : (sJ m i).toNat < 2 ^ 64 := BitVec.isLt _
  have hmul : BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 7804) =
      BitVec.ofNat 64 (7804 * (sJ m i).toNat) := by
    rw [hY.rax, toN (sJ m i), mulN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsj, Nat.mul_comm]
  have hptr : E.load 1 8 8 = ptrAt m.dmem (rsV m) := hw 8 (by decide)
  have htup : tupS.eval E = sT m i := by
    show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .rax)
      (BitVec.ofNat 64 7804)) = _
    rw [hptr, hmul]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  ok_split w501_ok with bx bp r12 kp r14 r15 cx dx si di sp ra m40 m112 m128 ww rg
  walk_open hp w501 hwf hY.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, and_true] at hc1
    change (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rax) (E.load 1 16 8))) = true at hc1
    rw [hY.rax, toN (sJ m i), hlen, ult_ofNat hsj hll] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · have hl' : ∀ q ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 40, 48), (0, 112, 136)],
        q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 := fun q hq => by
      have := List.all_eq_true.mp (show xbLim [(0, 8, 16), (0, 40, 48), (0, 112, 136)] = true by decide) q hq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 40, 48), (0, 112, 136)]) :=
      frR hm1 hwf ww (r := 0) rfl (by decide)
    have hsb : SB m i d0 (vst st st1) :=
      sb_move (st' := vst st st1) hpre hB hf1
        (fun q ⟨p, hp, h1, h2⟩ => .inl (r_in_Z hpre (by omega) (by have := (hl' p hp).2.1; omega)))
        (fun q ⟨p, hp, h1, h2⟩ o ho => by have := (hl' p hp).2.2 o ho; omega) (hB.kp.trans (hm1.kept hwf)) hm1.df
        hB.rsp fun q _ => congrFun (live_walk hpre hf1 (by decide)) q
    have W : ∀ o, o + 8 ≤ 3392 →
        word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w501.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho
    have hH : HAt d0 (vst st st1).data.dmem (SP m + BitVec.ofNat 64 96) [] := by
      refine NewCall0XKit22.hat_nil ?_ ?_
      · unfold capAt
        rw [sp_r]
        show (word st1.data.dmem (R m + BitVec.ofNat 64 112)).toNat = 0
        rw [W 112 (by decide), m112]
        rfl
      · unfold lenAt
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
        show (word st1.data.dmem (R m + BitVec.ofNat 64 128)).toNat = 0
        rw [W 128 (by decide), m128]
        rfl
    have hlab := hP.lab 21 (by simp)
    have hrcx : reg st1.data .rcx = sT m i + BitVec.ofNat 64 4704 := by
      refine (reg_of hm1 cx).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4704) (tupS.eval E) = _
      rw [htup]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    refine NewCall0SKit11.pp_callS (hpp hP.sz) hpre hP (st := vst st st1) (st1 := st1) ⟨hsb, hH⟩
      (fit_nil (by decide)) (fun _ _ => rfl) (Kept.refl _) rfl ((reg_of hm1 sp).trans (eval_ptr rfl 8))
      ((reg_of hm1 di).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) sizeS21
      (nameS 21 "sp_rand" (by simp) hP.img) (by decide +kernel) (by decide) (by decide) hlab
      ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ hlab)) (reg_of hm1 dx) (by decide) hrcx hpc1
      fun st2 hpc2 hsh2 hcs hfk => .done _ ⟨hpc2, hsh2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hfA := fks_wz hpre hfk
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      show word st2.data.dmem (SP m + BitVec.ofNat 64 24) = tO m i 32
      rw [word_wz hpre hfA (o := 24) (by decide), sp_r]
      show word st1.data.dmem (R m + BitVec.ofNat 64 40) = _
      rw [W 40 (by decide), m40]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (tupS.eval E) = _
      rw [htup]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · have e1 : st2.data.regs.get64 .rbx = E.load 1 8 8 := (hcs .rbx rfl).trans (reg_of hm1 bx)
      have e2 : st2.data.regs.get64 .r12 =
          BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 7804) :=
        (hcs .r12 rfl).trans (reg_of hm1 r12)
      rw [e1, e2, hptr, hmul]
      rfl
    · exact (hcs .rbp rfl).trans ((reg_of hm1 bp).trans htup)
    · refine (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ?_)
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4704) (tupS.eval E) = _
      rw [htup]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · exact (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hY.r13)
    · exact (hcs .r14 rfl).trans (reg_of hm1 r14)

/-- **The head** (42 to 520). -/
theorem s42 {k : Nat} (hp : Placed code k) (hpp : 0 < size → PPk) : NewCall0SComp.S42 k := by
  intro m hpre hx hP i st hi hH
  refine Eventually.bind (h42S hp hpre hx hi hH) fun st1 h1 => ?_
  refine Eventually.bind (h123S hp hpre hx hi h1) fun st2 h2 => ?_
  refine Eventually.bind (h492 hp hpre hP h2) fun st3 h3 => ?_
  refine Eventually.bind (h495 hp hpre hP h3) fun st4 h4 => ?_
  refine Eventually.bind (h499 hp hpre hP h4) fun st5 h5 => ?_
  exact h501 hp hpp hpre hP h5

end

end X86.Pilot.NewCall0SS42c
