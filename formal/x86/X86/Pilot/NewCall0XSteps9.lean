module

public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XSteps1
public import X86.Code.F.Hash_th_2

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's path node

`s1367`: at level `lv`, the node below copied to frame 592, the select on bit `lv - 1` of the leaf index (`w1367a`,
then `w1367b` or `w1367c`), the node and the sibling in order at 2256, the tweak `(3, lv, index >> lv)` at 480, `th`
into frame 378: the node at level `lv` (`nodeB`, `curB_succ`).
-/

namespace X86.Pilot.NewCall0XSteps9

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit10
  X86.Pilot.NewCall0XKit11 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XW1367

@[expose] public section

variable [AllocModel] [XHost]

/-- **Level `lv`'s node** (1367 to 1393). -/
theorem s1367 {k : Nat} (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_2.sym) XmssTh.Pre XmssTh.Post) : S1367 k := by
  intro m hpre hx i d0 lv st h0 hX
  obtain ⟨g0, -, g2, g3, -, g5, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.xh.xb
  obtain ⟨-, hnR⟩ := mapR hpre hB.cf.kept
  have hlo := hX.lo
  have hhi := hX.hi
  have hi := hB.rng
  obtain ⟨tM, tN, tZ, -, -⟩ := hx.tM i hi.1 hi.2
  have tN' := tN
  unfold NoWrap at tN'
  unfold Apart at tZ
  have he32 : idxN m.dmem (xT m i) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1393)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E S1367a st.data := by
    have h0' : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rdi, .ptr 0 394),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm,
        (hX.rdi.trans (sp_r m 378)).trans (eval_ptr rfl 394).symm, hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1367a_ok with kpa axa cxa dia spa r12a r13a cpa wwa rga
  walk_open hp w1367a hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hfa := frR hm1 hwf wwa (r := 0) rfl (by decide)
  have hka : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hc : cB.eval E = decide ((idxN m.dmem (xT m i) >>> (lv - 1)) % 2 = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (st.data.regs.get64 .rbx)
        (BitVec.ofNat 64 18446744073709551615)))) (st.data.regs.get64 .r15)) (BitVec.ofNat 64 0) = _
    rw [hX.rbx, hX.r15]
    exact cB_eval lv _ hlo hhi he32
  have hrbx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 lv :=
    (reg_all hm1 kpa (q := .rbx) (by simp)).trans hX.rbx
  have hr15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (idxN m.dmem (xT m i)) :=
    (reg_all hm1 kpa (q := .r15) (by simp)).trans hX.r15
  have hr14 : st1.data.regs.get64 .r14 = sibA (xT m i) 0 (lv - 1) :=
    (reg_all hm1 kpa (q := .r14) (by simp)).trans hX.r14
  have hrbp : st1.data.regs.get64 .rbp = xT m i + BitVec.ofNat 64 16 :=
    (reg_all hm1 kpa (q := .rbp) (by simp)).trans hX.rbp
  -- The node below, copied to 592.
  have hcur1 : bytesOf st1.data.dmem (R m + BitVec.ofNat 64 592) 16 = curB m i (lv - 1) := by
    rw [bytes_copyR hm1 cpa rfl (by decide) rfl, ← hX.cur, sp_r]
    rfl
  -- The sibling, as at the entry.
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans (hB.kp.trans hka)
  obtain ⟨hmR1, -⟩ := mapR hpre hkm1
  have hsib : sibA (xT m i) 0 (lv - 1) = xT m i + BitVec.ofNat 64 (64 + 16 * (lv - 1)) := by
    simp only [sibA, lsO, Nat.mul_zero, Nat.add_zero]
  have hsN : (xT m i + BitVec.ofNat 64 (64 + 16 * (lv - 1))).toNat = (xT m i).toNat + (64 + 16 * (lv - 1)) :=
    toNat_add_ofNat _ _ (by omega_only [tN', hhi])
  have hmS : Mapped st1.data.dmem (sibA (xT m i) 0 (lv - 1)) 16 ∧ NoWrap (sibA (xT m i) 0 (lv - 1)) 16 := by
    rw [hsib]
    exact part_ok tM tN hkm1 (by rw [hsN]; omega_only []) (by rw [hsN]; omega_only [hhi])
  have aRS : Apart (R m) 3392 (sibA (xT m i) 0 (lv - 1)) 16 := by
    unfold Apart
    rw [hsib, hsN]
    omega_only [tZ, g0, g2, g3, hK, hhi]
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hfa).mono fun q hq => by
    rcases hq with hq | ⟨p, hp, h1, h2⟩
    · exact hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
  have hsib1 : bytesOf st1.data.dmem (sibA (xT m i) 0 (lv - 1) + BitVec.ofNat 64 0) 16 =
      bytesOf m.dmem (sibA (xT m i) 0 (lv - 1)) 16 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    unfold bytesOf
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [hsib, BitVec.add_assoc, ← BitVec.ofNat_add, tup_st hpre hx hi hfr1 h0 (by omega_only [hhi, hj'])]
  let E2 := Env.ofMachine st1.data [(R m, 3392), (sibA (xT m i) 0 (lv - 1), 16)] (fun _ => 0)
    (Host.addrOf (k + 1393)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmR1, hnR⟩, hmS, trivial⟩ (List.pairwise_pair.mpr aRS)
  have hM2 : ∀ {a c : Sym}, st1.data.regs.get64 .rax = a.eval E2 → st1.data.regs.get64 .rcx = c.eval E2 →
      Match E2 (S1378 a c) st1.data := fun {a c} ha hc' => by
    have h0' : Match E2 (init [3392, 16] [(.rax, a), (.rcx, c), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247),
        (.rdi, .ptr 0 394), (.rsp, .ptr 0 16)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨ha, hc', (reg_of hm1 r12a).trans (eval_ptr rfl 1232),
        (reg_of hm1 r13a).trans (eval_ptr rfl 1247), (reg_of hm1 dia).trans (eval_ptr rfl 394),
        (reg_of hm1 spa).trans (eval_ptr rfl 16), trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  -- From the call of `th` to 1393.
  have key : ∀ (S : SState) (st2 : MachineState), Match E2 S st2.data → NewCall0XW1367.callOk S = true →
      bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 2240) 32 =
        (if (idxN m.dmem (xT m i) >>> (lv - 1)) % 2 = 0 then
          curB m i (lv - 1) ++ bytesOf m.dmem (sibA (xT m i) 0 (lv - 1)) 16
        else bytesOf m.dmem (sibA (xT m i) 0 (lv - 1)) 16 ++ curB m i (lv - 1)) →
      Stop.Ok E2 k st2 (.call X86.Code.F.Hash_th_2.sym 1393) →
      Eventually (stepX) (X1393 k m i d0 lv) st2 := by
    intro S st2 hm2 hcall hpay hpc2
    unfold NewCall0XW1367.callOk at hcall
    ok_split hcall with kp2 cx2 dx2 si2 di2 sp2 r82 r122 r132 w0 w1 w2 ww2 rg2
    have hfb := frR hm2 hwf2 ww2 (r := 0) rfl (by decide)
    have hkb : Kept st1.data.dmem st2.data.dmem := hm2.kept hwf2
    have hf : SameOutside st.data.dmem st2.data.dmem fun q =>
        ∃ p ∈ ([(0, 592, 608), (0, 8, 16), (0, 480, 490), (0, 2256, 2288)] : List (Nat × Nat × Nat)),
          (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2 :=
      (hfa.trans hfb).mono fun q hq => by
        rcases hq with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          exact ⟨p, by simp only [hp, List.mem_cons, true_or], h⟩
        · exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
    have hsp2 : rspOf st2.data = R m + BitVec.ofNat 64 8 := (reg_of hm2 sp2).trans (eval_ptr rfl 8)
    have htw : HashHasher.twOf st2.data = R m + BitVec.ofNat 64 480 := (reg_of hm2 dx2).trans (eval_ptr rfl 480)
    have he64 : idxN m.dmem (xT m i) < 2 ^ 64 := by omega_only [he32]
    have haddr : HashHasher.addrB st2.data =
        addrT 3 (BitVec.ofNat 64 lv) (BitVec.ofNat 64 (idxN m.dmem (xT m i) >>> lv % 2 ^ 32)) := by
      refine addr_of htw (fun j hj => ?_) (fun j hj => ?_) ?_ ?_ (by decide)
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add, wr_get hm2 rfl w0 (by decide) hj]
        show some (byteOf (UnOp.apply .trunc .W32 (st1.data.regs.get64 .rbx)) j) = _
        rw [byteOf_trunc32 _ hj, hrbx1]
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 480 + (4 + j) = 484 + j by omega,
          wr_get hm2 rfl w1 (by decide) hj]
        show some (byteOf (UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 (st1.data.regs.get64 .r15)
          (st1.data.regs.get64 .rbx))) j) = _
        rw [byteOf_trunc32 _ hj, hr15, hrbx1, shr_nat he64 (by omega_only [hhi]),
          byteOf_mod32 (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) he64) hj]
      · have := wr_get hm2 (b := R m) (sz := 3392) rfl w2 (by decide) (j := 0) (by decide)
        have b30 : byteOf (BitVec.ofNat 64 3) 0 = 3 := by decide
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact this.trans (congrArg some b30)
      · have := wr_get hm2 (b := R m) (sz := 3392) rfl w2 (by decide) (j := 1) (by decide)
        have b31 : byteOf (BitVec.ofNat 64 3) 1 = 0 := by decide
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact this.trans (congrArg some b31)
    refine th_call hth hpre hx h0 hB hX.xh.h hf (by decide) (by decide) (hka.trans hkb) (hm2.df.trans hm1.df) hsp2
      (oo := 378) (ot := 464) (op := 2240) (n := 32) (by decide) (by decide) (by decide) (by decide)
      ((reg_of hm2 di2).trans ((eval_ptr rfl 394).trans (sp_r m 378).symm)) ((reg_of hm2 si2).trans hrbp)
      ((reg_of hm2 dx2).trans ((eval_ptr rfl 480).trans (sp_r m 464).symm))
      ((reg_of hm2 cx2).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) (reg_of hm2 r82) hpc2
      fun st3 hpc3 hB3 H3 hcs hkf hb3 => ?_
    have hK3 : ∀ o, 16 ≤ o → o < 3392 → (o < 394 ∨ 410 ≤ o) → (o < 480 ∨ 490 ≤ o) →
        (o < 592 ∨ 608 ≤ o) → (o < 2256 ∨ 2288 ≤ o) →
        st3.data.dmem.get? (R m + BitVec.ofNat 64 o) = st.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 h4 h5 h6 => by
        have hq : (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := r_off hpre h2
        refine (hkf o h1 h2 (by omega)).trans ((hfb _ ?_).trans (hfa _ ?_))
        · rintro ⟨p, hp', q1, q2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
          rw [hq] at q1 q2
          rcases hp' with rfl | rfl | rfl <;> dsimp only at q1 q2 <;> omega
        · rintro ⟨p, hp', q1, q2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
          subst hp'
          rw [hq] at q1 q2
          dsimp only at q1 q2
          omega
    refine .done _ ⟨hpc3, ⟨hB3, H3⟩, ws_keep hX.ws fun p hp j hj => ?_, hlo, hhi, hX.ok,
      fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := tbF_off p hp
      exact hK3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [← hX.cw j hj, sp_add]
      exact hK3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [curB_succ m i hlo, hb3, haddr, hpay]
      rfl
    · exact (hcs .rbx rfl).trans ((reg_all hm2 kp2 (q := .rbx) (by simp)).trans hrbx1)
    · exact (hcs .r14 rfl).trans ((reg_all hm2 kp2 (q := .r14) (by simp)).trans hr14)
    · exact (hcs .r15 rfl).trans ((reg_all hm2 kp2 (q := .r15) (by simp)).trans hr15)
    · exact (hcs .rbp rfl).trans ((reg_all hm2 kp2 (q := .rbp) (by simp)).trans hrbp)
    · exact (hcs .r12 rfl).trans ((reg_of hm2 r122).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    · exact (hcs .r13 rfl).trans ((reg_of hm2 r132).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm))
  -- The select, then the second walk.
  have hpay : ∀ {st2 : MachineState} {S : SState} {d1 s1 d2 s2 : Nat} {b1 b2 : BitVec 64} {z1 z2 : Nat},
      Match E2 S st2.data → NewCall0XCopy.copyX S.mem 0 2256 d1 s1 16 = true →
      NewCall0XCopy.copyX S.mem 0 2272 d2 s2 16 = true → E2.regions[d1]? = some (b1, z1) →
      E2.regions[d2]? = some (b2, z2) →
      bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 2240) 32 =
        bytesOf st1.data.dmem (b1 + BitVec.ofNat 64 s1) 16 ++ bytesOf st1.data.dmem (b2 + BitVec.ofNat 64 s2) 16 :=
      fun hm2 c1 c2 h1 h2 => by
    rw [show 32 = 16 + 16 from rfl, bytesOf_add, sp_r, BitVec.add_assoc, ← BitVec.ofNat_add,
      bytes_copyR hm2 c1 rfl (by decide) h1, bytes_copyR hm2 c2 rfl (by decide) h2]
    rfl
  have hs0 : (Sym.ptr 1 0).eval E2 = sibA (xT m i) 0 (lv - 1) := (eval_ptr (r := 1) rfl 0).trans (BitVec.add_zero _)
  by_cases hb : (idxN m.dmem (xT m i) >>> (lv - 1)) % 2 = 0
  · have hax : st1.data.regs.get64 .rax = (Sym.ptr 0 592).eval E2 := by
      rw [reg_of hm1 axa]
      show (if cB.eval E then _ else _) = _
      simp only [hc, decide_eq_true hb, ite_true]
      exact (eval_ptr rfl 592).trans (eval_ptr rfl 592).symm
    have hcx : st1.data.regs.get64 .rcx = (Sym.ptr 1 0).eval E2 := by
      rw [reg_of hm1 cxa]
      show (if cB.eval E then _ else _) = _
      simp only [hc, decide_eq_true hb, ite_true]
      exact hX.r14.trans hs0.symm
    ok_split w1367b_ok with hcall cp1 cp2
    walk_open hp w1367b hwf2 (show st1.pc = Host.addrOf (k + 1378) from hpc1) (hM2 hax hcx) [] [] as
      st2 hm2 hc2 hpc2
    refine key _ st2 hm2 hcall ?_ hpc2
    rw [hpay (b1 := R m) (b2 := sibA (xT m i) 0 (lv - 1)) hm2 cp1 cp2 rfl rfl, hcur1, hsib1]
    simp only [hb, ite_true]
  · have hax : st1.data.regs.get64 .rax = (Sym.ptr 1 0).eval E2 := by
      rw [reg_of hm1 axa]
      show (if cB.eval E then _ else _) = _
      simp only [hc, decide_eq_false hb, Bool.false_eq_true, ite_false]
      exact hX.r14.trans hs0.symm
    have hcx : st1.data.regs.get64 .rcx = (Sym.ptr 0 592).eval E2 := by
      rw [reg_of hm1 cxa]
      show (if cB.eval E then _ else _) = _
      simp only [hc, decide_eq_false hb, Bool.false_eq_true, ite_false]
      exact (eval_ptr rfl 592).trans (eval_ptr rfl 592).symm
    ok_split w1367c_ok with hcall cp1 cp2
    walk_open hp w1367c hwf2 (show st1.pc = Host.addrOf (k + 1378) from hpc1) (hM2 hax hcx) [] [] as
      st2 hm2 hc2 hpc2
    refine key _ st2 hm2 hcall ?_ hpc2
    rw [hpay (b1 := sibA (xT m i) 0 (lv - 1)) (b2 := R m) hm2 cp1 cp2 rfl rfl, hcur1, hsib1]
    simp only [hb, ite_false]

end

end X86.Pilot.NewCall0XSteps9
