module

public import X86.Pilot.STETurnB5
public meta import X86.Code.F.Extend_1a6ad599
public meta import X86.Sym

/-!
# `Hints::extend`: a turn from `Hints::stream`'s return

`turnB`: `w20` reads the stream's header and `other`'s entry `t`: `grow_amortized` (to `P53`), the empty append and
the next turn or the return (`Done`), or the copy's setup (`P30`).
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt X86.Code.F.Extend_1a6ad599

@[expose] public section

theorem toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem word_len {d : DataMem} {x : BitVec 64} : word d (x + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenAt d x) := by
  unfold lenAt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem word_cap {d : DataMem} {x : BitVec 64} : word d x = BitVec.ofNat 64 (capAt d x) := by
  unfold capAt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

variable [XHostV]

omit [AllocModel] [XHostV] in
theorem eval_add2 [Labels] (env : Env) :
    (Sym.bin .add .W64 (.load 1 40 8) (.load 2 16 8)).eval env = BinOp.apply .add .W64 (env.load 1 40 8)
      (env.load 2 16 8) := rfl

omit [AllocModel] in
/-- The two length writes of the empty append. -/
theorem wr0 {m : MachineData} {d : MachineData} {e y : BitVec 64} {R : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {st1 : MachineState} (hR : R = [(B m, 72), (e, 48), (y, 24)])
    (hm1 : Match (Env.ofMachine d R (fun _ => 0) ret) S st1.data) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hww : writesWithin S [(1, 40, 48), (2, 16, 24)] = true) (hrg : S.regions = [72, 48, 24])
    (hm1' : loadSym S.mem 1 40 8 = .lit 0) (hn1 : loadSym S.mem 2 16 8 = .bin .add .W64 (.load 1 40 8) (.load 2 16 8))
    {kk len : Nat} (lk : (Env.ofMachine d R (fun _ => 0) ret).load 1 40 8 = BitVec.ofNat 64 kk)
    (ll : (Env.ofMachine d R (fun _ => 0) ret).load 2 16 8 = BitVec.ofNat 64 len) {z : BitVec 64}
    (ez : e + BitVec.ofNat 64 40 = z + BitVec.ofNat 64 16) (yN : NoWrap y 24) (eN : NoWrap e 48) :
    SameOutside d.dmem st1.data.dmem (fun q => InRange (z + BitVec.ofNat 64 16) 8 q ∨
      InRange (y + BitVec.ofNat 64 16) 8 q) ∧
      word st1.data.dmem (y + BitVec.ofNat 64 16) = BitVec.ofNat 64 (len + kk) ∧
      word st1.data.dmem (z + BitVec.ofNat 64 16) = 0 := by
  subst hR
  have yN' := yN
  unfold NoWrap at yN'
  have eN' := eN
  unfold NoWrap at eN'
  refine ⟨(hm1.sameOutside_within hwf hww).mono fun q ⟨p, hp1, b, sz, hb, h1, h2⟩ => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
    simp only [Env.ofMachine_regions] at hb
    rcases hp1 with rfl | rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      dsimp only at h1 h2
      refine .inl ?_
      rw [← ez, inRange_iff (eN.shift (o := 40) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega)]
      omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      dsimp only at h1 h2
      refine .inr ?_
      rw [inRange_iff (yN.shift (o := 16) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega)]
      omega
  · rw [hm1.word hwf (r := 2) (sz := 24) (by rw [hrg]; rfl) rfl (o := 16) (by decide), hn1, eval_add2, lk, ll,
      addN, Nat.add_comm]
  · rw [← ez, hm1.word hwf (r := 1) (sz := 48) (by rw [hrg]; rfl) rfl (o := 40) (by decide), hm1']
    rfl

/-- **A turn from `Hints::stream`'s return.** -/
theorem turnB (hsz : 0 < size) (hK : 344 ≤ K) {k : Nat} (hp' : Placed code k)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN) {m : MachineData}
    (hp : Pre K o hs os m) {t i : Nat} {st : MachineState} (hA : A20 K o hs os k m t i st) :
    Eventually stepX (fun st' => Done K o hs os k m t st' ∨ P53 K o hs os k m t i st.data.dmem st' ∨
      P30 K o hs os k m t i st.data.dmem st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have ha := hA.ah
  have g := ag_of hsz hp ha
  have hx := ha.hx
  have ht : t < (oAt os t).length := by rw [oAt_length]; exact ha.ht
  have hi := ha.hi
  have mF := frame_ok hK hp hx
  have hB : (B m).toNat = (rspOf m).toNat - 64 := g4
  obtain ⟨-, -, hleO, hbO, mO, nO, gO, eZ⟩ := hgeo hx.oth ht
  obtain ⟨-, -, hle, hb, mV, nV, gV, eS⟩ := hgeo hx.self hi
  have eE := (hEnt_nat hx.oth ht).1
  obtain ⟨mE, nE⟩ := sub_ok (b := hEnt st.data.dmem o t) (n := 48) mO nO (by omega) (by omega)
  obtain ⟨-, -, -, -, h5⟩ := sepx hx.sep
  have oW := (h5 _ (List.mem_append_right _ mem_blk0)).2.2
  rw [hbO] at oW
  have oW' := oW (by dsimp only; omega) (by omega)
  have vW := (h5 _ (List.mem_append_left _ mem_blk0)).2.2
  rw [hb] at vW
  have vW' := vW (by dsimp only; omega) (by omega)
  have vo := (List.pairwise_append.mp (sepx hx.sep).2.2.2.1).2.2 _ mem_blk0 _ mem_blk0
  rw [hb, hbO] at vo
  have vo' := vo (by dsimp only; omega) (by dsimp only; omega)
  unfold Apart at oW' vW' vo'
  dsimp only at oW' vW' vo'
  have aFE : (B m).toNat + 72 ≤ (hEnt st.data.dmem o t).toNat ∨
      (hEnt st.data.dmem o t).toNat + 48 ≤ (B m).toNat := by omega
  have aFY : (B m).toNat + 72 ≤ (sA st.data.dmem (selfOf m) i).toNat ∨
      (sA st.data.dmem (selfOf m) i).toNat + 24 ≤ (B m).toNat := by omega
  have aEY : (hEnt st.data.dmem o t).toNat + 48 ≤ (sA st.data.dmem (selfOf m) i).toNat ∨
      (sA st.data.dmem (selfOf m) i).toNat + 24 ≤ (hEnt st.data.dmem o t).toNat := by omega
  let E := Env.ofMachine st.data [(B m, 72), (hEnt st.data.dmem o t, 48), (sA st.data.dmem (selfOf m) i, 24)]
    (fun _ => 0) (Host.addrOf (k + 53)).toBitVec
  have hwf : E.WF := by env_with [mF, ⟨mE, nE⟩, ⟨g.yM, g.yN⟩] [aFE, aFY, aEY]
  have pO : ptrAt st.data.dmem o = opOf m := (hdr_at (x := o) (x' := o) hx.oh (Nat.le_refl _)).2.1.trans hp.op
  have hal : st.data.regs.get64 .rbx + st.data.regs.get64 .r14 = hEnt st.data.dmem o t := by
    rw [hA.rbx, hA.r14, ← pO]
    rfl
  have hm : Match E S20 st.data := by match_with using [S20] [hA.rsp, hal, hA.rax] []
  have ez : hEnt st.data.dmem o t + BitVec.ofNat 64 40 = sA st.data.dmem o t + BitVec.ofNat 64 16 := by
    unfold sA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ez8 : hEnt st.data.dmem o t + BitVec.ofNat 64 32 = sA st.data.dmem o t + BitVec.ofNat 64 8 := by
    unfold sA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have lk : E.load 1 40 8 = BitVec.ofNat 64 (kOf os t) := by
    rw [load_eq (r := 1) rfl mE (by decide), ez, word_len, g.zl]
  have lz : E.load 1 32 8 = ptrAt st.data.dmem (sA st.data.dmem o t) := by
    rw [load_eq (r := 1) rfl mE (by decide), ez8]
    rfl
  have lc : E.load 2 0 8 = BitVec.ofNat 64 (capAt st.data.dmem (sA st.data.dmem (selfOf m) i)) := by
    rw [load_eq (r := 2) rfl g.yM (by decide), BitVec.add_zero, word_cap]
  have ll : E.load 2 16 8 = BitVec.ofNat 64 (lenAt st.data.dmem (sA st.data.dmem (selfOf m) i)) := by
    rw [load_eq (r := 2) rfl g.yM (by decide), word_len]
  have yle := g.yv.le
  have ycap := g.yv.capOk
  have lk32 := len_k hp ha
  have hn32 : os.length < 2 ^ 32 := by have := hp.fit.1; omega
  have hlt := ha.ht
  ok_split w20_ok with k0 a0 c0 d0 s0 i0 p0 r80 x0 y0 z0 t0 ww0 rg0 k1 a1 s1 p1 x1 y1 f1 z1 m1 n1 ww1 rg1
    k2 a2 b2 s2 bp2 p2 x2 y2 f2 z2 m2 n2 ww2 rg2 k3 s3 p3 x3 y3 z3 mm3 rg3
  walk_open hp' w20 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `grow_amortized`
    have hgt : capAt st.data.dmem (sA st.data.dmem (selfOf m) i) <
        lenAt st.data.dmem (sA st.data.dmem (selfOf m) i) + kOf os t := by
      leaf_only hc1 [lk, lc, ll] [yle, ycap, lk32]
    have hF8 : NoWrap (B m) 8 := mF.2.mono (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) :=
      (frR hm1 hwf ww0 (r := 0) rfl rfl).mono fun q ⟨p, hp1, h1, h2⟩ => by
        rw [inRange_iff hF8]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
        subst hp1
        dsimp only at h1 h2
        omega
    have hd : SameOutside st.data.dmem st1.data.dmem (InRange (W K m) (stack + K)) := hf1.mono fun q h => by
      rw [inRange_iff hF8] at h
      exact frame_win hK hp (lo := 0) (hi := 8) (by decide) (by omega) (by omega)
    have hk := hm1.kept hwf
    have hs1 : GrowAmortized.selfOf st1.data = sA st.data.dmem (selfOf m) i := (reg_of hm1 i0).trans hA.rax
    have hl1 : GrowAmortized.lenOf st1.data = lenAt st.data.dmem (sA st.data.dmem (selfOf m) i) := by
      unfold GrowAmortized.lenOf
      rw [show reg st1.data .rsi = _ from reg_of hm1 s0]
      show (E.load 2 16 8).toNat = _
      rw [ll, toNat_lt (by omega)]
    have had : GrowAmortized.addOf st1.data = kOf os t := by
      unfold GrowAmortized.addOf
      rw [show reg st1.data .rdx = _ from reg_of hm1 d0]
      show (E.load 1 40 8).toNat = _
      rw [lk, toNat_lt (by omega)]
    have hal1 : GrowAmortized.alignOf st1.data = 8 := by
      unfold GrowAmortized.alignOf
      rw [show reg st1.data .rcx = _ from reg_of hm1 c0]
      rfl
    have he1 : GrowAmortized.elemOf st1.data = 24 := by
      unfold GrowAmortized.elemOf
      rw [show reg st1.data .r8 = _ from reg_of hm1 r80]
      rfl
    have hsp1 : rspOf st1.data = B m := by
      rw [show rspOf st1.data = _ from reg_of hm1 p0]
      exact ptr0 rfl
    have kh : KB st.data.dmem st1.data.dmem (sA st.data.dmem (selfOf m) i) 24 := fun u hu => hd _ (g.yX u hu)
    have hcap : GrowAmortized.capOf st1.data = capAt st.data.dmem (sA st.data.dmem (selfOf m) i) := by
      unfold GrowAmortized.capOf
      rw [hs1]
      unfold capAt
      rw [(hdr_at (x := sA st.data.dmem (selfOf m) i) (x' := sA st.data.dmem (selfOf m) i) kh (Nat.le_refl _)).1]
    have hw1 := words_keep mF.2 hA.words hf1 fun q h1 h2 h => by rw [inRange_iff hF8] at h; omega
    refine call_leaf hpc1 hga (gr_pre hK hp ha g hd hk hs1 hl1 had hal1 he1 hsp1 (hm1.df.trans hA.df) hgt)
      fun st2 hpc2 hsp2 hq => .done _ (.inr (.inl ?_))
    exact p53_of hsz hK hp ha hd hk hs1 hl1 had he1 hsp1 ((reg_of hm1 x0).trans lk) ((reg_of hm1 y0).trans lz)
      ((reg_of hm1 z0).trans hA.rax) ((reg_all hm1 k0 (by simp)).trans hA.rbx)
      ((reg_all hm1 k0 (by simp)).trans hA.r14) ((reg_all hm1 k0 (by simp)).trans hA.rbp) hw1
      (hm1.df.trans hA.df) hgt hcap hpc2 hsp2 hq
  · -- empty, the next turn
    have hk0 : kOf os t = 0 := by
      leaf_only hc1 [lk, lc, ll, hA.rbp, hA.r14, BitVec.and_self] [lk32, yle, ycap, hlt, hn32]
    have hlt1 : t + 1 < os.length := by
      leaf_only hc1 [lk, lc, ll, hA.rbp, hA.r14, BitVec.and_self] [lk32, yle, ycap, hlt, hn32]
    obtain ⟨hso, hy2, hz2⟩ := wr0 rfl hm1 hwf ww1 rg1 m1 n1 lk ll ez g.yN nE
    have va := vapp_of g (room_keep g (SameOutside.refl _ _) (Kept.refl _) (by omega))
      (fun u hu => absurd hu (by omega))
      (SameOutside.refl _ _) (Kept.refl _) (hso.mono fun q h => by
        rcases h with h | h
        · exact .inr (.inl h)
        · exact .inl h) (hm1.kept hwf) hy2 hz2
    refine .done _ (.inl (.inr ⟨hpc1, hlt1, by reg_fast [] [], (reg_all hm1 k1 (by simp)).trans hA.rbx, ?_,
      (reg_all hm1 k1 (by simp)).trans hA.rbp, words_keep mF.2 hA.words hso fun q h1 h2 h => ?_,
      hm1.df.trans hA.df, hsx_fin hsz hp ha va⟩))
    · rw [reg_of hm1 f1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st.data.regs.get64 .r14) = _
      rw [hA.r14, addN]
      congr 1
      omega
    · have nE' := nE
      unfold NoWrap at nE'
      have yN := g.yN
      unfold NoWrap at yN
      rcases h with h | h
      · rw [← ez, inRange_iff (nE.shift (o := 40) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega)] at h
        omega
      · rw [inRange_iff (g.yN.shift (o := 16) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega)] at h
        omega
  · -- empty, the return
    have hk0 : kOf os t = 0 := by
      leaf_only hc1 [lk, lc, ll, hA.rbp, hA.r14, BitVec.and_self] [lk32, yle, ycap, hlt, hn32]
    have heq : t + 1 = os.length := by
      leaf_only hc1 [lk, lc, ll, hA.rbp, hA.r14, BitVec.and_self] [lk32, yle, ycap, hlt, hn32]
    obtain ⟨hso, hy2, hz2⟩ := wr0 rfl hm1 hwf ww2 rg2 m2 n2 lk ll ez g.yN nE
    have va := vapp_of g (room_keep g (SameOutside.refl _ _) (Kept.refl _) (by omega))
      (fun u hu => absurd hu (by omega))
      (SameOutside.refl _ _) (Kept.refl _) (hso.mono fun q h => by
        rcases h with h | h
        · exact .inr (.inl h)
        · exact .inl h) (hm1.kept hwf) hy2 hz2
    have hW := hA.words
    refine .done _ (.inl (.inl (ret_of heq (hsx_fin hsz hp ha va)
      (exit_ret (r := 0) (o := 64) rfl mF.1 (by decide) (hW (64, word m.dmem (rspOf m)) (by simp [ws])) hpc1)
      (exit_rsp hm1 (r := 0) rfl p2 (b72 m)) ?_ (hm1.df.trans hA.df))))
    refine exit_saved hm1 (r := 0) rfl mF.1 w20_pop (fun p hp => ?_) fun q hq hnq => ?_
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hW (16, reg m .rbx) (by simp [ws])⟩
      · exact ⟨by decide, hW (24, reg m .r12) (by simp [ws])⟩
      · exact ⟨by decide, hW (32, reg m .r13) (by simp [ws])⟩
      · exact ⟨by decide, hW (40, reg m .r14) (by simp [ws])⟩
      · exact ⟨by decide, hW (48, reg m .r15) (by simp [ws])⟩
      · exact ⟨by decide, hW (56, reg m .rbp) (by simp [ws])⟩
    · have h := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops] at hnq
  · -- the copy's setup
    have hk0 : kOf os t ≠ 0 := by leaf_only hc1 [lk, lc, ll, BitVec.and_self] [lk32, yle, ycap]
    have hle' : lenAt st.data.dmem (sA st.data.dmem (selfOf m) i) + kOf os t ≤
        capAt st.data.dmem (sA st.data.dmem (selfOf m) i) := by
      leaf_only hc1 [lk, lc, ll, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] [yle, ycap, lk32]
    have hso : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf w20_w3).mono fun q ⟨p, hp1, _⟩ => absurd hp1 (by simp)
    exact .done _ (.inr (.inr ⟨hpc1, by reg_fast [] [], (reg_all hm1 k3 (by simp)).trans hA.rbx,
      (reg_all hm1 k3 (by simp)).trans hA.r14, (reg_all hm1 k3 (by simp)).trans hA.rbp, (reg_of hm1 x3).trans lk,
      (reg_of hm1 y3).trans lz, (reg_of hm1 z3).trans hA.rax, (reg_of hm1 s3).trans ll,
      words_keep mF.2 hA.words hso fun _ _ _ h => h, hm1.df.trans hA.df, ha,
      room_keep g (hso.mono fun _ h => h.elim) (hm1.kept hwf) hle', by omega⟩))

end

end X86.Pilot.STE
