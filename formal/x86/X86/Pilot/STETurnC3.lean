module

public import X86.Pilot.STETurnC2
public meta import X86.Code.F.Extend_1a6ad599
public meta import X86.Sym

/-!
# `Hints::extend`: the lengths, the next turn or the return

`turn38`: back from `memcpy`, `w38` sets `self`'s stream's length to `len + k` and `other`'s stream `t`'s to zero, then
the next turn or the return (`Done`).
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt X86.Code.F.Extend_1a6ad599

@[expose] public section

theorem eval_add38 [Labels] (env : Env) :
    (Sym.bin .add .W64 (.reg .r12) (.load 1 16 8)).eval env = BinOp.apply .add .W64 (env.regs .r12)
      (env.load 1 16 8) := rfl

/-- The two length writes after the copy. -/
theorem wr38 [Labels] {m : MachineData} {d : MachineData} {e y : BitVec 64} {R : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} {st1 : MachineState} (hR : R = [(B m, 72), (y, 24), (e, 48)])
    (hm1 : Match (Env.ofMachine d R (fun _ => 0) ret) S st1.data) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hww : writesWithin S [(1, 16, 24), (2, 40, 48)] = true) (hrg : S.regions = [72, 24, 48])
    (hm2 : loadSym S.mem 2 40 8 = .lit 0) (hn1 : loadSym S.mem 1 16 8 = .bin .add .W64 (.reg .r12) (.load 1 16 8))
    {kk len : Nat} (lk : d.regs.get64 .r12 = BitVec.ofNat 64 kk)
    (ll : (Env.ofMachine d R (fun _ => 0) ret).load 1 16 8 = BitVec.ofNat 64 len) {z : BitVec 64}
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
      refine .inr ?_
      rw [inRange_iff (yN.shift (o := 16) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega)]
      omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      dsimp only at h1 h2
      refine .inl ?_
      rw [← ez, inRange_iff (eN.shift (o := 40) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega)]
      omega
  · rw [hm1.word hwf (r := 1) (sz := 24) (by rw [hrg]; rfl) rfl (o := 16) (by decide), hn1, eval_add38, ll]
    show BinOp.apply .add .W64 (d.regs.get64 .r12) _ = _
    rw [lk, addN, Nat.add_comm]
  · rw [← ez, hm1.word hwf (r := 2) (sz := 48) (by rw [hrg]; rfl) rfl (o := 40) (by decide), hm2]
    rfl

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm} [XHostV]

/-- **The lengths, the next turn or the return.** -/
theorem turn38 (hsz : 0 < size) (hK : 344 ≤ K) {k : Nat} (hp' : Placed code k) {m : MachineData}
    (hp : Pre K o hs os m) {t i : Nat} {d : DataMem} {st : MachineState} (hP : P38 K o hs os k m t i d st) :
    Eventually stepX (Done K o hs os k m t) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have ha := hP.ah
  have g := ag_of hsz hp ha
  have hx := ha.hx
  have ht : t < (oAt os t).length := by rw [oAt_length]; exact ha.ht
  have hi := ha.hi
  obtain ⟨d1, room, hcp, hso4, hk4⟩ := hP.mc
  have rKo := room.2.2.2.2.2.2.2
  have rL := room.2.1
  have rV := room.1
  have mF0 := frame_room hK hp ha rKo
  have mF1 : Mapped st.data.dmem (B m) 72 ∧ NoWrap (B m) 72 := ⟨mF0.1.of_kept hk4, mF0.2⟩
  have yM : Mapped st.data.dmem (sA d (selfOf m) i) 24 := (yM_room g rKo).of_kept hk4
  have hB : (B m).toNat = (rspOf m).toNat - 64 := g4
  obtain ⟨-, -, hleO, hbO, mO, nO, gO, eZ⟩ := hgeo hx.oth ht
  obtain ⟨-, -, hle, hb, mV, nV, gV, eS⟩ := hgeo hx.self hi
  have eE := (hEnt_nat hx.oth ht).1
  obtain ⟨mE0, nE⟩ := sub_ok (b := hEnt d o t) (n := 48) mO nO (by omega) (by omega)
  obtain ⟨-, -, -, -, h5⟩ := sepx hx.sep
  have oW := (h5 _ (List.mem_append_right _ mem_blk0)).2.2
  rw [hbO] at oW
  have oW' := oW (by dsimp only; omega) (by omega)
  have vW := (h5 _ (List.mem_append_left _ mem_blk0)).2.2
  rw [hb] at vW
  have vW' := vW (by dsimp only; omega) (by omega)
  have cross := (List.pairwise_append.mp (sepx hx.sep).2.2.2.1).2.2
  have vo := cross _ mem_blk0 _ mem_blk0
  rw [hb, hbO] at vo
  have vo' := vo (by dsimp only; omega) (by dsimp only; omega)
  unfold Apart at oW' vW' vo'
  dsimp only at oW' vW' vo'
  have aFE : (B m).toNat + 72 ≤ (hEnt d o t).toNat ∨ (hEnt d o t).toNat + 48 ≤ (B m).toNat := by omega
  have aFY : (B m).toNat + 72 ≤ (sA d (selfOf m) i).toNat ∨ (sA d (selfOf m) i).toNat + 24 ≤ (B m).toNat := by omega
  have aEY : (hEnt d o t).toNat + 48 ≤ (sA d (selfOf m) i).toNat ∨
      (sA d (selfOf m) i).toNat + 24 ≤ (hEnt d o t).toNat := by omega
  -- `other`'s entry `t` misses the old block, so it is data memory after the copy
  have YO := cross _ (mem_O hi) _ mem_blk0
  rw [hbO] at YO
  have mE : Mapped st.data.dmem (hEnt d o t) 48 := fun u hu => hk4 _ (rKo _ (fun h => by
    have h0 : blkAt d (sA d (selfOf m) i) 24 ≠ 0 := by unfold InRange at h; omega
    have inO : InRange (ptrAt d o) (capAt d o * 48) (hEnt d o t + BitVec.ofNat 64 u) :=
      inR_sub (by unfold NoWrap; omega) nE (by omega) (by omega) (inRange_self hu)
    exact not_both (g.blkN h0) (by unfold NoWrap; omega) (YO h0 (by dsimp only; omega)) h inO) (mE0 u hu))
  -- `self`'s stream header kept by the copy
  have yN := g.yN
  unfold NoWrap at yN
  have yK : ∀ u < 24, st.data.dmem.get? (sA d (selfOf m) i + BitVec.ofNat 64 u) =
      d1.get? (sA d (selfOf m) i + BitVec.ofNat 64 u) := fun u hu => hso4 _ fun h => by
    rcases h with h | h
    · have hk0 : 0 < kOf os t := by unfold InRange at h; omega
      have hc : capAt d1 (sA d (selfOf m) i) ≠ 0 := by have := rV.le; rw [rL] at this; have := room.2.2.1; omega
      obtain ⟨-, -, -, o4, -, o6⟩ := rV.own hc
      have o4' := o4
      unfold NoWrap at o4'
      have rC := room.2.2.1
      have e1 : (ptrAt d1 (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i))).toNat =
          (ptrAt d1 (sA d (selfOf m) i)).toNat + 24 * lenAt d (sA d (selfOf m) i) := toNat_add_ofNat _ _ (by omega)
      exact not_both o4 g.yN o6 (inR_sub o4 (by unfold NoWrap; omega) (by omega) (by omega) h) (inRange_self hu)
    · exact g.yX u hu h
  have pO : ptrAt d o = opOf m := (hdr_at (x := o) (x' := o) hx.oh (Nat.le_refl _)).2.1.trans hp.op
  have hal : st.data.regs.get64 .rbx + st.data.regs.get64 .r14 = hEnt d o t := by
    rw [hP.rbx, hP.r14, ← pO]
    rfl
  let E := Env.ofMachine st.data [(B m, 72), (sA d (selfOf m) i, 24), (hEnt d o t, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF1, ⟨yM, g.yN⟩, ⟨mE, nE⟩] [aFY, aFE, aEY]
  have hm : Match E S38 st.data := by match_with using [S38] [hP.rsp, hP.r15, hal] []
  have ez : hEnt d o t + BitVec.ofNat 64 40 = sA d o t + BitVec.ofNat 64 16 := by
    unfold sA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have lw : word st.data.dmem (sA d (selfOf m) i + BitVec.ofNat 64 16) =
      word d1 (sA d (selfOf m) i + BitVec.ofNat 64 16) :=
    word_congr fun u hu => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact yK _ (by omega)
  have ll : E.load 1 16 8 = BitVec.ofNat 64 (lenAt d (sA d (selfOf m) i)) := by
    rw [load_eq (r := 1) rfl yM (by decide), lw, word_len, rL]
  have hlt := ha.ht
  have hn32 : os.length < 2 ^ 32 := by have := hp.fit.1; omega
  ok_split w38_ok with k0 s0 p0 f0 m0 n0 ww0 rg0 k1 b1 s1 bp1 p1 x1 y1 f1 r1 m1 n1 ww1 rg1
  walk_open hp' w38 hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the next turn
    have hlt1 : t + 1 < os.length := by leaf_only hc1 [hP.rbp, hP.r14] [hlt, hn32]
    obtain ⟨hso, hy2, hz2⟩ := wr38 rfl hm1 hwf ww0 rg0 m0 n0 hP.r12 ll ez g.yN nE
    have va := vapp_of g room hcp hso4 hk4 (hso.mono fun q h => by
        rcases h with h | h
        · exact .inr (.inl h)
        · exact .inl h) (hm1.kept hwf) hy2 hz2
    refine .done _ (.inr ⟨hpc1, hlt1, by reg_fast [] [], (reg_all hm1 k0 (by simp)).trans hP.rbx, ?_,
      (reg_all hm1 k0 (by simp)).trans hP.rbp, words_keep mF1.2 hP.words hso fun q h1 h2 h => ?_,
      hm1.df.trans hP.df, hsx_fin hsz hp ha va⟩)
    · rw [reg_of hm1 f0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st.data.regs.get64 .r14) = _
      rw [hP.r14, addN]
      congr 1
      omega
    · have nE' := nE
      unfold NoWrap at nE'
      rcases h with h | h
      · rw [← ez, inRange_iff (nE.shift (o := 40) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega)] at h
        omega
      · rw [inRange_iff (g.yN.shift (o := 16) (by omega) (by omega)), toNat_add_ofNat _ _ (by omega)] at h
        omega
  · -- the return
    have heq : t + 1 = os.length := by leaf_only hc1 [hP.rbp, hP.r14] [hlt, hn32]
    obtain ⟨hso, hy2, hz2⟩ := wr38 rfl hm1 hwf ww1 rg1 m1 n1 hP.r12 ll ez g.yN nE
    have va := vapp_of g room hcp hso4 hk4 (hso.mono fun q h => by
        rcases h with h | h
        · exact .inr (.inl h)
        · exact .inl h) (hm1.kept hwf) hy2 hz2
    have hW := hP.words
    refine .done _ (.inl (ret_of heq (hsx_fin hsz hp ha va)
      (exit_ret (r := 0) (o := 64) rfl mF1.1 (by decide) (hW (64, word m.dmem (rspOf m)) (by simp [ws])) hpc1)
      (exit_rsp hm1 (r := 0) rfl p1 (b72 m)) ?_ (hm1.df.trans hP.df)))
    refine exit_saved hm1 (r := 0) rfl mF1.1 w38_pop (fun p hp => ?_) fun q hq hnq => ?_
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

end

end X86.Pilot.STE
