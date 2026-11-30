module

public import X86.Pilot.LeafBalanceRedLoop2
public import X86.Pilot.LeafBalanceRedFree
public import X86.Pilot.LeafBalanceRed1096

/-!
# `prove_balance`: the reduce loop's test (1132 to 1108 or 1140)

From `N1132`: the walk `wE` tests R12 against RBX. Partials left: `LB` at the next block. None: the partials' block is
freed (frame 40 holds the blocks' count, nonzero with a task) and `M1140` holds, the accumulator the messages by
`PassVals`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance X86.Pilot.LeafBalanceFree
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

theorem cmp0_true [Labels] {E : Env} {x : Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval E = true) :
    x.eval E = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at h
  exact h

theorem neReg_true [Labels] {E : Env} {a b : Reg64}
    (h : (SBool.not (SBool.cmp .eq .W64 (.reg a) (.reg b))).eval E = true) : E.regs a ≠ E.regs b := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact h

theorem neReg_false [Labels] {E : Env} {a b : Reg64}
    (h : (SBool.not (SBool.cmp .eq .W64 (.reg a) (.reg b))).eval E = false) : E.regs a = E.regs b := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_false', beq_iff_eq] at h
  exact h

theorem add_ofNat_inj {p : BitVec 64} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : p + BitVec.ofNat 64 x = p + BitVec.ofNat 64 y) : x = y := by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}
  {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
  {L : LSt} {chi : List V} {p : BitVec 64} {st0 : MachineState} {d1 : MachineData}

/-- **The loop's test**: the next block's head, or the partials freed (1140). -/
theorem exit1132 (hK : 64 ≤ K) (hv : PassVals C I k K D) (hp : Placed code k) (hc : Calls C Kc Kg D)
    (hpre : Pre C I K m) {sq : MachineState} (hQ : Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 sq)
    {b : Nat} {st : MachineState} (h : N1132 k K m sq p (nbOf L) b st) :
    Eventually stepX (fun st' => LB k K m sq p (nbOf L) (b + 1) st' ∨
      M1140 C I k K m al be point ls lam j r L chi st') st := by
  have hlr := h.lr
  have hlt := hlr.lt
  have hsh0 := sh_of_q hv hpre hQ
  have hm : mxN L ≠ 0 := fun h0 => by simp [nbOf, h0] at hlt
  have hnb : nbOf L = blkN L := by simp [nbOf, hm]
  obtain ⟨pM, pN, pA, hb⟩ := parBlk hsh0 hm
  have hb128 : blkN L ≤ 128 := Nat.min_le_right _ _
  have hsh := Sh.keep hpre hsh0 (X := XR K m) (fun _ => id) hlr.fr hlr.kept hlr.rsp hlr.rbp hlr.df
  have hbd := hsh.rn.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  obtain ⟨w8, w40⟩ := q40 hpre hQ
  have kF : ∀ o, o + 8 ≤ 160 → word st.data.dmem (fa m o) = word sq.data.dmem (fa m o) := fun o ho => by
    have hA : Ag sq.data.dmem st.data.dmem (fa m o) 8 := fun q hq => hlr.fr q (xr_frame hpre (o := o) (n := 8)
      (by omega) (by simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega) hq)
    have := hA.word (o := 0) (by decide)
    rwa [at_zero] at this
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1140)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hlr.rsp.trans (b0_add m).symm
  have hm0 : Match E LeafBalanceRedW.S0 st.data := by match_with using [LeafBalanceRedW.S0] [hrsp] [hal]
  have l40 : E.load 0 40 8 = p :=
    (load_eq (r := 0) rfl fM (by decide)).trans (by rw [b0_off m (by decide)]; exact (kF 8 (by decide)).trans w8)
  have l72 : E.load 0 72 8 = BitVec.ofNat 64 (if mxN L = 0 then 0 else blkN L) :=
    (load_eq (r := 0) rfl fM (by decide)).trans (by rw [b0_off m (by decide)]; exact (kF 40 (by decide)).trans w40)
  have hpN : p.toNat + 192 * blkN L ≤ 2 ^ 64 := pN
  have hreq : E.regs .r12 = E.regs .rbx → b + 1 = nbOf L := fun e => by
    have e' : p + BitVec.ofNat 64 (192 * (b + 1)) = p + BitVec.ofNat 64 (192 * nbOf L) := h.r12.symm.trans
      (e.trans hlr.rbx)
    rw [hnb] at e' ⊢
    have := add_ofNat_inj (by omega_only [hpN, hlt, hnb]) (by omega_only [hb128]) e'
    omega_only [this]
  ok_split LeafBalanceRedW.wE_ok with kp0 sp0 ww0 rg0 kp1 sp1 ww1 rg1 kp2 di2 sp2 l242 ww2 rg2
  walk_open hp LeafBalanceRedW.wE hwf h.pc hm0 [] [] as st1 hm1 hc1 hpc1
  all_goals
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  · -- partials left: the next block's head
    have hne : b + 1 ≠ nbOf L := fun e => neReg_true hc1.1 (by
      show st.data.regs.get64 .r12 = st.data.regs.get64 .rbx
      rw [show st.data.regs.get64 .r12 = _ from h.r12, show st.data.regs.get64 .rbx = _ from hlr.rbx, e])
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m []) := frR hm1 hwf ww0 (r := 0) rfl rfl
    have hr : ∀ q ∈ LeafBalanceRedW.allR, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 kp0 hq
    have hnil : ∀ q, ¬FW m [] q := fun q ⟨w, hw, _⟩ => by simp at hw
    refine .done _ (.inl ⟨hpc1, by omega_only [hlt, hne], ?_, (hr .r13 (by simp [LeafBalanceRedW.allR])).trans hlr.r13,
      (hr .r14 (by simp [LeafBalanceRedW.allR])).trans hlr.r14,
      (hr .r15 (by simp [LeafBalanceRedW.allR])).trans hlr.r15,
      (hr .r12 (by simp [LeafBalanceRedW.allR])).trans h.r12,
      (hr .rbx (by simp [LeafBalanceRedW.allR])).trans hlr.rbx,
      (hr .rbp (by simp [LeafBalanceRedW.allR])).trans hlr.rbp,
      fun i hi => (hf1.word fun j _ hx => hnil _ hx).trans (h.acc i hi),
      (hlr.fr.trans hf1).mono fun q h => h.elim id fun hx => absurd hx (hnil q), hlr.kept.trans hk1,
      hm1.df.trans hlr.df⟩)
    have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    exact this.trans (b0_add m)
  · -- no partial left but no block count: impossible with a task
    have e := cmp0_true hc1.1
    have e' : BitVec.ofNat 64 (blkN L) = 0 := by
      rw [← e]
      show _ = E.load 0 72 8
      rw [l72]
      simp [hm]
    have := congrArg BitVec.toNat e'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hb128])] at this
    exact absurd (show blkN L = 0 from this) (by omega_only [hb])
  · -- the partials freed
    have hbe : b + 1 = nbOf L := hreq (neReg_false hc1.2.1)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww2 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hdi : reg st1.data .rdi = p := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di2]
      exact l40
    have hpb : parB L p = [(p, 192 * blkN L)] := by simp [parB, hm]
    have hown' : Own K m st.data.dmem ((rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++
        eqBlks st.data.dmem m (eqOf point j))) ++ (p, 192 * blkN L) :: []) := by
      have := hsh.own
      rw [hpb] at this
      simpa only [List.append_assoc] using this
    have hmem : (p, 192 * blkN L) ∈ (rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++
        eqBlks st.data.dmem m (eqOf point j))) ++ (p, 192 * blkN L) :: [] :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hn : 192 * blkN L ≠ 0 := by omega_only [hb]
    obtain ⟨hp0, hB⟩ := hQ.src.pG hm
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 kp2 (q := .rbp) (by simp [LeafBalanceRedW.csR])
    refine call_leaf hpc1 hc.fr (freePre hpre (by omega) hbd hown' hmem hn hB (lim := [(0, 24, 32)]) (by decide)
      hf1 hk1 hs1 hdi hm1.df) fun st2 hpc2 hsp2 hq2 => .done _ (.inr ?_)
    have hrsp2 : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, b0_add]
    obtain ⟨hb2, hcs2, hf2, hl2, hown2, hag2, hps2⟩ := afterFree hpre (by omega) hbd hown' hn hp0
      (lim := [(0, 24, 32)]) (by decide) hf1 hk1 hs1 hdi hrbp1 hm1.df hq2 hrsp2
    have hX : ∀ q, FrX m [(0, 24, 32)] p (192 * blkN L) st1.data q →
        q.toNat < (B m).toNat ∨ ¬InRange (Stack K m).1 (Stack K m).2 q := fun q hq => by
      rcases hq with ⟨w, hw, a1, a2⟩ | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        simp only [] at a1 a2
        exact .inl (by omega)
      · exact .inr fun hs => own_stack hpre hown' hmem hq hs
      · exact .inr fun hs => LeafBalanceStepKit.stack_notBase hpre hs hq
      · exact .inl (win_bw hpre (by omega) hs1 (q := q) (by unfold InRange at hq ⊢; omega)).2
    have hsub : (rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++
        [])).Sublist (rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++
          parB L p)) :=
      List.Sublist.append_left (List.Sublist.append_left (List.nil_sublist _) _) _
    have hagS : ∀ x ∈ rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++
        []), Ag st.data.dmem st2.data.dmem x.1 x.2 := fun x hx => hag2 x (by simpa only [List.append_nil] using hx)
    have hsh2 := Sh.keepAg hpre hsh (Z' := []) hb2 hagS (liveB hl2 (LeafBalanceFree.Own.sub hsh.own hsub) hagS)
      hf2 hX (StackOpenPs.psOf_congr hps2) (by simpa only [List.append_nil] using hown2) hrsp2
    have kw2 : ∀ o, o + 8 ≤ 2400 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
      hf2.word fun i hi hx => by
        rw [fa_add] at hx
        have e := fa_toNat hpre (m := m) (o := o + i) (by omega)
        rcases hX _ hx with h' | h'
        · omega
        · exact h' (fr_stack hpre (by omega) (by omega))
    refine ⟨hpc2, (hcs2 .r14 rfl).trans ((reg_all hm1 kp2 (q := .r14) (by simp [LeafBalanceRedW.csR])).trans
      hlr.r14), hsh2, fun t ht c hc' => ?_⟩
    rw [← (hv m hpre al be point ls lam j r L chi p st0 d1 sq hQ).1 t ht c hc']
    unfold eAt
    rw [fa_add, fa_add, show 160 + 64 * t + (16 * c + 8) = 160 + 8 * (8 * t + 2 * c + 1) by omega_only [],
      show 160 + 64 * t + 16 * c = 160 + 8 * (8 * t + 2 * c) by omega_only [],
      kw2 _ (by omega_only [ht, hc']), kw2 _ (by omega_only [ht, hc']), h.acc _ (by omega_only [ht, hc']),
      h.acc _ (by omega_only [ht, hc']), hbe, show 8 * (8 * t + 2 * c + 1) = 64 * t + 16 * c + 8 by omega_only [],
      show 8 * (8 * t + 2 * c) = 64 * t + 16 * c by omega_only []]

end

end

end X86.Pilot.LeafBalanceRound
