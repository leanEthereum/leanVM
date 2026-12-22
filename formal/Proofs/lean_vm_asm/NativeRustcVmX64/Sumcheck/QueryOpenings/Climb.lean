module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Leaves
public import Bridge.NativeRustcVmX64.Code.Vm.TStateClimbLevel.Names

/-!
# `TState::query_openings`: the levels (x86-64)

`b18` reads the height (none: `b26`, on to the top's check), `b19` starts the loop (R12 the level
`j`, R14 and R15 the `MerkleW`'s node arrays), `b20` tests the level's count against
`QUERY_CAP` (never more), `b21` calls `climb_level` from array `j mod 2` to the other, `b22`
tests its result (`None`: the exit), `b23` steps to the next level (`CI`, `climb_step`). `b24`
tests the count again (never more). `climb_spec`: `.L24` (`b27`) with the top level (`TI`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeVm.Transcript (sortD)

@[expose] public section

/-- The address of the `MerkleW`'s node array `p`. -/
abbrev arrQ (m0 : MachineData) (p : Nat) : BitVec 64 := off (mwQ m0) (1808 + 9040 * p)

/-- What every level keeps: the frame, its words, the rows, the `MerkleW` and the output's
addresses in RBX, RCX. -/
structure CK [Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (d : MachineData) : Prop where
  fr : QF m0 8 d
  loc : Loc m0 root d
  rows : RowsAt d.dmem (off (fQ m0) 32) a (mwQ m0) (rowsQ s Q root)
  len : nB Q root ≤ s.proof.length
  rbx : reg d .rbx = mwQ m0
  rcx : reg d .rcx = outQ m0

/-- **The loop's invariant** at `.L17`, `j` levels climbed: their nodes `ns` in array
`j mod 2`, the `TState` the state after them. -/
structure CI [Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (j : Nat) (d : MachineData) : Prop where
  ck : CK a s Q m0 root d
  run : ∃ ns sj, (climbLevels j (lvQ s Q root)).run (s1Q s Q root) = some (ns, sj) ∧
    TStateAt d.dmem (tQ m0) a sj ∧ NodesAt d.dmem (arrQ m0 (j % 2)) ns ∧
    ns.length ≤ (PQ Q).length ∧ reg d .rdx = BitVec.ofNat 64 ns.length
  rdi : reg d .rdi = tQ m0
  r12 : reg d .r12 = BitVec.ofNat 64 j
  r13 : reg d .r13 = BitVec.ofNat 64 root.height
  r14 : reg d .r14 = arrQ m0 0
  r15 : reg d .r15 = arrQ m0 1

/-- **At `.L24`**: the top level, in array `height mod 2`, R13 the height. -/
structure TI [Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (d : MachineData) : Prop where
  ck : CK a s Q m0 root d
  run : ∃ ns sj, (climbLevels root.height (lvQ s Q root)).run (s1Q s Q root) = some (ns, sj) ∧
    TStateAt d.dmem (tQ m0) a sj ∧ NodesAt d.dmem (arrQ m0 (root.height % 2)) ns ∧
    ns.length ≤ (PQ Q).length ∧ reg d .rdx = BitVec.ofNat 64 ns.length
  r13 : reg d .r13 = BitVec.ofNat 64 root.height

end

public section

theorem and1_W32 (h : Nat) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 h) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (h % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low]
  simp [BitVec.toNat_and]
  omega

theorem even_eval (j : Nat) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = decide (j % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_ext]
  simp only [low]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp [BitVec.toNat_and]

theorem forty (x : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (40 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by native_decide]
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- **A rejection of the climb** is the opening's. -/
theorem run_climb_none {s : TState} {Q : Array UInt64} {m0 : MachineData} {root : RootW}
    (hok : RootOk s m0 root) (hlen : nB Q root ≤ s.proof.length)
    (h : (climbLevels root.height (lvQ s Q root)).run (s1Q s Q root) = none) :
    (queryOpenings (iQ m0) Q).run s = none := by
  rw [run_eq _ Q s root hok.get hok.row hlen]
  show ((climbLevels root.height (lvQ s Q root)).run (s1Q s Q root)).bind _ = none
  rw [h]
  rfl

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}

/-- Apart from the stack, as numbers. -/
theorem apStk (L : Lay m0 a) {x : BitVec 64} {n : Nat}
    (h : x.toNat + n ≤ (rspOf m0).toNat - 1184 ∨ (rspOf m0).toNat + 8 ≤ x.toNat) :
    NativeRustcVm.Apart x n (stackBelow m0 queryOpeningsStack) (queryOpeningsStack + 8) := by
  have := L.sp
  unfold NativeRustcVm.Apart
  rw [stk_nat L, stack_eq]
  omega

/-- What the function may change lies in the stack or a protected area. -/
theorem chg_area (hpre : QueryOpeningsPre a s Q m0) {q : BitVec 64} (hq : Chg m0 q) :
    NativeRustcVm.InRange (stackBelow m0 queryOpeningsStack) queryOpeningsStack q ∨
      ∃ x ∈ [(tQ m0, tstateBytes), (a.addr, a.size), (outQ m0, rowsBytes), (mwQ m0, merkleBytes),
        (rcAddr, 192)], NativeRustcVm.NoWrap x.1 x.2 ∧ NativeRustcVm.InRange x.1 x.2 q := by
  rcases hq with hq | hq | hq | hq
  · exact Or.inr ⟨(outQ m0, rowsBytes), .tail _ (.tail _ (.head _)), (pre_out hpre).2.1, hq⟩
  · exact Or.inr ⟨(tQ m0, tstateBytes), .head _, (pre_ts hpre).footprint.1.2, hq⟩
  · exact Or.inr ⟨(mwQ m0, merkleBytes), .tail _ (.tail _ (.tail _ (.head _))),
      (pre_mw hpre).2.1, hq⟩
  · exact Or.inl hq

omit [Labels] in
theorem arrQ_zero : arrQ m0 0 = off (mwQ m0) 1808 := by
  rw [arrQ, Nat.mul_zero, Nat.add_zero]

omit [Labels] in
theorem arrQ_one : arrQ m0 1 = off (mwQ m0) 10848 := by
  rw [arrQ, Nat.mul_one]

theorem arrQ_toNat (L : Lay m0 a) {p : Nat} (hp : p < 2) :
    (arrQ m0 p).toNat = (mwQ m0).toNat + 1808 + 9040 * p := by
  have := L.nwM
  rw [arrQ, toNat_off (by omega)]
  omega

end


theorem arr_sel {m0 : MachineData} (j : Nat) :
    (if decide (j % 2 = 0) = true then arrQ m0 0 else arrQ m0 1) = arrQ m0 (j % 2) := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]

theorem arr_sel' {m0 : MachineData} (j : Nat) :
    (if decide (j % 2 = 0) = true then arrQ m0 1 else arrQ m0 0) = arrQ m0 ((j + 1) % 2) := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h' : (j + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (j + 1) % 2 = 0 := by omega
    simp [h, h']

variable [Host] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}
  {k : Nat}

/-- **One level climbed**: from `.L17` with `j < height` levels, the exit (a rejection),
`.L17` with `j + 1`, or `b24` after the last. -/
theorem climb_step (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hcl : ∀ a s ns, Spec (Labels.label NativeRustcVmX64.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    {root : RootW} (hok : RootOk s m0 root) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b20Offset)) (hI : CI a s Q m0 root j st.data)
    (hj : j < root.height) :
    Eventually (step1 Host.exe)
      (fun st' ↦ Goal a s Q m0 st' ∨ CI a s Q m0 root (j + 1) st'.data ∧
        (st'.pc = Host.addrOf (k + b20Offset) ∧ j + 1 < root.height ∨
          st'.pc = Host.addrOf (k + b24Offset) ∧ j + 1 = root.height)) st := by
  have L := lay hpre
  have hsp := L.sp
  have hsp8 := L.sp8
  have c := ctx hpre
  have hPl : (PQ Q).length ≤ 226 := length_PQ_le (pre_cap hpre)
  have hck := hI.ck
  obtain ⟨ns, sj, hrun, hts, hnodes, hnsl, hrdx⟩ := hI.run
  have hh := hok.height
  -- `b20`: the count below `227`.
  refine stepR hp hpre b20_in_code (by simp [b20]) exit_b20 ok_b20.1 (ret := 0) nofun hpc hck.fr
    fun st1 hf1 _ hd1 hm1 hpc1 ↦ ?_
  obtain ⟨-, hmem20, hR20⟩ := ok_b20
  have hd1 := hd1 hmem20
  have hc20 : (SBool.not (.cmp .ult .W64 (.reg .rdx) (.lit 227))).eval (envQ m0 st.data [] 0) =
      false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdx = _ from hrdx, ← u64_ofNat,
      show BitVec.ofNat 64 227 = (227 : Nat).toUInt64.toBitVec from rfl,
      ult_u64 (by omega) (by native_decide)]
    simp; omega
  simp only [PcOk, hc20, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b21`: `climb_level`.
  refine stepR hp hpre b21_in_code (by simp [b21]) exit_b21 ok_b21.1
    (ret := (Host.addrOf (k + b21Offset + b21.length)).toBitVec) (fun _ _ ↦ rfl)
    (hpc1.trans (by rw [Nat.add_assoc, b20_next])) hf1 fun st2 hf2 hs2 _ hm2 hpc2 ↦ ?_
  obtain ⟨-, hW21, hR21⟩ := ok_b21
  have hwf21 := wfR hpre hf1 (Host.addrOf (k + b21Offset + b21.length)).toBitVec
  have hs2' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (NativeRustcVm.InRange (fQ m0) 8) :=
    sameOutside_low hwf21 hm2 (r := 0) rfl (hi := 8) (by omega) hW21
  have hs2n : ∀ q, NativeRustcVm.InRange (fQ m0) 8 q →
      (rspOf m0).toNat - 208 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 200 := fun q hq ↦ by
    rw [inR (by rw [fQ_nat L]; omega), fQ_nat L] at hq; omega
  have hr12 : reg st1.data .r12 = BitVec.ofNat 64 j := (regK hm1 hR20 .r12 rfl rfl).trans hI.r12
  have hev : evenL.eval (envQ m0 st1.data [] (Host.addrOf (k + b21Offset + b21.length)).toBitVec) =
      decide (j % 2 = 0) := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st1.data .r12) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hr12, even_eval]
  have hrsi2 : reg st2.data .rsi = arrQ m0 (j % 2) := by
    rw [regV hm2 hR21 .rsi rfl rfl, Sym.eval, hev]
    show (if _ then reg st1.data .r14 else reg st1.data .r15) = _
    rw [(regK hm1 hR20 .r14 rfl rfl).trans hI.r14, (regK hm1 hR20 .r15 rfl rfl).trans hI.r15]
    exact arr_sel j
  have hrcx2 : reg st2.data .rcx = arrQ m0 ((j + 1) % 2) := by
    rw [regV hm2 hR21 .rcx rfl rfl, Sym.eval, hev]
    show (if _ then reg st1.data .r15 else reg st1.data .r14) = _
    rw [(regK hm1 hR20 .r14 rfl rfl).trans hI.r14, (regK hm1 hR20 .r15 rfl rfl).trans hI.r15]
    exact arr_sel' j
  have hrdi2 : reg st2.data .rdi = tQ m0 :=
    ((regK hm2 hR21 .rdi rfl rfl).trans (regK hm1 hR20 .rdi rfl rfl)).trans hI.rdi
  have hrdx2 : reg st2.data .rdx = BitVec.ofNat 64 ns.length :=
    ((regK hm2 hR21 .rdx rfl rfl).trans (regK hm1 hR20 .rdx rfl rfl)).trans hrdx
  have hp2 : j % 2 < 2 := Nat.mod_lt _ (by omega)
  have hp2' : (j + 1) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hlvA := arrQ_toNat L hp2
  have hnxA := arrQ_toNat L hp2'
  have hdiff : j % 2 ≠ (j + 1) % 2 := by omega
  have hts1 : TStateAt st1.data.dmem (tQ m0) a sj := by rw [hd1]; exact hts
  have hts2 : TStateAt st2.data.dmem (tQ m0) a sj :=
    ts_keep L hts1 (hm2.kept hwf21) hs2' fun q hq ↦ by
      have := hs2n q hq; have := L.sT; have := L.sA; omega
  have hn1 : NodesAt st1.data.dmem (arrQ m0 (j % 2)) ns := by rw [hd1]; exact hnodes
  have hn2 : NodesAt st2.data.dmem (arrQ m0 (j % 2)) ns :=
    nodes_keep hn1 hs2' (by rw [hlvA]; have := L.nwM; interval_cases (j % 2) <;> omega)
      fun q hq h' ↦ by
        rw [hlvA] at h'; have := hs2n q hq; have := L.sM; omega
  obtain ⟨hloc2, hrows2⟩ := keepLR L (hck.loc.of_eq hd1) (by rw [hd1]; exact hck.rows) hs2'
    fun q hq ↦ Or.inl (by have := hs2n q hq; omega)
  have hat := hf2.at_ L
  have hlv : (arrQ m0 (j % 2)).toNat + 40 * ns.length ≤ (mwQ m0).toNat + 19888 := by
    rw [hlvA]; omega
  have hnx : (arrQ m0 ((j + 1) % 2)).toNat + 9040 ≤ (mwQ m0).toNat + 19888 := by
    rw [hnxA]; omega
  have hlvnx : (arrQ m0 (j % 2)).toNat + 40 * ns.length ≤ (arrQ m0 ((j + 1) % 2)).toNat ∨
      (arrQ m0 ((j + 1) % 2)).toNat + 9040 ≤ (arrQ m0 (j % 2)).toNat := by
    have hpp : j % 2 = 0 ∧ (j + 1) % 2 = 1 ∨ j % 2 = 1 ∧ (j + 1) % 2 = 0 := by omega
    rw [hlvA, hnxA]
    rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
  have hmM := L.nwM
  have hsM := L.sM
  have htM := L.tM
  have hmA := L.mA
  have hmRc := L.mRc
  have hPre : ClimbLevelPre a sj ns st2.data := by
    refine ⟨c.stackOk hat le_climb, c.rcAt hat le_climb, by rw [hrdi2]; exact hts2,
      by rw [hrdi2]; exact c.tstateOk hat le_climb, ?_, by unfold queryCap; omega,
      by rw [hrsi2]; exact hn2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrdx2, toNat_ofNat' (by omega)]
    · rw [hrsi2]; show _ + 40 * ns.length ≤ _; omega
    · rw [hrsi2]; exact c.apart hat le_climb (apStk L (by unfold nodeBytes; omega))
    · rw [hrsi2, hrdi2]; show _ ∨ _; unfold tstateBytes nodeBytes; omega
    · rw [hrcx2, hrdi2]
      have hmapN : NativeRustcVm.Mapped m0.dmem (arrQ m0 ((j + 1) % 2)) (nodeBytes * queryCap) :=
        mapped_off (pre_mw hpre).1 (N := 19888) (by unfold nodeBytes queryCap; omega)
      refine ⟨Mapped.keeps hmapN hf2.frame.kept, ?_, ?_, ?_,
        c.apart hat le_climb (apStk L (by unfold nodeBytes queryCap; omega)), ?_⟩
      · show _ + 40 * 226 ≤ _; omega
      · show _ ∨ _; unfold tstateBytes nodeBytes queryCap; omega
      · show _ ∨ _; unfold nodeBytes queryCap; omega
      · show _ ∨ _; unfold nodeBytes queryCap; omega
    · rw [hrcx2, hrsi2]; show _ ∨ _; unfold nodeBytes queryCap; omega
    · rw [hrdi2, hrcx2]
      refine c.gotAt hat le_climb ((pre_got hpre).symbols (List.Sublist.cons_cons _ (List.nil_sublist _)))
        hf2.same (fun q hq ↦ chg_area hpre hq) fun l hl y hy ↦ ?_
      have hl' : l ∈ ["memcpy", "memset"] := by simp at hl; simp [hl]
      have hg := ((pre_got hpre).1 l hl').2.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hg _ (.head _)
      · exact hg _ (.tail _ (.head _))
      · have := hg _ (.tail _ (.tail _ (.tail _ (.head _))))
        simp only [NativeRustcX64.Apart, merkleBytes, nodeBytes, queryCap] at this ⊢
        omega
      · exact hg _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine call_then hpc2 (hcl _ _ _) hPre fun st3 hpc3 hrsp3 hpost ↦ ?_
  simp only [ClimbLevelPost, hrcx2, hrdi2] at hpost
  obtain ⟨hrax3, hsome, hnext, hso3, hsv3⟩ := hpost
  have hR3 : ∀ q, (NativeRustcVm.InRange (arrQ m0 ((j + 1) % 2)) (nodeBytes * queryCap) q ∨
      NativeRustcVm.InRange (tQ m0) tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow st2.data climbLevelStack) climbLevelStack q) →
      ((arrQ m0 ((j + 1) % 2)).toNat ≤ q.toNat ∧ q.toNat < (arrQ m0 ((j + 1) % 2)).toNat + 9040) ∨
      ((tQ m0).toNat ≤ q.toNat ∧ q.toNat < (tQ m0).toNat + 728) ∨
      ((rspOf m0).toNat - 1184 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 208) := by
    intro q hq
    rcases hq with hq | hq | hq
    · rw [inR (by unfold nodeBytes queryCap; omega)] at hq
      unfold nodeBytes queryCap at hq
      exact Or.inl hq
    · rw [show tstateBytes = 728 from rfl, inR L.nwT] at hq
      exact Or.inr (Or.inl hq)
    · have := callee_below L hf2 (Nc := climbLevelStack) (by native_decide) hq
      have e : climbLevelStack = 976 := by native_decide
      rw [e] at this
      refine Or.inr (Or.inr ?_)
      rwa [Nat.sub_sub] at this
  have hf3 : QF m0 8 st3.data :=
    QF.call L hf2 (Nc := climbLevelStack) (by native_decide) hsv3 hrsp3
      (R := fun q ↦ NativeRustcVm.InRange (arrQ m0 ((j + 1) % 2)) (nodeBytes * queryCap) q ∨
        NativeRustcVm.InRange (tQ m0) tstateBytes q) (fun q hq ↦ by
        have h3 := hR3 q (by rcases hq with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
        have := L.sT
        refine ⟨(chg_iff L).mpr ?_, by omega⟩
        rcases h3 with h | h | h
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inl h)
        · omega)
      (NativeRustcVm.SameOutside.mono hso3 fun q hq ↦ by
        rcases hq with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h)
  obtain ⟨hloc3, hrows3⟩ := keepLR L hloc2 hrows2 hso3 fun q hq ↦ by
    rcases hR3 q hq with h | h | h
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (by omega)
  -- `b22`: the result.
  refine stepR hp hpre b22_in_code (by simp [b22]) exit_b22 ok_b22.1 (ret := 0) nofun
    (hpc3.trans (by rw [Nat.add_assoc, b21_next])) hf3 fun st4 hf4 _ hd4 hm4 hpc4 ↦ ?_
  obtain ⟨-, hmem22, hR22⟩ := ok_b22
  have hd4 := hd4 hmem22
  have hrcx4 : reg st4.data .rcx = outQ m0 := by
    rw [regV hm4 hR22 .rcx rfl rfl]; exact load_ofMachine (r := 0) (o := 16) rfl hloc3.out
  have hrdi4 : reg st4.data .rdi = tQ m0 := by
    rw [regV hm4 hR22 .rdi rfl rfl]; exact load_ofMachine (r := 0) (o := 24) rfl hloc3.t
  have hrax : (SBool.not (.cmp .eq .W64 (.reg .rax) (.lit 1))).eval (envQ m0 st3.data [] 0) =
      !((climbLevel ns).run sj).isSome := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [show st3.data.regs.get64 .rax = _ from hrax3]
    cases ((climbLevel ns).run sj).isSome <;> native_decide
  simp only [PcOk, hrax] at hpc4
  cases hr : (climbLevel ns).run sj with
  | none =>
    simp only [hr, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc4
    refine .mono (exit_b25' hp hpre (hpc4.trans (by rw [hp.label label_21_at]; rfl)) hf4 hrcx4
      (run_climb_none hok hck.len (climbLevels_none (j := j + 1) (by omega) ?_))) fun _ h ↦ .inl h
    rw [climbLevels_succ, hrun]
    exact hr
  | some p =>
    obtain ⟨ps, s'⟩ := p
    simp only [hr, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc4
    obtain ⟨hrdx3, hps3⟩ := hsome ps s' hr
    have hts3 := hnext ps s' hr
    have hpsl := climbLevel_length ns sj hr
    -- `b23`: the next level.
    refine stepR hp hpre b23_in_code (by simp [b23]) exit_b23 ok_b23.1 (ret := 0) nofun
      (hpc4.trans (by rw [Nat.add_assoc, b22_next])) hf4 fun st5 hf5 _ hd5 hm5 hpc5 ↦ ?_
    obtain ⟨-, hmem23, hR23⟩ := ok_b23
    have hd5 := hd5 hmem23
    have hd35 : st5.data.dmem = st3.data.dmem := hd5.trans hd4
    have sv : ∀ r, calleeSaved r = true → reg st3.data r = reg st.data r := by
      intro r hr'
      cases r <;> first | exact absurd hr' (by native_decide) |
        exact ((hsv3.1 _ rfl).trans (regK hm2 hR21 _ rfl rfl)).trans (regK hm1 hR20 _ rfl rfl)
    have hr125 : reg st5.data .r12 = BitVec.ofNat 64 (j + 1) := by
      rw [regV hm5 hR23 .r12 rfl rfl]
      show BinOp.apply .add .W64 (reg st4.data .r12) (BitVec.ofNat 64 1) = _
      rw [regK hm4 hR22 .r12 rfl rfl, sv .r12 rfl, hI.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
    have hI' : CI a s Q m0 root (j + 1) st5.data := by
      refine ⟨⟨hf5, hloc3.of_eq hd35, by rw [hd35]; exact hrows3, hck.len, ?_, ?_⟩,
        ⟨ps, s', by rw [climbLevels_succ, hrun]; exact hr, by rw [hd35]; exact hts3,
          by rw [hd35]; exact hps3, by omega, ?_⟩, ?_, hr125, ?_, ?_, ?_⟩
      · rw [regK hm5 hR23 .rbx rfl rfl, regK hm4 hR22 .rbx rfl rfl, sv .rbx rfl]; exact hck.rbx
      · rw [regK hm5 hR23 .rcx rfl rfl]; exact hrcx4
      · rw [regK hm5 hR23 .rdx rfl rfl, regK hm4 hR22 .rdx rfl rfl]
        apply BitVec.eq_of_toNat_eq
        rw [hrdx3, toNat_ofNat' (by omega)]
      · rw [regK hm5 hR23 .rdi rfl rfl]; exact hrdi4
      · rw [regK hm5 hR23 .r13 rfl rfl, regK hm4 hR22 .r13 rfl rfl, sv .r13 rfl]; exact hI.r13
      · rw [regK hm5 hR23 .r14 rfl rfl, regK hm4 hR22 .r14 rfl rfl, sv .r14 rfl]; exact hI.r14
      · rw [regK hm5 hR23 .r15 rfl rfl, regK hm4 hR22 .r15 rfl rfl, sv .r15 rfl]; exact hI.r15
    have hc : (SBool.not (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.reg .r12) (.lit 1)))).eval
        (envQ m0 st4.data [] 0) = !decide (root.height = j + 1) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        Env.ofMachine_regs]
      rw [show st4.data.regs.get64 .r13 = _ from
          ((regK hm4 hR22 .r13 rfl rfl).trans (sv .r13 rfl)).trans hI.r13,
        show st4.data.regs.get64 .r12 = _ from
          ((regK hm4 hR22 .r12 rfl rfl).trans (sv .r12 rfl)).trans hI.r12,
        ← BitVec.ofNat_add, ofNat_eq_iff hh (by omega)]
    simp only [PcOk, hc] at hpc5
    by_cases hl : root.height = j + 1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hl]))] at hpc5
      exact .done _ (.inr ⟨hI', .inr ⟨hpc5.trans (by rw [Nat.add_assoc, b23_next]), hl.symm⟩⟩)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hl]))] at hpc5
      exact .done _ (.inr ⟨hI', .inl ⟨hpc5.trans (by rw [hp.label label_17_at]; rfl), by omega⟩⟩)

/-- **The levels**: from `.L15`, the exit (a rejection) or `.L24` with the top level. -/
theorem climb_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hcl : ∀ a s ns, Spec (Labels.label NativeRustcVmX64.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    {root : RootW} (hok : RootOk s m0 root) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b18Offset)) (h : L18 a s Q m0 root st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ Goal a s Q m0 st' ∨ st'.pc = Host.addrOf (k + b27Offset) ∧
        TI a s Q m0 root st'.data) st := by
  have L := lay hpre
  have hPl : (PQ Q).length ≤ 226 := length_PQ_le (pre_cap hpre)
  have hh := hok.height
  have hrs := h.rs
  have hlvl : (lvQ s Q root).length = (PQ Q).length := length_leaves _ _
  -- `b18`: the height.
  refine stepR hp hpre b18_in_code (by simp [b18]) exit_b18 ok_b18.1 (ret := 0) nofun hpc hrs.fr
    fun st1 hf1 _ hd1 hm1 hpc1 ↦ ?_
  obtain ⟨-, hmem18, hR18⟩ := ok_b18
  have hd1 := hd1 hmem18
  have hl80 : (envQ m0 st.data [] 0).load 0 80 8 = BitVec.ofNat 64 root.height := by
    rw [load_ofMachine (r := 0) (o := 80) rfl hrs.loc.h, u64_ofNat]
  have hr131 : reg st1.data .r13 = BitVec.ofNat 64 root.height :=
    (regV hm1 hR18 .r13 rfl rfl).trans hl80
  have hc18 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 80 8) (.load 0 80 8)) (.lit 0)).eval
      (envQ m0 st.data [] 0) = decide (root.height = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [hl80, ofNat_eq_iff hh (by native_decide)]
  simp only [PcOk, hc18] at hpc1
  by_cases h0 : root.height = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h0))] at hpc1
    -- `b26`: the output's address.
    refine stepR hp hpre b26_in_code (by simp [b26]) exit_b26 ok_b26.1 (ret := 0) nofun
      (hpc1.trans (by rw [hp.label label_23_at]; rfl)) hf1 fun st2 hf2 _ hd2 hm2 hpc2 ↦ ?_
    obtain ⟨-, hmem26, hR26⟩ := ok_b26
    have hd2 := hd2 hmem26
    have hd02 : st2.data.dmem = st.data.dmem := hd2.trans hd1
    simp only [PcOk] at hpc2
    refine .done _ (.inr ⟨hpc2.trans (by rw [Nat.add_assoc, b26_next]), ⟨hf2, hrs.loc.of_eq hd02,
      by rw [hd02]; exact hrs.rows, hrs.len, ?_, ?_⟩, ⟨lvQ s Q root, s1Q s Q root, ?_,
        by rw [hd02]; exact hrs.ts, ?_, by omega, ?_⟩, ?_⟩)
    · rw [regK hm2 hR26 .rbx rfl rfl, regK hm1 hR18 .rbx rfl rfl]; exact hrs.rbx
    · rw [regV hm2 hR26 .rcx rfl rfl]
      exact load_ofMachine (r := 0) (o := 16) rfl (by rw [hd1]; exact hrs.loc.out)
    · rw [h0]; rfl
    · rw [hd02, h0, Nat.zero_mod, arrQ_zero]; exact h.nodes
    · rw [regK hm2 hR26 .rdx rfl rfl, regK hm1 hR18 .rdx rfl rfl, hlvl]; exact hrs.rdx
    · rw [regK hm2 hR26 .r13 rfl rfl]; exact hr131
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h0))] at hpc1
  -- `b19`: the loop's start.
  refine stepR hp hpre b19_in_code (by simp [b19]) exit_b19 ok_b19.1 (ret := 0) nofun
    (hpc1.trans (by rw [Nat.add_assoc, b18_next])) hf1 fun st2 hf2 _ hd2 hm2 hpc2 ↦ ?_
  obtain ⟨-, hmem19, hR19⟩ := ok_b19
  have hd2 := hd2 hmem19
  have hd02 : st2.data.dmem = st.data.dmem := hd2.trans hd1
  have hrbx1 : reg st1.data .rbx = mwQ m0 := (regK hm1 hR18 .rbx rfl rfl).trans hrs.rbx
  have hI0 : CI a s Q m0 root 0 st2.data := by
    refine ⟨⟨hf2, hrs.loc.of_eq hd02, by rw [hd02]; exact hrs.rows, hrs.len,
      (regK hm2 hR19 .rbx rfl rfl).trans hrbx1, ?_⟩, ⟨lvQ s Q root, s1Q s Q root, rfl,
        by rw [hd02]; exact hrs.ts, by rw [hd02, Nat.zero_mod, arrQ_zero]; exact h.nodes, by omega,
        ?_⟩, ?_,
      regV hm2 hR19 .r12 rfl rfl, (regK hm2 hR19 .r13 rfl rfl).trans hr131, ?_, ?_⟩
    · rw [regV hm2 hR19 .rcx rfl rfl]
      exact load_ofMachine (r := 0) (o := 16) rfl (by rw [hd1]; exact hrs.loc.out)
    · rw [regK hm2 hR19 .rdx rfl rfl, regK hm1 hR18 .rdx rfl rfl, hlvl]; exact hrs.rdx
    · rw [regV hm2 hR19 .rdi rfl rfl]
      exact load_ofMachine (r := 0) (o := 24) rfl (by rw [hd1]; exact hrs.loc.t)
    · rw [regV hm2 hR19 .r14 rfl rfl]
      show BinOp.apply .add .W64 (reg st1.data .rbx) (BitVec.ofNat 64 1808) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hrbx1, arrQ_zero]
    · rw [regV hm2 hR19 .r15 rfl rfl]
      show BinOp.apply .add .W64 (reg st1.data .rbx) (BitVec.ofNat 64 10848) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hrbx1, arrQ_one]
  simp only [PcOk] at hpc2
  have hloop : ∀ {nn : Nat} {st' : MachineState},
      (st'.pc = Host.addrOf (k + b20Offset) ∧ ∃ j, root.height - j = nn ∧ j < root.height ∧
        CI a s Q m0 root j st'.data) →
      Eventually (step1 Host.exe) (fun st'' ↦ Goal a s Q m0 st'' ∨
        st''.pc = Host.addrOf (k + b24Offset) ∧ CI a s Q m0 root root.height st''.data) st' :=
    Sym.loop (fun nn (st' : MachineState) ↦ st'.pc = Host.addrOf (k + b20Offset) ∧
        ∃ j, root.height - j = nn ∧ j < root.height ∧ CI a s Q m0 root j st'.data)
      fun nn st' ⟨hpc', j, hjn, hj, hI⟩ ↦ by
        refine Eventually.mono (climb_step hp hpre hcl hok hpc' hI hj) fun st'' h' ↦ ?_
        rcases h' with h' | ⟨hI', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact .inl (.inl h')
        · exact .inr ⟨root.height - (j + 1), by omega, h1, j + 1, rfl, h2, hI'⟩
        · exact .inl (.inr ⟨h1, h2 ▸ hI'⟩)
  refine Eventually.bind (hloop ⟨hpc2.trans (by rw [Nat.add_assoc, b19_next]), 0, rfl,
    Nat.pos_of_ne_zero h0, hI0⟩) fun st3 h3 ↦ ?_
  rcases h3 with h3 | ⟨hpc3, hI3⟩
  · exact .done _ (.inl h3)
  -- `b24`: the count below `227`.
  obtain ⟨ns, sh, hrun, hts, hnodes, hnsl, hrdx⟩ := hI3.run
  refine stepR hp hpre b24_in_code (by simp [b24]) exit_b24 ok_b24.1 (ret := 0) nofun hpc3
    hI3.ck.fr fun st4 hf4 _ hd4 hm4 hpc4 ↦ ?_
  obtain ⟨-, hmem24, hR24⟩ := ok_b24
  have hd4 := hd4 hmem24
  have hc24 : (SBool.or (.cmp .ult .W64 (.reg .rdx) (.lit 226)) (.cmp .eq .W64 (.reg .rdx)
      (.lit 226))).eval (envQ m0 st3.data [] 0) = true := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [show st3.data.regs.get64 .rdx = _ from hrdx, ofNat_eq_iff (by omega) (by native_decide),
      ← u64_ofNat, show BitVec.ofNat 64 226 = (226 : Nat).toUInt64.toBitVec from rfl,
      ult_u64 (by omega) (by native_decide)]
    by_cases h230 : ns.length = 226 <;> simp [h230]; omega
  simp only [PcOk, hc24, ↓reduceIte] at hpc4
  refine .done _ (.inr ⟨hpc4.trans (by rw [hp.label label_24_at]; rfl), ⟨hf4,
    hI3.ck.loc.of_eq hd4, by rw [hd4]; exact hI3.ck.rows, hI3.ck.len,
    (regK hm4 hR24 .rbx rfl rfl).trans hI3.ck.rbx, (regK hm4 hR24 .rcx rfl rfl).trans hI3.ck.rcx⟩,
    ⟨ns, sh, hrun, by rw [hd4]; exact hts, by rw [hd4]; exact hnodes, hnsl,
      (regK hm4 hR24 .rdx rfl rfl).trans hrdx⟩, (regK hm4 hR24 .r13 rfl rfl).trans hI3.r13⟩)
end

end NativeRustcVmX64.Sumcheck.QueryOpenings
