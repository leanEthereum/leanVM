module

public import X86.Pilot.WsqTurn

/-!
# `sample_queries`' inner turn, the sponge's ground word kept

`WsqTurn.stepE` also carrying the word at the sponge's base: no end of the turn writes the sponge.
-/

namespace X86.Pilot.WsqGTurn

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqWalks X86.Pilot.WsqModel X86.Pilot.WsqEntry X86.Pilot.WsqSetup X86.Pilot.WsqAlloc
open X86.Pilot.WsqSample X86.Pilot.WsqElem X86.Pilot.WsqInner X86.Pilot.WsqTurn
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)

@[expose] public section

variable [AllocModel] [XHostV]

/-- The return's walk keeps the sponge's ground word. -/
theorem retSelf {k : Nat} {m : MachineData} (hpre : Pre m) {d : Nat} {q : BitVec 64} {acc : List (BitVec 64)}
    {v : BitVec 64 × BitVec 64} {j : Nat} {st st' : MachineState} (hI : Inner k m d q acc v j st)
    (hwf : (env84 k m q (acc.length + j) st.data).WF)
    (hm' : Match (env84 k m q (acc.length + j) st.data) w84.S2 st'.data) :
    word st'.data.dmem (selfOf m) = word st.data.dmem (selfOf m) := by
  have hfx := hI.fix
  have hLl : (acc ++ (List.range j).map (chunk (blOf m) d v)).length = acc.length + j := by simp
  have hlt := hfx.lt
  rw [hLl] at hlt
  obtain ⟨hB, hW, hsp, hsp8, hBm⟩ := geo hpre
  have hF := hfx.fresh
  have hFn := hF.1
  unfold NoWrap at hFn
  have hc := hlt
  unfold cntOf at hc hFn
  have hnB : NoWrap (B m) 152 := by unfold NoWrap; omega
  have aqB := AllocZeroed.fresh_apart hF (by unfold cntOf; omega) hBm (by decide) hnB
  have aqO := AllocZeroed.fresh_apart hF (by unfold cntOf; omega) hpre.oMap (by decide) hpre.oNw
  unfold Apart at aqB aqO
  unfold cntOf at aqB aqO
  pre_facts hpre
  have hEa : (eA q (acc.length + j)).toNat = q.toNat + 8 * (acc.length + j) := toNat_add_ofNat _ _ (by omega)
  ok_split w84_ok2 with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  have hfr := fr3 hm' hwf a15 (c1 := 40) (c2 := 8) (c3 := 24) (by decide) (by decide) (by decide) (by decide)
  have sW := hpre.sW
  have sO := hpre.sO
  unfold Apart at sW sO
  have hself : ∀ i < 328, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hfr _ fun h => by
    have hn := RustAlloc.not_fresh hF (hpre.sMap i hi)
    clear aqB aqO
    rcases h with h | h | h
    · revert h; range_omega
    · exact hn (by revert h; unfold eA cntOf; range_omega)
    · revert h; range_omega
  exact word_congr fun i hi => hself i (by omega)


/-- **An inner turn**, the ground word kept. -/
theorem stepEG {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d : Nat} (hd : blOf m = 2 ^ d)
    (hd1 : 1 ≤ d) (hd64 : d < 64) {q : BitVec 64} {acc : List (BitVec 64)} {v : BitVec 64 × BitVec 64} {j : Nat}
    {st : MachineState} (hI : Inner k m d q acc v j st) (hg : word st.data.dmem (selfOf m) = 0) :
    Eventually (stepX) (fun st' => (Ret m st' ∨ Inner k m d q acc v (j + 1) st' ∨
      Outer k m d q (acc ++ round (blOf m) d (cntOf m) acc.length v) st') ∧
      word st'.data.dmem (selfOf m) = 0) st := by
  have hfx := hI.fix
  have hLl : (acc ++ (List.range j).map (chunk (blOf m) d v)).length = acc.length + j := by simp
  have hlt := hfx.lt
  rw [hLl] at hlt
  have hj := hI.hj
  have hjn := (Nat.lt_min.mp hj).2
  obtain ⟨hB, hW, hsp, hsp8, hBm⟩ := geo hpre
  have hF := hfx.fresh
  have hFn := hF.1
  unfold NoWrap at hFn
  have hc := hlt
  unfold cntOf at hc hFn hjn
  have hnB : NoWrap (B m) 152 := by unfold NoWrap; omega
  have aqB := AllocZeroed.fresh_apart hF (by unfold cntOf; omega) hBm (by decide) hnB
  have aqO := AllocZeroed.fresh_apart hF (by unfold cntOf; omega) hpre.oMap (by decide) hpre.oNw
  have oW := hpre.oW
  unfold Apart at aqB aqO oW
  unfold cntOf at aqB aqO
  pre_facts hpre
  have hEa : (eA q (acc.length + j)).toNat = q.toNat + 8 * (acc.length + j) := toNat_add_ofNat _ _ (by omega)
  have hBk : Mapped st.data.dmem (B m) 152 := hBm.of_kept hfx.cf.kept
  have hok : Mapped st.data.dmem (outOf m) 24 := hpre.oMap.of_kept hfx.cf.kept
  have hEk : Mapped st.data.dmem (eA q (acc.length + j)) 8 :=
    mapped_sub hF.2.2.1 hF.1 (by omega) (by unfold cntOf; omega)
  have hwf : (env84 k m q (acc.length + j) st.data).WF := by unfold env84; env_auto
  have hrdi : st.data.regs.get64 .rdi = q := hfx.rdi
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (acc.length + j) := hI.rbp
  have hld : ∀ o, o + 8 ≤ 152 → (Sym.load 0 o 8).eval (env84 k m q (acc.length + j) st.data) =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hBk ho
  have h56 : (Sym.load 0 56 8).eval (env84 k m q (acc.length + j) st.data) = outOf m := by
    rw [hld 56 (by decide)]; exact hfx.cf.word_at (by simp [ws, outOf])
  have hal : BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbp)
      (BitVec.ofNat 64 8)) = eA q (acc.length + j) := by
    rw [hrdi, hrbp]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, eA]
    omega
  have hm : Match (env84 k m q (acc.length + j) st.data) S84 st.data := by
    unfold env84; match_auto using [S84] [hfx.rsp, h56, hal, eA]
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 j := hI.r15
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (min (128 / d) (cntOf m - acc.length)) := hI.r12
  have hr8 : st.data.regs.get64 .r8 = reg m .rcx := hfx.r8
  have hn64 : min (128 / d) (cntOf m - acc.length) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
  have h64 : word st.data.dmem (B m + BitVec.ofNat 64 64) = reg m .rcx := hfx.cf.word_at (by simp [ws])
  have hsg : ∀ {st' : MachineState}, (∀ i < 328, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i)) →
      spongeOf st'.data.dmem (selfOf m) = spongeOf st.data.dmem (selfOf m) := fun h => spongeOf_congr hfx.n4 h
  -- the inner loop's test: `j + 1 < n`
  have hT : ∀ b, (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .r15) (.lit 1)) (.reg .r12)).eval
      (env84 k m q (acc.length + j) st.data) = b → (b = true ↔ j + 1 < min (128 / d) (cntOf m - acc.length)) := by
    intro b hb
    rw [← hb]
    simp only [SBool.eval, Sym.eval, ultN, decide_eq_true_eq, env84, Env.ofMachine_regs, hr15, hr12, addN,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn64]
  -- the outer loop's test: `len + j + 1 < count`
  have hU : ∀ b, (SBool.and (.not (.cmp .ult .W64 (.load 0 64 8) (.bin .add .W64 (.reg .rbp) (.lit 1))))
      (.not (.cmp .eq .W64 (.load 0 64 8) (.bin .add .W64 (.reg .rbp) (.lit 1))))).eval
      (env84 k m q (acc.length + j) st.data) = b → (b = true ↔ acc.length + j + 1 < cntOf m) := by
    intro b hb
    rw [← hb]
    simp only [SBool.eval, Sym.eval, ultN, eqN, env84, Env.ofMachine_regs, hrbp, addN, BitVec.toNat_ofNat]
    rw [show (Env.ofMachine st.data [(B m, 152), (eA q (acc.length + j), 8), (outOf m, 24)] (fun _ => 0)
      (Host.addrOf (k + 95)).toBitVec).load 0 64 8 = _ from hld 64 (by decide), h64, Nat.mod_eq_of_lt (by omega)]
    unfold cntOf
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  walk_leaves hp w84 hwf hI.pc hm []
  · -- the next chunk
    have hc1 := (hT _ hc.1).mp rfl
    obtain ⟨hfix, hself⟩ := fixNext hpre hd1 hd64 hfx hj (by omega) hI.r14 hI.r13 hI.r11 hI.rdx hI.rbp ok0 hm' hwf
    obtain ⟨f, hgo, hf⟩ := hI.go
    refine .done _ ⟨.inr (.inl ⟨hfix, hpc', hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨f, by rw [hsg hself]; exact hgo, hf⟩⟩), (word_congr fun i hi => hself i (by omega)).trans hg⟩
    · show st'.data.regs.get64 .rbp = _; rw [reg_of hm' ok0.rbp]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _; rw [hrbp, addN]; rfl
    · show st'.data.regs.get64 .r15 = _; rw [reg_of hm' ok0.r15]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _; rw [hr15, addN]
    · ok_split w84_ok0 with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
      show st'.data.regs.get64 .r14 = _; rw [reg_of hm' a6]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .r14) = _
      rw [show st.data.regs.get64 .rsi = _ from hI.rsi, show st.data.regs.get64 .r14 = _ from hI.r14, addN,
        Nat.succ_mul, Nat.add_comm]
    · show st'.data.regs.get64 .r12 = _; rw [reg_of hm' ok0.r12]; exact hI.r12
    · show st'.data.regs.get64 .r13 = _; rw [reg_of hm' ok0.r13]; exact hI.r13
    · show st'.data.regs.get64 .r11 = _; rw [reg_of hm' ok0.r11]; exact hI.r11
    · show st'.data.regs.get64 .rdx = _; rw [reg_of hm' ok0.rdx]; exact hI.rdx
    · show st'.data.regs.get64 .rsi = _; rw [reg_of hm' ok0.rsi]; exact hI.rsi
  · -- the next sample
    have hc1 := (hU _ hc.1).mp rfl
    have hc2 : ¬j + 1 < min (128 / d) (cntOf m - acc.length) := fun h => absurd ((hT _ hc.2.1).mpr h) (by decide)
    have hn : min (128 / d) (cntOf m - acc.length) = j + 1 := by omega
    obtain ⟨hfix, hself⟩ := fixNext hpre hd1 hd64 hfx hj hc1 hI.r14 hI.r13 hI.r11 hI.rdx hI.rbp ok1 hm' hwf
    have hr : round (blOf m) d (cntOf m) acc.length v = (List.range (j + 1)).map (chunk (blOf m) d v) := by
      unfold round; rw [hn]
    obtain ⟨f, hgo, hf⟩ := hI.go
    ok_split w84_ok1 with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    refine .done _ ⟨.inr (.inr ⟨hr ▸ hfix, hpc', ?_, ?_, ⟨f, by rw [hsg hself]; exact hgo, ?_⟩⟩),
      (word_congr fun i hi => hself i (by omega)).trans hg⟩
    · show st'.data.regs.get64 .rbp = _; rw [reg_of hm' ok1.rbp]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      rw [hrbp, addN, hr]
      simp only [List.length_append, List.length_map, List.length_range]
      rfl
    · show st'.data.regs.get64 .r14 = _; rw [reg_of hm' a6, hld 64 (by decide), h64]
    · rw [hr]; simp only [List.length_append, List.length_map, List.length_range]; omega
  · -- the return
    have hc1 : ¬acc.length + j + 1 < cntOf m := fun h => absurd ((hU _ hc.1).mpr h) (by decide)
    exact .done _ ⟨.inl (retLeaf hpre hd hd1 hd64 hI hwf hm' hpc' (by omega)),
      (retSelf hpre hI hwf hm').trans hg⟩
  · -- `grow_one`, refuted: the length is below the capacity
    exfalso
    have h1 : (SBool.not (SBool.cmp .eq .W64 (.reg .rbp) (.reg .r8))).eval (env84 k m q (acc.length + j) st.data) =
      false := hc.1
    simp only [SBool.eval, Sym.eval, eqN, env84, Env.ofMachine_regs, hrbp, hr8, BitVec.toNat_ofNat,
      Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega

end

end X86.Pilot.WsqGTurn
