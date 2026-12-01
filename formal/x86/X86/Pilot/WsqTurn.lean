module

public import X86.Pilot.WsqInner

/-!
# `sample_queries`' inner turn, its three ends
-/

namespace X86.Pilot.WsqTurn

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqWalks X86.Pilot.WsqModel X86.Pilot.WsqEntry X86.Pilot.WsqSetup X86.Pilot.WsqAlloc
open X86.Pilot.WsqSample X86.Pilot.WsqElem X86.Pilot.WsqInner
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The return**: the last chunk stored, `out` written, the frame popped. -/
theorem retLeaf {k : Nat} {m : MachineData} (hpre : Pre m) {d : Nat} (hd : blOf m = 2 ^ d) (hd1 : 1 ≤ d)
    (hd64 : d < 64) {q : BitVec 64} {acc : List (BitVec 64)} {v : BitVec 64 × BitVec 64} {j : Nat}
    {st st' : MachineState} (hI : Inner k m d q acc v j st) (hwf : (env84 k m q (acc.length + j) st.data).WF)
    (hm' : Match (env84 k m q (acc.length + j) st.data) w84.S2 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 144 8).eval (env84 k m q (acc.length + j) st.data)))
    (hcnt : acc.length + j + 1 = cntOf m) : Ret m st' := by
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
  have hrdi : st.data.regs.get64 .rdi = q := hfx.rdi
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (acc.length + j) := hI.rbp
  have hld : ∀ o, o + 8 ≤ 152 → (Sym.load 0 o 8).eval (env84 k m q (acc.length + j) st.data) =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hBk ho
  ok_split w84_ok2 with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  have hn : min (128 / d) (cntOf m - acc.length) = j + 1 := by omega
  have hr : round (blOf m) d (cntOf m) acc.length v = (List.range (j + 1)).map (chunk (blOf m) d v) := by
    unfold round; rw [hn]
  have hlen : (acc ++ round (blOf m) d (cntOf m) acc.length v).length = cntOf m := by
    rw [hr]; simp only [List.length_append, List.length_map, List.length_range]; omega
  have hfr := fr3 hm' hwf a15 (c1 := 40) (c2 := 8) (c3 := 24) (by decide) (by decide) (by decide) (by decide)
  have bB := b_base hpre
  have sW := hpre.sW
  have sO := hpre.sO
  have g := hF.2.2.2
  have oG := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at bB sW sO g oG
  unfold NoWrap at b0
  unfold cntOf at g
  have hwo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym w84.S2.mem 2 o 8).eval (env84 k m q (acc.length + j) st.data) :=
    fun o ho => hm'.word hwf (r := 2) (by rw [a16]; rfl) rfl ho
  have hjd : j * d < 128 := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp (Nat.lt_min.mp hj).1
    rw [Nat.succ_mul] at this
    omega
  have hmask : reg m .rdx - 1#64 = BitVec.ofNat 64 (blOf m - 1) := by
    apply BitVec.eq_of_toNat_eq
    have := hpre.bl2
    unfold blOf at this ⊢
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hel : word st'.data.dmem (eA q (acc.length + j)) = chunk (blOf m) d v j := by
    have h := hm'.word hwf (r := 1) (o := 0) (by rw [a16]; rfl) rfl (by decide)
    rw [add_ofNat_zero, a0, elem_eval _ hjd hI.r13 hI.r11 hI.r14 hI.rdx, hmask] at h
    exact h
  have hself : ∀ i < 328, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hfr _ fun h => by
    have hn := RustAlloc.not_fresh hF (hpre.sMap i hi)
    clear bB g oG oW aqB aqO
    rcases h with h | h | h
    · revert h; range_omega
    · exact hn (by revert h; unfold eA cntOf; range_omega)
    · revert h; range_omega
  have hblk : blk m st'.data = q := by
    unfold blk; rw [hwo 8 (by decide), a11, hld 24 (by decide)]; exact hfx.s24
  have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hfr fun i hi h => by
    clear sW sO oW aqB aqO
    rcases h with h | h | h <;> revert h <;> (try unfold eA) <;> range_omega
  have hdone : ∀ t < cntOf m, word st'.data.dmem (q + BitVec.ofNat 64 (8 * t)) =
      (acc ++ round (blOf m) d (cntOf m) acc.length v).getD t 0 := fun t ht => by
    rw [hr, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
    rcases Nat.lt_or_ge t (acc.length + j) with h | h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hLl]; exact h),
        ← List.getD_eq_getElem?_getD, ← hfx.done t (by rw [hLl]; exact h)]
      exact hfr.word fun i hi h' => by
        clear bB sW sO g oG oW
        rcases h' with h' | h' | h' <;> revert h' <;> (try unfold eA) <;> range_omega
    · obtain rfl : t = acc.length + j := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hLl), hLl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [← hel]
      rfl
  obtain ⟨f, hgo, hf⟩ := hI.go
  have hres : res m d = (acc ++ round (blOf m) d (cntOf m) acc.length v, spongeOf st.data.dmem (selfOf m)) := by
    rw [← hgo]; exact go_done _ _ (by omega)
  refine ⟨exit_ret (r := 0) rfl hBk (by decide) (hfx.cf.word_at (by simp [ws, ws0])) hpc',
    exit_rsp hm' rfl a6 (by rw [← b_add m, BitVec.add_assoc]; rfl), fun h => absurd hd (h d), fun d' hd' => ?_,
    ?_, fun r hr => ?_, hfx.cf.kept.trans (hm'.kept hwf), hm'.df.trans hfx.cf.df⟩
  · obtain rfl : d' = d := by rw [← Nat.log2_two_pow (n := d'), ← hd', hd, Nat.log2_two_pow]
    refine ⟨?_, ?_, by rw [hres]; exact hlen, fun h => absurd h (by omega), fun _ => ⟨by rw [hblk]; exact hfx.q0,
      by rw [hblk]; exact hfx.al, by rw [hblk]; exact ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm'.kept hwf), hF.2.2.2⟩,
      by rw [hblk]; exact ⟨by rw [hlv]; exact hfx.adds.1, fun a ha => by rw [hlv]; exact hfx.adds.2 a ha, hfx.adds.3⟩,
      fun t ht => by rw [hblk, hdone t ht, hres]⟩, by rw [hres, spongeOf_congr hfx.n4 hself]⟩
    · rw [← add_ofNat_zero (outOf m), hwo 0 (by decide), a12, hld 16 (by decide)]
      exact hfx.cf.word_at (by simp [ws])
    · rw [hwo 16 (by decide), a13]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      rw [hrbp, addN, hcnt]
      exact BitVec.eq_of_toNat_eq (by unfold cntOf; simp)
  · rw [hblk]
    refine (hfx.frame.trans hfr).mono fun a ha => ?_
    rcases ha with (h | h | h | h) | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inr (.inr (b_win hpre (by revert h; range_omega)))))
    · exact .inr (.inr (.inl (by revert h; unfold eA cntOf; range_omega)))
    · exact .inl h
  · have h := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [reg_of hm' a3, hld 96 (by decide)]; exact hfx.cf.word_at (by simp [ws, ws0])
    · rw [reg_of hm' a5, hld 136 (by decide)]; exact hfx.cf.word_at (by simp [ws, ws0])
    · rw [reg_of hm' a7, hld 104 (by decide)]; exact hfx.cf.word_at (by simp [ws, ws0])
    · rw [reg_of hm' a8, hld 112 (by decide)]; exact hfx.cf.word_at (by simp [ws, ws0])
    · rw [reg_of hm' a9, hld 120 (by decide)]; exact hfx.cf.word_at (by simp [ws, ws0])
    · rw [reg_of hm' a10, hld 128 (by decide)]; exact hfx.cf.word_at (by simp [ws, ws0])


/-- **An inner turn**: the chunk stored; the next chunk, the next sample, or the return. -/
theorem stepE {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d : Nat} (hd : blOf m = 2 ^ d)
    (hd1 : 1 ≤ d) (hd64 : d < 64) {q : BitVec 64} {acc : List (BitVec 64)} {v : BitVec 64 × BitVec 64} {j : Nat}
    {st : MachineState} (hI : Inner k m d q acc v j st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Inner k m d q acc v (j + 1) st' ∨
      Outer k m d q (acc ++ round (blOf m) d (cntOf m) acc.length v) st') st := by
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
    refine .done _ (.inr (.inl ⟨hfix, hpc', hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨f, by rw [hsg hself]; exact hgo, hf⟩⟩))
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
    refine .done _ (.inr (.inr ⟨hr ▸ hfix, hpc', ?_, ?_, ⟨f, by rw [hsg hself]; exact hgo, ?_⟩⟩))
    · show st'.data.regs.get64 .rbp = _; rw [reg_of hm' ok1.rbp]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      rw [hrbp, addN, hr]
      simp only [List.length_append, List.length_map, List.length_range]
      rfl
    · show st'.data.regs.get64 .r14 = _; rw [reg_of hm' a6, hld 64 (by decide), h64]
    · rw [hr]; simp only [List.length_append, List.length_map, List.length_range]; omega
  · -- the return
    have hc1 : ¬acc.length + j + 1 < cntOf m := fun h => absurd ((hU _ hc.1).mpr h) (by decide)
    exact .done _ (.inl (retLeaf hpre hd hd1 hd64 hI hwf hm' hpc' (by omega)))
  · -- `grow_one`, refuted: the length is below the capacity
    exfalso
    have h1 : (SBool.not (SBool.cmp .eq .W64 (.reg .rbp) (.reg .r8))).eval (env84 k m q (acc.length + j) st.data) =
      false := hc.1
    simp only [SBool.eval, Sym.eval, eqN, env84, Env.ofMachine_regs, hrbp, hr8, BitVec.toNat_ofNat,
      Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega


end

end X86.Pilot.WsqTurn
