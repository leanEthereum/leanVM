module

public import X86.Pilot.NC10TaskCall

/-!
# `New_call_10`'s task turn after `vec!`: `tasks[t]` read (56 to 61), then the stage head or the tail (61 to 86, 464)

`tasks[t]` has its chunks nonempty (`Pre.nchPos`), so the trap after reading it is refuted. From 61, column 0's
length `L` decides: `L = 0` goes to the tail with no row to write, else the stage head of stage 0 with the stage count
`(L + 63) / 64` at frame offset 176 (`nstS_eval`).
-/

namespace X86.Pilot.NC10TaskMid

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks X86.Pilot.NC10TaskKit X86.Pilot.NC10TaskCall

@[expose] public section

section
variable [AllocModel]

/-- `tasks[t]`'s place and its words. -/
theorem tv_nat {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < eOf m) :
    (tv m t).toNat = (tasksP m).toNat + 24 * t ∧ (tasksP m).toNat + 24 * tlenOf m ≤ 2 ^ 64 ∧ t < tlenOf m := by
  have hn := hpre.tNw
  have he := hpre.eLe
  unfold NoWrap at hn
  exact ⟨toNat_add_ofNat _ _ (by omega), hn, by omega⟩

theorem tv_word {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (XT m t)) {o : Nat} (ho : o + 8 ≤ 24) :
    word d (tv m t + BitVec.ofNat 64 o) = word m.dmem (tv m t + BitVec.ofNat 64 o) := by
  obtain ⟨-, -, h3⟩ := tv_nat hpre ht
  have h := tasks_word hpre (Nat.le_of_lt ht) hf (o := 24 * t + o) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at h

end


/-- The frame offsets of the words at 61. -/
theorem wsV24_off {m : MachineData} {t : Nat} {c p : BitVec 64} {q : Nat × BitVec 64}
    (hq : q ∈ wsV m t c p ++ [(24, chP m t)]) : q.1 + 8 ≤ 392 := by
  have h := List.mem_map_of_mem (f := Prod.fst) hq
  rw [show (wsV m t c p ++ [((24 : Nat), chP m t)]).map Prod.fst = [336, 344, 352, 360, 368, 376, 384, 8, 48, 120,
    128, 136, 144, 160, 184, 192, 200, 208, 216, 240, 72, 312, 320, 328, 24] from rfl] at h
  generalize q.1 = o at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem addW (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The chunks' end as `w61` computes it. -/
theorem rbp_eq (a x : BitVec 64) :
    BinOp.apply .add .W64 a (BinOp.apply .shl .W64 x (BitVec.ofNat 64 4)) = a + BitVec.ofNat 64 (16 * x.toNat) := by
  rw [addW, X86.Pilot.HashMany.shlN _ (by decide), Nat.mul_comm]

section
variable [AllocModel] [Host]

/-- **`tasks[t]` read**: its chunks and their count. -/
theorem s56 {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64}
    (st : MachineState) (hT : At56 k cv m t c p st) : Eventually (step1 Host.exe) (At61 k cv m t c p) st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  obtain ⟨e1, e2, e3⟩ := tv_nat hpre hT.hi
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have fT := hpre.fT
  unfold Apart at fT
  have hte : t ≤ eOf m := Nat.le_of_lt hT.hi
  obtain ⟨tM, tN⟩ := part_ok hpre.tMap hpre.tNw hk (b := tv m t) (n := 24) (by omega_only [e1])
    (by omega_only [e1, e3])
  let E := Env.ofMachine st.data [(G m, 392), (tv m t, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩, ⟨tM, tN⟩] [g0, g1, g2, fT, e1, e3]
  have hm : Match E S56a st.data := by match_with using [S56a] [hT.rsp, hT.rbx] [g0, g1, g2]
  have hL : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (tv m t + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl tM ho).trans (tv_word hpre hT.hi hT.frame ho)
  have hl16 := hL 16 (by decide)
  have hn0 : (word m.dmem (tv m t + BitVec.ofNat 64 16)).toNat ≠ 0 := hpre.nchPos t ⟨hT.lo, hT.hi⟩
  ok_split w56a_ok with a0kp a0bp a0sp a0mem a1kp a1ax a1bp a1sp a1w24 a1ww a1rg
  walk_open hp w56a hwf hT.pc hm [hl16] [hn0] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hfw := frR hm1 hwf a1ww (r := 0) rfl rfl
  have hw24 : word st1.data.dmem (G m + BitVec.ofNat 64 24) = chP m t := by
    rw [hm1.word hwf (r := 0) (sz := 392) (by rw [a1rg]; rfl) rfl (by decide), a1w24]
    exact hL 8 (by decide)
  refine .done _ ⟨hpc1, hT.lo, hT.hi, by reg_fast [hT.rsp] [], ?_, ?_,
    by show st1.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
    by show st1.data.regs.get64 .r13 = _; reg_fast [hT.r13] [],
    Stg.keep hT.stg hk1 (live_walk hpre (by decide) hfw),
    ⟨WordsAt.append (WordsAt.walk1 hT.cf.words hm1 hwf a1ww (r := 0) (sz := 392) rfl
      (by simp [wordsAvoid, wsV, wsT, wsE, wsX]) (by decide))
      fun q hq => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact hw24, hm1.df.trans hT.cf.df, hT.cf.kept.trans hk1⟩,
    (hT.frame.trans hfw).mono fun q h => h.elim id fun h => nc_xt (nc_frR hpre (by decide) h),
    dones_keep hpre hte hT.done hfw fun q h => nc_frR hpre (by decide) h⟩
  · show st1.data.regs.get64 .rax = _
    rw [reg_of hm1 a1ax]
    exact hL 8 (by decide)
  · show st1.data.regs.get64 .rbp = _
    rw [reg_of hm1 a1bp]
    exact hl16


/-- **Column 0's length decides**: the tail for an empty task, else stage 0's head. -/
theorem s61 {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) {t : Nat} {c p : BitVec 64}
    (st : MachineState) (hT : At61 k cv m t c p st) :
    Eventually (step1 Host.exe) (fun st' => At86 k cv m t 0 c p st' ∨ AtTail k cv m t c p st') st := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have ht : InT m t := ⟨hT.lo, hT.hi⟩
  have hk : Kept m.dmem st.data.dmem := hT.cf.kept
  have fC := hpre.fCh t ht
  have cN := hpre.chNw t ht
  have n0 := hpre.nchPos t ht
  have big := hpre.big
  unfold Apart at fC
  unfold NoWrap at cN
  have hte : t ≤ eOf m := Nat.le_of_lt hT.hi
  obtain ⟨cM, cNw⟩ := part_ok (hpre.chMap t ht) (hpre.chNw t ht) hk (b := chP m t) (n := 16) (Nat.le_refl _)
    (by omega_only [n0])
  let E := Env.ofMachine st.data [(G m, 392), (chP m t, 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm.of_kept hk, fn⟩, ⟨cM, cNw⟩] [g0, g1, g2, fC, cN, n0]
  have hm : Match E S61 st.data := by match_with using [S61] [hT.rsp, hT.rax] [g0, g1, g2]
  have hl8 : E.load 1 8 8 = word m.dmem (chP m t + BitVec.ofNat 64 8) :=
    (load_eq (r := 1) rfl cM (by decide)).trans (chunks_word hpre ht hte hT.frame (by omega_only [n0]))
  have hlen : lenOf m t = (word m.dmem (chP m t + BitVec.ofNat 64 8)).toNat := rfl
  have hW : ∀ o v, (o, v) ∈ wsV m t c p ++ [(24, chP m t)] → E.load 0 o 8 = v := fun o v h =>
    (load_eq (r := 0) rfl (fm.of_kept hk) (wsV24_off h)).trans (hT.cf.words _ h)
  ok_split w61_ok with b0kp b0sp b0w176 b0ww b0rg b1kp b1ax b1bp b1sp b1rg b1ww
  walk_open hp w61 hwf hT.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hz : (word m.dmem (chP m t + BitVec.ofNat 64 8)).toNat = 0 := by leaf_only hc1 [hl8] []
    have hfw := frR hm1 hwf b0ww (r := 0) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine .done _ (.inr ⟨hpc1, hT.lo, hT.hi, by reg_fast [hT.rsp] [],
      by show st1.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
      by show st1.data.regs.get64 .r13 = _; reg_fast [hT.r13] [],
      Stg.keep hT.stg hk1 (live_walk hpre (by decide) hfw),
      ⟨WordsAt.sub (WordsAt.walk1 hT.cf.words hm1 hwf b0ww (r := 0) (sz := 392) rfl
        (by simp [wordsAvoid, wsV, wsT, wsE, wsX]) (by decide)) fun q hq => ?_, hm1.df.trans hT.cf.df,
        hT.cf.kept.trans hk1⟩,
      (hT.frame.trans hfw).mono fun q h => h.elim (xt_mono (by omega_only [])) fun h =>
        nc_xt (nc_frR hpre (by decide) h), fun t' h1 h2 => ?_⟩)
    · simp only [wsL, wsV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
    · rcases Nat.lt_or_ge t' t with h3 | h3
      · exact dones_keep hpre hte hT.done hfw (fun q h => nc_frR hpre (by decide) h) t' h1 h3
      · have e : t' = t := by omega_only [h2, h3]
        subst e
        exact fun _ _ i _ hl => absurd hl (by rw [hlen, hz]; omega_only [])
  · have hnz : (word m.dmem (chP m t + BitVec.ofNat 64 8)).toNat ≠ 0 := by leaf_only hc1 [hl8] []
    have hfw := frR hm1 hwf b1ww (r := 0) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hsv := words_walk hm1 hwf (r := 0) (sz' := 392) (by rw [b1rg]; rfl) rfl w61_syms
    simp only [List.map_cons, List.map_nil] at hsv
    have hbp : BinOp.apply .add .W64 (E.load 0 24 8) (BinOp.apply .shl .W64 (E.regs .rbp) (BitVec.ofNat 64 4)) =
        chP m t + BitVec.ofNat 64 (16 * nch m t) := by
      rw [hW 24 (chP m t) (by simp), show E.regs .rbp = _ from hT.rbp, rbp_eq]
      rfl
    have h2 : WordsAt st1.data.dmem (G m) [(168, BitVec.ofNat 64 t), (32, chP m t + BitVec.ofNat 64 (16 * nch m t)),
        (80, BitVec.ofNat 64 (16384 * t + 256 * 0)), (112, BitVec.ofNat 64 (512 * 0)),
        (16, BitVec.ofNat 64 (64 * widthOf m)), (88, p), (152, BitVec.ofNat 64 (4096 * t)),
        (176, BitVec.ofNat 64 (nst m t))] := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hsv (168, (Sym.reg .r12).eval E) (by simp)).trans hT.r12
      · exact (hsv (32, (Sym.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.reg .rbp) (.lit 4))).eval E)
          (by simp)).trans hbp
      · exact (hsv (80, (Sym.load 0 72 8).eval E) (by simp)).trans
          ((hW 72 (BitVec.ofNat 64 (16384 * t)) (by simp [wsV, wsT])).trans (by rw [Nat.mul_zero, Nat.add_zero]))
      · exact (hsv (112, (Sym.lit 0).eval E) (by simp)).trans rfl
      · exact (hsv (16, (Sym.load 0 328 8).eval E) (by simp)).trans (hW 328 _ (by simp [wsV]))
      · exact (hsv (88, (Sym.load 0 320 8).eval E) (by simp)).trans (hW 320 _ (by simp [wsV]))
      · refine (hsv (152, (Sym.bin .shl .W64 (.reg .r12) (.lit 12)).eval E) (by simp)).trans ?_
        show BinOp.apply .shl .W64 (E.regs .r12) (BitVec.ofNat 64 12) = _
        rw [show E.regs .r12 = _ from hT.r12, X86.Pilot.HashMany.shlN _ (by decide), BitVec.toNat_ofNat]
        congr 1
        omega_only [big, hT.hi]
      · refine (hsv (176, (nstS (.load 1 8 8)).eval E) (by simp)).trans ?_
        rw [nstS_eval, show (Sym.load 1 8 8).eval E = E.load 1 8 8 from rfl, hl8]
        rfl
    refine .done _ (.inl ⟨hpc1, hT.lo, hT.hi, by unfold nst; omega_only [hnz, hlen], by reg_fast [hT.rsp] [],
      by show st1.data.regs.get64 .rax = _; rw [reg_of hm1 b1ax]; rfl,
      by show st1.data.regs.get64 .r12 = _; reg_fast [hT.r12] [],
      by show st1.data.regs.get64 .r13 = _; reg_fast [hT.r13] [],
      by show st1.data.regs.get64 .rbp = _; rw [reg_of hm1 b1bp]; exact hbp,
      Stg.keep hT.stg hk1 (live_walk hpre (by decide) hfw),
      ⟨wsJ0_of (WordsAt.walk1 hT.cf.words hm1 hwf b1ww (r := 0) (sz := 392) rfl
        (by simp [wordsAvoid, wsV, wsT, wsE, wsX]) (by decide)) h2, hm1.df.trans hT.cf.df, hT.cf.kept.trans hk1⟩,
      (hT.frame.trans hfw).mono fun q h => h.elim (xt_mono (by omega_only [])) fun h =>
        nc_xt (nc_frR hpre (by decide) h),
      dones_keep hpre hte hT.done hfw fun q h => nc_frR hpre (by decide) h,
      fun _ _ i hi _ => absurd hi (by omega_only [])⟩)

end

end

end X86.Pilot.NC10TaskMid
