module

public import X86.Pilot.NC5Head

/-!
# `keccak_gkr::open::slices`' pool task: the entry and the exit

`entry`: the pushes, the frame, the closure's words into it, the first slot's words; the first slot's head, or with
no slots the exit. `exit`: the pops and the return.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

theorem rsi_s (m : MachineData) : m.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) := by
  unfold sOf
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host]

/-- **The entry**: the first slot's head, or the exit. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => H37 k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have k1 := hpre.kNw
  have c1 := hpre.cNw
  have c2 := hpre.cK
  have n1 := hpre.nNw
  have n2 := hpre.nK
  have n3 := hpre.cN
  unfold NoWrap at k1 c1 n1
  unfold Apart at c2 n2 n3
  have hmF : Mapped m.dmem (Fb m) 1256 := mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)
  have hmC := hpre.cMap
  have hmN := hpre.nMap
  let E := Env.ofMachine m [(Fb m, 1256), (clOf m, 56), (cw m 16, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hc : ∀ o, o + 8 ≤ 56 → E.load 1 o 8 = cw m o := fun o ho => load_eq (r := 1) rfl hmC ho
  have hm : Match E SE m := by
    have h0 : Match E (init [1256, 56, 8] [(.rsp, .ptr 0 1248)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr (env := E) (r := 0) (sz := 1256) rfl 1248).trans
        (below_add (rspOf m) 1248)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias (x := .reg .rdi) (r := 1) (o := 0) ?_).withAlias (x := .load 1 16 8) (r := 2) (o := 0) ?_
    · show m.regs.get64 .rdi = _
      rw [Env.base_eq (b := clOf m) (n := 56) rfl]
      simp [clOf]
    · show E.load 1 16 8 = _
      rw [hc 16 (by decide), Env.base_eq (b := cw m 16) (n := 8) rfl]
      simp
  ok_split wE_ok with hcs0 hk0 hsp0 h64a hsv0 hww0 hrg0 hk1 hbx1 hsp1 h8 h16 h40 h48 h32 h56 h64b hsv1 hww1 hrg1
  have hsv : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → S.regions = [1256, 56, 8] →
      ([0, 1, 2, 3, 4, 5].all (fun i => loadSym S.mem 0 (1200 + 8 * i) 8 ==
        .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax))) = true →
      ∀ i < 6, word st1.data.dmem (Fb m + BitVec.ofNat 64 (1200 + 8 * i)) =
        m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun S st1 hm1 hrg h i hi => by
    rw [hm1.word hwf (r := 0) (o := 1200 + 8 * i) (sz := 1256) (by rw [hrg]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp h i (by simp; omega))]
    rfl
  have hret : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 1248) →
      word st1.data.dmem (Fb m + BitVec.ofNat 64 1248) = word m.dmem (rspOf m) := fun S st1 lim hm1 hww hl => by
    rw [show rspOf m = Fb m + BitVec.ofNat 64 1248 by unfold Fb; rw [below_add]]
    refine (hm1.sameOutside_within hwf hww).word fun b hb ⟨q, hq, bb, sz, hbb, h1, h2⟩ => ?_
    obtain ⟨hq0, hq2⟩ := hl q hq
    simp only [hq0] at hbb
    obtain ⟨rfl, -⟩ := hbb
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h2
    omega
  have hwX : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      S.regions = [1256, 56, 8] → writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 1248) →
      ([0, 1, 2, 3, 4, 5].all (fun i => loadSym S.mem 0 (1200 + 8 * i) 8 ==
        .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax))) = true →
      WordsAt st1.data.dmem (Fb m) (wsX m) := fun S st1 lim hm1 hrg hww hl h p hp => by
    simp only [wsX, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv S st1 hm1 hrg h 0 (by decide)
    · exact hsv S st1 hm1 hrg h 1 (by decide)
    · exact hsv S st1 hm1 hrg h 2 (by decide)
    · exact hsv S st1 hm1 hrg h 3 (by decide)
    · exact hsv S st1 hm1 hrg h 4 (by decide)
    · exact hsv S st1 hm1 hrg h 5 (by decide)
    · exact hret S st1 lim hm1 hww hl
  have hfr : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 1248) → ∀ n,
      SameOutside m.dmem st1.data.dmem (Wr m n) := fun S st1 lim hm1 hww hl n =>
    (hm1.sameOutside_within hwf hww).mono fun p ⟨q, hq, bb, sz, hbb, h1, h2⟩ => by
      obtain ⟨hq0, hq2⟩ := hl q hq
      simp only [hq0] at hbb
      obtain ⟨rfl, -⟩ := hbb
      refine .inr ?_
      unfold InRange
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have h : (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = true := hcs.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
      at h
    have hse : eOf m ≤ sOf m := by unfold sOf eOf; exact Nat.le_of_not_lt h
    have hl : ∀ q ∈ [((0 : Nat), 64, 72), (0, 1200, 1248)], q.1 = 0 ∧ q.2.2 ≤ 1248 := by decide
    refine ⟨hpc1, (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 8), ⟨hwX _ _ _ hm1 hrg0 hww0 hl hsv0, hm1.df,
      hm1.kept hwf⟩, fun j' h1 h2 => absurd (Nat.lt_of_lt_of_le h2 hse) (Nat.not_lt.mpr h1), hfr _ _ _ hm1 hww0 hl _⟩
  · have h : (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = false := hcs.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]
      at h
    have hse : sOf m < eOf m := h
    have hl : ∀ q ∈ [((0 : Nat), 8, 24), (0, 32, 72), (0, 1200, 1248)], q.1 = 0 ∧ q.2.2 ≤ 1248 := by decide
    have hwd : ∀ o, o + 8 ≤ 1256 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1256)
      (by rw [hrg1]; rfl) rfl ho
    have hX := hwX _ _ _ hm1 hrg1 hww1 hl hsv1
    have hw8 : word st1.data.dmem (Fb m + BitVec.ofNat 64 8) = wP m (sOf m) := by
      rw [hwd 8 (by decide), h8]
      show BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (E.load 2 0 8)
        (m.regs.get64 .rsi)) (BitVec.ofNat 64 3)) = _
      rw [hc 0 (by decide), load_eq (r := 2) rfl hmN (by decide), BitVec.add_zero, rsi_s]
      simp only [BinOp.apply, low_W64, ext_W64, wP, nN]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, shiftCount, shiftMask, low,
        BitVec.toNat_setWidth, Width.bits, Nat.reducePow, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reduceAnd]
      have := (m.regs.get64 .rsi).isLt
      unfold sOf
      rw [Nat.mod_eq_of_lt (show (m.regs.get64 .rsi).toNat < 18446744073709551616 from this),
        Nat.mul_comm (word m.dmem (cw m 16)).toNat]
      omega
    refine ⟨hpc1, (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 8), (hm1.regs .rsi _ (beq_iff_eq.mp
      (List.all_eq_true.mp hk1 .rsi (by simp)))).trans (rsi_s m), (hm1.regs .rbx _ hbx1).trans
      (load_eq (r := 2) rfl hmN (by decide) |>.trans (by rw [BitVec.add_zero])), Nat.le_refl _, hse,
      ⟨wa_cons hw8 ?_, hm1.df, hm1.kept hwf⟩, fun j' h1 h2 => absurd h2 (Nat.not_lt.mpr h1), hfr _ _ _ hm1 hww1 hl _⟩
    refine wa_cons ((hwd 16 (by decide)).trans (by rw [h16]; exact hc 24 (by decide)))
      (wa_cons ((hwd 32 (by decide)).trans (by rw [h32]; exact hc 32 (by decide)))
      (wa_cons ((hwd 40 (by decide)).trans (by rw [h40]; exact hc 8 (by decide)))
      (wa_cons ((hwd 48 (by decide)).trans (by rw [h48]; exact hc 48 (by decide)))
      (wa_cons ((hwd 56 (by decide)).trans (by rw [h56]; exact hc 40 (by decide)))
      (wa_cons ((hwd 64 (by decide)).trans (by rw [h64b]; rfl)) hX)))))

end

end

end X86.Pilot.NC5Model
