module

public import X86.Pilot.GrindTask
public import X86.Cfg.SpecWLeaf

/-!
# The grind search's pool task, every step's writes confined: the entry and the outer loop

`Wt m`, what `Post` frames: the range's slots and the frame below the return address. A walk writes the frame
(`covG`) or block `b`'s slot (`covO`, from `outOk`).
-/

namespace X86.Pilot.GrindTask

open X86.Sym X86.Code.F.New_call_6d209e4f
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the range's slots, the frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outR m) (16 * (eOf m - sOf m)) p ∨ InRange (G m) 2928 p

theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 2928 → Wt m q :=
  fun q h1 h2 => .inr (box_in (hpre.kNw.mono (by decide)) q h1 h2)

theorem covO {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) :
    ∀ q : BitVec 64, (outAt m b).toNat + 0 ≤ q.toNat → q.toNat < (outAt m b).toNat + 16 → Wt m q := by
  intro q hq1 hq2
  obtain ⟨he, hn⟩ := outAt_nat hpre h1 h2
  exact .inl (inRange_of_nat hn (by omega) (by omega))

omit [XHostV] in
theorem outOk_ww {S : SState} {t i : Sym} (h : outOk S t i = true) : writesWithin S [(1, 0, 16)] = true := by
  simp only [outOk, Bool.and_eq_true] at h
  exact h.1.2

/-- **The entry**: an empty range returns; else the outer head at `s`. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => Ret m st ∨ OHead k m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(G m, 2936), (clOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.kc])
    exact ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 2928).trans (gk_add m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hl1 : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = word m.dmem (clOf m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hpre.cMap ho
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hww0⟩, hr0⟩, hrg⟩, h48⟩, h56⟩, h64⟩, h72⟩, hpush⟩, hww1⟩, hr1⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hbx, hbp, h14, hsp1⟩ := hrg
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenW hp wA hwf (by walk_ret)
    ⟨written_box (r := 0) (lo := 0) (hi := 2928) hww0 rfl (by decide) (covG hpre),
    written_box (r := 0) (lo := 0) (hi := 2928) hww1 rfl (by decide) (covG hpre), trivial⟩
    rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 2936) (lo := 2872) (hi := 2928) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨?_, ?_, fun b h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
      (hpre.kNw.mono (by decide)) (by decide)), hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [hpc', show (Sym.load 0 2928 8).eval E = E.load 0 2928 8 from rfl,
        load_eq (r := 0) rfl hpre.kMap (by decide), gk_add]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (sz := 2936) rfl 2936).trans ?_
      rw [← gk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hw0 : ∀ o, o + 8 ≤ 2936 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2936) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 2936) (lo := 2848) (hi := 2928) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, ⟨(hm'.regs .r14 _ h14).trans (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)),
      (hm'.regs .rbx _ hbx).trans (show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide),
      (hm'.regs .rbp _ hbp).trans (hl1 24 (by decide)),
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 2840)⟩,
      ⟨?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hm'.kept hwf, hm'.df⟩,
      ⟨fun b' h1 h2 => absurd h2 (by omega), hf.mono fun p h => .inr (h.widen (by decide)
        (hpre.kNw.mono (by decide)) (by decide))⟩⟩
    · rw [hw0 2848 (by decide), h48]; exact hl1 16 (by decide)
    · rw [hw0 2856 (by decide), h56]; exact hl1 8 (by decide)
    · rw [hw0 2864 (by decide), h64]; exact hl1 32 (by decide)
    · rw [hw0 2872 (by decide), h72]; rfl
    · have hb : p.2 + 8 ≤ 2936 := by
        simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hw0 _ hb, beq_iff_eq.mp (List.all_eq_true.mp hpush p hp)]
      rfl
    · rw [hf.word fun j hj => by range_omega, gk_add]
      rfl

/-- **The outer head**: `block`'s arguments, the call. -/
theorem toBlkW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState)
    (hH : OHead k m b st) : Eventually (wstep (Wt m)) (AtBlk k m b) st := by
  have hkd := hH.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have k0 := hpre.kNw
  unfold NoWrap at k0
  obtain ⟨-, -, hon⟩ := caps0 hpre
  let E := Env.ofMachine st.data [(G m, 2936), (nPOf m, 8), (bPOf m, 8)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hpre.kn, hpre.kb, hpre.nb])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hpre.nMap.of_kept hkd, hpre.nNw⟩, ⟨hpre.bMap.of_kept hkd, hpre.bNw⟩,
      trivial⟩
  have hl0 : ∀ o, o + 8 ≤ 2936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) ho
  have hrd : ∀ {a : BitVec 64}, Apart (G m) 2936 a 8 → Apart (outR m) (16 * (eOf m - sOf m)) a 8 → NoWrap a 8 →
      word st.data.dmem a = word m.dmem a := fun h1 h2 h3 => hH.prog.frame.word fun j hj => not_or.mpr
    ⟨fun h => by
      have := notIn (o := 0) h2 hon h3 (n := 16 * (b - sOf m)) (by omega) (by decide) hj
      rw [BitVec.add_zero] at this
      exact this h,
     fun h => by
      have := notIn (o := 0) h1 hpre.kNw h3 (n := 2928) (by decide) (by decide) hj
      rw [BitVec.add_zero] at this
      exact this h⟩
  have hm : Match E SO st.data := by
    have h0 : Match E (init [2936, 8, 8] [(.rsp, .ptr 0 2840)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.regs.rsp.trans (eval_ptr rfl 2840).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show E.load 0 2856 8 = E.base 1 + BitVec.ofInt 64 0
      rw [hl0 2856 (by decide), hH.fix.s56, Env.base_eq (b := nPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 0 2848 8 = E.base 2 + BitVec.ofInt 64 0
      rw [hl0 2848 (by decide), hH.fix.s48, Env.base_eq (b := bPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hrg, hcs⟩, hww⟩, hr⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨hdi, hsi, hdx, hsp, h14, hbx, hbp⟩ := hrg
  refine walk_thenW hp wO hwf (by walk_ret)
    ⟨written_box (r := 0) (lo := 0) (hi := 2928) hww rfl (by decide) (covG hpre), trivial⟩
    hH.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hpc'' : st'.pc = Labels.label "_RNvCs6Asrera4wPK_15stable_parallel5block" ∧
    retOf st'.data = Host.addrOf (k + 27) := hpc'
  have hf := hm'.sameOutside_range hwf hww (r := 0) (sz := 2936) (lo := 2832) (hi := 2840) rfl
    (hpre.kNw.mono (by decide)) (by decide)
  simp only [Nat.reduceSub] at hf
  refine ⟨hpc''.1, hpc''.2, hge, hlt, (hm'.regs .rdi _ hdi).trans hH.regs.r14,
    (hm'.regs .rsi _ hsi).trans ((load_eq (r := 1) rfl (hpre.nMap.of_kept hkd) (by decide)).trans
      (by rw [BitVec.add_zero]; exact hrd hpre.kn hpre.on hpre.nNw)),
    (hm'.regs .rdx _ hdx).trans ((load_eq (r := 2) rfl (hpre.bMap.of_kept hkd) (by decide)).trans
      (by rw [BitVec.add_zero]; exact hrd hpre.kb hpre.ob hpre.bNw)),
    ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
      (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2832)⟩,
    fix_of hpre hH.fix (by decide) hf (hm'.kept hwf) hm'.df,
    prog_of hpre hH.prog (by omega) (by decide) (by decide) hf⟩

/-- **Back from `block`**: an empty block written and the next, or the inner head at its first index. -/
theorem postBlkW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState)
    (hH : A27 k m b st) :
    Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ OHead k m (b + 1) st' ∨
      IHead k m b (loOf m b).toNat st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hkd := hH.fix.kept
  obtain ⟨hom, hon, hko, -⟩ := outEnv hpre hge hlt
  let E := Env.ofMachine st.data [(G m, 2936), (outAt m b, 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ (by simp [E, hko])
    exact ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hom.of_kept hkd, hon⟩, trivial⟩
  have hm : Match E SP st.data := by
    have h0 : Match E (init [2936, 16] [(.rsp, .ptr 0 2840)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.regs.rsp.trans (eval_ptr rfl 2840).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (E.load 0 2864 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 4)) =
      E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) (by decide), hH.fix.s64, hH.regs.r14,
      Env.base_eq (b := outAt m b) (n := 16) rfl]
    unfold outAt
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
      Width.bits]
    omega
  have hult : (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E =
      !decide ((loOf m b).toNat < (hiOf m b).toNat) := by
    show (!(CmpOp.apply .ult .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdx))) = _
    rw [hH.rax, hH.rdx]
    rfl
  have hnx := next_eval (R' := [(outAt m b, 16)]) (ret := 0) hpre hH.fix hH.regs.r14 hlt
  have hok := wP_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hn0, ho0⟩, hx1⟩, ho1⟩, hrg2⟩, hm2⟩ := hok
  -- An empty block: its slot.
  have empty : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → outOk S (.lit 0) (.reg .r13) = true →
      ¬(loOf m b).toNat < (hiOf m b).toNat →
      SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) ∧ Prog m st'.data.dmem (b + 1) := by
    intro S st' hm' ho hne
    simp only [outOk, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨h0, -⟩, hww⟩, hr⟩ := ho
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hon (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    refine ⟨hf, prog_next hpre hH.prog hge hlt hf (.inr ⟨?_, fun ⟨i,
      hi⟩ => hne (by have := hi.1; have := hi.2.1; omega)⟩)⟩
    have := hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this, h0]
    rfl
  refine walk_thenW hp wP hwf (by walk_ret)
    ⟨written_box (r := 1) (lo := 0) (hi := 16) (outOk_ww ho0) rfl (by decide) (covO hpre hge hlt),
    written_box (r := 1) (lo := 0) (hi := 16) (outOk_ww ho1) rfl (by decide) (covO hpre hge hlt),
    written_none hm2, trivial⟩
    hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · have hb1 : b + 1 ≠ eOf m := by
      have h : _ = true := hc.1; rw [hnx] at h; simpa using h
    have hne : ¬(loOf m b).toNat < (hiOf m b).toNat := by
      have h : _ = true := hc.2.1; rw [hult] at h; simpa using h
    obtain ⟨hf, hP⟩ := empty hm' ho0 hne
    simp only [nextOk, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hn0
    obtain ⟨h14, hbx, hbp, hsp⟩ := hn0
    refine ⟨hpc', by omega, by omega, ⟨?_, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
      (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩,
      fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df, hP⟩
    rw [hm'.regs .r14 _ h14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hH.regs.r14]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · have hb1 : b + 1 = eOf m := by
      have h : _ = false := hc.1; rw [hnx] at h; simpa using h
    have hne : ¬(loOf m b).toNat < (hiOf m b).toNat := by
      have h : _ = true := hc.2.1; rw [hult] at h; simpa using h
    obtain ⟨hf, hP⟩ := empty hm' ho1 hne
    obtain ⟨hpcR, hspR, hcs⟩ := exitG (R' := [(outAt m b, 16)]) hpre hH.fix hm' hx1 hpc'
    have hfx := fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df
    exact ⟨hpcR, hspR, fun b' h1 h2 => hP.done b' h1 (by omega), by rw [← hb1]; exact hP.frame, hcs, hfx.kept, hfx.df⟩
  · have hlh : (loOf m b).toNat < (hiOf m b).toNat := by
      have h : _ = false := hc.1; rw [hult] at h; simpa using h
    simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg2
    obtain ⟨hax, h15, h12, h14, hbx, hbp, hsp⟩ := hrg2
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm2
    refine ⟨hpc', hge, hlt, Nat.le_refl _, hlh, (hm'.regs .r15 _ h15).trans (hH.rax.trans
      (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]))),
      (hm'.regs .r12 _ h12).trans hH.rdx, .inr ⟨(hm'.regs .rax _ hax).trans rfl, fun j h1 h2 => absurd h2 (by omega)⟩,
      ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
        (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩,
      ?_, by rw [hd]; exact hH.prog⟩
    have hf := hH.fix
    exact ⟨by rw [hd]; exact hf.s48, by rw [hd]; exact hf.s56, by rw [hd]; exact hf.s64, by rw [hd]; exact hf.s72,
      fun p hp => by rw [hd]; exact hf.push p hp, by rw [hd]; exact hf.retS, by rw [hd]; exact hf.kept,
      hm'.df.trans hf.df⟩

end

end

end X86.Pilot.GrindTask
