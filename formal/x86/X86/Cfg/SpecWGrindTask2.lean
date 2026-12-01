module

public import X86.Cfg.SpecWGrindTask
public import X86.Cfg.SpecWFirstNonce2
public import X86.Cfg.SpecWBlock

/-!
# The grind search's pool task, every step's writes confined: the inner loop and the contract

`block` writes nothing; `first_nonce`'s window, the stack below its return address, is the frame's first 2832 bytes
(`fnWin`).
-/

namespace X86.Pilot.GrindTask

open X86.Sym X86.Code.F.New_call_6d209e4f
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

section
variable [XHostV]

/-- `first_nonce`'s window inside the task's. -/
theorem fnWin {k : Nat} {m : MachineData} {b i : Nat} {st : MachineState} (hF : AtFN k m b i st) :
    ∀ p, FirstNonce.Wt st.data p → Wt m p := by
  intro p h
  have hT : FirstNonce.TOf st.data = G m := by
    unfold FirstNonce.TOf
    rw [hF.regs.rsp]
    exact BitVec.add_sub_cancel _ _
  simp only [FirstNonce.Wt, hT] at h
  exact .inr (h.mono (by decide))

/-- **The inner head**: a hit skips the call (the next index, or the slot written and the next block or the
return); else `first_nonce`'s arguments and the call. -/
theorem innerW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} (st : MachineState)
    (hH : IHead k m b i st) :
    Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ OHead k m (b + 1) st' ∨ IHead k m b (i + 1) st' ∨
      AtFN k m b i st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hlo := hH.lo
  have hhi := hH.hi
  have hkd := hH.fix.kept
  have hhi64 : (hiOf m b).toNat < 2 ^ 64 := (hiOf m b).isLt
  obtain ⟨hom, hon, hko, -⟩ := outEnv hpre hge hlt
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := cap_mem (m := m)
  have hX : 16 * (b - sOf m) ≤ 16 * (eOf m - sOf m) := by omega
  have hcw := fun {a n o} (hx : (a, n) ∈ capsT m) (ho : o + 8 ≤ n) => cap_word hpre hX hH.prog.frame hx ho
  have hcap := hpre.caps
  rw [capsOf, List.pairwise_cons, List.pairwise_cons] at hcap
  obtain ⟨-, ⟨hoc, hcc⟩⟩ := hcap
  obtain ⟨hn', hon'⟩ := outAt_nat hpre hge hlt
  let E := Env.ofMachine st.data ((G m, 2936) :: (outAt m b,
    16) :: capsT m) (fun _ => 0) (Host.addrOf (k + 56)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hpre.kMap.of_kept hkd, hpre.kNw⟩, ⟨hom.of_kept hkd, hon⟩, ?_⟩ ?_
    · have h := hpre.capsMap
      rw [capsOf] at h
      exact allOf_imp (fun x hx => ⟨hx.1.of_kept hkd, hx.2⟩) h.2.2
    · refine List.Pairwise.cons (fun x hx => ?_) (List.Pairwise.cons (fun x hx => ?_) hcc)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hko
        · exact (cap_ok hpre hx).1
      · have h := hoc x hx
        dsimp only at h
        exact Apart.sub (c := outAt m b) (k := 16) h (by omega) (by omega)
  have hl : ∀ {r : Nat} {a : BitVec 64} {n : Nat}, ((G m, 2936) :: (outAt m b, 16) :: capsT m)[r]? = some (a, n) →
      (a, n) ∈ capsT m → ∀ o, o + 8 ≤ n → E.load r o 8 = word m.dmem (a + BitVec.ofNat 64 o) := fun hr hx o ho => by
    rw [load_eq hr ((cap_ok hpre hx).2.2.1.of_kept hkd) ho, hcw hx ho]
  have hm : Match E SI st.data := by
    have h0 : Match E (init [2936, 16, 8, 16, 32, 8, 8, 8, 1] [(.rsp, .ptr 0 2840)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
        ⟨hH.regs.rsp.trans (eval_ptr rfl 2840).symm, trivial⟩ trivial trivial trivial
    refine (((((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias
      ?_).withAlias ?_
    · show BinOp.apply .add .W64 (E.load 0 2864 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
        (BitVec.ofNat 64 4)) = E.base 1 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl (hpre.kMap.of_kept hkd) (by decide), hH.fix.s64, hH.regs.r14,
        Env.base_eq (b := outAt m b) (n := 16) rfl]
      unfold outAt
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
        Width.bits]
      omega
    · rw [Env.base_eq (b := r1Of m) (n := 8) rfl]
      exact hH.regs.rbp.trans (BitVec.add_zero _).symm
    · show E.load 2 0 8 = E.base 3 + BitVec.ofInt 64 0
      rw [hl rfl m1 0 (by decide), BitVec.add_zero, Env.base_eq (b := p1Of m) (n := 16) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 3 0 8 = E.base 4 + BitVec.ofInt 64 0
      rw [hl rfl m2 0 (by decide), BitVec.add_zero, Env.base_eq (b := bcOf m) (n := 32) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 3 8 8 = E.base 5 + BitVec.ofInt 64 0
      rw [hl rfl m2 8 (by decide), Env.base_eq (b := wPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 4 8 8 = E.base 6 + BitVec.ofInt 64 0
      rw [hl rfl m3 8 (by decide), Env.base_eq (b := lanePOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 4 16 8 = E.base 7 + BitVec.ofInt 64 0
      rw [hl rfl m3 16 (by decide), Env.base_eq (b := fromPOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 4 24 8 = E.base 8 + BitVec.ofInt 64 0
      rw [hl rfl m3 24 (by decide), Env.base_eq (b := bitsPOf m) (n := 1) rfl]
      exact (BitVec.add_zero _).symm
  have hnz : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval E =
      decide (st.data.regs.get64 .rax ≠ 0) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      (BitVec.ofNat 64 0))) = _
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]
    rfl
  have hlast : (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r15) (.lit 1)))).eval E =
      !decide (i + 1 = (hiOf m b).toNat) := by
    show (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r12) (BinOp.apply .add .W64 (st.data.regs.get64 .r15)
      (BitVec.ofNat 64 1)))) = _
    rw [hH.r12, hH.r15]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [Bool.beq_comm, bv_beq_ofNat (by omega)]
  have hnx := next_eval (R' := (outAt m b, 16) :: capsT m) (ret := (Host.addrOf (k + 56)).toBitVec) hpre hH.fix
    hH.regs.r14 hlt
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrg0, hm0⟩, hn1⟩, ho1⟩, hx2⟩, ho2⟩, hrg3⟩, -⟩, hww3⟩, -⟩ := hok
  -- The found case of the accumulator.
  have found : st.data.regs.get64 .rax ≠ 0 → ∃ j, (loOf m b).toNat ≤ j ∧ j < i ∧ predOf m j ∧
      (∀ j', (loOf m b).toNat ≤ j' → j' < j → ¬predOf m j') ∧ st.data.regs.get64 .r13 = BitVec.ofNat 64 j := by
    intro h
    rcases hH.acc with ⟨-, hj⟩ | ⟨h0, -⟩
    · exact hj
    · exact absurd h0 h
  -- The slot of a block whose hit was found.
  have slot : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → outOk S (.lit 1) (.reg .r13) = true →
      st.data.regs.get64 .rax ≠ 0 → i + 1 = (hiOf m b).toNat →
      SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) ∧ Prog m st'.data.dmem (b + 1) := by
    intro S st' hm' ho hax hend
    simp only [outOk, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨h0, h8⟩, hww⟩, hr⟩ := ho
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hon (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := found hax
    refine ⟨hf, prog_next hpre hH.prog hge hlt hf (.inl ⟨?_, j, ⟨⟨hj1, by omega, hj3⟩, hj4⟩, ?_⟩)⟩
    · have := hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 0) (by decide)
      rw [BitVec.add_zero] at this
      rw [this, h0]
      rfl
    · rw [hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 8) (by decide), h8]
      exact hj5
  refine walk_thenW hp wI hwf (by walk_ret) ⟨written_none hm0,
    written_box (r := 1) (lo := 0) (hi := 16) (outOk_ww ho1) rfl (by decide) (covO hpre hge hlt),
    written_box (r := 1) (lo := 0) (hi := 16) (outOk_ww ho2) rfl (by decide) (covO hpre hge hlt),
    written_box (r := 0) (lo := 0) (hi := 2928) hww3 rfl (by decide) (covG hpre), trivial⟩
    hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr (.inl ?_))),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr (.inr ?_))), trivial⟩
  · -- A hit found: the next index.
    have hax : st.data.regs.get64 .rax ≠ 0 := by have h : _ = true := hc.2.1; rw [hnz] at h; simpa using h
    have hne : i + 1 ≠ (hiOf m b).toNat := by have h : _ = true := hc.1; rw [hlast] at h; simpa using h
    simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg0
    obtain ⟨h0, h15, h12, h13, h14, hbx, hbp, hsp⟩ := hrg0
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := found hax
    refine ⟨hpc', hge, hlt, by omega, by omega, ?_, (hm'.regs .r12 _ h12).trans hH.r12,
      .inl ⟨(hm'.regs .rax _ h0).trans rfl, j, hj1, by omega, hj3, hj4, (hm'.regs .r13 _ h13).trans hj5⟩,
      ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
        (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩, ?_,
      by rw [hd]; exact hH.prog⟩
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hH.r15]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · have hf := hH.fix
      exact ⟨by rw [hd]; exact hf.s48, by rw [hd]; exact hf.s56, by rw [hd]; exact hf.s64, by rw [hd]; exact hf.s72,
        fun p hp => by rw [hd]; exact hf.push p hp, by rw [hd]; exact hf.retS, by rw [hd]; exact hf.kept,
        hm'.df.trans hf.df⟩
  · -- A hit found, the block done: the next block.
    have hax : st.data.regs.get64 .rax ≠ 0 := by have h : _ = true := hc.2.2.1; rw [hnz] at h; simpa using h
    have hend : i + 1 = (hiOf m b).toNat := by have h : _ = false := hc.2.1; rw [hlast] at h; simpa using h
    have hb1 : b + 1 ≠ eOf m := by have h : _ = true := hc.1; rw [hnx] at h; simpa using h
    obtain ⟨hf, hP⟩ := slot hm' ho1 hax hend
    simp only [nextOk, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hn1
    obtain ⟨h14, hbx, hbp, hsp⟩ := hn1
    refine ⟨hpc', by omega, by omega, ⟨?_, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
      (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩,
      fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df, hP⟩
    rw [hm'.regs .r14 _ h14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hH.regs.r14]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · -- A hit found, the last block done: the return.
    have hax : st.data.regs.get64 .rax ≠ 0 := by have h : _ = true := hc.2.2.1; rw [hnz] at h; simpa using h
    have hend : i + 1 = (hiOf m b).toNat := by have h : _ = false := hc.2.1; rw [hlast] at h; simpa using h
    have hb1 : b + 1 = eOf m := by have h : _ = false := hc.1; rw [hnx] at h; simpa using h
    obtain ⟨hf, hP⟩ := slot hm' ho2 hax hend
    obtain ⟨hpcR, hspR, hcs⟩ := exitG hpre hH.fix hm' hx2 hpc'
    have hfx := fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df
    exact ⟨hpcR, hspR, fun b' h1 h2 => hP.done b' h1 (by omega), by rw [← hb1]; exact hP.frame, hcs, hfx.kept, hfx.df⟩
  · -- No hit yet: `first_nonce`.
    have hax : st.data.regs.get64 .rax = 0 := by
      have h : _ = false := hc.1; rw [hnz] at h; simpa using h
    have hnone : ∀ j, (loOf m b).toNat ≤ j → j < i → ¬predOf m j := by
      rcases hH.acc with ⟨h1, -⟩ | ⟨-, hn⟩
      · rw [hax] at h1; exact absurd h1 (by decide)
      · exact hn
    have hpc'' : st'.pc = Labels.label "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes11first_nonce" ∧
      retOf st'.data = Host.addrOf (k + 56) := hpc'
    simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg3
    obtain ⟨hdi, hsi, hdx, hcx, h8, hsp, h15, h12, -, h14, hbx, hbp⟩ := hrg3
    have hf := hm'.sameOutside_range hwf hww3 (r := 0) (sz := 2936) (lo := 2832) (hi := 2840) rfl
      (hpre.kNw.mono (by decide)) (by decide)
    simp only [Nat.reduceSub] at hf
    have hw5 : E.load 5 0 8 = wOf m := by rw [hl rfl m4 0 (by decide), BitVec.add_zero]; rfl
    have hw7 : E.load 7 0 8 = fromOf m := by rw [hl rfl m6 0 (by decide), BitVec.add_zero]; rfl
    have hbb : bbS.eval E = bbOf m i := by
      show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (E.load 5 0 8)) (BitVec.ofNat 64
        6) = _
      rw [hH.r15, hw5]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hb256 : bitsOf m < 256 := by have := hpre.bits64; omega
    have hbits : E.load 8 0 1 = BitVec.ofNat 64 (bitsOf m) := by
      rw [load_eqN (r := 8) rfl ((cap_ok hpre m7).2.2.1.of_kept hkd) (Nat.le_refl 1), BitVec.add_zero]
      have e1 : wordN st.data.dmem (bitsPOf m) 1 = wordN m.dmem (bitsPOf m) 1 := by
        obtain ⟨hk, hor, -, hnw⟩ := cap_ok hpre m7
        obtain ⟨-, -, hrn⟩ := caps0 hpre
        refine hH.prog.frame.wordN fun j hj => ?_
        have h1 := notIn (o := 0) hor hrn hnw hX (Nat.le_refl 1) hj
        have h2 := notIn (o := 0) hk hpre.kNw hnw (n := 2928) (by decide) (Nat.le_refl 1) hj
        rw [BitVec.add_zero] at h1 h2
        exact not_or.mpr ⟨h1, h2⟩
      rw [e1]
      exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show bitsOf m < 2 ^ 64 by omega)]; rfl))
    refine ⟨hpc''.1, hpc''.2, hge, hlt, hlo, hhi, hnone,
      (hm'.regs .rdi _ hdi).trans ((hl rfl m3 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)),
      (hm'.regs .rsi _ hsi).trans ((hl rfl m5 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)), ?_, ?_, ?_,
      (hm'.regs .r15 _ h15).trans hH.r15, (hm'.regs .r12 _ h12).trans hH.r12,
      ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
        (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2832)⟩,
      fix_of hpre hH.fix (by decide) hf (hm'.kept hwf) hm'.df, prog_of hpre hH.prog (by omega) (by decide) (by
        decide) hf⟩
    · rw [hm'.regs .rdx _ hdx]
      show (if ((!(CmpOp.apply .ult .W64 (bbS.eval E) (E.load 7 0 8))) && !(CmpOp.apply .eq .W64 (bbS.eval E)
        (E.load 7 0 8))) = true then bbS.eval E else E.load 7 0 8) = _
      rw [hbb, hw7]
      simp only [CmpOp.apply, low_W64]
      exact start_eq _ _
    · rw [hm'.regs .rcx _ hcx]
      show (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 64) (bbS.eval E) = true then st.data.regs.get64 .rbx else
        BinOp.apply .add .W64 (BitVec.ofNat 64 64) (bbS.eval E)) = _
      rw [hbb, hH.regs.rbx]
      exact end_eq _
    · rw [hm'.regs .r8 _ h8]
      show UnOp.apply .not .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BinOp.apply .merge .W8 (E.load 4 24 8)
        (UnOp.apply .trunc .W8 (E.load 8 0 1)))) = _
      rw [hH.regs.rbx, hbits]
      simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 ((E.load 4 24 8).replaceLow (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 (bitsOf m)))))) =
          bitsOf m by
        have := cnt_eq (E.load 4 24 8) (bitsOf m) hb256
        simp only [BinOp.apply, UnOp.apply] at this
        rw [this, Nat.mod_eq_of_lt hpre.bits64]]
      exact mask_eq _ hpre.bits64

open Classical in
/-- **Back from `first_nonce`**: the accumulator updated; the next index, or the slot written and the next block or
the return. -/
theorem postFNW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} (st : MachineState)
    (hH : A56 k m b i st) :
    Eventually (wstep (Wt m)) (fun st' => Ret m st' ∨ OHead k m (b + 1) st' ∨ IHead k m b (i + 1) st') st := by
  have hge := hH.ge
  have hlt := hH.lt
  have hlo := hH.lo
  have hhi := hH.hi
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
  have hhit : hitS.eval E = decide (predOf m i) := by
    show CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    simp only [CmpOp.apply, low_W64]
    rcases hH.rax with ⟨h1, hp1⟩ | ⟨h0, hp0⟩
    · rw [h1, decide_eq_true hp1]; rfl
    · rw [h0, decide_eq_false hp0]; rfl
  have hflag : flagS.eval E = if predOf m i then 1 else 0 := by
    show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if hitS.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hhit, flag_eq]
    simp only [decide_eq_true_eq]
  have hidx : idxS.eval E = if predOf m i then BitVec.ofNat 64 i else st.data.regs.get64 .r13 := by
    show (if hitS.eval E then st.data.regs.get64 .r15 else st.data.regs.get64 .r13) = _
    rw [hhit, hH.r15]
    simp only [decide_eq_true_eq]
  have hhi64 : (hiOf m b).toNat < 2 ^ 64 := (hiOf m b).isLt
  have hlast : (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .r15) (.lit 1)))).eval E =
      !decide (i + 1 = (hiOf m b).toNat) := by
    show (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r12) (BinOp.apply .add .W64 (st.data.regs.get64 .r15)
      (BitVec.ofNat 64 1)))) = _
    rw [hH.r12, hH.r15]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    rw [Bool.beq_comm, bv_beq_ofNat (by omega)]
  have hnx := next_eval (R' := [(outAt m b, 16)]) (ret := 0) hpre hH.fix hH.regs.r14 hlt
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hrg0, hm0⟩, hn1⟩, ho1⟩, hx2⟩, ho2⟩ := hok
  -- The slot when the block ends at `i + 1`.
  have slot : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → outOk S flagS idxS = true →
      i + 1 = (hiOf m b).toNat →
      SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) ∧ Prog m st'.data.dmem (b + 1) := by
    intro S st' hm' ho hend
    simp only [outOk, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨⟨⟨h0, h8⟩, hww⟩, hr⟩ := ho
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outAt m b) 16) := by
      have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hon (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hw0 : word st'.data.dmem (outAt m b) = if predOf m i then 1 else 0 := by
      have := hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 0) (by decide)
      rw [BitVec.add_zero] at this
      rw [this, h0, hflag]
    have hw8 : word st'.data.dmem (outAt m b + BitVec.ofNat 64 8) =
        if predOf m i then BitVec.ofNat 64 i else st.data.regs.get64 .r13 := by
      rw [hm'.word hwf (r := 1) (sz := 16) hr rfl (o := 8) (by decide), h8, hidx]
    refine ⟨hf, prog_next hpre hH.prog hge hlt hf ?_⟩
    by_cases hpi : predOf m i
    · refine .inl ⟨by rw [hw0]; simp only [hpi, ↓reduceIte], i, ⟨⟨hlo, hhi, hpi⟩, hH.none⟩,
        by rw [hw8]; simp only [hpi, ↓reduceIte]⟩
    · refine .inr ⟨by rw [hw0]; simp only [hpi, ↓reduceIte], fun ⟨j, hj1, hj2, hj3⟩ => ?_⟩
      rcases Nat.lt_or_ge j i with h | h
      · exact hH.none j hj1 h hj3
      · obtain rfl : j = i := by omega
        exact hpi hj3
  refine walk_thenW hp wR hwf (by walk_ret) ⟨written_none hm0,
    written_box (r := 1) (lo := 0) (hi := 16) (outOk_ww ho1) rfl (by decide) (covO hpre hge hlt),
    written_box (r := 1) (lo := 0) (hi := 16) (outOk_ww ho2) rfl (by decide) (covO hpre hge hlt), trivial⟩
    hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- The next index.
    have hne : i + 1 ≠ (hiOf m b).toNat := by have h : _ = true := hc.1; rw [hlast] at h; simpa using h
    simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg0
    obtain ⟨hax, h13, h15, h12, h14, hbx, hbp, hsp⟩ := hrg0
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨hpc', hge, hlt, by omega, by omega, ?_, (hm'.regs .r12 _ h12).trans hH.r12, ?_,
      ⟨(hm'.regs .r14 _ h14).trans hH.regs.r14, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
        (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩, ?_,
      by rw [hd]; exact hH.prog⟩
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hH.r15]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · have hax' := (hm'.regs .rax _ hax).trans hflag
      have h13' := (hm'.regs .r13 _ h13).trans hidx
      by_cases hpi : predOf m i
      · simp only [hpi, ↓reduceIte] at hax' h13'
        exact .inl ⟨hax', i, hlo, by omega, hpi, hH.none, h13'⟩
      · simp only [hpi, ↓reduceIte] at hax'
        refine .inr ⟨hax', fun j hj1 hj2 hj3 => ?_⟩
        rcases Nat.lt_or_ge j i with h | h
        · exact hH.none j hj1 h hj3
        · obtain rfl : j = i := by omega
          exact hpi hj3
    · have hf := hH.fix
      exact ⟨by rw [hd]; exact hf.s48, by rw [hd]; exact hf.s56, by rw [hd]; exact hf.s64, by rw [hd]; exact hf.s72,
        fun p hp => by rw [hd]; exact hf.push p hp, by rw [hd]; exact hf.retS, by rw [hd]; exact hf.kept,
        hm'.df.trans hf.df⟩
  · -- The block done: the next block.
    have hend : i + 1 = (hiOf m b).toNat := by have h : _ = false := hc.2.1; rw [hlast] at h; simpa using h
    have hb1 : b + 1 ≠ eOf m := by have h : _ = true := hc.1; rw [hnx] at h; simpa using h
    obtain ⟨hf, hP⟩ := slot hm' ho1 hend
    simp only [nextOk, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hn1
    obtain ⟨h14, hbx, hbp, hsp⟩ := hn1
    refine ⟨hpc', by omega, by omega, ⟨?_, (hm'.regs .rbx _ hbx).trans hH.regs.rbx,
      (hm'.regs .rbp _ hbp).trans hH.regs.rbp, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 2840)⟩,
      fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df, hP⟩
    rw [hm'.regs .r14 _ h14]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
    rw [hH.regs.r14]
    simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  · -- The last block done: the return.
    have hend : i + 1 = (hiOf m b).toNat := by have h : _ = false := hc.2.1; rw [hlast] at h; simpa using h
    have hb1 : b + 1 = eOf m := by have h : _ = false := hc.1; rw [hnx] at h; simpa using h
    obtain ⟨hf, hP⟩ := slot hm' ho2 hend
    obtain ⟨hpcR, hspR, hcs⟩ := exitG hpre hH.fix hm' hx2 hpc'
    have hfx := fix_out hpre hH.fix hge hlt hf (hm'.kept hwf) hm'.df
    exact ⟨hpcR, hspR, fun b' h1 h2 => hP.done b' h1 (by omega), by rw [← hb1]; exact hP.frame, hcs, hfx.kept, hfx.df⟩

/-! ## The contract -/

/-- **The contract**: placed anywhere, the task writes each block's first hit, `block`'s and `first_nonce`'s
contracts hypotheses. -/
theorem specW {k : Nat} (hp : Placed code k)
    (hblk : SpecW (Labels.label "_RNvCs6Asrera4wPK_15stable_parallel5block") Block.Pre Block.Wt Block.Post)
    (hfn : SpecW (Labels.label "_RNvNtCsdMKr2rK1sPb_9keccak2565lanes11first_nonce") FirstNonce.Pre FirstNonce.Wt
      FirstNonce.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => ?_
  rcases h with hR | hO
  · exact .done _ hR
  have hW : ∀ b, b < eOf m → (eOf m - b) * 2 ^ 65 = (eOf m - (b + 1)) * 2 ^ 65 + 2 ^ 65 := fun b hb => by
    rw [show eOf m - b = (eOf m - (b + 1)) + 1 by omega, Nat.succ_mul]
  exact Sym.loop (tr := wstep (Wt m)) (Q := Ret m)
    (fun n st => (∃ b, n = (eOf m - b) * 2 ^ 65 ∧ OHead k m b st) ∨
      (∃ b i, n = (eOf m - b) * 2 ^ 65 - 1 - i ∧ IHead k m b i st))
    (fun _ st hI => by
      rcases hI with ⟨b, hn, hO⟩ | ⟨b, i, hn, hH⟩
      · have hw := hW b hO.lt
        exact Eventually.bindW (toBlkW hp hpre st hO) fun st2 hB =>
          call_leafW (env := Env.ofMachine st2.data [] (fun _ => 0) 0) (k := k) (i := 27) ⟨hB.pc, hB.ret⟩ hblk
            (blkPre hpre hB) (fun _ h => False.elim h) fun st3 hpc3 hsp3 hQ =>
            Eventually.monoW (postBlkW hp hpre st3 (a27_of hB hpc3 hsp3 hQ)) fun st4 h4 => by
              rcases h4 with hR | hO' | hI'
              · exact .inl hR
              · exact .inr ⟨_, by omega, .inl ⟨b + 1, rfl, hO'⟩⟩
              · have := hI'.hi
                exact .inr ⟨_, by omega, .inr ⟨b, _, rfl, hI'⟩⟩
      · have hw := hW b hH.lt
        have hi64 : i < 2 ^ 64 := Nat.lt_trans hH.hi (BitVec.isLt _)
        exact Eventually.bindW (innerW hp hpre st hH) fun st2 h2 => by
          rcases h2 with hR | hO' | hI' | hF
          · exact .done _ (.inl hR)
          · exact .done _ (.inr ⟨_, by omega, .inl ⟨b + 1, rfl, hO'⟩⟩)
          · exact .done _ (.inr ⟨_, by omega, .inr ⟨b, i + 1, rfl, hI'⟩⟩)
          · exact call_leafW (env := Env.ofMachine st2.data [] (fun _ => 0) 0) (k := k) (i := 56) ⟨hF.pc, hF.ret⟩ hfn
              (fnPre hpre hF) (fnWin hF) fun st3 hpc3 hsp3 hQ =>
              Eventually.monoW (postFNW hp hpre st3 (a56_of hpre hF hpc3 hsp3 hQ)) fun st4 h4 => by
                rcases h4 with hR | hO' | hI'
                · exact .inl hR
                · exact .inr ⟨_, by omega, .inl ⟨b + 1, rfl, hO'⟩⟩
                · exact .inr ⟨_, by omega, .inr ⟨b, i + 1, rfl, hI'⟩⟩)
    (.inl ⟨sOf m, rfl, hO⟩)

end

end

end X86.Pilot.GrindTask
