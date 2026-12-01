module

public import X86.Pilot.RV2Kit2
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: a level's rounds done

`s65`: back from `skip_samples(2)`, the next round (`In`), or the level's values computed (`RM`, `RF`) and either the
last level (`A156`) or, below it, `skip_scalars(2 + fold_count)` called (`B88`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

/-- A level below the last after its rounds: `log_n`, `block_length`, `folded`. -/
def mW (m : MachineData) (l : Nat) : List (Nat × BitVec 64) :=
  [(8, reg m .rsi), (32, BitVec.ofNat 64 ((wpOf m).bl l)), (56, BitVec.ofNat 64 (6 + 4 * l))]

omit [AllocModel] in
theorem mW_off (m : MachineData) (l : Nat) : offOk (mW m l) = true := by simp [mW, offOk]

/-- The registers of a level below the last after its rounds: `mu`, the leaf words, the level. -/
def RM (m : MachineData) (l : Nat) (d : MachineData) : Prop :=
  reg d .r12 = BitVec.ofNat 64 ((wpOf m).mu l) ∧ reg d .rbp = BitVec.ofNat 64 (lw l) ∧
    reg d .r13 = BitVec.ofNat 64 l ∧ WordsAt d.dmem (B m) (mW m l)

/-- The registers of the last level after its rounds: `mu`, the leaf words, the fold count, `block_length`. -/
def RF (m : MachineData) (d : MachineData) : Prop :=
  reg d .r12 = BitVec.ofNat 64 ((wpOf m).mu (wpOf m).R) ∧ reg d .rbp = BitVec.ofNat 64 (lw (wpOf m).R) ∧
    reg d .rbx = BitVec.ofNat 64 (WdcModel.foldAt (wpOf m).R) ∧
    WordsAt d.dmem (B m) [(32, BitVec.ofNat 64 ((wpOf m).bl (wpOf m).R))]

/-- Back from `skip_scalars(2 + fold_count)` at a level below the last. -/
def B88 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ x, Back k m c 88 (skS (wpOf m) (2 + WdcModel.foldAt l) x)
    (md2 (wpOf m) l (levels (wpOf m) ((wpOf m).R - l) (l + 1))) (RM m l) true st

/-- At the last level after its rounds. -/
def A156 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop :=
  ∃ x, At k m c 156 x (fin (wpOf m) (wpOf m).R) (RF m) st

theorem s65 {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sscL) SkipScalars.Pre SkipScalars.Post)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {l j : Nat} {st : MachineState}
    (hA6 : A65 k m c l j st) :
    Eventually stepX (fun st' => In k m c l (j - 1) st' ∨ A156 k m c st' ∨ B88 k m c l st') st := by
  obtain ⟨hl, hj1, hj, x, hA⟩ := hA6
  obtain ⟨r12, rbx, rbp, r13, hw⟩ := hA.regs
  have hwf := E1_wf hpre hA.b.ko (Host.addrOf (k + 88)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 88)).toBitVec
  ok_split w65_ok with k0 sp0 r0 mem0 rg0 k1 ax1 cx1 bp1 sp1 r1 m32 ww1 rg1 k2 ax2 bx2 cx2 si2 di2 bp2 sp2 r2 m0 m56
    m32' ww2 rg2
  have h8 : X86.word st.data.dmem (B m + BitVec.ofNat 64 8) = reg m .rsi := hw (8, reg m .rsi) (by simp [lvW])
  have h56 : X86.word st.data.dmem (B m + BitVec.ofNat 64 56) = BitVec.ofNat 64 (fb l) :=
    hw (56, BitVec.ofNat 64 (fb l)) (by simp [lvW])
  have h40 := w40 hA.b.words
  have hn : reg m .rsi = BitVec.ofNat 64 (nOf m) := word_ofNat_toNat _
  obtain ⟨hshp, -⟩ := hok
  have hL6 := LOf_le hshp
  obtain ⟨s1, s2, s3, s4⟩ := hshp
  have hlR : l ≤ (wpOf m).R := by unfold LOf at hl; exact Nat.le_of_lt_succ hl
  obtain ⟨vfd, vmu, vbl, vlw⟩ := vals_tab (n := nOf m) (r := rOf m) (l := l) s3 s4 s1 s2 hlR
  have e8 := E1_load hpre hA.b.ko (Host.addrOf (k + 88)).toBitVec (o := 8) (by decide)
  have e56 := E1_load hpre hA.b.ko (Host.addrOf (k + 88)).toBitVec (o := 56) (by decide)
  have e40 := E1_load hpre hA.b.ko (Host.addrOf (k + 88)).toBitVec (o := 40) (by decide)
  -- the level's values, from the walks' terms
  have hmu : ∀ {S : SState} {st1 : MachineState}, Match (E1 m st.data (Host.addrOf (k + 88)).toBitVec) S st1.data →
      S.reg .r12 = some (.bin .sub .W64 (.load 0 8 8) (.bin .add .W64 (.reg .rbx) (.load 0 56 8))) →
      reg st1.data .r12 = BitVec.ofNat 64 ((wpOf m).mu l) := @fun _ st1 hm1 h => by
    rw [show reg st1.data .r12 = _ from reg_of hm1 h, muS_eval, e8, e56, h8, h56, hn]
    show muF _ (reg st.data .rbx) _ = _
    rw [rbx]
    exact vmu
  have hlw : ∀ {S : SState} {st1 : MachineState}, Match (E1 m st.data (Host.addrOf (k + 88)).toBitVec) S st1.data →
      S.reg .rbp = some (.bin .shl .W64 (.bin .sub .W64 (.lit 2) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 1)) (.lit 1)
        (.lit 0))) (.reg .rbx)) → reg st1.data .rbp = BitVec.ofNat 64 (lw l) := @fun _ st1 hm1 h => by
    rw [show reg st1.data .rbp = _ from reg_of hm1 h, lwS_eval]
    show lwF (reg st.data .r13) (reg st.data .rbx) = _
    rw [r13, rbx]
    exact vlw
  have hbl : ∀ {S : SState} {st1 : MachineState}, Match (E1 m st.data (Host.addrOf (k + 88)).toBitVec) S st1.data →
      S.regions = [280] → loadSym S.mem 0 32 8 = .bin .shl .W64 (.lit 1) (.bin .add .W32 (.bin .sub .W64 (.load 0 8 8)
        (.bin .add .W64 (.reg .rbx) (.load 0 56 8))) (.reg .rbp)) →
      X86.word st1.data.dmem (B m + BitVec.ofNat 64 32) = BitVec.ofNat 64 ((wpOf m).bl l) := @fun _ st1 hm1 hr h => by
    rw [wword hpre hA.b.ko hm1 hr (by decide), h, blS_eval, e8, e56, h8, h56, hn]
    show blF _ (reg st.data .rbx) _ (reg st.data .rbp) = _
    rw [rbx, rbp]
    exact vbl
  have hj64 : j < 2 ^ 64 := by unfold WdcModel.foldAt at hj; split at hj <;> omega
  refine walk_then hp w65 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- the next round
    have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .r12) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = true := hc1.1
    rw [r12, subN hj1, eqN, lt64 (n := j - 1) (by omega), lt64 (n := 0) (by decide)] at hc
    have hj2 : j - 1 ≠ 0 := by simpa using hc
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    have hcs : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k0 hq
    refine .done _ (.inl ⟨hl, by omega, by omega, x, hpc1,
      hA.b.same hd (hcs .r14 (by simp)) ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) hm1.df, hA.run,
      ⟨?_, (hcs .rbx (by simp)).trans rbx, (hcs .rbp (by simp)).trans rbp, (hcs .r13 (by simp)).trans r13,
        by rw [hd]; exact hw⟩, by rw [hd]; exact hA.mem, by rw [hd]; exact hA.gnd⟩)
    rw [show reg st1.data .r12 = _ from reg_of hm1 r0]
    show BinOp.apply .sub .W64 (reg st.data .r12) (BitVec.ofNat 64 1) = _
    rw [r12, subN hj1]
  · -- the last level
    have hc : CmpOp.apply .eq .W64 (reg st.data .r13) ((Sym.load 0 40 8).eval (E1 m st.data
        (Host.addrOf (k + 88)).toBitVec)) = true := hc1.1
    rw [e40, h40, r13, eqN, lt64 (n := l) (by omega), lt64 (n := LOf m - 1) (by omega)] at hc
    have hc' : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .r12) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = false := hc1.2.1
    rw [r12, subN hj1, eqN, lt64 (n := j - 1) (by omega), lt64 (n := 0) (by decide)] at hc'
    have hlR' : l = (wpOf m).R := by
      simp only [decide_eq_true_eq] at hc; unfold LOf at hc; exact hc.trans (Nat.add_sub_cancel _ _)
    have hjz : j - 1 = 0 := by simpa using hc'
    obtain ⟨hf1, hk1, -, -, -, -, -⟩ := ptb_walk hpre hA.b hm1 ww1 (by decide) (by decide) rfl
    have hcs : ∀ q ∈ [Reg64.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15],
        reg st1.data q = reg st.data q := fun q hq => reg_all hm1 k1 hq
    subst hlR'
    refine .done _ (.inr (.inl ⟨x, hpc1, ptb_of_walk hpre hA.b hm1 ww1 (by decide) (by decide) rfl
      (beq_iff_eq.mp (List.all_eq_true.mp k1 .r14 (by simp))) sp1, ?_,
      ⟨hmu hm1 r1, hlw hm1 bp1, (hcs .rbx (by simp)).trans rbx, ?_⟩, hA.mem.frame hpre hf1 hk1,
      by rw [gnd_frame hpre hf1]; exact hA.gnd⟩))
    · rw [hA.run, hjz]
      simp only [folds, Kn, aft, ite_true]
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact hbl hm1 rg1 m32
  · -- a level below the last: `skip_scalars(2 + fold_count)`
    have hc : CmpOp.apply .eq .W64 (reg st.data .r13) ((Sym.load 0 40 8).eval (E1 m st.data
        (Host.addrOf (k + 88)).toBitVec)) = false := hc1.1
    rw [e40, h40, r13, eqN, lt64 (n := l) (by omega), lt64 (n := LOf m - 1) (by omega)] at hc
    have hc' : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .r12) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = false := hc1.2.1
    rw [r12, subN hj1, eqN, lt64 (n := j - 1) (by omega), lt64 (n := 0) (by decide)] at hc'
    have hlR' : l ≠ (wpOf m).R := by
      simp only [decide_eq_false_iff_not] at hc; unfold LOf at hc; intro h; exact hc (by rw [h]; rfl)
    have hjz : j - 1 = 0 := by simpa using hc'
    obtain ⟨hf1, hk1, hw1, -, -, -, -⟩ := ptb_walk hpre hA.b hm1 ww2 (by decide) (by decide) rfl
    obtain ⟨hdi1, hsp1, hdf1⟩ := callFactsF hA.b hm1 di2 sp2
    have hcs : ∀ q ∈ [Reg64.rdx, .r8, .r9, .r10, .r11, .r13, .r14, .r15], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 k2 hq
    have hM1 := hA.mem.frame hpre hf1 hk1
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by rw [gnd_frame hpre hf1]; exact hA.gnd
    have hcnt : SkipScalars.cntOf st1.data = 2 + WdcModel.foldAt l := by
      unfold SkipScalars.cntOf
      rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 si2]
      show (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (reg st.data .rbx)).toNat = _
      rw [rbx, addN, lt64 (n := 2 + WdcModel.foldAt l) (by unfold WdcModel.foldAt; split <;> omega)]
    have hmw : WordsAt st1.data.dmem (B m) (mW m l) := by
      intro p hp
      simp only [mW, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact (WordsAt.walk1 (tbl := [(8, reg m .rsi)])
          (WordsAt.sub hw fun p hp => by simp at hp; simp [lvW, hp]) hm1 hwf
          ww2 (r := 0) (sz := 280) rfl rfl (by decide)) _
          (List.mem_singleton_self _)
      · exact hbl hm1 rg2 m32'
      · show X86.word st1.data.dmem (B m + BitVec.ofNat 64 56) = BitVec.ofNat 64 (6 + 4 * l)
        rw [wword hpre hA.b.ko hm1 rg2 (by decide), m56]
        show BinOp.apply .add .W64 (reg st.data .rbx) ((Sym.load 0 56 8).eval _) = _
        rw [e56, h56, rbx]
        exact vfd
    refine call_leaf hpc1 hss (sscPre hpre hM1 hg1 hdi1 hsp1 (hdf1.trans (hA.b.df.trans hpre.stk.df)))
      fun st2 hpc2 hsp2 hq => .done _ (.inr (.inr ⟨by omega, x, ?_⟩))
    obtain ⟨hax, hok2, hgr, hxc, hsv⟩ := sscStep hpre hM1 hdi1 hsp1 hcnt hq
    refine ⟨hpc2, ptb_callF hpre hA.b hf1 hk1 hw1 hsp1 hdf1 (hcs .r14 (by simp)) hxc (fun _ h => h) hsv hsp2, ?_,
      by rw [hax]; exact (lift_word _ x).symm, fun e he => RVKc.skip_ne (lift_err he),
      ⟨(hsv.1 .r12 rfl).trans (hmu hm1 r2), (hsv.1 .rbp rfl).trans (hlw hm1 bp2),
        (hsv.1 .r13 rfl).trans ((hcs .r13 (by simp)).trans r13), words_xt hpre (mW_off m l) hmw hxc fun _ h => h⟩,
      fun y hy => ?_⟩
    · rw [hA.run, hjz]
      simp only [folds, Kn, aft, hlR', ite_false, mid]
    · obtain ⟨h1, h2⟩ := lift_ok hy
      rw [h2]
      exact ⟨hok2 _ h1, fun _ => hgr⟩

end

end X86.Pilot.RV2
