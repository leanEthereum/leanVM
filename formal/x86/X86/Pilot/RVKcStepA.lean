module

public import X86.Pilot.RVKcEntry
public import X86.Code.F.Skip_samples_42bcc216
public import X86.Code.F.Next_scalar_de082897
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym

/-!
# `keccak::replay_keccak`: before the loop

`errLeaf` and `back_ok`: a callee's result tested, its error returned or its state taken. `s43`: `skip_samples`;
`s48`: more than one segment, `next_scalar`, else the loop's head; `s54`: its error returned, or the loop's head
(`Hd`, the layers left in R13, `pack_bits + segment_bits` in R12).
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RVKcWalks X86.Code.F.Keccak_replay_keccak_72c08093

@[expose] public section

def sksL : Label := X86.Code.F.Skip_samples_42bcc216.sym
def nsL : Label := X86.Code.F.Next_scalar_de082897.sym

/-- The registers after the call to `next_scalar` before the loop. -/
def RB [AllocModel] (m d : MachineData) : Prop :=
  reg d .r12 = reg m .rcx ∧ reg d .r14 = segB m ∧ reg d .r15 = reg m .rdx ∧ reg d .rbp = rbpF (segB m) ∧
    reg d .r13 = B m + BitVec.ofNat 64 8
/-- The registers in the loop, `n` layers left. -/
def RL (m : MachineData) (n : Nat) (d : MachineData) : Prop :=
  reg d .r12 = BitVec.ofNat 64 (pOf m).r1 ∧ reg d .r13 = BitVec.ofNat 64 n ∧ reg d .r14 = segB m ∧
    reg d .r15 = reg m .rdx
/-- The registers after the loop. -/
def RT (m d : MachineData) : Prop := reg d .r14 = segB m

/-- After `skip_samples`: the segments' scalar if more than one, then the layers. -/
def K48 (m : MachineData) (y : TS) : Res :=
  if 1 < (pOf m).segs then (nextScalar (zOf m) y).bind (body (pOf m) (depOf m)) else body (pOf m) (depOf m) y

theorem seg_iff {d : Nat} (h : d ≠ 0) : 1 < 24 / d ↔ ¬12 < d := by
  rw [show (1 < 24 / d) = (2 ≤ 24 / d) from rfl, Nat.le_div_iff_mul_le (by omega)]
  omega

/-- A byte of a mapped word: its low byte. -/
theorem byte_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    ((d.get? a).getD 0).toNat = (X86.word d a).toNat % 256 := by
  rw [word_eq hm]
  simp only [BitVec.toNat_ofNat, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.add_zero]
  have := ((d.get? a).getD 0).toNat_lt
  omega

theorem byte_test0 : ∀ b < 256, CmpOp.apply .eq .W8 (BitVec.ofNat 64 b) (BitVec.ofNat 64 0) = (b == 0) := by
  decide +kernel

section
variable [Labels]

theorem big_eval (E : Env) : (SBool.and (.not (.cmp .ult .W64 (.reg .r15) (.lit 12)))
    (.not (.cmp .eq .W64 (.reg .r15) (.lit 12)))).eval E = decide (12 < (E.regs .r15).toNat) := by
  show (!(CmpOp.apply .ult .W64 (E.regs .r15) (BitVec.ofNat 64 12)) &&
    !(CmpOp.apply .eq .W64 (E.regs .r15) (BitVec.ofNat 64 12))) = _
  rw [eqN]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  by_cases h : 12 < (E.regs .r15).toNat <;> simp [h] <;> omega

end

variable [AllocModel] [XHostV]

theorem self_notW {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 360) {k : Nat} (hk : k ≤ stack + 1216) :
    ¬InRange (W m) k (selfOf m + BitVec.ofNat 64 i) :=
  X86.Pilot.ReplaySc.nin0 hpre.sN (wNw hpre.stk) hpre.sW hk hi

/-- The tag byte of `next_scalar`'s result. -/
theorem tag_eval {m : MachineData} (hpre : Pre m) {st : MachineState} (hb : PtB m st) (ret : BitVec 64) :
    (SBool.cmp .eq .W8 (.load 0 8 1) (.lit 0)).eval (E1 m st.data ret) =
      ((X86.word st.data.dmem (B m + BitVec.ofNat 64 8)).toNat % 256 == 0) := by
  show CmpOp.apply .eq .W8 ((Sym.load 0 8 1).eval (E1 m st.data ret)) (BitVec.ofNat 64 0) = _
  rw [eval_load1 (r := 0) rfl 8, byte_word ((B_ok hpre hb.ko).1.shift (by decide))]
  exact byte_test0 _ (Nat.mod_lt _ (by decide))

/-- **An error leaf**: the callee's error returned. -/
theorem errLeaf {m : MachineData} (hpre : Pre m) {k i : Nat} {r : Res} {K : TS → Res} {R : MachineData → Prop}
    {g : Bool} {st st' : MachineState} {ret : BitVec 64} {S : SState} (hB : Back k m i r K R g st)
    (hm' : Match (E1 m st.data ret) S st'.data) (hret : retOk S = true) (hkax : kp S [.rax] = true)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (E1 m st.data ret)))
    (hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval (E1 m st.data ret) = true) :
    Ret m st' := by
  rw [err_test _ _ hB.rax] at hc
  obtain ⟨e, he⟩ : ∃ e, r = .error e := by
    cases h : r with
    | ok x =>
      rw [h, show resWord (Except.ok x : Res) = 18446744073709551615#64 from rfl, ok_word] at hc
      exact absurd hc (by decide)
    | error e => exact ⟨e, rfl⟩
  have hrun : runOf m = .error e := by rw [hB.run, he]; rfl
  refine exitRet hpre hB.b hm' hret hpc ?_ fun x hx => by rw [hrun] at hx; cases hx
  rw [hrun, show reg st'.data .rax = _ from reg_all hm' hkax (by simp), show (E1 m st.data ret).regs .rax = _ from
    hB.rax, he]

/-- **A result taken**: the test passed, the callee returned `Ok`. -/
theorem back_ok {m : MachineData} {k i : Nat} {r : Res} {K : TS → Res} {R : MachineData → Prop} {g : Bool}
    {st : MachineState} {ret : BitVec 64} (hB : Back k m i r K R g st)
    (hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval (E1 m st.data ret) = false) :
    ∃ x, r = .ok x := by
  rw [err_test _ _ hB.rax] at hc
  cases h : r with
  | ok x => exact ⟨x, rfl⟩
  | error e =>
    rw [h] at hc
    have := hB.ne e h
    simp only [resWord, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc
    exact absurd hc this

omit [AllocModel] [XHostV] in
/-- The registers before the loop through a walk keeping them and a callee. -/
theorem RA.call {m : MachineData} {st st1 st2 : MachineData} (h : RA m st)
    (hcs : ∀ q ∈ allCs, reg st1 q = reg st q) (hsv : Saved st1 st2) : RA m st2 :=
  ⟨(hsv.1 .r12 rfl).trans ((hcs .r12 (by simp [allCs])).trans h.1),
    (hsv.1 .r13 rfl).trans ((hcs .r13 (by simp [allCs])).trans h.2.1),
    (hsv.1 .r14 rfl).trans ((hcs .r14 (by simp [allCs])).trans h.2.2.1),
    (hsv.1 .r15 rfl).trans ((hcs .r15 (by simp [allCs])).trans h.2.2.2.1),
    (hsv.1 .rbp rfl).trans ((hcs .rbp (by simp [allCs])).trans h.2.2.2.2)⟩

/-- The call's common facts: the slot written, the memory kept, RDI the transcript, RSP the frame's base. -/
theorem callFacts {m : MachineData} (hpre : Pre m) {st st1 : MachineState} {ret : BitVec 64} {S : SState}
    (hb : PtB m st) (hm1 : Match (E1 m st.data ret) S st1.data) (hcall : callOk S = true) :
    SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) ∧ Kept st.data.dmem st1.data.dmem ∧
      reg st1.data .rdi = selfOf m ∧ rspOf st1.data = B m ∧ st1.data.df = st.data.df := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hcall
  obtain ⟨⟨⟨⟨sdi, ssp⟩, -⟩, sww⟩, -⟩ := hcall
  exact ⟨slot_of hpre hb hm1 sww, hm1.kept (E1_wf hpre hb ret), (reg_of hm1 sdi).trans hb.rbx,
    (reg_of hm1 ssp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm1.df⟩

/-- **Back from the first grind**: `skip_samples(segment_bits + LANE_BITS)`. -/
theorem s43 {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sksL) SkipSamples.Pre RVSkipS.Post2)
    {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hB : Back k m 43 (grindCheck (zOf m) (gb0 m) (x0 m)) (hd1 (pOf m) (sbOf m) (depOf m)) (RA m)
      (decide (gb0 m = 0)) st) :
    Eventually stepX (fun st' => Ret m st' ∨ ∃ x, At k m 48 x (K48 m) (RA m) st') st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 48)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 48)).toBitVec
  have hok := w43_ok
  simp only [errCall, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩, hsi⟩ := hok
  refine walk_then hp w43 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    (errLeaf hpre hB hm' hret hkax hpc' hc'.1)), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  obtain ⟨x, hx⟩ := back_ok hB hc1.1
  obtain ⟨hMx, -⟩ := hB.ok x hx
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMx.slot hpre hf1 hk1
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : SkipSamples.cntOf st1.data = sbOf m + 5 := by
    unfold SkipSamples.cntOf
    rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi,
      show (Sym.reg .r13).eval (E1 m st.data (Host.addrOf (k + 48)).toBitVec) = reg st.data .r13 from rfl,
      hB.regs.2.1, segB_eq, r13_tab _ (seg_le _), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := (rbp_tab _ (seg_le (depOf m))).2; show _ < 2 ^ 64; omega)]
    rfl
  refine call_leaf hpc1 hss (sksPre hpre hM1 hdi1 hsp1 (hdf1.trans (hB.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨(skip (sbOf m + 5) x.1, x.2), ?_⟩)
  obtain ⟨hM2, hg2, hxc, hsv⟩ := sksStep hpre hM1 hdi1 hsp1 hc (by omega) hq
  exact ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2,
    by rw [hB.run, hx]; rfl, hB.regs.call hcs hsv, hM2, hg2⟩

/-- The loop's head, `n` layers left. -/
def Hd [XHostV] (k : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop :=
  0 < n ∧ n ≤ depOf m ∧ ∃ x, At k m 76 x (body (pOf m) n) (RL m n) st

omit [AllocModel] [XHostV] in
/-- R12 and R13 at the loop's entry. -/
theorem rl_entry {m : MachineData} (hsh : ShOk m) {d : MachineData} (h12 : reg d .r12 = BinOp.apply .add .W64
    (BitVec.ofNat 64 60) (BinOp.apply .sub .W64 (reg m .rcx) (rbpF (segB m)))) (h13 : reg d .r13 = reg m .rdx)
    (h14 : reg d .r14 = segB m) (h15 : reg d .r15 = reg m .rdx) : RL m (depOf m) d := by
  refine ⟨?_, ?_, h14, h15⟩
  · rw [h12, segB_eq, r1_eq (seg_le _) (by have h1 := hsh.1; have h2 := hsh.2; unfold laOf lsOf at h1 h2; omega)]
    show _ = BitVec.ofNat 64 ((lsOf m - 4 + log2Ceil (24 / depOf m)) % 2 ^ 64)
    rw [show (reg m .rcx).toNat = lsOf m from hsh.1]
  · rw [h13]
    unfold depOf
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **After `skip_samples`**: with more than one segment `next_scalar`, else the loop's head. -/
theorem s48 {k : Nat} (hp : Placed code k) (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    {m : MachineData} (hpre : Pre m) (hsh : ShOk m) {x : TS} {st : MachineState} (hA : At k m 48 x (K48 m) (RA m) st) :
    Eventually stepX (fun st' => Hd k m (depOf m) st' ∨
      BackN k m 54 (nextScalar (zOf m) x) (body (pOf m) (depOf m)) (RB m) st') st := by
  have hwf := E1_wf hpre hA.b (Host.addrOf (k + 54)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 54)).toBitVec
  ok_split w48_ok with asp a12 a13 akp amem bsi bdi bsp b13 bkp bret bww brg
  have hdep := hpre.dep
  refine walk_then hp w48 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hbig : 12 < depOf m := by
      have h := hc'.1
      dsimp only at h
      rw [big_eval, show (E1 m st.data _).regs .r15 = reg st.data .r15 from rfl, hA.regs.2.2.2.1] at h
      exact of_decide_eq_true h
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf amem
    have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r14, .r15], reg st'.data q = reg st.data q := fun q hq => reg_all hm' akp hq
    refine ⟨Nat.pos_of_ne_zero hdep, Nat.le_refl _, x, hpc', ⟨(hcs .rbx (by simp)).trans hA.b.rbx,
      (reg_of hm' asp).trans (eval_ptr rfl 8), by rw [hd]; exact hA.b.words, hm'.df.trans hA.b.df,
      by rw [hd]; exact hA.b.fr, by rw [hd]; exact hA.b.ko⟩, ?_, ?_, by rw [hd]; exact hA.mem,
      by rw [hd]; exact hA.gnd⟩
    · rw [hA.run]
      unfold K48
      simp only [show (pOf m).segs = 24 / depOf m from rfl,
          show ¬1 < 24 / depOf m from fun h => (seg_iff hdep).mp h hbig, ↓reduceIte]
    · obtain ⟨r12, r13, r14, r15, rbp⟩ := hA.regs
      refine rl_entry hsh ((reg_of hm' a12).trans ?_) ((reg_of hm' a13).trans r15)
        ((hcs .r14 (by simp)).trans r14) ((hcs .r15 (by simp)).trans r15)
      show BinOp.apply .add .W64 _ (BinOp.apply .sub .W64 (reg st.data .r12) (reg st.data .rbp)) = _
      rw [r12, rbp]
      rfl
  · have hsmall : ¬12 < depOf m := by
      have h := hc1.1
      dsimp only at h
      rw [big_eval, show (E1 m st.data _).regs .r15 = reg st.data .r15 from rfl, hA.regs.2.2.2.1] at h
      intro h'
      rw [decide_eq_true (show 12 < (reg m .rdx).toNat from h')] at h
      exact absurd h (by decide)
    have hf1 := slot_of hpre hA.b hm1 bww
    have hk1 := hm1.kept hwf
    have hM1 := hA.mem.slot hpre hf1 hk1
    have hsi1 : reg st1.data .rsi = selfOf m := (reg_of hm1 bsi).trans hA.b.rbx
    have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 8 := (reg_of hm1 bdi).trans (eval_ptr rfl 8)
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 bsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf1 : st1.data.df = false := hm1.df.trans (hA.b.df.trans hpre.stk.df)
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
      rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
      exact hA.gnd
    refine call_leaf hpc1 hns (nsPre hpre hM1 hg1 hsi1 hdi1 hsp1 hdf1) fun st2 hpc2 hsp2 hq => .done _ (.inr ?_)
    obtain ⟨hok, herr, hg2, hxc, hsv⟩ := nsStep hpre hM1 hg1 hsi1 hdi1 hsp1 hq
    have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 bkp hq
    obtain ⟨r12, r13, r14, r15, rbp⟩ := hA.regs
    refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hm1.df (hcs .rbx (by simp)) hxc hsv hsp2, ?_,
      ⟨(hsv.1 .r12 rfl).trans ((hcs .r12 (by simp)).trans r12), (hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans r14),
        (hsv.1 .r15 rfl).trans ((hcs .r15 (by simp)).trans r15),
            (hsv.1 .rbp rfl).trans ((hcs .rbp (by simp)).trans rbp),
        (hsv.1 .r13 rfl).trans ((reg_of hm1 b13).trans (eval_ptr rfl 8))⟩,
      fun y hy => ?_, fun e he => ?_⟩
    · rw [hA.run]
      unfold K48
      simp only [show (pOf m).segs = 24 / depOf m from rfl, show 1 < 24 / depOf m from (seg_iff hdep).mpr hsmall,
        ↓reduceIte]
    · by_cases hlt : x.2 < lenN m
      · obtain ⟨h0, hn, hM⟩ := hok hlt
        have hn' : nextScalar (zOf m) x = _ := hn
        rw [hn'] at hy
        cases hy
        exact ⟨h0, hM, hg2⟩
      · have hn' : nextScalar (zOf m) x = _ := (herr (by omega)).2.2
        rw [hn'] at hy
        cases hy
    · by_cases hlt : x.2 < lenN m
      · have hn' : nextScalar (zOf m) x = _ := (hok hlt).2.1
        rw [hn'] at he
        cases he
      · obtain ⟨h1, h2, hn⟩ := herr (by omega)
        have hn' : nextScalar (zOf m) x = _ := hn
        rw [hn'] at he
        cases he
        refine ⟨h1, ?_⟩
        rw [show B m + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 by
          rw [BitVec.add_assoc]; rfl]
        exact h2

end

end X86.Pilot.RVKc
