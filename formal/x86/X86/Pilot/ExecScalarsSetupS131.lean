module

public import X86.Pilot.ExecScalarsSetupPut
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the public input's two `put`s (`S123Ok`, `S131Ok`)

`w118` (from `Mem::grow`'s return) and `w123` (from the first `put`'s; its error leaf refuted by RAX zero) load the
public input's words at R15 and call `Mem::put(&mem, 0, pi[0])`, `Mem::put(&mem, 1, pi[1])`; `put_step` does the rest.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [AllocModel] [XHost]

/-- The public input's words as the entry has them. -/
theorem pi_word {m : MachineData} {st : MachineState} {L : List (BitVec 64 × Nat)} (hbp : SetBP m) (sc : SC m st L)
    {o : Nat} (ho : o + 8 ≤ 32) : word st.data.dmem (piP m + BitVec.ofNat 64 o) = word m.dmem (at' (piP m) o) :=
  word_congr fun i hi => by
    have bn := base_nw (self := ‹AllocModel›)
    have hW := (win_facts hbp.ep.stk).1
    rw [add2]
    refine sc.keep _ (not_inRange_of_apart hbp.piW hbp.piNw hW (by omega))
      (not_inRange_of_apart hbp.piG hbp.piNw bn (by omega)) (hbp.piMap _ (by omega))

omit [XHost] in
/-- The walk's return slot: its only write. -/
theorem slot_only {m : MachineData} (hs : Stk (1736 + cStk) m) {d d' : DataMem}
    (h : SameOutside d d' fun q => ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))],
      (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2) :
    SameOutside d d' (InRange (F8 m) 8) := by
  have hnF := (f8_ok hs).2
  unfold NoWrap at hnF
  refine h.mono fun q hq => ?_
  obtain ⟨p, hp, h1, h2⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  rw [X86.Sym.inRange_iff (by omega)]
  simp only at h1 h2
  omega

/-- **`put(0, pi[0])`** (`S123Ok`). -/
theorem s123Ok {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hput : PutSpec) : S123Ok GR k := by
  intro m mw st hbp hpt c
  have he := hbp.ep
  have hs := he.stk
  have sc := c.sc
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have hkm : Kept m.dmem st.data.dmem := sc.cf.kept
  have hM0 : mM m = F8 m + BitVec.ofNat 64 280 := by
    have h := fr_f8 hs 272
    simp only [Nat.reduceAdd] at h
    exact h
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hpW := hbp.piW
  unfold Apart nWn at hpW
  have hpN := hbp.piNw
  unfold NoWrap at hpN
  have aFP : Apart (F8 m) 1752 (reg st.data .r15) 32 := by
    rw [c.rs.r15]; unfold Apart; omega_only [hpW, e1, e3, hsp, hc]
  let E := Env.ofMachine st.data [(F8 m, 1752), (reg st.data .r15, 32)] (fun _ => 0)
    (Host.addrOf (k + 123)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF.of_kept hkm, hnF⟩, ⟨by rw [c.rs.r15]; exact hbp.piMap.of_kept hkm,
    by rw [c.rs.r15]; exact hbp.piNw⟩, trivial⟩ (List.pairwise_pair.mpr aFP)
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := sc.rsp.trans (f8_add hs).symm
  have hr12 : st.data.regs.get64 .r12 = F8 m + BitVec.ofNat 64 280 := c.r12.trans hM0
  have hm : Match E S118 st.data := by
    match_with using [S118] [hrsp8, hr12] []
  walk_open hp w118 hwf c.pc hm [] [] as st1 hm1 hc1 hpc1
  have f := w118_f
  simp only [putS, Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := f
  have hpM : Mapped st.data.dmem (reg st.data .r15) 32 := by rw [c.rs.r15]; exact hbp.piMap.of_kept hkm
  have hv : (reg st1.data .rdx, reg st1.data .rcx) = (piOf m).1 := by
    rw [reg, reg, reg_of hm1 g5, reg_of hm1 g6]
    show (E.load 1 0 8, E.load 1 8 8) = (word m.dmem (piP m), word m.dmem (at' (piP m) 8))
    rw [load_eq (r := 1) rfl hpM (by decide), load_eq (r := 1) rfl hpM (by decide), c.rs.r15,
      pi_word hbp sc (o := 0) (by decide), pi_word hbp sc (o := 8) (by decide), at0]
  refine put_step hput hs hbp.al ⟨c.sc, c.rs, c.inv, c.dec, c.mi, c.mem⟩
    (slot_only hs (frR hm1 hwf g2 (r := 0) rfl (by decide))) (hm1.kept hwf) (hm1.df)
    ((reg_of hm1 g0).trans (ptr0 rfl)) hpc1
    (by rw [reg, reg_of hm1 g3]; exact (eval_ptr (env := E) rfl 280).trans hM0.symm)
    (by rw [reg, reg_of hm1 g4]; rfl) (by decide) hv hpt
    (fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp g7 q hq)))
    fun st2 hpc2 cm hrax => .done _ ⟨hpc2, cm.sc, cm.rs, cm.inv, cm.dec, cm.mi, cm.mem, hrax⟩

/-- **`put(1, pi[1])`** (`S131Ok`). -/
theorem s131Ok {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hput : PutSpec) : S131Ok GR k := by
  intro m mw s0 st hbp hpt hg c
  have he := hbp.ep
  have hs := he.stk
  have sc := c.sc
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have hkm : Kept m.dmem st.data.dmem := sc.cf.kept
  have hM0 : mM m = F8 m + BitVec.ofNat 64 280 := by
    have h := fr_f8 hs 272
    simp only [Nat.reduceAdd] at h
    exact h
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hpW := hbp.piW
  unfold Apart nWn at hpW
  have hpN := hbp.piNw
  unfold NoWrap at hpN
  have aFP : Apart (F8 m) 1752 (reg st.data .r15) 32 := by
    rw [c.rs.r15]; unfold Apart; omega_only [hpW, e1, e3, hsp, hc]
  let E := Env.ofMachine st.data [(F8 m, 1752), (reg st.data .r15, 32)] (fun _ => 0)
    (Host.addrOf (k + 131)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF.of_kept hkm, hnF⟩, ⟨by rw [c.rs.r15]; exact hbp.piMap.of_kept hkm,
    by rw [c.rs.r15]; exact hbp.piNw⟩, trivial⟩ (List.pairwise_pair.mpr aFP)
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := sc.rsp.trans (f8_add hs).symm
  have hm : Match E S123 st.data := by
    match_with using [S123] [hrsp8] []
  walk_open hp w123 hwf c.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h1 : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval] at h1
    rw [show E.regs .rax = reg st.data .rax from rfl, c.rax] at h1
    exact absurd h1 (by decide)
  have f := w123_f
  simp only [putS, Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := f
  have hpM : Mapped st.data.dmem (reg st.data .r15) 32 := by rw [c.rs.r15]; exact hbp.piMap.of_kept hkm
  have hv : (reg st1.data .rdx, reg st1.data .rcx) = (piOf m).2 := by
    rw [reg, reg, reg_of hm1 g5, reg_of hm1 g6]
    show (E.load 1 16 8, E.load 1 24 8) = (word m.dmem (at' (piP m) 16), word m.dmem (at' (piP m) 24))
    rw [load_eq (r := 1) rfl hpM (by decide), load_eq (r := 1) rfl hpM (by decide), c.rs.r15,
      pi_word hbp sc (o := 16) (by decide), pi_word hbp sc (o := 24) (by decide)]
  refine put_step hput hs hbp.al ⟨c.sc, c.rs, c.inv, c.dec, c.mi, c.mem⟩
    (slot_only hs (frR hm1 hwf g2 (r := 0) rfl (by decide))) (hm1.kept hwf) (hm1.df)
    ((reg_of hm1 g0).trans (ptr0 rfl)) hpc1
    (by rw [reg, reg_of hm1 g3]; exact (eval_ptr (env := E) rfl 280).trans hM0.symm)
    (by rw [reg, reg_of hm1 g4]; rfl) (by decide) hv hpt
    (fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp g7 q hq)))
    fun st2 hpc2 cm hrax => .done _ ⟨hpc2, cm.sc, cm.rs, cm.inv, cm.dec.trans hg.symm, cm.mi, cm.mem, hrax⟩

end

end X86.Pilot.ExecScalarsSetup
