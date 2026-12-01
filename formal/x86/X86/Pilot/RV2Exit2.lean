module

public import X86.Pilot.RV2Kit
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the exits

`At189`: at the error exit (the drop, then the error word returned), `At146`: at the `Ok` exit, `At178`: at the queries'
`free` on an error, each with its walk to the return (`e189`, `e146`, `e178`). `QA`: the queries' block apart from the
configuration's. `errLeaf`: a callee's error word tested, the error exit reached.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

/-- The queries' block apart from the configuration's. -/
def QA (c : Cfg) (q : BitVec 64) (n : Nat) : Prop := Apart q n c.pL (c.cL * 8) ∧ Apart q n c.pF (c.cF * 8)

variable [AllocModel] [XHostV]

/-- **At the error exit.** -/
structure At189 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 189)
  b : PtB m c st
  err : ∃ e, reg st.data .rbp = e ∧ runOf m = .error e

/-- **At the `Ok` exit.** -/
structure At146 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 146)
  b : PtB m c st
  fin : ∃ x, runOf m = .ok x ∧ Mem m x.1 x.2.1 x.2.2 st.data.dmem ∧ X86.word st.data.dmem (selfOf m) = 0

/-- **At the queries' `free` on an error.** -/
structure At178 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 178)
  b : PtB m c st
  blk : ∃ q qs, reg st.data .rdi = q ∧ QB m q qs st.data.dmem ∧ QA c q (8 * qs.length) ∧ 0 < qs.length
  err : ∃ e, reg st.data .rbp = e ∧ runOf m = .error e

theorem e189 {k : Nat} (hp : Placed code k) (hdr : Spec (Labels.label dropL) DropVec2.Pre DropVec2.Post)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {st : MachineState} (h : At189 k m c st) :
    Eventually stepX (Ret m) st := by
  have hwf := E1_wf hpre h.b.ko (Host.addrOf (k + 192)).toBitVec
  have hm := E1_match h.b (Host.addrOf (k + 192)).toBitVec
  obtain ⟨e, hbp, hrun⟩ := h.err
  refine walk_then hp w189 hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hcs := hm1.calleeSaved (by have := d189; simp only [dropOk, Bool.and_eq_true] at this; exact this.2)
  exact dropErr hp hdr hpre hpc1 (dropIn_of hpre h.b hm1 d189) ((hcs .rbp rfl).trans hbp) hrun

theorem e146 {k : Nat} (hp : Placed code k) (hdr : Spec (Labels.label dropL) DropVec2.Pre DropVec2.Post)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {st : MachineState} (h : At146 k m c st) :
    Eventually stepX (Ret m) st := by
  have hwf := E1_wf hpre h.b.ko (Host.addrOf (k + 150)).toBitVec
  have hm := E1_match h.b (Host.addrOf (k + 150)).toBitVec
  obtain ⟨x, hrun, hM, hg⟩ := h.fin
  refine walk_then hp w146 hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hww : writesWithin w146.S0 [(0, 0, 8)] = true := by
    have := d146; simp only [dropOk, Bool.and_eq_true] at this; exact this.1.1.2
  have hf := slot_of hpre h.b.ko hm1 hww
  have hk := hm1.kept hwf
  have hf' : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 272) := hf.mono fun q h => by
    unfold InRange at *; omega
  exact dropFin hp hdr hpre hpc1 (dropIn_of hpre h.b hm1 d146) hrun (hM.slot hpre hf hk)
    (by rw [gnd_frame hpre hf']; exact hg)

/-- **An error leaf**: the callee's error word tested, the error exit reached with it in RBP. -/
theorem errLeaf {k : Nat} {m : MachineData} (hpre : Pre m) {c : Cfg} {i : Nat} {r : Res} {K : WS → Res}
    {R : MachineData → Prop} {g : Bool} {st st1 : MachineState} {ret : BitVec 64} {S : SState}
    (hB : Back k m c i r K R g st) (hm1 : Match (E1 m st.data ret) S st1.data) (hok : errAt S = true)
    (hpc : st1.pc = Host.addrOf (k + 189))
    (hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval (E1 m st.data ret) = true) :
    At189 k m c st1 := by
  simp only [errAt, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hbp, hsp⟩, h14⟩, hmem⟩, -⟩ := hok
  have hwf := E1_wf hpre hB.b.ko ret
  have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
  rw [err_test _ _ hB.rax] at hc
  obtain ⟨e, he⟩ : ∃ e, r = .error e := by
    cases h : r with
    | ok x =>
      rw [h, show resWord (Except.ok x : Res) = 18446744073709551615#64 from rfl, ok_word] at hc
      exact absurd hc (by decide)
    | error e => exact ⟨e, rfl⟩
  refine ⟨hpc, ⟨(reg_of hm1 h14).trans hB.b.r14, (reg_of hm1 hsp).trans (eval_ptr rfl 8),
    by rw [hd]; exact hB.b.words,
    hm1.df.trans hB.b.df, by rw [hd]; exact hB.b.fr, by rw [hd]; exact hB.b.ko, by rw [hd]; exact hB.b.lv,
    by rw [hd]; exact hB.b.cfg⟩, e, ?_, by rw [hB.run, he]; rfl⟩
  refine (reg_of hm1 hbp).trans ?_
  show reg st.data .rax = e
  rw [hB.rax, he]
  rfl

/-- The queries' `free`: its window, a block's `Owned`. -/
theorem freePre {m : MachineData} (hpre : Pre m) {st1 : MachineState} (hsp : rspOf st1.data = B m)
    (hk : Kept m.dmem st1.data.dmem) (hdf : st1.data.df = false) {q : BitVec 64} {qs : List (BitVec 64)}
    (hq : QB m q qs st1.data.dmem) (hdi : reg st1.data .rdi = q) (hl : 0 < qs.length) : FreePre st1.data := by
  have hwin : win st1.data = rspOf st1.data - BitVec.ofNat 64 stack := rfl
  obtain ⟨wM, wN⟩ := win_map hpre hk hsp (k := stack) (n := stack + 8) (by omega) (by omega)
  obtain ⟨wM0, -⟩ := win_map hpre (Kept.refl m.dmem) hsp (k := stack) (n := stack + 8) (by omega) (by omega)
  have h1128 := sp_B hpre hsp
  refine ⟨⟨by omega, by rw [hwin]; exact wM, by rw [hwin]; exact wN, ?_, hdf⟩, .inr ⟨8 * qs.length, ?_⟩⟩
  · rw [hwin]
    exact (win_apart hpre hsp (k := stack) (n := stack + 8) (by omega) (by omega) (wG hpre.stk).symm).symm
  · rw [hdi]
    exact ⟨hq.live, hq.map, hq.nw, hq.ag, by rw [hwin]; exact apart_fresh (by omega) (by omega) hq.nw hq.fr wM0⟩

end

end X86.Pilot.RV2
