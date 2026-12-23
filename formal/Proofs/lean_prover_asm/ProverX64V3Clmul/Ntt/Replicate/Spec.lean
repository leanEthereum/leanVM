module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Ntt.Replicate.Loop
public import Elf.X64.Got

/-!
# `replicate`'s task closure on x86-64

**`repl_spec`**: the closure, placed anywhere in the program, meets its contract (`ReplSpec`), given
`memcpy`'s (`MemcpySpec`). From the entry:

- no task (`lo ≥ hi`): `b0` to the epilogue, which returns (`leaf_done`);
- else the entry's path (`b0`, `b1`) to task `lo`'s head (`head_lo`), the task loop (`loop`), the
  epilogue (`epilogue`).

The entry's environment: the frame, the word at RDI, the closure, `memcpy`'s GOT slot, the last
three read-only (`entEnv`).
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0 ProverAsm.Runtime

namespace Run

@[expose] public section

/-- The entry's environment: the frame, the word at RDI, the closure, `memcpy`'s GOT slot. -/
def entEnv [Kraken.Labels] (R : Run) : Env :=
  { frameEnv R.m0 R.m0 replFrame [(reg R.m0 .rdi, 8), (R.c.cl, 40), (gotAddr "memcpy", 8)] with
    roRegions := [1, 2, 3] }

end

variable {R : Run}

public section

variable [Kraken.Labels] (h : R.Pre)
include h

theorem got : GotAt R.m0 R.n [(R.c.dst, R.c.winBytes)] ["memcpy"] := h.2.2.2.2.2.2.2.2.1

/-- The frame's 64 bytes and the return address: the stack of a leaf of frame 64. -/
theorem stack64 : StackOk R.m0 replFrame := by
  have h1 := rspOf_eq h
  have hF := F_noWrap h
  have hst := stk_toNat h
  have hs := (stack_ok h).2.2
  have hrf : replFrame = 64 := rfl
  refine ⟨by simp only [replFrame]; omega, by omega, fun i hi ↦ ?_⟩
  have hnn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
  have := hs (R.S + i) (by omega)
  rwa [show rspOf R.m0 - BitVec.ofNat 64 R.n + BitVec.ofNat 64 (R.S + i) =
    rspOf R.m0 - BitVec.ofNat 64 replFrame + BitVec.ofNat 64 i by
      rw [← addr_add, show rspOf R.m0 - BitVec.ofNat 64 R.n + BitVec.ofNat 64 R.S = R.F by
        apply BitVec.eq_of_toNat_eq
        rw [show rspOf R.m0 - BitVec.ofNat 64 R.n = stackBelow R.m0 R.n from rfl,
          toNat_add_ofNat _ _ (by omega)]
        omega]
      rfl] at this

/-- The return address is not one of the bytes the closure changes. -/
theorem ret_same {d : DataMem} (hmem : R.MemInv R.hi d) {j : Nat} (hj : j < 8) :
    d.get? (rspOf R.m0 + BitVec.ofNat 64 j) = R.m0.dmem.get? (rspOf R.m0 + BitVec.ofNat 64 j) := by
  have h1 := rspOf_eq h
  have hF := F_noWrap h
  have hst := stk_toNat h
  have hn := stk_noWrap h
  have hnn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
  have hto : (rspOf R.m0 + BitVec.ofNat 64 j).toNat = R.F.toNat + 64 + j := by
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine hmem.same _ fun hin ↦ ?_
  rcases hin with ⟨t', h1', h2', hc⟩ | hin
  · have ht' := tasks_lt h h2' (by omega)
    have := copyDst_toNat h ht'
    have hw := win_noWrap h
    have hap := win_stack h
    have hc := hc.2
    rw [inRange_iff (by omega), this.1, hto] at hc
    unfold Apart at hap
    omega
  · rw [inRange_iff (by omega), hto] at hin
    omega

end

public section

variable [Host] (h : R.Pre) {k : Nat} (hp : Placed code k)
include h hp

/-- **The epilogue**: from `.L…_10` after the tasks, the return, `ReplPost`. -/
theorem epilogue {st : MachineState} (hfin : R.Fin st.data) (hpc : st.pc = Host.addrOf (k + b13Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf R.m0 ∧ rspOf st'.data = rspOf R.m0 + 8#64 ∧
      ReplPost R.S R.c R.m0 st'.data) st := by
  let env := frameEnv R.m0 st.data replFrame []
  have h64 := stack64 h
  have hF := F_noWrap h
  have hmapF : Mapped st.data.dmem R.F 72 := fun i hi ↦ hfin.mem.kept _ (h64.2.2 i hi)
  have hwf : env.WF := Env.wf_of ⟨⟨hmapF, hF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env epiS st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st.data .rsp = R.F + BitVec.ofInt 64 8
      rw [hfin.rsp]
      rfl, trivial⟩ trivial trivial trivial
  refine exec_at (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) epi.run hwf
    (fun l hl ↦ by rw [epi_exit] at hl; cases hl) hpc hm fun st2 hm2 hpc2 ↦ .done _ ?_
  have hd2 : st2.data.dmem = st.data.dmem := hm2.dmem_eq hwf epi_mem
  rw [epi_exit] at hpc2
  have hpush : ∀ q ∈ pushedSlots, ∀ v, epi.out.reg q.2 = some (.load 0 q.1 8) → v = q.2 →
      reg st2.data v = reg R.m0 v := by
    intro q hq v hv hvq
    subst hvq
    exact (hm2.regs q.2 _ hv).trans (KeccakF.load_of_wordAt (hfin.pushed q hq))
  obtain ⟨hrbx, hr12, hr13, hr14, hr15, hrbp⟩ := epi_regs
  refine ⟨?_, ?_, ⟨fun t h1 h2 hns ↦ ?_, ?_, ⟨fun r hr ↦ ?_, ?_⟩, hm2.df.trans (hfin.df.trans h.2.1.symm)⟩⟩
  · exact hpc2.trans (load_ret h64 fun j hj ↦ ret_same h hfin.mem hj)
  · exact (hm2.regs .rsp _ epi_rsp).trans (frame_rsp replFrame 8)
  · rw [hd2]; exact hfin.mem.copies t h1 h2 hns
  · rw [hd2]; exact hfin.mem.same
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hpush (16, .rbx) (by simp [pushedSlots]) _ hrbx rfl
    · exact hpush (56, .rbp) (by simp [pushedSlots]) _ hrbp rfl
    · exact hpush (24, .r12) (by simp [pushedSlots]) _ hr12 rfl
    · exact hpush (32, .r13) (by simp [pushedSlots]) _ hr13 rfl
    · exact hpush (40, .r14) (by simp [pushedSlots]) _ hr14 rfl
    · exact hpush (48, .r15) (by simp [pushedSlots]) _ hr15 rfl
  · rw [hd2]; exact hfin.mem.kept

omit hp in
theorem wf_ent : R.entEnv.WFRo := by
  have h64 := stack64 h
  have hF := F_noWrap h
  have hst := stk_toNat h
  have hg := got h
  have hgl := hg.1 "memcpy" (by simp)
  have hnn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
  have hgm := hg.mapped (l := "memcpy") (by simp)
  have hra := reads_apart h
  have hrm := reads_mapped h
  have hrn := reads_noWrap h
  refine Env.wf_of_ro ⟨⟨h64.2.2, by unfold NoWrap; have := frame_noWrap h64; unfold NoWrap at this; omega⟩,
    ⟨hrm _ (by simp [reads]), hrn _ (by simp [reads])⟩, ⟨hrm _ (by simp [reads]), hrn _ (by simp [reads])⟩,
    ⟨hgm, hgl.2.1⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne hb hb'
  have hr0 : r = 0 := by
    have : r < 4 := (List.getElem?_eq_some_iff.mp hb).1
    simp only [entEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  subst hr0
  have h0 : some (R.F, 72) = some (b, n) := hb
  cases h0
  have hlt : r' < 4 := (List.getElem?_eq_some_iff.mp hb').1
  have hstk : ∀ {a : BitVec 64} {m : Nat}, Apart a m (stackBelow R.m0 R.n) (R.n + 8) → Apart R.F 72 a m :=
    fun hap ↦ by unfold Apart at hap ⊢; omega
  match r', hlt, hne with
  | 1, _, _ =>
    have : some (reg R.m0 .rdi, 8) = some (b', n') := hb'
    cases this
    exact hstk (hra (reg R.m0 .rdi, 8) (by simp [reads])).2
  | 2, _, _ =>
    have : some (R.c.cl, 40) = some (b', n') := hb'
    cases this
    exact hstk (hra (R.c.cl, 40) (by simp [reads])).2
  | 3, _, _ =>
    have : some (gotAddr "memcpy", 8) = some (b', n') := hb'
    cases this
    have := hgl.2.2.1
    rw [show rspOf R.m0 - BitVec.ofNat 64 R.n = stackBelow R.m0 R.n from rfl] at this
    exact hstk this

omit hp in
/-- The machine at the entry is `entryS`'s. -/
theorem match_ent : Match R.entEnv entryS R.m0 := by
  have hc := capture h
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨((frame_rsp (m := R.m0) replFrame 0).trans (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, trivial⟩
    ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
  show R.entEnv.load 1 0 8 = R.c.cl + BitVec.ofInt 64 0
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact KeccakF.load_of_wordAt (by
    show KeccakF.WordAt R.m0.dmem (reg R.m0 .rdi + BitVec.ofNat 64 0) R.c.cl
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hc.1)

omit hp in
/-- **Task `lo`'s head**, after the entry's path. -/
theorem head_lo (hlt : R.lo < R.hi) {d : MachineData} (hm : Match R.entEnv ent.out d) : R.Head R.lo d := by
  have hc := capture h
  have hwf := wf_ent h
  have hst := stk_toNat h
  have hF := F_noWrap h
  have hnn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
  have hok := ent_ok
  simp only [entOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hrbx, hr14⟩, hr15⟩, hr12⟩, hr13⟩, hrbp⟩, hrsp⟩, -⟩ := hok
  have hb : ∀ r : Nat, r < 4 → R.entEnv.base r = ((R.entEnv.regions[r]?).map (·.1)).getD 0 := fun _ _ ↦ rfl
  have hw : ∀ {r : Nat} {a v : BitVec 64}, R.entEnv.base r = a → KeccakF.WordAt R.m0.dmem a v →
      R.entEnv.load r 0 8 = v := fun hb hv ↦ KeccakF.load_of_wordAt (by
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv)
  have hgot : KeccakF.WordAt R.m0.dmem (gotAddr "memcpy") (Kraken.label! "memcpy").toBitVec := by
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [(got h).byte (by simp) hi]
    simp
  refine ⟨le_refl _, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq ↦ ?_, ⟨fun t h1 h2 ↦ absurd h2 (by omega),
    fun a ha ↦ Match.get?_mem0_ro hm hwf fun ⟨w, hw', b, sz, hb', h1, h2⟩ ↦ ha (.inr ?_), Match.kept_ro hm hwf⟩,
    hm.df.trans h.2.1⟩
  · exact (hm.regs .r14 _ hr14).trans (BitVec.ofNat_toNat _ _ ▸ (BitVec.setWidth_eq _).symm)
  · exact (hm.regs .rbx _ hrbx).trans (BitVec.ofNat_toNat _ _ ▸ (BitVec.setWidth_eq _).symm)
  · exact (hm.regs .r15 _ hr15).trans (hw (r := 1) rfl hc.1)
  · exact (hm.regs .r12 _ hr12).trans (hw (r := 2) rfl hc.2.1)
  · exact hm.regs .r13 _ hr13
  · exact (hm.regs .rbp _ hrbp).trans (hw (r := 3) rfl hgot)
  · exact (hm.regs .rsp _ hrsp).trans rfl
  · have hfo := ent_pushed q hq
    have := KeccakF.wordAt_write hm (r := 0) (b := R.F) (sz := 72) rfl (by
      simp only [pushedSlots, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) hfo
    exact this
  · obtain ⟨hr, h8, h64⟩ := ent_mem w hw'
    rw [hr] at hb'
    have hb'' : some (R.F, 72) = some (b, sz) := hb'
    cases hb''
    rw [inRange_iff (by omega)]
    omega

/-- **The task closure meets its contract.** -/
theorem repl_main (hmc : MemcpySpec R.S) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf R.m0 ∧ rspOf st'.data = rspOf R.m0 + 8#64 ∧
      ReplPost R.S R.c R.m0 st'.data) ⟨R.m0, Host.addrOf (k + 0)⟩ := by
  have h64 := stack64 h
  have hc : noTaskC.eval R.entEnv = !decide (R.lo < R.hi) := by
    simp only [noTaskC, SBool.eval, Sym.eval]
    rw [show R.entEnv.regs .rsi = BitVec.ofNat 64 R.lo from (BitVec.ofNat_toNat _ _ ▸ (BitVec.setWidth_eq _).symm),
      show R.entEnv.regs .rdx = BitVec.ofNat 64 R.hi from (BitVec.ofNat_toNat _ _ ▸ (BitVec.setWidth_eq _).symm),
      ult_ofNat (a := R.lo) (b := R.hi) (reg R.m0 .rsi).isLt (reg R.m0 .rdx).isLt]
  by_cases hlt : R.lo < R.hi
  · refine part_then hp (wf_ent h) ent.run ent_exit (by
      simp only [List.mem_singleton]
      rintro q rfl
      rw [hc, decide_eq_true hlt]
      rfl) paths_at.2.1 (match_ent h) rfl fun st1 hm1 hpc1 ↦ ?_
    exact (loop h hp hmc (head_lo h hlt hm1) hpc1).bind fun st2 hs ↦ epilogue h hp hs.2 hs.1
  · -- No task.
    let env := frameEnv R.m0 R.m0 replFrame []
    have hwf : env.WF := Env.wf_of ⟨⟨h64.2.2, frame_noWrap h64⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm0 : Match env entry0S R.m0 :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨((frame_rsp (m := R.m0) replFrame 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    have hc0 : noTaskC.eval env = true := by
      simp only [noTaskC, SBool.eval, Sym.eval]
      rw [show env.regs .rsi = BitVec.ofNat 64 R.lo from (BitVec.ofNat_toNat _ _ ▸ (BitVec.setWidth_eq _).symm),
        show env.regs .rdx = BitVec.ofNat 64 R.hi from (BitVec.ofNat_toNat _ _ ▸ (BitVec.setWidth_eq _).symm),
        ult_ofNat (a := R.lo) (b := R.hi) (reg R.m0 .rsi).isLt (reg R.m0 .rdx).isLt, decide_eq_false hlt]
      rfl
    refine part_then hp hwf.toWFRo entZ.run entZ_exit (by
      simp only [List.mem_singleton]
      rintro q rfl
      exact hc0) paths_at.1 hm0 rfl fun st1 hm1 hpc1 ↦ ?_
    refine exec_at (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) zret.run hwf
      (fun l hl ↦ by rw [zret_exit] at hl; cases hl) hpc1 hm1 fun st2 hm2 hpc2 ↦ .done _ ?_
    rw [zret_exit] at hpc2
    obtain ⟨hpc, hsp, hso, hsv⟩ := leaf_done h64 hwf hm0 hm2 hpc2 zret_rsp zret_keeps zret_mem
    have hst := stk_toNat h
    have hF := F_noWrap h
    have hnn : R.n = R.S + 64 := by unfold n replStack replFrame; omega
    refine ⟨hpc, hsp, fun t h1 h2 ↦ absurd (Nat.lt_of_le_of_lt h1 h2) hlt, fun a ha ↦ hso a fun hin ↦ ha (.inr ?_),
      hsv, hm2.df⟩
    have hn := stk_noWrap h
    have hrf : replFrame = 64 := rfl
    rw [show stackBelow R.m0 replFrame = R.F from rfl, inRange_iff (by omega)] at hin
    show InRange (stackBelow R.m0 R.n) R.n a
    rw [inRange_iff (by omega)]
    omega

end

end Run

public section

variable [Host] {k : Nat}

/-- **`replicate`'s task closure meets its contract**, given `memcpy`'s. -/
theorem repl_spec (hp : Placed code k) {S : Nat} (hmc : MemcpySpec S) : ReplSpec S := by
  intro c m hpre
  let R : Run := ⟨S, c, m⟩
  have h : R.Pre := hpre
  rw [show Kraken.label! replLabel = Host.addrOf (k + 0) from hp.label entry_at]
  exact Run.repl_main h hp hmc

end

#guard_axioms repl_spec

end ProverX64V3Clmul.Ntt.Replicate
