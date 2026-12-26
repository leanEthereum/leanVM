module

public import ProverX64V3Clmul.Shim.Drop.Prog.Outer
import ProverAsm.Heavy

/-!
# The `Program` drop meets `ProgramDropSpec`

`Cx.s_end` (`b31` to `b33`): the outer buffer freed by a tail call of `free`, or the return.
`prog_spec`: the drop in `Run`'s form (`Pre`, `Post`), the stages chained (`Cx.s_b1` to `Cx.s_end`).
`programDrop_spec`: `Shim.ProgramDropSpec`, the contract the shim's entry takes, from `prog_spec`
with the callees' stack `S - 80`; the hint map's drop runs with `S - 176`, `free` within it.
-/

namespace ProverX64V3Clmul.Shim.Drop.Prog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.ProgramProgramProgram
open ProverX64V3Clmul.Shim.Drop.Hints (ups ups_succ ups_zero ups_prefix jtA)

public section

variable [Host] {k kh : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64}
  {m0 mp : MachineData} {st : MachineState}

section
variable (C : Cx k kh rt S Sf σ a m0 mp)
include C

/-- **The end** (`b31` to `b33`): the outer buffer freed by a tail call of `free`, or the return. -/
theorem Cx.s_end (E' : EAt rt S σ a m0 mp st) (hpc : st.pc = Host.addrOf (k + b31Offset)) :
    Eventually (step1 Host.exe) (Done pF rt S σ (programBlocks m0.dmem a) m0) st := by
  have T := E'.tail
  have hwf := wf2 (ret := 0) (a := (a, 216)) (b := got) (C.frmOk T) (C.pArea T) (C.gotArea T) C.p_got
  have hm := m_t T.rsp 0 E'.l16 fun _ hj ↦ C.got_byte T hj
  refine T.test C.hdk (b31_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q31_exit ▸ q31.run) hwf hm rfl q31_mem
    ⟨q31_rsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hc : (cz 1 152).eval (E m0 st.data [(a, 216), got] 0) = decide (bf m0 a 0 = 0) := by
    show CmpOp.apply .eq .W64 ((E m0 st.data [(a, 216), got] 0).load 1 152 8) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word, C.pword T (o := 152) (j := 19) rfl (by decide), bf_eq]
  rw [hc] at hpc1
  by_cases h0 : bf m0 a 0 = 0
  · simp only [h0, decide_true, ↓reduceIte, C.lbl label_24_at, label_24_eq] at hpc1
    have hall : D6 m0 a (bf m0 a 2) = programBlocks m0.dmem a := by
      rw [all_eq, show obuf m0 a = [] by simp [obuf, vecBlock, h0], List.append_nil]
    rw [hall] at T1
    exact ret_done C.V C.P C.hdk T1 (rest := []) (b33_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
      (q33_exit ▸ q33.run) (wf0 (C.frmOk T1)) (m_n T1.rsp 0) q33_mem q33_regs.1 q33_regs.2 pF_cover hpc1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b31_next] at hpc1
  have hall : D6 m0 a (bf m0 a 2) ++ [(BitVec.ofNat 64 (bf m0 a 1), 24 * bf m0 a 0)] = programBlocks m0.dmem a := by
    rw [all_eq, show obuf m0 a = [(BitVec.ofNat 64 (bf m0 a 1), 24 * bf m0 a 0)] by simp [obuf, vecBlock, h0]]
  obtain ⟨hrsp, hrdi, hsv⟩ := q32_regs
  exact free_done_mem C.V C.P C.hdk C.hSf C.hfree hall T1 (stx := st) hd1.symm (rest := [(a, 216), got])
    (b32_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q32_exit ▸ q32.run) hwf hm1 q32_mem hrsp hsv pF_cover
    hrdi E'.r14 hpc1

end

/-- **The `Program` drop meets its contract** in `Run`'s form, using the hint map's drop's and
`free`'s (`FreeSpec`, its stack `Sf` within the hint map's drop's callees' `S - 96`): the program at
RDI well formed, the hint map's jump table placed, its blocks given back. -/
theorem prog_spec (hp : Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code k)
    (hph : Placed Isa.IsaRHintHashMap.code kh) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 96 ≤ S)
    (a : BitVec 64) (σ : RtState) :
    Spec (Kraken.label! entryLabel)
      (fun m ↦ Pre pF rt S σ (objs a) (programBlocks m.dmem a) m ∧ reg m .rdi = a ∧ ProgramOk m.dmem a ∧
        HintsJtAt m.dmem)
      (fun m m' ↦ Post pF rt S σ (programBlocks m.dmem a) m m' ∧ HoleKept m m') := by
  intro m0 ⟨V, hrdi, hok, hjt⟩
  rw [hp.label entry_at, entry_eq]
  have hst := Left.of_kept (σ := σ) (all := programBlocks m0.dmem a) (m := m0) (dm := (⟨m0, 0⟩ : MachineState).data.dmem) fun _ h ↦ h
  have hwf : (E m0 m0 [(a, 216)] 0).WF :=
    wf1 ⟨V.frm_mapped hst, V.frm_noWrap⟩ (V.area_obj hst Cx.obj_a within_self (Nat.succ_pos 215))
  have hm : Match (E m0 m0 [(a, 216)] 0) eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(a, 216)]) (pF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        hrdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine df_then hdk (exec_at (R := fun st ↦ Match (E m0 m0 [(a, 216)] 0) q0.out st.data ∧
      PcOk (E m0 m0 [(a, 216)] 0) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) q0.run hwf (fun _ h ↦ by rw [q0_exit] at h; cases h) rfl hm
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 q0_find q0_written q0_regs.1
  have C : Cx k kh rt S Sf σ a m0 st1.data := ⟨V, P, hp, hph, hdk, hfree, hS, hrdi, hok, hjt⟩
  have T : Tail pF rt S σ (programBlocks m0.dmem a) m0 st1.data [] st1 :=
    ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, ProverAsm.Runtime.HoleKept.refl _⟩
  have h13 : st1.data.regs.get64 .r13 = a := by
    rw [hm1.regs _ _ q0_regs.2]
    show a + BitVec.ofInt 64 0 = a
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hc0 : (cz 1 0).eval (E m0 m0 [(a, 216)] 0) = decide (pf m0 a 0 = 0) := by
    show CmpOp.apply .eq .W64 ((E m0 m0 [(a, 216)] 0).load 1 0 8) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word]
    rfl
  rw [q0_exit] at hpc1
  simp only [PcOk, hc0] at hpc1
  -- From `b2` on.
  have rest : ∀ st', Tail pF rt S σ (programBlocks m0.dmem a) m0 st1.data (b1s m0 a) st' →
      st'.data.regs.get64 .r13 = a → st'.pc = Host.addrOf (k + b2Offset) →
      Eventually (step1 Host.exe) (Done pF rt S σ (programBlocks m0.dmem a) m0) st' :=
    fun st2 T2 h2 hpc2 ↦ C.s_b2 T2 h2 hpc2 fun st3 T3 h3 hpc3 ↦ C.s_fn T3 h3 hpc3 fun st4 T4 h4 h4' hpc4 ↦
      C.s_bufs T4 h4 h4' hpc4 fun st5 T5 h5 hpc5 ↦ C.s_bc T5 h5 hpc5 fun st6 E6 hpc6 ↦ C.s_end E6 hpc6
  by_cases h0 : pf m0 a 0 = 0
  · simp only [h0, decide_true, ↓reduceIte, hp.label label_2_at, label_2_eq] at hpc1
    exact rest st1 (by rw [show b1s m0 a = [] by simp [b1s, vecBlock, h0]]; exact T) h13 hpc1
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
    exact C.s_b1 T h13 h0 hpc1 rest

/-- **`drop_glue::<isa::program::Program>` meets `ProgramDropSpec`**, using the hint map's drop's
code and `free`'s contract (`FreeSpec`, its stack `Sf`, `176` bytes below the drop's callees' `S`:
the drop's frame, `80` bytes, and the hint map drop's, `96`). -/
theorem programDrop_spec (PR : ProverAsm.Model.End.ProgramRepr)
    (hp : Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code k)
    (hph : Placed Isa.IsaRHintHashMap.code kh) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 176 ≤ S) :
    ProgramDropSpec PR rt S := by
  intro σ p bl m hpre
  obtain ⟨hrt, hdf, ⟨-, hok, hbl⟩, hnd, hlive, hco, hjt, hap, hga, hgj, hbk⟩ := hpre
  rw [hbl] at hnd hlive hbk
  have hS80 : S - 80 + pF.P + 8 = S := by show S - 80 + 72 + 8 = S; omega
  have V : Pre pF rt (S - 80) σ (objs (reg m .rdi)) (programBlocks m.dmem (reg m .rdi)) m := by
    refine ⟨⟨by decide, by decide⟩, by rw [hS80]; exact hrt, hdf, fun o ho ↦ ?_,
      .cons (fun o ho ↦ by rw [List.mem_singleton] at ho; subst ho; exact hap) (List.pairwise_singleton _ _),
      hlive, hnd, fun b hb i hi ↦ ⟨by rw [hS80]; exact (hbk b hb i hi).2.2, fun o ho ↦ ?_⟩⟩
    · simp only [objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · obtain ⟨hm, hnw, hs⟩ := hco _ List.mem_cons_self
        exact ⟨hm, hnw, fun i hi ↦ ⟨(hs i hi).1, by rw [hS80]; exact (hs i hi).2⟩, hga⟩
      · obtain ⟨hm, hnw, hs⟩ := hco _ (.tail _ List.mem_cons_self)
        exact ⟨hm, hnw, fun i hi ↦ ⟨(hs i hi).1, by rw [hS80]; exact (hs i hi).2⟩, hgj⟩
    · simp only [objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact (hbk b hb i hi).1
      · exact (hbk b hb i hi).2.1
  have h := prog_spec (S := S - 80) hp hph hdk hfree (by omega) (reg m .rdi) σ m ⟨V, rfl, hok, hjt⟩
  refine h.mono fun st ⟨h1, h2, ⟨σ', hpost, _, hdf'⟩, _⟩ ↦ ⟨h1, h2, ⟨σ', ?_⟩, hdf'⟩
  rw [hS80] at hpost
  rw [hbl]
  exact hpost

end

end ProverX64V3Clmul.Shim.Drop.Prog

#guard_axioms ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec
#guard_axioms ProverX64V3Clmul.Shim.Drop.Hints.hintsDrop_spec
