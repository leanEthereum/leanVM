module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
public import NativeRustcVmArm.Sumcheck.RowsLeaf.Base
public import Bridge.NativeRustcVmArm.Code.Vm.TranscriptInsD.Names

/-! `query_openings` inserts each position into the sorted distinct prefix at the start of `MerkleW`. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeVm.Transcript (sortD insD)
open NativeRustcVm (Region WordAt WordsAt)

@[expose] public section

abbrev sortedPrefix (Q : Array UInt64) (j : Nat) : List UInt64 := sortD (Q.toList.take j)

/-- The three saved registers used by the sort are X20 (length), X22 (cursor), X26 (bytes left). -/
def SortKeep (d0 d : MachineData) : Prop :=
  ∀ r ∈ ([.X19, .X21, .X23, .X24, .X25, .X27, .X28, .X29] : List XReg),
    d.regs.getXReg r = d0.regs.getXReg r

structure SortInv (Q : Array UInt64) (m0 d0 : MachineData) (j : Nat) (d : MachineData) : Prop where
  sp : d.regs.SP = d0.regs.SP
  keep : SortKeep d0 d
  kept : Kept d0.dmem d.dmem
  same : SameOutside d0.dmem d.dmem (InRange (merkle m0) (8 * queryCap))
  words : WordsAt d.dmem (merkle m0) (sortedPrefix Q j)
  x20 : d.regs.X20.toNat = (sortedPrefix Q j).length
  x22 : d.regs.X22.toBitVec = off m0.regs.X3.toBitVec (8 * j)
  x26 : d.regs.X26.toNat = 8 * (Q.size - j)

end

public section

private theorem length_prefix (Q : Array UInt64) (j : Nat) : (sortedPrefix Q j).length ≤ j :=
  (NativeVm.Transcript.length_sortD _).trans (List.length_take_le _ _)

private theorem nat_bv {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem next_off (p : BitVec 64) (j : Nat) : off (off p (8 * j)) 8 = off p (8 * (j + 1)) := by
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem getReg_eq [Labels] {d d' : MachineData} {env : Env} {rs : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match env S d') (he : env = Env.ofMachine d rs) {r : XReg}
    (hr : S.reg r = some (.reg r)) : d'.regs.getXReg r = d.regs.getXReg r := by
  apply UInt64.toBitVec_inj.mp
  rw [hm.regs r _ hr, he]
  rfl

private theorem sortRegs_callee {r : XReg}
    (hr : r ∈ ([.X19, .X21, .X23, .X24, .X25, .X27, .X28, .X29] : List XReg)) :
    calleeSaved r = true := by
  cases r <;> simp_all [calleeSaved]

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 d0 : MachineData} {k : Nat}

omit [Host] in
private theorem positions_slice {p : BitVec 64} {d : DataMem} (h : WordsAt d p Q.toList) {j : Nat}
    (hj : j < Q.size) : WordAt d (off p (8 * j)) Q[j] := by
  have hw := NativeRustcVm.wordsAt_iff.mp h j (by simpa using hj)
  simpa using hw

private theorem start (hp : Placed code k) (hcap : Q.size ≤ queryCap) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b5Offset))
    (hx3 : st.data.regs.X3 = m0.regs.X3) (hx4 : st.data.regs.X4.toNat = Q.size) :
    Eventually (step1 Host.exe) (fun u ↦
      u.pc = Host.addrOf (k + b6Offset) ∧ SortInv Q m0 st.data 0 u.data) st := by
  refine exec_at (infix_of b5_in_code (by native_decide) hp) run_b5 (Env.wf_nil st.data) hpc
    (match_nil st.data) fun u hm hc ↦ ?_
  have hd : u.data.dmem = st.data.dmem := hm.dmem_eq (Env.wf_nil _) rfl
  have hsp : u.data.regs.SP = st.data.regs.SP := UInt64.toBitVec_inj.mp (hm.sp.trans rfl)
  have hr20 : u.data.regs.X20.toBitVec = 0 := hm.regs .X20 (.lit 0) (by rfl)
  have hr22 : u.data.regs.X22.toBitVec = st.data.regs.X3.toBitVec := hm.regs .X22 (.reg .X3) (by rfl)
  have hr26 : u.data.regs.X26.toBitVec = UnOp.apply (.ubfm 61 60) .W64 st.data.regs.X4.toBitVec :=
    hm.regs .X26 (.un (.ubfm 61 60) .W64 (.reg .X4)) (by rfl)
  refine .done _ ⟨hc.trans (by rw [Nat.add_assoc, b5_next]), hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    apply getReg_eq hm rfl
    cases r <;> simp_all <;> rfl
  · rw [hd]; exact fun _ h ↦ h
  · rw [hd]; exact fun _ _ ↦ rfl
  · simp [NativeRustcVm.WordsAt, NativeRustcVm.BytesAt, sortD]
  · rw [← UInt64.toNat_toBitVec, hr20]
    rfl
  · simpa [hx3] using hr22
  · have hh : 8 * Q.size < 2 ^ 64 := by unfold queryCap at hcap; omega
    have hmul : 8 * st.data.regs.X4.toBitVec.toNat = 8 * Q.size := by rw [UInt64.toNat_toBitVec, hx4]
    rw [← UInt64.toNat_toBitVec, hr26]
    change (UnOp.apply (.ubfm 61 60) .W64 st.data.regs.X4.toBitVec).toNat = _
    rw [RowsLeaf.lsl3, hmul, nat_bv hh, Nat.sub_zero]

private theorem insert_step (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hins : ∀ ps, Spec (Labels.label NativeRustcVmArm.Vm.TranscriptInsD.entryLabel) (InsDPre ps) (InsDPost ps))
    (hf : BodyAt m0 d0) (hmw : d0.regs.X19.toBitVec = merkle m0)
    (hqs : WordsAt d0.dmem m0.regs.X3.toBitVec Q.toList) {j : Nat} {st : MachineState}
    (hj : j < Q.size) (hpc : st.pc = Host.addrOf (k + b6Offset))
    (hi : SortInv Q m0 d0 j st.data) :
    Eventually (step1 Host.exe) (fun u ↦ SortInv Q m0 d0 (j + 1) u.data ∧
      u.pc = if j + 1 < Q.size then Host.addrOf (k + b6Offset) else Host.addrOf (k + b8Offset)) st := by
  have ho := pre_merkle hpre
  obtain ⟨hst, _, _, _, _, hn, hcap, _, hqn, _, hqp, _, _, _⟩ := hpre
  rw [← hn] at hqn hqp
  have hBytes : 8 * queryCap ≤ merkleBytes := by native_decide
  have hmw8 : NoWrap (merkle m0) (8 * queryCap) := le_trans (Nat.add_le_add_left hBytes _) ho.2.1
  have hwords : (Q.toList.flatMap NativeRustcVm.wordBytes).length = 8 * Q.size := by
    rw [NativeRustcVm.length_wordsBytes, Array.length_toList]
  have hqword : WordAt st.data.dmem (off m0.regs.X3.toBitVec (8 * j)) Q[j] := by
    apply positions_slice (Q := Q) _ hj
    apply NativeRustcVm.BytesAt.of_sameOutside_apart hqs hi.same
    · rw [hwords]
      exact Apart.sub hqp le_rfl (Nat.add_le_add_left hBytes _)
    · rwa [hwords]
    · exact hmw8
  let ps := off m0.regs.X3.toBitVec (8 * j)
  let es := [(ps, 8)]
  let env := Env.ofMachine st.data es
  have hpn : ps.toNat = m0.regs.X3.toBitVec.toNat + 8 * j := toNat_off (by
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj (by native_decide)) _) hqn)
  have hpnw : ps.toNat + 8 ≤ 2 ^ 64 := by
    rw [hpn]
    have hn' : m0.regs.X3.toBitVec.toNat + 8 * Q.size ≤ 2 ^ 64 := hqn
    omega
  have hmap : Mapped st.data.dmem ps 8 := by
    change NativeRustcVm.Mapped st.data.dmem (off m0.regs.X3.toBitVec (8 * j)) 8
    simpa only [NativeRustcVm.length_wordBytes] using NativeRustcVm.BytesAt.mapped hqword
  have hwf : env.WF := Env.wf_of (show AllOf _ es from ⟨⟨hmap, hpnw⟩, trivial⟩)
    (show es.Pairwise _ from .cons (by simp) .nil)
  have hptr : st.data.regs.X22.toBitVec = (Sym.ptr 0 0).eval env :=
    hi.x22.trans (eval_ptr (by rfl : es[0]? = some (ps, 8))).symm
  have hm : Match env sortS st.data :=
    match_ofMachine ⟨rfl, fun h ↦ Bool.noConfusion h, trivial⟩ rfl ⟨hptr, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b6_in_code (by native_decide) hp) run_b6 hwf hpc hm fun u hu hcu ↦ ?_
  have hDu : u.data.dmem = st.data.dmem := hu.dmem_eq hwf rfl
  have hSPu : u.data.regs.SP = st.data.regs.SP := UInt64.toBitVec_inj.mp (hu.sp.trans rfl)
  have h0u : u.data.regs.X0.toBitVec = merkle m0 := by
    rw [show u.data.regs.X0.toBitVec = (st.data.regs.getXReg .X19).toBitVec from
      hu.regs .X0 (.reg .X19) (by rfl), hi.keep .X19 (List.Mem.head _)]
    exact hmw
  have h1u : u.data.regs.X1.toNat = (sortedPrefix Q j).length := by
    rw [← UInt64.toNat_toBitVec, show u.data.regs.X1.toBitVec = st.data.regs.X20.toBitVec from
      hu.regs .X1 (.reg .X20) (by rfl), UInt64.toNat_toBitVec]
    exact hi.x20
  have h2u : u.data.regs.X2 = Q[j] := UInt64.toBitVec_inj.mp
    ((hu.regs .X2 (.load 0 0 8) (by rfl)).trans (load_ofMachine (by rfl : es[0]? = some (ps, 8)) (by
      change WordAt st.data.dmem (ps + 0#64) Q[j]
      rw [BitVec.add_zero]
      exact hqword)))
  have h22u : u.data.regs.X22.toBitVec = off m0.regs.X3.toBitVec (8 * (j + 1)) := by
    calc
      _ = off ps 8 := hu.regs .X22 _ (by rfl)
      _ = _ := next_off _ _
  have h26u : u.data.regs.X26.toNat = 8 * (Q.size - j) := by
    rw [show u.data.regs.X26 = st.data.regs.X26 from getReg_eq hu rfl (r := .X26) (by rfl)]
    exact hi.x26
  have hcall : InsDPre (sortedPrefix Q j) u.data := by
    refine ⟨?_, h1u.symm, (length_prefix Q j).trans_lt (hj.trans_le hcap), ?_, ?_, ?_⟩
    · have hsp : u.data.regs.SP.toBitVec = fb m0 := by rw [hSPu, hi.sp, hf.frame.sp]
      refine ⟨?_, Nat.zero_le _, fun i hi' ↦ (Nat.not_lt_zero i hi').elim⟩
      rw [← UInt64.toNat_toBitVec, hsp]
      exact frame_aligned hst frame_le (by native_decide)
    · rw [hDu, h0u]; exact hi.words
    · rw [hDu, h0u]
      exact Mapped.keeps (NativeRustcVm.Mapped.mono ho.1 hBytes) (kept_trans hf.frame.kept hi.kept)
    · rwa [h0u]
  refine call_then (next := Host.addrOf (k + b7Offset)) (by
    simpa only [Nat.add_assoc, b6_next] using hcu) (hins _) hcall fun v hpcv hv ↦ ?_
  obtain ⟨hv0, hvws, hvso, hvs⟩ := hv
  have hl : insD (sortedPrefix Q j) u.data.regs.X2 = sortedPrefix Q (j + 1) := by
    rw [h2u]
    exact (NativeVm.Transcript.sortD_take_succ Q.toList (by simpa using hj)).symm
  rw [hl] at hv0 hvws
  rw [h0u] at hvws
  rw [h0u, hDu] at hvso
  refine exec_at (infix_of b7_in_code (by native_decide) hp) run_b7 (Env.wf_nil v.data) hpcv
    (match_nil v.data) fun w hw hcw ↦ ?_
  have hDw : w.data.dmem = v.data.dmem := hw.dmem_eq (Env.wf_nil _) rfl
  have hSPw : w.data.regs.SP = v.data.regs.SP := UInt64.toBitVec_inj.mp (hw.sp.trans rfl)
  have hv26 : v.data.regs.X26.toNat = 8 * (Q.size - j) := by
    rw [show v.data.regs.X26 = u.data.regs.X26 from hvs.1 .X26 rfl]; exact h26u
  have hsub : (v.data.regs.X26.toBitVec - 8#64).toNat = 8 * (Q.size - (j + 1)) := by
    rw [NativeRustcVm.toNat_sub_ofNat (by rw [UInt64.toNat_toBitVec, hv26]; omega),
      UInt64.toNat_toBitVec, hv26]
    omega
  have he20 : w.data.regs.X20.toNat = (sortedPrefix Q (j + 1)).length := by
    rw [show w.data.regs.X20 = v.data.regs.X0 from UInt64.toBitVec_inj.mp (hw.regs .X20 (.reg .X0) (by rfl))]
    exact hv0
  refine .done _ ⟨⟨hSPw.trans (hvs.2.1.trans (hSPu.trans hi.sp)), ?_, ?_, ?_, ?_, he20, ?_, ?_⟩, ?_⟩
  · intro r hr
    rw [getReg_eq hw rfl (by cases r <;> simp_all <;> rfl), hvs.1 r (sortRegs_callee hr),
      getReg_eq hu rfl (by cases r <;> simp_all <;> rfl)]
    exact hi.keep r hr
  · rw [hDw]
    exact kept_trans (hDu ▸ hi.kept) hvs.2.2
  · intro q hq
    rw [hDw, hvso q hq, hi.same q hq]
  · rw [hDw]; exact hvws
  · rw [show w.data.regs.X22 = v.data.regs.X22 from getReg_eq hw rfl (r := .X22) (by rfl),
      show v.data.regs.X22 = u.data.regs.X22 from hvs.1 .X22 rfl]
    exact h22u
  · have he := hw.regs .X26 (.bin .sub .W64 (.reg .X26) (.lit 8)) (by rfl)
    simp only [Sym.eval, BinOp.apply, low_W64, Env.ofMachine_regs] at he
    change w.data.regs.X26.toBitVec = v.data.regs.X26.toBitVec - 8#64 at he
    rw [← UInt64.toNat_toBitVec, he]
    exact hsub
  · simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hcw
    change w.pc = (if !((v.data.regs.X26.toBitVec == 8#64)) then Labels.label _ else _) at hcw
    by_cases hmore : j + 1 < Q.size
    · have hz : v.data.regs.X26.toBitVec ≠ 8#64 := by
        intro hz
        have he := congrArg BitVec.toNat hz
        rw [UInt64.toNat_toBitVec, hv26] at he
        change 8 * (Q.size - j) = 8 at he
        omega
      simpa [hmore, hz, hp.label (j := b6Offset) label_6_at] using hcw
    · have hz : v.data.regs.X26.toBitVec = 8#64 := BitVec.eq_of_toNat_eq (by
        rw [UInt64.toNat_toBitVec, hv26]; change 8 * (Q.size - j) = 8; omega)
      simpa [hz, hmore, Nat.add_assoc, b7_next] using hcw

/-- Every input position is inserted; the only writes are to the prefix's work array. -/
theorem sort_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hins : ∀ ps, Spec (Labels.label NativeRustcVmArm.Vm.TranscriptInsD.entryLabel) (InsDPre ps) (InsDPost ps))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset)) (hf : BodyAt m0 st.data)
    (hmw : st.data.regs.X19.toBitVec = merkle m0)
    (hqs : WordsAt st.data.dmem m0.regs.X3.toBitVec Q.toList)
    (hx3 : st.data.regs.X3 = m0.regs.X3) (hx4 : st.data.regs.X4.toNat = Q.size) (hn : Q.size ≠ 0) :
    Eventually (step1 Host.exe) (fun u ↦
      SortInv Q m0 st.data Q.size u.data ∧ u.pc = Host.addrOf (k + b8Offset)) st := by
  have hcap : Q.size ≤ queryCap := by
    obtain ⟨_, _, _, _, _, _, hcap, _⟩ := hpre
    exact hcap
  refine Eventually.bind (start hp hcap hpc hx3 hx4) fun u ⟨hpcu, hu⟩ ↦ ?_
  let I j (v : MachineState) := ∃ i < Q.size, j = Q.size - i ∧
    v.pc = Host.addrOf (k + b6Offset) ∧ SortInv Q m0 st.data i v.data
  apply loop I (n := Q.size) _ ⟨0, by omega, by simp, hpcu, hu⟩
  intro j v ⟨i, hi, he, hpcv, hv⟩
  subst j
  refine Eventually.bind (insert_step hp hpre hins hf hmw hqs hi hpcv hv) fun w ⟨hw, hpcw⟩ ↦ ?_
  by_cases hn' : i + 1 < Q.size
  · exact .done _ (Or.inr ⟨Q.size - (i + 1), by omega, i + 1, hn', rfl, by simpa [hn'] using hpcw, hw⟩)
  · have he : i + 1 = Q.size := by omega
    exact .done _ (Or.inl ⟨he ▸ hw, by simpa [hn'] using hpcw⟩)

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
