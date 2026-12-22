module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Entry
public import Bridge.NativeRustcVmX64.Code.Vm.TranscriptInsD.Names

/-!
# `TState::query_openings`: the distinct positions (x86-64)

The `sortD` loop: `b4` starts it (R13 the queries' offset `8 j`, R15 their bytes `8 n`, RAX the
count of distinct positions), `b5` calls `ins_d` with query `j`, `b6` steps to the next
(`PI`, `pos_spec`). Without queries `b10` sets the count to `0`. Both reach `.L9` (`b11`) with
the distinct positions `sortD Q` at the `MerkleW` (`At11`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeVm.Transcript (sortD insD)

@[expose] public section

/-- The distinct positions of the first `j` queries. -/
abbrev psJ (Q : Array UInt64) (j : Nat) : List UInt64 := sortD (Q.toList.take j)

/-- **The loop's invariant** at `.L5`, `j` queries inserted. -/
structure PI [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (j : Nat) (d : MachineData) : Prop where
  fr : QF m0 8 d
  loc : Loc m0 root d
  ts : TStateAt d.dmem (tQ m0) a s
  qs : NativeRustcVm.WordsAt d.dmem (posQ m0) Q.toList
  pos : NativeRustcVm.WordsAt d.dmem (mwQ m0) (psJ Q j)
  rbx : reg d .rbx = mwQ m0
  r12 : reg d .r12 = posQ m0
  rbp : reg d .rbp = BitVec.ofNat 64 root.width
  r14 : reg d .r14 = BitVec.ofNat 64 (root.width - root.row)
  r15 : reg d .r15 = BitVec.ofNat 64 (8 * nQ m0)
  r13 : reg d .r13 = BitVec.ofNat 64 (8 * j)
  rax : reg d .rax = BitVec.ofNat 64 (psJ Q j).length

/-- **At `.L9`**: the distinct positions at the `MerkleW`, their count in RAX. -/
structure At11 [Kraken.Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (d : MachineData) : Prop where
  fr : QF m0 8 d
  loc : Loc m0 root d
  ts : TStateAt d.dmem (tQ m0) a s
  pos : NativeRustcVm.WordsAt d.dmem (mwQ m0) (sortD Q.toList)
  rbx : reg d .rbx = mwQ m0
  rbp : reg d .rbp = BitVec.ofNat 64 root.width
  r14 : reg d .r14 = BitVec.ofNat 64 (root.width - root.row)
  rax : reg d .rax = BitVec.ofNat 64 (sortD Q.toList).length

end

public section

theorem shl3 (x : BitVec 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem add8 (j : Nat) : BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j + 1)) := by
  rw [← BitVec.ofNat_add]; congr 1; omega

theorem ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem length_psJ (Q : Array UInt64) (j : Nat) : (psJ Q j).length ≤ j :=
  (NativeVm.Transcript.length_sortD _).trans (List.length_take_le _ _)

theorem toNat_ofNat' {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

variable [Host] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}
  {k : Nat}

/-- **One query inserted**: from `.L5` with `j < n` inserted, `.L5` with `j + 1 < n`, or `b7`
after the last. -/
theorem pos_step (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hins : ∀ ps, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TranscriptInsD.entryLabel) (InsDPre ps)
      (InsDPost ps))
    {root : RootW} {j : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b5Offset))
    (hI : PI a s Q m0 root j st.data) (hj : j < nQ m0) :
    Eventually (step1 Host.exe)
      (fun st' ↦ PI a s Q m0 root (j + 1) st'.data ∧
        (st'.pc = Host.addrOf (k + b5Offset) ∧ j + 1 < nQ m0 ∨
          st'.pc = Host.addrOf (k + b7Offset) ∧ j + 1 = nQ m0)) st := by
  have L := lay hpre
  have hsp := L.sp
  have hsp8 := L.sp8
  have hn : nQ m0 ≤ 226 := by
    have := pre_cap hpre; have := pre_size hpre; unfold queryCap at *; omega
  have hQl : Q.toList.length = nQ m0 := by simp [pre_size hpre]
  have hqj : j < Q.toList.length := by omega
  have hpsl := length_psJ Q j
  -- `b5`: query `j`, `ins_d`.
  set x := off (posQ m0) (8 * j) with hx
  have hxn : x.toNat = (posQ m0).toNat + 8 * j := toNat_off (by have := L.nwP; omega)
  have hqw : NativeRustcVm.WordAt st.data.dmem x Q.toList[j] := (wordsAt_iff.mp hI.qs) j hqj
  have hmapQ : NativeRustcVm.Mapped m0.dmem (posQ m0) (8 * nQ m0) := by
    have := (pre_qs hpre).mapped
    rwa [hQl] at this
  have hmap : NativeRustcVm.Mapped m0.dmem x 8 := mapped_off hmapQ (by omega)
  have hwf := wf1 hpre hI.fr hmap (by have := L.nwP; omega) (by have := L.sP; omega)
    (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have hal : (addR .r12 .r13).eval (envQ m0 st.data [(x, 8)] (Host.addrOf (k + b5Offset + b5.length)).toBitVec) =
      (envQ m0 st.data [(x, 8)] (Host.addrOf (k + b5Offset + b5.length)).toBitVec).base 1 +
        BitVec.ofInt 64 0 := by
    show reg st.data .r12 + reg st.data .r13 = x + _
    rw [hI.r12, hI.r13, ofInt_zero64, BitVec.add_zero]
  have hm : Match (envQ m0 st.data [(x, 8)] (Host.addrOf (k + b5Offset + b5.length)).toBitVec) qS
      st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.fr.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨hal, trivial⟩
  refine stepM hp hpre b5_in_code (by simp [b5]) exit_b5 ok_b5.1 (fun _ _ ↦ rfl) hpc hI.fr hwf hm
    (Or.inl fun w hw ↦ (ok_b5.2.1 w hw).1) fun st1 hf1 _ _ hm1 hpc1 ↦ ?_
  obtain ⟨-, hW5, hR5⟩ := ok_b5
  have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (NativeRustcVm.InRange (fQ m0) 8) :=
    sameOutside_low hwf hm1 (r := 0) rfl (hi := 8) (by omega) hW5
  have hs1n : ∀ q, NativeRustcVm.InRange (fQ m0) 8 q →
      (rspOf m0).toNat - 208 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 200 := fun q hq ↦ by
    rw [inR (by rw [fQ_nat L]; omega), fQ_nat L] at hq; omega
  have hrdi1 : reg st1.data .rdi = mwQ m0 := (regA hm1 hR5 .rdi rfl).trans hI.rbx
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 (psJ Q j).length :=
    (regA hm1 hR5 .rsi rfl).trans hI.rax
  have hrdx1 : reg st1.data .rdx = Q.toList[j].toBitVec :=
    (regA hm1 hR5 .rdx rfl).trans (load_ofMachine (r := 1) (o := 0) rfl (by rw [off_zero]; exact hqw))
  have hkeepM : ∀ {ws : List UInt64}, ws.length ≤ 226 →
      NativeRustcVm.WordsAt st.data.dmem (mwQ m0) ws → NativeRustcVm.WordsAt st1.data.dmem (mwQ m0) ws :=
    fun hl h ↦ words_keep h hs1 (by have := L.nwM; omega) fun q hq h' ↦ by
      have := hs1n q hq; have := L.sM; omega
  have hat := hf1.at_ L
  have hapM : NativeRustcVm.Apart (mwQ m0) (8 * queryCap) (stackBelow m0 queryOpeningsStack)
      (queryOpeningsStack + 8) := by
    have := (pre_mw hpre).2.2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcX64.Apart, merkleBytes, queryCap,
      nodeBytes] at this ⊢
    omega
  have hPre : InsDPre (psJ Q j) st1.data := by
    refine ⟨(ctx hpre).stackOk hat le_insD, ?_, by unfold queryCap; omega, ?_, ?_, ?_, ?_⟩
    · rw [hrsi1, toNat_ofNat' (by omega)]
    · rw [hrdi1]; exact hkeepM (by omega) hI.pos
    · rw [hrdi1]
      exact Mapped.keeps (NativeRustcVm.Mapped.mono (pre_mw hpre).1
        (by unfold merkleBytes queryCap nodeBytes; omega)) hf1.frame.kept
    · rw [hrdi1]; have := L.nwM; simp only [NativeRustcX64.NoWrap, queryCap]; omega
    · rw [hrdi1]; exact (ctx hpre).apart hat le_insD hapM
  refine call_then hpc1 (hins _) hPre fun st2 hpc2 hrsp2 hpost ↦ ?_
  simp only [InsDPost, hrdi1, hrdx1] at hpost
  obtain ⟨hrax2, hws2, hso2, hsv2⟩ := hpost
  have hins' : NativeVm.Transcript.insD (psJ Q j) (UInt64.ofBitVec Q.toList[j].toBitVec) =
      psJ Q (j + 1) := (NativeVm.Transcript.sortD_take_succ Q.toList hqj).symm
  rw [hins'] at hrax2 hws2
  have hR2 : ∀ q, (NativeRustcVm.InRange (mwQ m0) (8 * queryCap) q ∨
      NativeRustcVm.InRange (stackBelow st1.data insDStack) insDStack q) →
      (mwQ m0).toNat ≤ q.toNat ∧ q.toNat < (mwQ m0).toNat + 1808 ∨
        (rspOf m0).toNat - 256 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 208 := by
    intro q hq
    rcases hq with hq | hq
    · rw [inR (by have := L.nwM; unfold queryCap; omega)] at hq
      unfold queryCap at hq
      exact Or.inl hq
    · have := callee_below L hf1 (Nc := insDStack) (by decide) hq
      exact Or.inr (by unfold insDStack at this; omega)
  have hf2 : QF m0 8 st2.data :=
    QF.call L hf1 (Nc := insDStack) (by decide) hsv2 hrsp2
      (R := NativeRustcVm.InRange (mwQ m0) (8 * queryCap)) (fun q hq ↦ by
        rw [inR (by have := L.nwM; unfold queryCap; omega)] at hq
        unfold queryCap at hq
        have := L.sM
        refine ⟨(chg_iff L).mpr (Or.inr (Or.inr (Or.inl (by omega)))), by omega⟩) hso2
  -- What `b5` and `ins_d` kept.
  have hs12 : ∀ q, (NativeRustcVm.InRange (fQ m0) 8 q ∨
      (NativeRustcVm.InRange (mwQ m0) (8 * queryCap) q ∨
        NativeRustcVm.InRange (stackBelow st1.data insDStack) insDStack q)) →
      (mwQ m0).toNat ≤ q.toNat ∧ q.toNat < (mwQ m0).toNat + 1808 ∨
        (rspOf m0).toNat - 256 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 200 := by
    intro q hq
    rcases hq with hq | hq
    · have := hs1n q hq; omega
    · rcases hR2 q hq with h | h <;> omega
  have hs02 := hs1.trans hso2
  have hloc2 : Loc m0 root st2.data := Loc.keep L hI.loc hs02 fun q hq ↦ by
    have := hs12 q hq; have := L.sM; omega
  have hts2 : TStateAt st2.data.dmem (tQ m0) a s :=
    ts_keep L hI.ts (kept_trans (hm1.kept hwf) hsv2.2) hs02 fun q hq ↦ by
      have := hs12 q hq; have := L.sT; have := L.sA; have := L.tM; have := L.mA; omega
  have hqs2 : NativeRustcVm.WordsAt st2.data.dmem (posQ m0) Q.toList :=
    words_keep hI.qs hs02 (by rw [hQl]; exact L.nwP) fun q hq ↦ by
      rw [hQl]; have := hs12 q hq; have := L.sP; have := L.pM; omega
  have sv : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := by
    intro r hr
    cases r <;> first | exact absurd hr (by decide) | exact (hsv2.1 _ rfl).trans (regK hm1 hR5 _ rfl rfl)
  -- `b6`: the next query.
  refine stepR hp hpre b6_in_code (by simp [b6]) exit_b6 ok_b6.1 (ret := 0) nofun
    (hpc2.trans (by rw [Nat.add_assoc, b5_next])) hf2 fun st3 hf3 _ hd3 hm3 hpc3 ↦ ?_
  obtain ⟨-, hmem6, hR6⟩ := ok_b6
  have hd3 := hd3 hmem6
  have r13_3 : reg st3.data .r13 = BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [regV hm3 hR6 .r13 rfl rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st2.data .r13) = _
    rw [sv .r13 rfl, hI.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact add8 j
  have hI' : PI a s Q m0 root (j + 1) st3.data := by
    refine ⟨hf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r13_3, ?_⟩
    · exact ⟨by rw [FW, hd3]; exact hloc2.out, by rw [FW, hd3]; exact hloc2.t,
        by rw [FW, hd3]; exact hloc2.h, by rw [FW, hd3]; exact hloc2.row,
        by rw [FW, hd3]; exact hloc2.d3, by rw [FW, hd3]; exact hloc2.d2,
        by rw [FW, hd3]; exact hloc2.d1, by rw [FW, hd3]; exact hloc2.d0⟩
    · rw [hd3]; exact hts2
    · rw [hd3]; exact hqs2
    · rw [hd3]; exact hws2
    · rw [regK hm3 hR6 .rbx rfl rfl, sv .rbx rfl]; exact hI.rbx
    · rw [regK hm3 hR6 .r12 rfl rfl, sv .r12 rfl]; exact hI.r12
    · rw [regK hm3 hR6 .rbp rfl rfl, sv .rbp rfl]; exact hI.rbp
    · rw [regK hm3 hR6 .r14 rfl rfl, sv .r14 rfl]; exact hI.r14
    · rw [regK hm3 hR6 .r15 rfl rfl, sv .r15 rfl]; exact hI.r15
    · rw [regK hm3 hR6 .rax rfl rfl]
      apply BitVec.eq_of_toNat_eq
      rw [hrax2, toNat_ofNat' (by have := length_psJ Q (j + 1); omega)]
  have hc : (SBool.not (.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 8) (.reg .r13)))).eval
      (envQ m0 st2.data [] 0) = !decide (nQ m0 = j + 1) := by
    have e := r13_3
    rw [regV hm3 hR6 .r13 rfl rfl] at e
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine_regs] at e ⊢
    rw [e, show st2.data.regs.get64 .r15 = _ from (sv .r15 rfl).trans hI.r15,
      ofNat_eq_iff (by omega) (by omega)]
    simp only [Bool.not_inj_iff]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega
  simp only [PcOk, hc] at hpc3
  by_cases hl : nQ m0 = j + 1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hl]))] at hpc3
    exact .done _ ⟨hI', Or.inr ⟨hpc3.trans (by rw [Nat.add_assoc, b6_next]), hl.symm⟩⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hl]))] at hpc3
    exact .done _ ⟨hI', Or.inl ⟨hpc3.trans (by rw [hp.label label_5_at]; rfl), by omega⟩⟩

/-- `At11` from the invariant after every query. -/
theorem at11_of_PI (hpre : QueryOpeningsPre a s Q m0) {root : RootW} {d : MachineData}
    (h : PI a s Q m0 root (nQ m0) d) : At11 a s Q m0 root d := by
  have he : psJ Q (nQ m0) = sortD Q.toList := by
    rw [psJ, List.take_of_length_le (by simp [pre_size hpre])]
  exact ⟨h.fr, h.loc, h.ts, he ▸ h.pos, h.rbx, h.rbp, h.r14, he ▸ h.rax⟩

/-- **The distinct positions**: from the entry's end, `.L9` with them at the `MerkleW`. -/
theorem pos_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hins : ∀ ps, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TranscriptInsD.entryLabel) (InsDPre ps)
      (InsDPost ps))
    {root : RootW} {st : MachineState} (hE : E a s Q m0 root st.data)
    (hpc : st.pc = Host.addrOf (k + b4Offset) ∧ nQ m0 ≠ 0 ∨
      st.pc = Host.addrOf (k + b10Offset) ∧ nQ m0 = 0) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = Host.addrOf (k + b11Offset) ∧ At11 a s Q m0 root st'.data) st := by
  have L := lay hpre
  have hn : nQ m0 ≤ 226 := by
    have := pre_cap hpre; have := pre_size hpre; unfold queryCap at *; omega
  rcases hpc with ⟨hpc, hn0⟩ | ⟨hpc, hn0⟩
  · -- `b4`, the loop, `b7`.
    refine stepR hp hpre b4_in_code (by simp [b4]) exit_b4 ok_b4.1 (ret := 0) nofun hpc hE.fr
      fun st1 hf1 _ hd1 hm1 hpc1 ↦ ?_
    obtain ⟨-, hmem4, hR4⟩ := ok_b4
    have hd1 := hd1 hmem4
    have hI0 : PI a s Q m0 root 0 st1.data := by
      refine ⟨hf1, ?_, by rw [hd1]; exact hE.ts, by rw [hd1]; exact hE.qs,
        by rw [hd1]; exact NativeRustcVm.Transcript.wordsAt_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨by rw [FW, hd1]; exact hE.loc.out, by rw [FW, hd1]; exact hE.loc.t,
          by rw [FW, hd1]; exact hE.loc.h, by rw [FW, hd1]; exact hE.loc.row,
          by rw [FW, hd1]; exact hE.loc.d3, by rw [FW, hd1]; exact hE.loc.d2,
          by rw [FW, hd1]; exact hE.loc.d1, by rw [FW, hd1]; exact hE.loc.d0⟩
      · rw [regK hm1 hR4 .rbx rfl rfl]; exact hE.rbx
      · rw [regK hm1 hR4 .r12 rfl rfl]; exact hE.r12
      · rw [regK hm1 hR4 .rbp rfl rfl]; exact hE.rbp
      · rw [regK hm1 hR4 .r14 rfl rfl]; exact hE.r14
      · rw [regV hm1 hR4 .r15 rfl rfl]
        show BinOp.apply .shl .W64 (reg st.data .r15) (BitVec.ofNat 64 3) = _
        rw [hE.r15, shl3]
      · rw [regV hm1 hR4 .r13 rfl rfl]; rfl
      · rw [regV hm1 hR4 .rax rfl rfl]; rfl
    simp only [PcOk] at hpc1
    have hloop : ∀ {nn : Nat} {st' : MachineState},
        (st'.pc = Host.addrOf (k + b5Offset) ∧ ∃ j, nQ m0 - j = nn ∧ j < nQ m0 ∧
          PI a s Q m0 root j st'.data) →
        Eventually (step1 Host.exe) (fun st'' ↦ st''.pc = Host.addrOf (k + b7Offset) ∧
          PI a s Q m0 root (nQ m0) st''.data) st' :=
      Sym.loop (fun nn (st' : MachineState) ↦ st'.pc = Host.addrOf (k + b5Offset) ∧
          ∃ j, nQ m0 - j = nn ∧ j < nQ m0 ∧ PI a s Q m0 root j st'.data)
        fun nn st' ⟨hpc', j, hjn, hj, hI⟩ ↦ by
        refine Eventually.mono (pos_step hp hpre hins hpc' hI hj) fun st'' ⟨hI', h⟩ ↦ ?_
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr ⟨nQ m0 - (j + 1), by omega, h1, j + 1, rfl, h2, hI'⟩
        · exact .inl ⟨h1, h2 ▸ hI'⟩
    refine Eventually.bind (hloop ⟨hpc1.trans (by rw [Nat.add_assoc, b4_next]), 0, rfl,
      Nat.pos_of_ne_zero hn0, hI0⟩) fun st2 ⟨hpc2, hI2⟩ ↦ ?_
    refine stepR hp hpre b7_in_code (by simp [b7]) exit_b7 ok_b7.1 (ret := 0) nofun hpc2 hI2.fr
      fun st3 hf3 _ hd3 hm3 hpc3 ↦ ?_
    obtain ⟨-, hmem7, hR7⟩ := ok_b7
    have hd3 := hd3 hmem7
    have h11 := at11_of_PI hpre hI2
    simp only [PcOk] at hpc3
    refine .done _ ⟨hpc3.trans (by rw [hp.label label_9_at]; rfl), hf3, ?_, by rw [hd3]; exact h11.ts,
      by rw [hd3]; exact h11.pos, ?_, ?_, ?_, ?_⟩
    · exact ⟨by rw [FW, hd3]; exact h11.loc.out, by rw [FW, hd3]; exact h11.loc.t,
        by rw [FW, hd3]; exact h11.loc.h, by rw [FW, hd3]; exact h11.loc.row,
        by rw [FW, hd3]; exact h11.loc.d3, by rw [FW, hd3]; exact h11.loc.d2,
        by rw [FW, hd3]; exact h11.loc.d1, by rw [FW, hd3]; exact h11.loc.d0⟩
    · rw [regK hm3 hR7 .rbx rfl rfl]; exact h11.rbx
    · rw [regK hm3 hR7 .rbp rfl rfl]; exact h11.rbp
    · rw [regK hm3 hR7 .r14 rfl rfl]; exact h11.r14
    · rw [regK hm3 hR7 .rax rfl rfl]; exact h11.rax
  · -- `b10`: no queries.
    have hQ : Q.toList = [] := by
      apply List.eq_nil_of_length_eq_zero; simp [pre_size hpre, hn0]
    refine stepR hp hpre b10_in_code (by simp [b10]) exit_b10 ok_b10.1 (ret := 0) nofun hpc hE.fr
      fun st1 hf1 _ hd1 hm1 hpc1 ↦ ?_
    obtain ⟨-, hmem, hR⟩ := ok_b10
    have hd1 := hd1 hmem
    simp only [PcOk] at hpc1
    refine .done _ ⟨hpc1.trans (by rw [Nat.add_assoc, b10_next]), hf1, ?_,
      by rw [hd1]; exact hE.ts, by rw [hd1, hQ]; exact NativeRustcVm.Transcript.wordsAt_nil _ _,
      ?_, ?_, ?_, ?_⟩
    · exact ⟨by rw [FW, hd1]; exact hE.loc.out, by rw [FW, hd1]; exact hE.loc.t,
        by rw [FW, hd1]; exact hE.loc.h, by rw [FW, hd1]; exact hE.loc.row,
        by rw [FW, hd1]; exact hE.loc.d3, by rw [FW, hd1]; exact hE.loc.d2,
        by rw [FW, hd1]; exact hE.loc.d1, by rw [FW, hd1]; exact hE.loc.d0⟩
    · rw [regK hm1 hR .rbx rfl rfl]; exact hE.rbx
    · rw [regK hm1 hR .rbp rfl rfl]; exact hE.rbp
    · rw [regK hm1 hR .r14 rfl rfl]; exact hE.r14
    · rw [regV hm1 hR .rax rfl rfl, hQ]; rfl
end

end NativeRustcVmX64.Sumcheck.QueryOpenings
