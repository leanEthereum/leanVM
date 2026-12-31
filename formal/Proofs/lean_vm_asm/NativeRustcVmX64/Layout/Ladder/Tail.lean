module

public import NativeRustcVmX64.Layout.Ladder.Head

/-!
# `ladder`'s query counts and its result (`b7` to `b23`, x86-64)

From `b7` (`R7`), one environment (`envM`: region 0 the frame, region 1 the result, region 2 the
row of `QUERY_TABLE`): `b7`, `b12`, `b16`, `b22` branch on the count, `b7`, `b12`, `b16`, `b22`,
`b23` load the counts of the levels, `b8`, `b13`, `b17`, `b18` zero the missing ones, `b19`
stores the result, `b20` its tag, restores the registers and returns (`tail`). Each path's end
(`EndOk`) gives the result `Whir.ladder μ r` (`finish`).
-/

namespace NativeRustcVmX64.Layout.Ladder

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Ladder NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript LeanVM.Parameters NativeRustcVm.Layout
open NativeRustcVmX64.Layout.Stack (WritesW wordAt_writesW wordAt_nat)

@[expose] public section

/-- `QUERY_TABLE`'s row `(r - 1, μ - 16)`. -/
def qtBase [Labels] (m : MachineData) : BitVec 64 :=
  rodataAddr .queryTable +
    BitVec.ofNat 64 (952 * ((reg m .rdx).toNat - 1) + 56 * ((reg m .rsi).toNat - 16))

/-- The environment from `b7`. -/
abbrev envM [Labels] (m d : MachineData) : Env :=
  frameEnv m d 96 [(reg m .rdi, 184), (qtBase m, 56)] (fun _ ↦ 0) 0

end

public section

/-- Three words from `p`. -/
theorem words3 {d : DataMem} {p : BitVec 64} {a b c : UInt64} (ha : NativeRustcVm.WordAt d p a)
    (hb : NativeRustcVm.WordAt d (off p 8) b) (hc : NativeRustcVm.WordAt d (off (off p 8) 8) c) :
    NativeRustcVm.WordsAt d p [a, b, c] := by
  rw [wordsAt_cons, wordsAt_cons, wordsAt_cons]
  exact ⟨ha, hb, hc, wordsAt_nil _ _⟩

variable [Labels]

/-- The row of `QUERY_TABLE` the executor's alias names. -/
theorem qtSym_eval {m d : MachineData} (hadm : Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat)
    (hR : RodataAt m 96) (h13 : (reg d .r13).toNat = (reg m .rdx).toNat - 1)
    (h12 : (reg d .r12).toNat = (reg m .rsi).toNat - 16) :
    qtSym.eval (envM m d) = (envM m d).base 2 + BitVec.ofInt 64 0 := by
  have hb := admissible_iff.mp hadm
  have hn := hR.noWrap .queryTable
  rw [length_table_bytes] at hn
  have hn' : (rodataAddr .queryTable).toNat + 3808 ≤ 2 ^ 64 := hn
  rw [ofInt_zero64, BitVec.add_zero]
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (reg d .r13) (BitVec.ofNat 64 952))
    (rodataAddr .queryTable)) (BinOp.apply .mul .W64 (reg d .r12) (BitVec.ofNat 64 56)) = qtBase m
  have t1 : (BinOp.apply .mul .W64 (reg d .r13) (BitVec.ofNat 64 952)).toNat =
      952 * ((reg m .rdx).toNat - 1) := by
    rw [mul_lit_toNat, h13]; omega
  have t2 : (BinOp.apply .mul .W64 (reg d .r12) (BitVec.ofNat 64 56)).toNat =
      56 * ((reg m .rsi).toNat - 16) := by
    rw [mul_lit_toNat, h12]; omega
  apply BitVec.eq_of_toNat_eq
  generalize hA : BinOp.apply .mul .W64 (reg d .r13) (BitVec.ofNat 64 952) = A at t1 ⊢
  generalize hB : BinOp.apply .mul .W64 (reg d .r12) (BitVec.ofNat 64 56) = B at t2 ⊢
  simp only [BinOp.apply, low_W64, ext_W64, qtBase, BitVec.toNat_add, BitVec.toNat_ofNat, t1, t2]
  omega

/-- `QUERY_TABLE`'s entry's `i`th count, in memory where only the frame changed. -/
theorem table_word' {m : MachineData} {d : DataMem} (hst : StackOk m 96) (hR : RodataAt m 96)
    (hadm : Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat)
    (hd : NativeRustcVm.SameOutside m.dmem d (NativeRustcVm.InRange (stackBelow m 96) 96))
    {i : Nat} (hi : i < 7) :
    NativeRustcVm.WordAt d (off (qtBase m) (8 * i)) (qAt (reg m .rsi).toNat (reg m .rdx).toNat i).toUInt64 := by
  have hb := admissible_iff.mp hadm
  have hw := table_word (hR.bytesAt .queryTable) hadm hi
  have e : off (qtBase m) (8 * i) = rodataAddr .queryTable + BitVec.ofNat 64 (952 * ((reg m .rdx).toNat - 1)) +
      BitVec.ofNat 64 (8 * i + 56 * ((reg m .rsi).toNat - 16)) := by
    simp only [qtBase, off, NativeRustcVm.addr_add_add]
    congr 2
    omega
  rw [e]
  have hn := hR.noWrap .queryTable
  have hap := hR.apart .queryTable
  rw [length_table_bytes] at hn hap
  refine NativeRustcVm.BytesAt.of_sameOutside hw hd fun j hj h ↦ ?_
  have hj8 : j < 8 := by simpa [NativeRustcVm.length_wordBytes] using hj
  rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at h
  have hin : NativeRustcVm.InRange (rodataAddr .queryTable) 3808 (rodataAddr .queryTable +
      BitVec.ofNat 64 (952 * ((reg m .rdx).toNat - 1) + (8 * i + 56 * ((reg m .rsi).toNat - 16) + j))) :=
    inRange_off_self (N := 3808) (by omega) (by omega)
  have h' : NativeRustcVm.InRange (stackBelow m 96) 96 (rodataAddr .queryTable +
      BitVec.ofNat 64 (952 * ((reg m .rdx).toNat - 1) + (8 * i + 56 * ((reg m .rsi).toNat - 16) + j))) := h
  exact not_inRange_of_apart hap hn (noWrap_stackBelow hst) hin
    (inRange_mono (k := 96) (k' := 96 + 8) h' (by omega))

/-- **A path's end**: the result `Whir.ladder μ r`, only the result and the frame changed, the
registers restored. -/
theorem finish {m d d' : MachineData} (hpre : LadderPre m)
    (hadm : Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat) (hR7 : R7 m d)
    (hwf : (envM m d).WF) {S : SState} (hm : Match (envM m d) S d') {v3 v4 v5 v6 : Sym}
    (hE : EndOk S v3 v4 v5 v6)
    (hv3 : 3 < nOf (reg m .rsi).toNat →
      (v3.eval (envM m d)).toNat = qAt (reg m .rsi).toNat (reg m .rdx).toNat 3)
    (hv4 : 4 < nOf (reg m .rsi).toNat →
      (v4.eval (envM m d)).toNat = qAt (reg m .rsi).toNat (reg m .rdx).toNat 4)
    (hv5 : 5 < nOf (reg m .rsi).toNat →
      (v5.eval (envM m d)).toNat = qAt (reg m .rsi).toNat (reg m .rdx).toNat 5)
    (hv6 : 6 < nOf (reg m .rsi).toNat →
      (v6.eval (envM m d)).toNat = qAt (reg m .rsi).toNat (reg m .rdx).toNat 6) :
    LadderPost m d' ∧ rspOf d' = rspOf m + 8#64 := by
  obtain ⟨hst, hR, -, -, -⟩ := hpre
  obtain ⟨hepi, hws, hW⟩ := hE
  set o := reg m .rdi with hodef
  set μ := (reg m .rsi).toNat with hμ
  set r := (reg m .rdx).toNat with hr
  have hb := admissible_iff.mp hadm
  have hn := nOf_le μ
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hR7.frame hwf hm hepi
  refine ⟨⟨?_, ?_, hsv⟩, hrsp⟩
  · have W : ∀ (j : Nat) (v : Sym) {x : Nat},
        (j, v) ∈ common ++ [(96, v3), (120, v4), (144, v5), (168, v6)] → j + 8 ≤ 184 →
        (v.eval (envM m d)).toNat = x → NativeRustcVm.WordAt d'.dmem (off o j) x.toUInt64 :=
      fun j v _ hmem hle hx ↦ wordAt_nat (wordAt_writesW hm (r := 1) rfl hW hmem hle) hx
    have hc : ∀ {j : Nat} {v : Sym}, (j, v) ∈ common →
        (j, v) ∈ common ++ [(96, v3), (120, v4), (144, v5), (168, v6)] :=
      fun h ↦ List.mem_append_left _ h
    have hq : ∀ i < 7, ((Sym.load 2 (8 * i) 8).eval (envM m d)).toNat = qAt μ r i := by
      intro i hi
      show ((envM m d).load 2 (8 * i) 8).toNat = _
      rw [load_ofMachine (o := 8 * i) rfl (table_word' hst hR hadm hR7.dmem hi)]
      rw [show (qAt μ r i).toUInt64.toBitVec = BitVec.ofNat 64 (qAt μ r i) from rfl]
      exact toNat_lit (by have := qAt_le μ r i; omega)
    have hdx : (Sym.reg .rdx).eval (envM m d) = reg m .rdx := hR7.rdx
    have hadd : ∀ c ≤ 18, ((addS .rdx c).eval (envM m d)).toNat = r + c := fun c hc ↦ by
      show (BinOp.apply .add .W64 ((Sym.reg .rdx).eval (envM m d)) (BitVec.ofNat 64 c)).toNat = _
      rw [hdx]; exact add_lit_toNat _ c (by omega)
    have hlit : ∀ c < 2 ^ 64, ((Sym.lit c).eval (envM m d)).toNat = c := fun c hc ↦ toNat_lit hc
    have lev : ∀ (j a b c : Nat), NativeRustcVm.WordAt d'.dmem (off o j) a.toUInt64 →
        NativeRustcVm.WordAt d'.dmem (off o (j + 8)) b.toUInt64 →
        NativeRustcVm.WordAt d'.dmem (off o (j + 8 + 8)) c.toUInt64 →
        NativeRustcVm.WordsAt d'.dmem (off o j) [a.toUInt64, b.toUInt64, c.toUInt64] :=
      fun j a b c ha hb' hc' ↦ words3 ha (by rw [off_off]; exact hb')
        (by rw [off_off, off_off]; exact hc')
    rw [ladder_eq hadm]
    refine ⟨?_, by rw [length_ladderW]; exact hn.2, ?_, fun i hi ↦ ?_⟩
    · have := W 0 (.lit 1) (hc (by decide)) (by decide) (hlit 1 (by decide))
      rwa [off_zero] at this
    · rw [length_ladderW]
      exact W 176 (.reg .r8) (hc (by decide)) (by decide) hR7.r8
    · rw [length_ladderW] at hi
      simp only [ladderW, List.getElem_map, List.getElem_range]
      refine ⟨show foldAt i < 2 ^ 64 by unfold foldAt; split <;> omega,
        show r + 3 * i < 2 ^ 64 by omega,
        show qAt μ r i < 2 ^ 64 from lt_of_le_of_lt (qAt_le _ _ _) (by decide), ?_⟩
      have hi7 : i < 7 := by omega
      rw [off_off, show NativeRustcVm.Whir.levelBytes = 24 from rfl]
      have hr0 : ((Sym.reg .rdx).eval (envM m d)).toNat = r := by rw [hdx]
      interval_cases i
      · show NativeRustcVm.WordsAt d'.dmem (off o 8)
          [(6 : Nat).toUInt64, r.toUInt64, (qAt μ r 0).toUInt64]
        exact lev 8 _ _ _ (W 8 (.lit 6) (hc (by decide)) (by decide) (hlit 6 (by decide)))
          (W (8 + 8) (.reg .rdx) (hc (by decide)) (by decide) hr0)
          (W (8 + 8 + 8) (.load 2 0 8) (hc (by decide)) (by decide) (hq 0 (by decide)))
      · show NativeRustcVm.WordsAt d'.dmem (off o 32)
          [(4 : Nat).toUInt64, (r + 3).toUInt64, (qAt μ r 1).toUInt64]
        exact lev 32 _ _ _ (W 32 (.lit 4) (hc (by decide)) (by decide) (hlit 4 (by decide)))
          (W (32 + 8) (addS .rdx 3) (hc (by decide)) (by decide) (hadd 3 (by decide)))
          (W (32 + 8 + 8) (.load 2 8 8) (hc (by decide)) (by decide) (hq 1 (by decide)))
      · show NativeRustcVm.WordsAt d'.dmem (off o 56)
          [(4 : Nat).toUInt64, (r + 6).toUInt64, (qAt μ r 2).toUInt64]
        exact lev 56 _ _ _ (W 56 (.lit 4) (hc (by decide)) (by decide) (hlit 4 (by decide)))
          (W (56 + 8) (addS .rdx 6) (hc (by decide)) (by decide) (hadd 6 (by decide)))
          (W (56 + 8 + 8) (.load 2 16 8) (hc (by decide)) (by decide) (hq 2 (by decide)))
      · obtain ⟨h15, h10⟩ := hR7.l3 hi
        show NativeRustcVm.WordsAt d'.dmem (off o 80)
          [(4 : Nat).toUInt64, (r + 9).toUInt64, (qAt μ r 3).toUInt64]
        exact lev 80 _ _ _ (W 80 (.reg .r15) (hc (by decide)) (by decide) h15)
          (W (80 + 8) (.reg .r10) (hc (by decide)) (by decide) h10)
          (W (80 + 8 + 8) v3 (List.mem_append_right _ (by simp)) (by decide) (hv3 hi))
      · obtain ⟨h11, h9⟩ := hR7.l4 hi
        show NativeRustcVm.WordsAt d'.dmem (off o 104)
          [(4 : Nat).toUInt64, (r + 12).toUInt64, (qAt μ r 4).toUInt64]
        exact lev 104 _ _ _ (W 104 (.reg .r11) (hc (by decide)) (by decide) h11)
          (W (104 + 8) (.reg .r9) (hc (by decide)) (by decide) h9)
          (W (104 + 8 + 8) v4 (List.mem_append_right _ (by simp)) (by decide) (hv4 hi))
      · obtain ⟨h14, h3⟩ := hR7.l5 hi
        show NativeRustcVm.WordsAt d'.dmem (off o 128)
          [(4 : Nat).toUInt64, (r + 15).toUInt64, (qAt μ r 5).toUInt64]
        exact lev 128 _ _ _ (W 128 (.reg .r14) (hc (by decide)) (by decide) h14)
          (W (128 + 8) (.reg .rbx) (hc (by decide)) (by decide) h3)
          (W (128 + 8 + 8) v5 (List.mem_append_right _ (by simp)) (by decide) (hv5 hi))
      · obtain ⟨hbp, hw0⟩ := hR7.l6 hi
        have h0 : ((Sym.load 0 0 8).eval (envM m d)).toNat = r + 18 := by
          show ((envM m d).load 0 0 8).toNat = _
          rw [load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hw0)]
          rw [show (r + 18).toUInt64.toBitVec = BitVec.ofNat 64 (r + 18) from rfl]
          exact toNat_lit (by omega)
        show NativeRustcVm.WordsAt d'.dmem (off o 152)
          [(4 : Nat).toUInt64, (r + 18).toUInt64, (qAt μ r 6).toUInt64]
        exact lev 152 _ _ _ (W 152 (.reg .rbp) (hc (by decide)) (by decide) hbp)
          (W (152 + 8) (.load 0 0 8) (hc (by decide)) (by decide) h0)
          (W (152 + 8 + 8) v6 (List.mem_append_right _ (by simp)) (by decide) (hv6 hi))
  · have h2 := sameOutside_W2 hwf hm (r := 0) (r' := 1) rfl rfl
      (W := fun j ↦ j < 48) (W' := fun j ↦ j < 184) fun w hw ↦ by
        rcases hws w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h1, by omega, fun j _ hj ↦ by omega⟩
        · exact .inr ⟨h1, by omega, fun j _ hj ↦ by omega⟩
    have hfnw : NativeRustcVm.NoWrap (stackBelow m 96) (96 + 8) := frame_noWrap hst (by decide)
    intro q hq
    rw [h2 q fun hq' ↦ hq ?_]
    · exact hR7.dmem q fun h ↦ hq (.inr h)
    rcases hq' with ⟨j, -, hj, rfl⟩ | ⟨j, -, hj, rfl⟩
    · exact .inr (inRange_off_self (N := 96) (by omega) (by omega))
    · exact .inl (inRange_off_self (N := 184) hj (by omega))

end

public section

variable [Host] {k : Nat}

/-- **`b7` to `b23`**: the counts, the result, the return. -/
theorem tail (hp : Placed code k) {m : MachineData} (hpre : LadderPre m)
    (hadm : Whir.Admissible (reg m .rsi).toNat (reg m .rdx).toNat) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Ladder.b7Offset)) (hR7 : R7 m st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      LadderPost m st'.data) st := by
  have hpre' := hpre
  obtain ⟨hst, hR, ⟨hOm, hOn⟩, hOS, hOR⟩ := hpre'
  set o := reg m .rdi with hodef
  set μ := (reg m .rsi).toNat with hμ
  set r := (reg m .rdx).toNat with hr
  have hb := admissible_iff.mp hadm
  have hn := nOf_le μ
  have hf := hR7.frame
  have hfnw : NativeRustcVm.NoWrap (stackBelow m 96) (96 + 8) := frame_noWrap hst (by decide)
  have hTn := hR.noWrap .queryTable
  have hTap := hR.apart .queryTable
  have hTm := (hR.bytesAt .queryTable).mapped
  have hOT := hOR .queryTable
  rw [length_table_bytes] at hTn hTap hTm hOT
  have hsub : 952 * (r - 1) + 56 * (μ - 16) + 56 ≤ 3808 := by omega
  have hqb : (qtBase m).toNat = (rodataAddr .queryTable).toNat + (952 * (r - 1) + 56 * (μ - 16)) :=
    NativeRustcVm.toNat_add_ofNat (by unfold NativeRustcVm.NoWrap at hTn; omega)
  have hwf : (envM m st.data).WF := frame_wf
    ⟨Mapped.keeps (frame_mapped hst (by decide)) hf.kept, hfnw⟩
    (rest2_ok ⟨hOm, hOn⟩ ⟨NativeRustcVm.Mapped.sub hTm hsub, NativeRustcVm.NoWrap.sub hTn hsub⟩
      hf.kept)
    (pairwise3 (Apart.symm' hOS)
      (show NativeRustcVm.Apart (stackBelow m 96) (96 + 8) (qtBase m) 56 from
        NativeRustcVm.Apart.mono (Apart.symm' hTap) le_rfl le_rfl (by omega) (by omega))
      (show NativeRustcVm.Apart o 184 (qtBase m) 56 from
        NativeRustcVm.Apart.mono hOT le_rfl le_rfl (by omega) (by omega)))
  have hm : Match (envM m st.data) midS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.rsp_eval, known_ptr rfl hR7.rdi, trivial⟩ trivial
      trivial ⟨qtSym_eval hadm hR hR7.r13 hR7.r12, trivial⟩
  have hq : ∀ i < 7, ((Sym.load 2 (8 * i) 8).eval (envM m st.data)).toNat = qAt μ r i := by
    intro i hi
    show ((envM m st.data).load 2 (8 * i) 8).toNat = _
    rw [load_ofMachine (o := 8 * i) rfl (table_word' hst hR hadm hR7.dmem hi)]
    rw [show (qAt μ r i).toUInt64.toBitVec = BitVec.ofNat 64 (qAt μ r i) from rfl]
    exact toNat_lit (by have := qAt_le μ r i; omega)
  have h8 : (envM m st.data).regs .r8 = BitVec.ofNat 64 (nOf μ) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_lit (by omega)]; exact hR7.r8
  have hnext : ∀ {j j' : Nat}, j = j' → Host.addrOf (k + j) = Host.addrOf (k + j') :=
    fun h ↦ congrArg (fun j ↦ Host.addrOf (k + j)) h
  have done : ∀ {S : SState} {v3 v4 v5 v6 : Sym} {st' : MachineState},
      Match (envM m st.data) S st'.data → EndOk S v3 v4 v5 v6 →
      PcOk (envM m st.data) (.ret (.load 0 96 8)) (Host.addrOf 0) st' →
      (3 < nOf μ → (v3.eval (envM m st.data)).toNat = qAt μ r 3) →
      (4 < nOf μ → (v4.eval (envM m st.data)).toNat = qAt μ r 4) →
      (5 < nOf μ → (v5.eval (envM m st.data)).toNat = qAt μ r 5) →
      (6 < nOf μ → (v6.eval (envM m st.data)).toNat = qAt μ r 6) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧
        rspOf st'.data = rspOf m + 8#64 ∧ LadderPost m st'.data) st' :=
    fun hm' hE hpc' h3 h4 h5 h6 ↦ by
      obtain ⟨hpost, hrsp⟩ := finish hpre hadm hR7 hwf hm' hE h3 h4 h5 h6
      simp only [PcOk] at hpc'
      exact .done _ ⟨by rw [hpc']; exact hf.load_ret hst (by decide), hrsp, hpost⟩
  have hpcret : ∀ {x : Int64} {st' : MachineState},
      PcOk (envM m st.data) (.ret (.load 0 96 8)) x st' →
      PcOk (envM m st.data) (.ret (.load 0 96 8)) (Host.addrOf 0) st' := fun h ↦ h
  -- The tail from `b19` and `b20`, the same for every path.
  have fin19 : ∀ {S S' : SState} {v3 v4 v5 v6 : Sym} {st' : MachineState},
      exec b19 S = some (S', .fall) → exec b20 S' = some (after b20 S', .ret (.load 0 96 8)) →
      EndOk (after b20 S') v3 v4 v5 v6 →
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Ladder.b19Offset) →
      Match (envM m st.data) S st'.data →
      (3 < nOf μ → (v3.eval (envM m st.data)).toNat = qAt μ r 3) →
      (4 < nOf μ → (v4.eval (envM m st.data)).toNat = qAt μ r 4) →
      (5 < nOf μ → (v5.eval (envM m st.data)).toNat = qAt μ r 5) →
      (6 < nOf μ → (v6.eval (envM m st.data)).toNat = qAt μ r 6) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧
        rspOf st'.data = rspOf m + 8#64 ∧ LadderPost m st'.data) st' := by
    intro S S' v3 v4 v5 v6 st' hx19 hx20 hE hpc' hm' h3 h4 h5 h6
    refine exec_at (infix_of b19_in_code (by simp [b19]) hp) hx19 hwf nofun hpc' hm'
      fun s19 hm19 hpc19 ↦ ?_
    simp only [PcOk] at hpc19
    exact exec_at (infix_of b20_in_code (by simp [b20]) hp) hx20 hwf nofun
      (hpc19.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b19_next)) hm19
      fun s20 hm20 hpc20 ↦ done hm20 hE (hpcret hpc20) h3 h4 h5 h6
  -- `b17`, `b18`, then `b19`: the counts past the last level zeroed.
  have fin17 : ∀ {S S17 S18 S19 : SState} {v3 v4 : Sym} {st' : MachineState},
      exec b17 S = some (S17, .fall) → exec b18 S17 = some (S18, .fall) →
      exec b19 S18 = some (S19, .fall) → exec b20 S19 = some (after b20 S19, .ret (.load 0 96 8)) →
      EndOk (after b20 S19) v3 v4 (.lit 0) (.lit 0) →
      st'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.Ladder.b17Offset) →
      Match (envM m st.data) S st'.data → nOf μ ≤ 5 →
      (3 < nOf μ → (v3.eval (envM m st.data)).toNat = qAt μ r 3) →
      (4 < nOf μ → (v4.eval (envM m st.data)).toNat = qAt μ r 4) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧
        rspOf st'.data = rspOf m + 8#64 ∧ LadderPost m st'.data) st' := by
    intro S S17 S18 S19 v3 v4 st' hx17 hx18 hx19 hx20 hE hpc' hm' h5 h3 h4
    refine exec_at (infix_of b17_in_code (by simp [b17]) hp) hx17 hwf nofun hpc' hm'
      fun s17 hm17 hpc17 ↦ ?_
    simp only [PcOk] at hpc17
    refine exec_at (infix_of b18_in_code (by simp [b18]) hp) hx18 hwf nofun
      (hpc17.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b17_next)) hm17
      fun s18 hm18 hpc18 ↦ ?_
    simp only [PcOk] at hpc18
    exact fin19 hx19 hx20 hE
      (hpc18.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b18_next)) hm18
      h3 h4 (by omega) (by omega)
  have hl : ∀ i < 7, ∀ {v : Sym}, v = .load 2 (8 * i) 8 →
      (v.eval (envM m st.data)).toNat = qAt μ r i := fun i hi v hv ↦ hv ▸ hq i hi
  -- `b7`: `n = 3`?
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hwf nofun hpc hm
    fun s7 hm7 hpc7 ↦ ?_
  simp only [PcOk, nm1, SBool.eval, Sym.eval, h8] at hpc7
  rcases (show nOf μ = 3 ∨ 3 < nOf μ by omega) with h3 | h3
  · rw [h3] at hpc7
    simp (config := { decide := true }) only [↓reduceIte] at hpc7
    refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf nofun
      (hpc7.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b7_next)) hm7
      fun s8 hm8 hpc8 ↦ ?_
    simp only [PcOk] at hpc8
    exact fin17 exit_b17a exit_b18a exit_b19a exit_b20a end_a
      (hpc8.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_17_at)) hm8 (by omega)
      (by omega) (by omega)
  have c7 : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (nOf μ))
      (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 2)) = true := by
    rcases (show nOf μ = 4 ∨ nOf μ = 5 ∨ nOf μ = 6 ∨ nOf μ = 7 by omega) with h | h | h | h <;>
      rw [h] <;> decide
  rw [c7] at hpc7
  simp only [↓reduceIte] at hpc7
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 hwf nofun
    (hpc7.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_12_at)) hm7 fun s12 hm12 hpc12 ↦ ?_
  simp only [PcOk, nm1, SBool.eval, Sym.eval, h8] at hpc12
  rcases (show nOf μ = 4 ∨ 4 < nOf μ by omega) with h4 | h4
  · rw [h4] at hpc12
    simp (config := { decide := true }) only [↓reduceIte] at hpc12
    refine exec_at (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hwf nofun
      (hpc12.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b12_next)) hm12
      fun s13 hm13 hpc13 ↦ ?_
    simp only [PcOk] at hpc13
    exact fin17 exit_b17b exit_b18b exit_b19b exit_b20b end_b
      (hpc13.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_17_at)) hm13 (by omega)
      (fun _ ↦ hl 3 (by decide) rfl) (by omega)
  have c12 : (!CmpOp.apply .eq .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 (nOf μ))
      (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 3)) = true := by
    rcases (show nOf μ = 5 ∨ nOf μ = 6 ∨ nOf μ = 7 by omega) with h | h | h <;> rw [h] <;> decide
  rw [c12] at hpc12
  simp only [↓reduceIte] at hpc12
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) exit_b16 hwf nofun
    (hpc12.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_16_at)) hm12 fun s16 hm16 hpc16 ↦ ?_
  simp only [PcOk, nm1, SBool.eval, Sym.eval, h8] at hpc16
  rcases (show nOf μ = 5 ∨ 5 < nOf μ by omega) with h5 | h5
  · rw [h5] at hpc16
    simp (config := { decide := true }) only [↓reduceIte] at hpc16
    exact fin17 exit_b17c exit_b18c exit_b19c exit_b20c end_c
      (hpc16.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b16_next)) hm16
      (by omega) (fun _ ↦ hl 3 (by decide) rfl) (fun _ ↦ hl 4 (by decide) rfl)
  have c16 : (!CmpOp.apply .eq .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 (nOf μ))
      (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 4)) = true := by
    rcases (show nOf μ = 6 ∨ nOf μ = 7 by omega) with h | h <;> rw [h] <;> decide
  rw [c16] at hpc16
  simp only [↓reduceIte] at hpc16
  refine exec_at (infix_of b22_in_code (by simp [b22]) hp) exit_b22 hwf nofun
    (hpc16.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_22_at)) hm16 fun s22 hm22 hpc22 ↦ ?_
  simp only [PcOk, nm1, SBool.eval, Sym.eval, h8] at hpc22
  rcases (show nOf μ = 6 ∨ nOf μ = 7 by omega) with h6 | h7
  · rw [h6] at hpc22
    simp (config := { decide := true }) only [↓reduceIte] at hpc22
    refine exec_at (infix_of b18_in_code (by simp [b18]) hp) exit_b18d hwf nofun
      (hpc22.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_18_at)) hm22 fun s18 hm18 hpc18 ↦ ?_
    simp only [PcOk] at hpc18
    exact fin19 exit_b19d exit_b20d end_d
      (hpc18.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b18_next)) hm18
      (fun _ ↦ hl 3 (by decide) rfl) (fun _ ↦ hl 4 (by decide) rfl)
      (fun _ ↦ hl 5 (by decide) rfl) (by omega)
  · rw [h7] at hpc22
    simp (config := { decide := true }) only [↓reduceIte] at hpc22
    refine exec_at (infix_of b23_in_code (by simp [b23]) hp) exit_b23 hwf nofun
      (hpc22.trans (by rw [Nat.add_assoc]; exact hnext NativeRustcVmX64.Vm.Ladder.b22_next)) hm22
      fun s23 hm23 hpc23 ↦ ?_
    simp only [PcOk] at hpc23
    exact fin19 exit_b19e exit_b20e end_e
      (hpc23.trans (hp.label NativeRustcVmX64.Vm.Ladder.label_19_at)) hm23
      (fun _ ↦ hl 3 (by decide) rfl) (fun _ ↦ hl 4 (by decide) rfl)
      (fun _ ↦ hl 5 (by decide) rfl) (fun _ ↦ hl 6 (by decide) rfl)

end

end NativeRustcVmX64.Layout.Ladder
