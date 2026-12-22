module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Pos
public import NativeRustcVm.Transcript.Bytes

/-!
# `TState::query_openings`: the rows, from the back (x86-64)

`b11` multiplies the row's bytes by the distinct positions' count (never past `2^64`: the row
at most `64` words, at most `226` positions), `b12` compares the product with the bytes left
(fewer: `None`, the model's `run_short`), `b13` takes them from the back cursor and tests the
count against `QUERY_CAP` (never more), `b14` builds the `Rows` in the frame at `32`. `rows_spec`:
on to `b15` with positions, `b18` without (`RS`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript
open NativeVm.Transcript (sortD)

@[expose] public section

/-- The distinct positions. -/
abbrev PQ (Q : Array UInt64) : List UInt64 := sortD Q.toList
/-- The rows' bytes. -/
abbrev nB (Q : Array UInt64) (root : RootW) : Nat := 8 * root.row * (PQ Q).length
/-- The rows read. -/
abbrev rowsQ (s : TState) (Q : Array UInt64) (root : RootW) : RowsW :=
  ⟨s.proof.drop (s.proof.length - nB Q root), (PQ Q).toArray, root.row, root.width - root.row⟩
/-- The state after the rows. -/
abbrev s1Q (s : TState) (Q : Array UInt64) (root : RootW) : TState :=
  { s with proof := s.proof.take (s.proof.length - nB Q root) }

/-- **After the rows**: the `Rows` in the frame at `32`, the `TState` the state after them. -/
structure RS [Labels] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (d : MachineData) : Prop where
  fr : QF m0 8 d
  loc : Loc m0 root d
  ts : TStateAt d.dmem (tQ m0) a (s1Q s Q root)
  rows : RowsAt d.dmem (off (fQ m0) 32) a (mwQ m0) (rowsQ s Q root)
  len : nB Q root ≤ s.proof.length
  rbx : reg d .rbx = mwQ m0
  rbp : reg d .rbp = BitVec.ofNat 64 root.width
  r15 : reg d .r15 = BitVec.ofNat 64 (PQ Q).length
  rdx : reg d .rdx = BitVec.ofNat 64 (PQ Q).length

end

public section

theorem length_PQ_le {Q : Array UInt64} (h : Q.size ≤ queryCap) : (PQ Q).length ≤ 226 :=
  (NativeVm.Transcript.length_sortD _).trans (by simp; unfold queryCap at h; omega)

/-- The proof's bytes between the cursors are fewer than `2^64`. -/
theorem proof_len_lt {d : Mem 64} {t : BitVec 64} {a : NativeRustcVm.Region} {s : TState}
    (h : TStateAt d t a s) : s.proof.length < 2 ^ 64 := by
  obtain ⟨q, -, -, -, -, hqa⟩ := h.proof
  have := h.proof_end
  rcases Nat.eq_zero_or_pos s.proof.length with h0 | h0
  · omega
  · have := hqa h0; have := q.isLt; omega

variable [Host] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}
  {k : Nat}

/-- **The rows**: from `.L9`, `None` or `RS` at `b15` (positions) or `b18` (none). -/
theorem rows_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {root : RootW}
    (hok : RootOk s m0 root) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b11Offset))
    (h : At11 a s Q m0 root st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ Goal a s Q m0 st' ∨ RS a s Q m0 root st'.data ∧
        (st'.pc = Host.addrOf (k + b15Offset) ∧ (PQ Q).length ≠ 0 ∨
          st'.pc = Host.addrOf (k + b18Offset) ∧ (PQ Q).length = 0)) st := by
  have L := lay hpre
  have hsp := L.sp
  have hsp8 := L.sp8
  have hPl : (PQ Q).length ≤ 226 := length_PQ_le (pre_cap hpre)
  have hPl' : (sortD Q.toList).length ≤ 226 := hPl
  have hrow := hok.row
  have hwid := hok.width
  have hnB : nB Q root ≤ 8 * 64 * 226 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hPl
  have hlen := proof_len_lt h.ts
  -- `b11`: the rows' bytes.
  refine stepR hp hpre b11_in_code (by simp [b11]) exit_b11 ok_b11.1 (ret := 0) nofun hpc h.fr
    fun st1 hf1 _ hd1 hm1 hpc1 ↦ ?_
  obtain ⟨-, hmem11, hR11⟩ := ok_b11
  have hd1 := hd1 hmem11
  have hl88 : (envQ m0 st.data [] 0).load 0 88 8 = BitVec.ofNat 64 root.row := by
    rw [load_ofMachine (r := 0) (o := 88) rfl h.loc.row, u64_ofNat]
  have hrax1 : reg st1.data .rax = BitVec.ofNat 64 (nB Q root) := by
    rw [regV hm1 hR11 .rax rfl rfl]
    show BinOp.apply .mul .W64 (BinOp.apply .mul .W64 ((envQ m0 st.data [] 0).load 0 88 8)
      (BitVec.ofNat 64 8)) (reg st.data .rax) = _
    rw [hl88, h.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm root.row 8]
  have hrcx1 : reg st1.data .rcx = outQ m0 := by
    rw [regV hm1 hR11 .rcx rfl rfl]
    exact load_ofMachine (r := 0) (o := 16) rfl h.loc.out
  have hrdi1 : reg st1.data .rdi = tQ m0 := by
    rw [regV hm1 hR11 .rdi rfl rfl]
    exact load_ofMachine (r := 0) (o := 24) rfl h.loc.t
  have hr91 : reg st1.data .r9 = BitVec.ofNat 64 root.row := by
    rw [regV hm1 hR11 .r9 rfl rfl]; exact hl88
  have hr151 : reg st1.data .r15 = BitVec.ofNat 64 (PQ Q).length := by
    rw [regV hm1 hR11 .r15 rfl rfl]; exact h.rax
  have hc11 : (SBool.cmp .mulC .W64 (.bin .mul .W64 (.load 0 88 8) (.lit 8)) (.reg .rax)).eval
      (envQ m0 st.data [] 0) = false := by
    simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [hl88, show st.data.regs.get64 .rax = _ from h.rax, ← BitVec.ofNat_mul]
    exact mulC_small _ _ (by omega) (by omega)
      (show root.row * 8 * (PQ Q).length < 2 ^ 64 by
        rw [Nat.mul_comm root.row 8]; exact lt_of_le_of_lt hnB (by native_decide))
  simp only [PcOk, hc11, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b12`: the bytes left.
  have hts1 : TStateAt st1.data.dmem (tQ m0) a s := by rw [hd1]; exact h.ts
  have hwf2 := wf1 hpre hf1 (x := tQ m0) (n := 728) (pre_ts hpre).footprint.1.1 L.nwT L.sT 0
  have hm2 : Match (envQ m0 st1.data [(tQ m0, 728)] 0) tS st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf1.frame.rsp_eval, known_ptr rfl hrdi1, trivial⟩
      trivial trivial trivial
  obtain ⟨q, hq0, hqw, hlw, hqb, hqa⟩ := hts1.proof
  rw [off_off] at hlw
  have hl336 : (envQ m0 st1.data [(tQ m0, 728)] 0).load 1 376 8 = BitVec.ofNat 64 s.proof.length := by
    rw [load_ofMachine (r := 1) (o := 376) rfl hlw, u64_ofNat]
  have hl328 : (envQ m0 st1.data [(tQ m0, 728)] 0).load 1 368 8 = q :=
    load_ofMachine (r := 1) (o := 368) rfl hqw
  refine stepM hp hpre b12_in_code (by simp [b12]) exit_b12 ok_b12.1 nofun
    (hpc1.trans (by rw [Nat.add_assoc, b11_next])) hf1 hwf2 hm2
    (Or.inl (by rw [ok_b12.2.1]; simp)) fun st2 hf2 _ hs2 hm2' hpc2 ↦ ?_
  obtain ⟨-, hmem12, hR12⟩ := ok_b12
  have hd2 : st2.data.dmem = st1.data.dmem := hm2'.dmem_eq hwf2 hmem12
  have hc12 : (SBool.cmp .ult .W64 (.load 1 376 8) (.reg .rax)).eval
      (envQ m0 st1.data [(tQ m0, 728)] 0) = decide (s.proof.length < nB Q root) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [hl336, show st1.data.regs.get64 .rax = _ from hrax1, ← u64_ofNat, ← u64_ofNat,
      ult_u64 hlen (by omega)]
  simp only [PcOk, hc12] at hpc2
  by_cases hshort : s.proof.length < nB Q root
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hshort))] at hpc2
    exact .mono (exit_b25' hp hpre (hpc2.trans (by rw [hp.label label_21_at]; rfl)) hf2
      ((regK hm2' hR12 .rcx rfl rfl).trans hrcx1) (run_short hok.get hshort)) fun _ h ↦ .inl h
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hshort))] at hpc2
  have hle : nB Q root ≤ s.proof.length := by omega
  -- `b13`: the back cursor moved.
  have hm3 : Match (envQ m0 st2.data [(tQ m0, 728)] 0) tS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf2.frame.rsp_eval,
      known_ptr rfl ((regV hm2' hR12 .rdi rfl rfl).trans (eval_ptr rfl)), trivial⟩
      trivial trivial trivial
  have hwf3 := wf1 hpre hf2 (x := tQ m0) (n := 728) (pre_ts hpre).footprint.1.1 L.nwT L.sT 0
  refine stepM hp hpre b13_in_code (by simp [b13]) exit_b13 ok_b13.1 nofun
    (hpc2.trans (by rw [Nat.add_assoc, b12_next])) hf2 hwf3 hm3
    (Or.inr fun q hq ↦ (chg_iff L).mpr (Or.inr (Or.inl (by
      rw [inR L.nwT] at hq; exact hq)))) fun st3 hf3 _ _ hm3' hpc3 ↦ ?_
  obtain ⟨-, hW13, hw336, hR13⟩ := ok_b13
  have hrsi2 : reg st2.data .rsi = BitVec.ofNat 64 s.proof.length := by
    rw [regV hm2' hR12 .rsi rfl rfl]
    show (envQ m0 st1.data [(tQ m0, 728)] 0).load 1 376 8 = _
    exact hl336
  have hrax2 : reg st2.data .rax = BitVec.ofNat 64 (nB Q root) :=
    (regK hm2' hR12 .rax rfl rfl).trans hrax1
  have hsub : (Sym.bin .sub .W64 (.reg .rsi) (.reg .rax)).eval (envQ m0 st2.data [(tQ m0, 728)] 0) =
      BitVec.ofNat 64 (s.proof.length - nB Q root) := by
    show BinOp.apply .sub .W64 (reg st2.data .rsi) (reg st2.data .rax) = _
    rw [hrsi2, hrax2]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact ofNat_sub hle
  have hs3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem
      (Touch (tQ m0) 728 (fun j ↦ 376 ≤ j ∧ j < 384)) :=
    sameOutside_touch hwf3 hm3' (r := 1) rfl (by omega) hW13
  have hw336' : NativeRustcVm.WordAt st3.data.dmem (off (tQ m0) 376)
      (s.proof.take (s.proof.length - nB Q root)).length.toUInt64 := by
    exact wordAt_written hm3' (r := 1) (o := 376) rfl (by omega) hw336 (by
      rw [hsub, List.length_take, Nat.min_eq_left (by omega), u64_ofNat])
  have hTA : ∀ x, Touch (tQ m0) 728 (fun j ↦ 376 ≤ j ∧ j < 384) x →
      (tQ m0).toNat ≤ x.toNat ∧ x.toNat < (tQ m0).toNat + 728 := by
    intro x hx
    have := inRange_of_touch L.nwT hx
    rwa [inR L.nwT] at this
  have hqw3 : NativeRustcVm.WordAt st3.data.dmem (off (tQ m0) 368) (UInt64.ofBitVec q) := by
    have hx : (off (tQ m0) 368).toNat = (tQ m0).toNat + 368 := toNat_off (by have := L.nwT; omega)
    refine word_keep (by rw [hd2]; exact hqw) hs3 (by rw [hx]; have := L.nwT; omega)
      fun x hx' h' ↦ ?_
    obtain ⟨j, hj, ⟨hj1, hj2⟩, rfl⟩ := hx'
    rw [hx, toNat_off (by have := L.nwT; omega)] at h'
    omega
  have hqb3 : NativeRustcVm.BytesAt st3.data.dmem q (s.proof.take (s.proof.length - nB Q root)) := by
    rcases Nat.eq_zero_or_pos s.proof.length with h0 | h0
    · intro i hi; simp at hi; omega
    obtain ⟨hq1, hq2⟩ := hqa h0
    refine bytes_keep (by rw [hd2]; exact bytesAt_take hqb _) hs3 (by simp; have := L.nwA; omega)
      fun x hx' h' ↦ ?_
    have := hTA x hx'; have := L.tA; simp at h'; omega
  have hslice : SliceAt st3.data.dmem (off (tQ m0) 368) a (s.proof.take (s.proof.length - nB Q root)) :=
    ⟨q, hq0, hqw3, by rw [off_off]; exact hw336', hqb3, fun hp' ↦ by
      have := hqa (by simp at hp'; omega); simp; omega⟩
  have hts2 : TStateAt st2.data.dmem (tQ m0) a s := by rw [hd2]; exact hts1
  have hts3 : TStateAt st3.data.dmem (tQ m0) a (s1Q s Q root) :=
    hts2.with_proof (R := fun _ ↦ False) (hm3'.kept hwf3) (fun _ h ↦ h.elim)
      (NativeRustcVm.SameOutside.mono hs3 fun _ ⟨j, hj, ⟨_, h2⟩, he⟩ ↦
        Or.inl ⟨j, hj, ⟨by omega, h2⟩, he⟩) hslice
  -- What `b11` to `b13` kept.
  have hk13 : ∀ {x : BitVec 64} {bs : List UInt8}, x.toNat + bs.length ≤ 2 ^ 64 →
      (x.toNat + bs.length ≤ (tQ m0).toNat ∨ (tQ m0).toNat + 728 ≤ x.toNat) →
      NativeRustcVm.BytesAt st.data.dmem x bs → NativeRustcVm.BytesAt st3.data.dmem x bs := by
    intro x bs hnw hap hb
    refine bytes_keep (by rw [hd2, hd1]; exact hb) hs3 hnw fun y hy h' ↦ ?_
    have := hTA y hy; omega
  have hR13 := hR13
  have hrsi3 : reg st3.data .rsi = BitVec.ofNat 64 (s.proof.length - nB Q root) :=
    (regV hm3' hR13 .rsi rfl rfl).trans hsub
  have hr83 : reg st3.data .r8 = q := (regV hm3' hR13 .r8 rfl rfl).trans (by
    show (envQ m0 st2.data [(tQ m0, 728)] 0).load 1 368 8 = q
    exact load_ofMachine (r := 1) (o := 368) rfl (by rw [hd2]; exact hqw))
  have hr153 : reg st3.data .r15 = BitVec.ofNat 64 (PQ Q).length :=
    ((regK hm3' hR13 .r15 rfl rfl).trans (regK hm2' hR12 .r15 rfl rfl)).trans hr151
  have hrdx3 : reg st3.data .rdx = BitVec.ofNat 64 (PQ Q).length :=
    (regV hm3' hR13 .rdx rfl rfl).trans ((regK hm2' hR12 .r15 rfl rfl).trans hr151)
  have hrax3 : reg st3.data .rax = BitVec.ofNat 64 (nB Q root) :=
    (regK hm3' hR13 .rax rfl rfl).trans hrax2
  have hr93 : reg st3.data .r9 = BitVec.ofNat 64 root.row :=
    ((regK hm3' hR13 .r9 rfl rfl).trans (regK hm2' hR12 .r9 rfl rfl)).trans hr91
  have hrbx3 : reg st3.data .rbx = mwQ m0 :=
    (((regK hm3' hR13 .rbx rfl rfl).trans (regK hm2' hR12 .rbx rfl rfl)).trans
      (regK hm1 hR11 .rbx rfl rfl)).trans h.rbx
  have hrbp3 : reg st3.data .rbp = BitVec.ofNat 64 root.width :=
    (((regK hm3' hR13 .rbp rfl rfl).trans (regK hm2' hR12 .rbp rfl rfl)).trans
      (regK hm1 hR11 .rbp rfl rfl)).trans h.rbp
  have hr143 : reg st3.data .r14 = BitVec.ofNat 64 (root.width - root.row) :=
    (((regK hm3' hR13 .r14 rfl rfl).trans (regK hm2' hR12 .r14 rfl rfl)).trans
      (regK hm1 hR11 .r14 rfl rfl)).trans h.r14
  have hc13 : (SBool.and (.not (.cmp .ult .W64 (.reg .r15) (.lit 226)))
      (.not (.cmp .eq .W64 (.reg .r15) (.lit 226)))).eval (envQ m0 st2.data [(tQ m0, 728)] 0) =
      false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [show st2.data.regs.get64 .r15 = _ from (regK hm2' hR12 .r15 rfl rfl).trans hr151,
      ← u64_ofNat, show BitVec.ofNat 64 226 = (226 : Nat).toUInt64.toBitVec from rfl,
      ult_u64 (by omega) (by native_decide), u64_ofNat,
      show (Nat.toUInt64 226).toBitVec = BitVec.ofNat 64 226 from rfl,
      ofNat_eq_iff (by omega) (by native_decide)]
    by_cases h230 : (PQ Q).length = 226 <;> simp [h230]; omega
  simp only [PcOk, hc13, Bool.false_eq_true, ↓reduceIte] at hpc3
  -- `b14`: the `Rows` in the frame.
  have hfr3 := hf3
  refine stepR hp hpre b14_in_code (by simp [b14]) exit_b14 ok_b14.1 (ret := 0) nofun
    (hpc3.trans (by rw [Nat.add_assoc, b13_next])) hf3 fun st4 hf4 _ _ hm4 hpc4 ↦ ?_
  obtain ⟨-, hW14, w32, w40, w48, w56, w64, w72, hR14⟩ := ok_b14
  have hwf4 := wfR hpre hfr3 0
  have hs4 : NativeRustcVm.SameOutside st3.data.dmem st4.data.dmem
      (Touch (fQ m0) 216 (fun j ↦ 32 ≤ j ∧ j < 80)) :=
    sameOutside_touch hwf4 hm4 (r := 0) rfl (by omega) hW14
  have hF4 : ∀ x, Touch (fQ m0) 216 (fun j ↦ 32 ≤ j ∧ j < 80) x →
      (rspOf m0).toNat - 176 ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat - 128 := by
    rintro x ⟨j, hj, ⟨h1, h2⟩, rfl⟩
    rw [fQ_off L hj]; omega
  have hk14 : ∀ {x : BitVec 64} {bs : List UInt8}, x.toNat + bs.length ≤ 2 ^ 64 →
      (x.toNat + bs.length ≤ (rspOf m0).toNat - 1184 ∨ (rspOf m0).toNat + 8 ≤ x.toNat) →
      NativeRustcVm.BytesAt st3.data.dmem x bs → NativeRustcVm.BytesAt st4.data.dmem x bs := by
    intro x bs hnw hap hb
    refine bytes_keep hb hs4 hnw fun y hy h' ↦ ?_
    have := hF4 y hy; omega
  let env4 := envQ m0 st3.data [] 0
  have wr : ∀ o, o + 8 ≤ 216 → ∀ {v : Sym} {w : UInt64}, WordW 0 o v (after b14 regS) →
      v.eval env4 = w.toBitVec → FW m0 st4.data o w := fun o ho v w hv he ↦
    wordAt_written hm4 (r := 0) (o := o) rfl ho hv he
  -- The proof's bytes.
  have hqaL : 0 < s.proof.length → a.addr.toNat ≤ q.toNat ∧ q.toNat + s.proof.length ≤ a.addr.toNat + a.size :=
    fun h0 ↦ hqa h0
  have hend := hts1.proof_end
  have hqnw : q.toNat + (s.proof.length - nB Q root) < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos s.proof.length with h0 | h0
    · have := q.isLt; omega
    · have := hqaL h0; omega
  set q' := off q (s.proof.length - nB Q root) with hq'
  have hq'n : q'.toNat = q.toNat + (s.proof.length - nB Q root) := toNat_off hqnw
  have hdl : (s.proof.drop (s.proof.length - nB Q root)).length = nB Q root := by
    rw [List.length_drop]; omega
  have hbytes : NativeRustcVm.BytesAt st4.data.dmem q' (s.proof.drop (s.proof.length - nB Q root)) := by
    have hb := bytesAt_drop hqb (s.proof.length - nB Q root)
    rcases Nat.eq_zero_or_pos (nB Q root) with h0 | h0
    · intro i hi; rw [hdl] at hi; omega
    have := hqaL (by omega)
    refine hk14 (by rw [hdl, hq'n]; have := L.nwA; omega) (by rw [hdl, hq'n]; have := L.sA; omega)
      (hk13 (by rw [hdl, hq'n]; have := L.nwA; omega) (by rw [hdl, hq'n]; have := L.tA; omega)
        (by rw [← hd1]; exact hb))
  have hrows : RowsAt st4.data.dmem (off (fQ m0) 32) a (mwQ m0) (rowsQ s Q root) := by
    refine ⟨⟨q', ?_, ?_, ?_, hbytes, ?_⟩, ?_, ?_, ⟨by simpa [queryCap] using hPl, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro h0
      have : q'.toNat = 0 := by rw [h0]; rfl
      have : q.toNat ≠ 0 := fun h' ↦ hq0 (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
      omega
    · refine wr 32 (by omega) w32 ?_
      show reg st3.data .rsi + reg st3.data .r8 = q'
      rw [hrsi3, hr83, BitVec.add_comm]
    · rw [off_off]
      refine wr 40 (by omega) w40 ?_
      show reg st3.data .rax = _
      rw [hrax3, hdl, u64_ofNat]
    · intro h0
      rw [hdl] at h0
      have := hqaL (by omega)
      rw [hdl, hq'n]
      omega
    · rw [off_off]
      exact wr 48 (by omega) w48 (by show reg st3.data .rbx = _; rw [hrbx3])
    · rw [off_off]
      exact wr 56 (by omega) w56 (by
        show reg st3.data .rdx = _; rw [hrdx3, List.size_toArray, u64_ofNat])
    · rw [List.toList_toArray]
      have hpos := h.pos
      have hl : 8 * (PQ Q).length ≤ 1808 := by omega
      refine hk14 (by rw [length_flatMap_wordBytes]; have := L.nwM; omega)
        (by rw [length_flatMap_wordBytes]; have := L.sM; omega)
        (hk13 (by rw [length_flatMap_wordBytes]; have := L.nwM; omega)
          (by rw [length_flatMap_wordBytes]; have := L.tM; omega) hpos)
    · rw [off_off]
      exact wr 64 (by omega) w64 (by show reg st3.data .r9 = _; rw [hr93, u64_ofNat])
    · rw [off_off]
      exact wr 72 (by omega) w72 (by show reg st3.data .r14 = _; rw [hr143, u64_ofNat])
    · show root.width - root.row + root.row ≤ 64; omega
    · rw [hdl]; simp
  have hs03 := hs3
  rw [hd2, hd1] at hs03
  have hloc : Loc m0 root st4.data := Loc.keep L h.loc (hs03.trans hs4) fun x hx ↦ by
    rcases hx with hx | hx
    · have := hTA x hx; have := L.sT; omega
    · have := hF4 x hx; omega
  have hts4 : TStateAt st4.data.dmem (tQ m0) a (s1Q s Q root) :=
    ts_keep L hts3 (hm4.kept hwf4) hs4 fun x hx ↦ by
      have := hF4 x hx; have := L.sT; have := L.sA; omega
  have hRS : RS a s Q m0 root st4.data :=
    ⟨hf4, hloc, hts4, hrows, hle, (regK hm4 hR14 .rbx rfl rfl).trans hrbx3,
      (regK hm4 hR14 .rbp rfl rfl).trans hrbp3, (regK hm4 hR14 .r15 rfl rfl).trans hr153,
      (regK hm4 hR14 .rdx rfl rfl).trans hrdx3⟩
  have hc14 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
      (envQ m0 st3.data [] 0) = decide ((PQ Q).length = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, Env.ofMachine_regs]
    rw [show st3.data.regs.get64 .rdx = _ from hrdx3, ofNat_eq_iff (by omega) (by native_decide)]
  simp only [PcOk, hc14] at hpc4
  by_cases h0 : (PQ Q).length = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h0))] at hpc4
    exact .done _ (.inr ⟨hRS, .inr ⟨hpc4.trans (by rw [hp.label label_15_at]; rfl), h0⟩⟩)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h0))] at hpc4
    exact .done _ (.inr ⟨hRS, .inl ⟨hpc4.trans (by rw [Nat.add_assoc, b14_next]), h0⟩⟩)

end

end NativeRustcVmX64.Sumcheck.QueryOpenings
