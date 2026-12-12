module

public import NativeRustcVmArm.Code.Vm.TStateBackDigest.Names
public import NativeRustcVmArm.Spec.Transcript
public import NativeRustcVmArm.Transcript.BackDigest.Exec
public import NativeRustcVmArm.Transcript.FrameRun
public import NativeRustcVm.Transcript.Bytes
public import NativeRustcVm.Transcript.Update

/-!
# `TState::back_digest` on AArch64

**`backDigest_spec`**: the `Option<Digest>` at X0 becomes `backDigest`'s digest and the `TState`
at X1 its state. `b0` compares the bytes' count with `31`: at most, `b1` stores the tag `0`.
Otherwise `b2` saves X23 to X19 in a 48-byte frame, takes `32` from the count and copies the four
words of the last `32` bytes, read byte by byte (`le8_eval`), to the output with the tag `1`, and
restores the registers. Each block runs from a fresh environment of the state it starts in.
-/

namespace NativeRustcVmArm.Transcript.BackDigest

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateBackDigest
open NativeRustcVm.Transcript NativeVm.Model NativeRustcArm

public section

/-! ## The model -/

theorem run_short {s : TState} (hl : s.proof.length < 32) : backDigest.run s = none := by
  simp [backDigest, back, StateT.run, reject, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, show ¬ 32 ≤ s.proof.length by omega]

theorem run_ok {s : TState} (hl : 32 ≤ s.proof.length) :
    backDigest.run s = some (#v[wordAt (s.proof.drop (s.proof.length - 32)) 0,
      wordAt (s.proof.drop (s.proof.length - 32)) 8, wordAt (s.proof.drop (s.proof.length - 32)) 16,
      wordAt (s.proof.drop (s.proof.length - 32)) 24],
      { s with proof := s.proof.take (s.proof.length - 32) }) := by
  simp [backDigest, back, StateT.run, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, pure, StateT.pure, set, StateT.set, MonadStateOf.set, hl]

theorem toNat_toUInt64 {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- What `b0` keeps of the machine state it starts in. -/
structure Same (m m' : MachineData) : Prop where
  dmem : m'.dmem = m.dmem
  saved : Saved m m'
  x0 : m'.regs.X0 = m.regs.X0
  x1 : m'.regs.X1 = m.regs.X1
  x30 : m'.regs.X30 = m.regs.X30

variable [Host] {k : Nat}

/-- **`TState::back_digest` meets its contract.** -/
theorem backDigest_spec (hp : Placed code k) (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.TStateBackDigest.entryLabel) (BackDigestPre a s)
      (BackDigestPost a s) := by
  rintro m0 ⟨hst, hts, ⟨hapT, hapA, -⟩, ⟨hom, hon, hoT, hoA, hoS, -⟩⟩
  set t := m0.regs.X1.toBitVec with htdef
  set o := m0.regs.X0.toBitVec with hodef
  set fb := frameBase m0 48 with hfb
  have hn : backDigestStack ≤ m0.regs.SP.toNat := hst.2.1
  have hfnw : fb.toNat + 48 ≤ 2 ^ 64 := frame_noWrap (m := m0) (F := 48) hn
  have hfb' : fb.toNat = m0.regs.SP.toNat - 48 := frameBase_toNat hn le_rfl
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, hTA⟩ := hts.footprint
  have hend := hts.proof_end
  have hTn' : t.toNat + 688 ≤ 2 ^ 64 := hTn
  have hon' : o.toNat + 40 ≤ 2 ^ 64 := hon
  have hoT' : o.toNat + 40 ≤ t.toNat ∨ t.toNat + 688 ≤ o.toNat := hoT
  have hTF : NativeRustcVm.Apart t 688 fb 48 := apart_frame hapT hn le_rfl
  have hAF : NativeRustcVm.Apart a.addr a.size fb 48 := apart_frame hapA hn le_rfl
  have hoF : NativeRustcVm.Apart o 40 fb 48 := apart_frame hoS hn le_rfl
  have hTF' : t.toNat + 688 ≤ fb.toNat ∨ fb.toNat + 48 ≤ t.toNat := hTF
  have hAF' : a.addr.toNat + a.size ≤ fb.toNat ∨ fb.toNat + 48 ≤ a.addr.toNat := hAF
  have hoF' : o.toNat + 40 ≤ fb.toNat ∨ fb.toNat + 48 ≤ o.toNat := hoF
  have hwfT : (Env.ofMachine m0 [(t, 688)]).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hTm i hi, hTn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmT : Match (Env.ofMachine m0 [(t, 688)]) tsS m0 :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  obtain ⟨q, hq0, hqw, hlw, hqb, hqa⟩ := hts.proof
  rw [off_off] at hlw
  have hlen : s.proof.length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos s.proof.length with h | h
    · omega
    · have := hqa h; have := q.isLt; omega
  have hlen' : (Env.ofMachine m0 [(t, 688)]).load 0 336 8 = s.proof.length.toUInt64.toBitVec :=
    load_ofMachine (o := 336) rfl hlw
  -- `b0`: the bytes' count against `31`.
  unfold NativeRustcVmArm.Vm.TStateBackDigest.entryLabel
  rw [hp.label NativeRustcVmArm.Vm.TStateBackDigest.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwfT hmT
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hk1, hmem1, hx81, hr1⟩ := ok_b0
  have hreg : ∀ r v, r ≠ .X8 → tsS.reg r = some v → st1.data.regs.getXReg r = m0.regs.getXReg r :=
    fun r v hr8 hv ↦ Match.reg_eq hmT hm1 hv ((hr1 r (mem_allXRegs r) hr8).trans hv)
  have hK1 : Same m0 st1.data :=
    ⟨hm1.dmem_eq hwfT hmem1, Match.saved hmT hm1 hwfT rfl hk1,
      hreg .X0 (.reg .X0) (by decide) (by decide), hreg .X1 (.ptr 0 0) (by decide) (by decide),
      hreg .X30 (.reg .X30) (by decide) (by decide)⟩
  have hx8 : (st1.data.regs.getXReg .X8).toBitVec = s.proof.length.toUInt64.toBitVec :=
    (hm1.regs .X8 _ hx81).trans hlen'
  have hcond : condB0.eval (Env.ofMachine m0 [(t, 688)]) = decide (32 ≤ s.proof.length) := by
    simp only [condB0, SBool.eval, CmpOp.apply, Sym.eval, hlen', low_W64]
    have h1 : s.proof.length.toUInt64.toBitVec.ult (BitVec.ofNat 64 31) =
        decide (s.proof.length < 31) := by
      simp only [BitVec.ult, UInt64.toNat_toBitVec, toNat_toUInt64 hlen, BitVec.toNat_ofNat]
    have h2 : (s.proof.length.toUInt64.toBitVec == BitVec.ofNat 64 31) =
        decide (s.proof.length = 31) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rwa [UInt64.toNat_toBitVec, toNat_toUInt64 hlen, BitVec.toNat_ofNat] at this
      · intro e
        apply BitVec.eq_of_toNat_eq
        rw [UInt64.toNat_toBitVec, toNat_toUInt64 hlen, BitVec.toNat_ofNat, e]
    rw [h1, h2]
    cases h1' : decide (s.proof.length < 31) <;> cases h2' : decide (s.proof.length = 31) <;>
      cases h3 : decide (32 ≤ s.proof.length) <;> simp_all <;> omega
  simp only [PcOk, hcond] at hpc1
  by_cases hl : 32 ≤ s.proof.length
  swap
  · -- `b1`: the tag `0`; the model's `none`.
    simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hr : backDigest.run s = none := run_short (by omega)
    have hwf : (Env.ofMachine st1.data [(o, 40)]).WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hK1.saved.2.2 _ (hom i hi), hon⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm : Match (Env.ofMachine st1.data [(o, 40)]) noneS st1.data :=
      match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨known_ptr rfl (by
        show st1.data.regs.X0.toBitVec = _; rw [hK1.x0]), trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf hpc1 hm
      fun st' hm' hpc' => ?_
    obtain ⟨hw, hws, hkeeps, h30⟩ := none_b1
    have hx30 : st'.data.regs.X30 = m0.regs.X30 := (Match.reg_eq hm hm' rfl h30).trans hK1.x30
    have hsame : SameOutside st1.data.dmem st'.data.dmem (NativeRustcVm.InRange o 40) :=
      sameOutside_region hwf hm' rfl hws
    refine .done _ ⟨by simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, hx30], ?_, ?_, ?_,
      hK1.saved.trans (Match.saved hm hm' hwf rfl hkeeps)⟩
    · rw [hr]
      have := wordAt_write hm' (r := 0) (o := 0) rfl (by omega) fun i hi ↦ by
        rw [Nat.zero_add]; exact hw i hi
      rwa [off_zero] at this
    · rw [hr]; intro x s' h; cases h
    · intro x hx
      rw [hsame x fun h ↦ hx (Or.inl h), hK1.dmem]
  simp only [hl, decide_true, ↓reduceIte] at hpc1
  -- `b2`: the last 32 bytes.
  have hpos : 0 < s.proof.length := by omega
  obtain ⟨hqa1, hqa2⟩ := hqa hpos
  set L := s.proof.length with hL
  have hoA' : o.toNat + 40 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ o.toNat := hoA
  have hTA' : t.toNat + 688 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ t.toNat := hTA
  set e := off q (L - 32) with he
  have he' : e.toNat = q.toNat + (L - 32) := toNat_off (by omega)
  have hsp1 : st1.data.regs.SP = m0.regs.SP := hK1.saved.2.1
  have hwf2 : (Env.ofMachine st1.data [(fb, 48), (t, 688), (o, 40), (e, 32)]).WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ ?_, hfnw⟩, ⟨fun i hi ↦ ?_, hTn⟩, ⟨fun i hi ↦ ?_, hon⟩,
      ⟨fun i hi ↦ ?_, ?_⟩, trivial⟩ ?_
    · show (st1.data.dmem.get? _).isSome
      rw [hK1.dmem]; exact frame_mapped hst le_rfl i hi
    · show (st1.data.dmem.get? _).isSome
      rw [hK1.dmem]; exact hTm i hi
    · show (st1.data.dmem.get? _).isSome
      rw [hK1.dmem]; exact hom i hi
    · show (st1.data.dmem.get? (e + BitVec.ofNat 64 i)).isSome
      rw [hK1.dmem, he, off_add, hqb (L - 32 + i) (by omega)]; rfl
    · show e.toNat + 32 ≤ 2 ^ 64
      omega
    · refine List.Pairwise.cons (fun x hx ↦ ?_) (List.Pairwise.cons (fun x hx ↦ ?_)
        (List.Pairwise.cons (fun x hx ↦ ?_) (List.pairwise_singleton _ _)))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · show fb.toNat + 48 ≤ t.toNat ∨ t.toNat + 688 ≤ fb.toNat
          omega
        · show fb.toNat + 48 ≤ o.toNat ∨ o.toNat + 40 ≤ fb.toNat
          omega
        · show fb.toNat + 48 ≤ e.toNat ∨ e.toNat + 32 ≤ fb.toNat
          omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · show t.toNat + 688 ≤ o.toNat ∨ o.toNat + 40 ≤ t.toNat
          omega
        · show t.toNat + 688 ≤ e.toNat ∨ e.toNat + 32 ≤ t.toNat
          omega
      · simp only [List.mem_singleton] at hx
        subst hx
        show o.toNat + 40 ≤ e.toNat ∨ e.toNat + 32 ≤ o.toNat
        omega
  set env2 := Env.ofMachine st1.data [(fb, 48), (t, 688), (o, 40), (e, 32)] with henv2
  have hlq : env2.load 1 328 8 = q :=
    load_ofMachine (o := 328) rfl (by rw [hK1.dmem]; exact hqw)
  have hm2 : Match env2 bodyS st1.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst le_rfl (by decide), rfl, nofun, rfl,
      nofun, rfl, nofun, trivial⟩ ?_
      ⟨known_ptr rfl (by show st1.data.regs.X1.toBitVec = _; rw [hK1.x1]),
        known_ptr rfl (by show st1.data.regs.X0.toBitVec = _; rw [hK1.x0]), trivial⟩
      trivial trivial ⟨?_, trivial⟩
    · show st1.data.regs.SP.toBitVec = env2.base 0 + BitVec.ofInt 64 48
      rw [show env2.base 0 = fb from rfl, hsp1]
      exact frameBase_add.symm
    · show lastAddr.eval env2 = env2.base 3 + BitVec.ofInt 64 0
      have hx8e : env2.regs .X8 = s.proof.length.toUInt64.toBitVec := hx8
      simp only [lastAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, hlq, hx8e]
      rw [show env2.base 3 = e from rfl, ofInt_zero64, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub, he',
        show L.toUInt64.toBitVec.toNat = L by rw [UInt64.toNat_toBitVec, toNat_toUInt64 hlen],
        BitVec.toNat_ofNat]
      dsimp only [MemWidth.bits]
      omega
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf2
    (hpc1.trans (hp.label NativeRustcVmArm.Vm.TStateBackDigest.label_2_at)) hm2
    fun st3 hm3 hpc3 => ?_
  obtain ⟨hw336, hwt, hww, hws, hkeeps, h30⟩ := body_b2
  have hx30 : st3.data.regs.X30 = m0.regs.X30 := (Match.reg_eq hm2 hm3 rfl h30).trans hK1.x30
  have hs3 : SameOutside st1.data.dmem st3.data.dmem (fun x ↦ NativeRustcVm.InRange fb 48 x ∨
      Touch t 688 (fun j ↦ 336 ≤ j ∧ j < 344) x ∨ NativeRustcVm.InRange o 40 x) :=
    fun x hx ↦ hm3.get?_mem0 hwf2 fun hW ↦ hx (by
      obtain ⟨w, hw, b, sz, hb, j, h1, h2, rfl⟩ := written_off hwf2 hW
      rcases hws w hw with ⟨hr, -, h⟩ | ⟨hr, hlo, h⟩ | ⟨hr, h⟩ <;> rw [hr] at hb
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact Or.inl (inRange_off_self (by omega) (by omega))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact Or.inr (Or.inl ⟨j, by omega, ⟨by omega, by omega⟩, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact Or.inr (Or.inr (inRange_off_self (by omega) (by omega))))
  have hs03 : SameOutside m0.dmem st3.data.dmem (fun x ↦ NativeRustcVm.InRange fb 48 x ∨
      Touch t tstateBytes (fun j ↦ 328 ≤ j ∧ j < 344) x ∨ NativeRustcVm.InRange o 40 x) :=
    fun x hx ↦ by
      rw [hs3 x fun h ↦ hx (by
        rcases h with h | ⟨j, hj, hj', rfl⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨j, hj, ⟨by omega, hj'.2⟩, rfl⟩)
        · exact Or.inr (Or.inr h)), hK1.dmem]
  -- The words read and written.
  have hd := bytesAt_drop hqb (L - 32)
  have hdl : (s.proof.drop (L - 32)).length = 32 := by rw [List.length_drop]; omega
  have hword : ∀ i < 4, (le8 3 (8 * i)).eval env2 =
      (wordAt (s.proof.drop (L - 32)) (8 * i)).toBitVec := fun i hi ↦
    le8_ofMachine rfl (by rw [hK1.dmem]; exact wordAt_of_bytesAt hd (by omega))
  have hout : OptDigestAt st3.data.dmem o (some #v[wordAt (s.proof.drop (L - 32)) 0,
      wordAt (s.proof.drop (L - 32)) 8, wordAt (s.proof.drop (L - 32)) 16,
      wordAt (s.proof.drop (L - 32)) 24]) := by
    refine ⟨?_, ?_⟩
    · have := wordAt_write hm3 (r := 2) (o := 0) rfl (by omega) fun i hi ↦ by
        rw [Nat.zero_add]; exact hwt i hi
      rwa [off_zero] at this
    · rw [wordsAt_iff]
      intro i hi
      have hi4 : i < 4 := by simpa using hi
      have := wordAt_write hm3 (r := 2) (o := 8 + 8 * i) rfl (by omega) (hww i hi4)
      rw [hword i hi4] at this
      rw [off_off]
      convert this using 2
      interval_cases i <;> rfl
  have hl' : NativeRustcVm.WordAt st3.data.dmem (off (off t 328) 8)
      (s.proof.take (L - 32)).length.toUInt64 := by
    have := wordAt_write hm3 (r := 1) (o := 336) rfl (by omega) hw336
    rw [off_off]
    have e2 : (Sym.bin .sub .W64 (.reg .X8) (.lit 32)).eval env2 =
        BitVec.ofNat 64 (s.proof.take (L - 32)).length := by
      have hx8e : env2.regs .X8 = s.proof.length.toUInt64.toBitVec := hx8
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx8e, List.length_take]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, UInt64.toNat_toBitVec,
        toNat_toUInt64 hlen]
      dsimp only [MemWidth.bits]
      omega
    rw [e2] at this
    exact this
  have hsv : Saved m0 st3.data := hK1.saved.trans (Match.saved hm2 hm3 hwf2 rfl hkeeps)
  have hslice : SliceAt st3.data.dmem (off t 328) a (s.proof.take (L - 32)) := by
    have hq' : NativeRustcVm.WordAt st3.data.dmem (off t 328) (UInt64.ofBitVec q) := by
      intro i hi
      rw [hs3 _ fun h ↦ ?_, hK1.dmem]
      · exact hqw i hi
      · have hi8 : i < 8 := by simpa [NativeRustcVm.wordBytes, LeanVM.Protocol.KeccakHash.wordBytes]
          using hi
        have hx : off t 328 + BitVec.ofNat 64 i = off t (328 + i) := off_off t 328 i
        have hin : NativeRustcVm.InRange t 688 (off t (328 + i)) :=
          inRange_off_self (b := t) (N := 688) (j := 328 + i) (by omega) (by omega)
        rw [hx] at h
        rcases h with h | ⟨j, hj, hj', hje⟩ | h
        · exact not_inRange_of_apart hTF hTn hfnw hin h
        · have := congrArg BitVec.toNat hje
          rw [toNat_off (b := t) (j := 328 + i) (by omega),
            toNat_off (b := t) (j := j) (by omega)] at this
          omega
        · exact not_inRange_of_apart hoT hon hTn h hin
    refine ⟨q, hq0, hq', hl', ?_, fun hp ↦ ?_⟩
    · have ht := bytesAt_take hqb (L - 32)
      intro i hi
      rw [hs03 _ fun h ↦ ?_]
      · exact ht i hi
      · rw [List.length_take] at hi
        have hin : NativeRustcVm.InRange a.addr a.size (q + BitVec.ofNat 64 i) := by
          rw [show q + BitVec.ofNat 64 i = off q i from rfl, inRange_iff' hAn, toNat_off (by omega)]
          omega
        rcases h with h | h | h
        · exact not_inRange_of_apart hAF hAn hfnw hin h
        · exact not_inRange_of_apart hTA hTn hAn (inRange_of_touch hTn h) hin
        · exact not_inRange_of_apart hoA hon hAn h hin
    · rw [List.length_take] at hp ⊢
      omega
  have hR' : ∀ x, (NativeRustcVm.InRange fb 48 x ∨ NativeRustcVm.InRange o 40 x) →
      ¬ NativeRustcVm.InRange t tstateBytes x ∧ ¬ NativeRustcVm.InRange a.addr a.size x := by
    rintro x (hx | hx)
    · exact ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hx,
        fun h ↦ not_inRange_of_apart hAF hAn hfnw h hx⟩
    · exact ⟨fun h ↦ not_inRange_of_apart hoT hon hTn hx h,
        fun h ↦ not_inRange_of_apart hoA hon hAn hx h⟩
  refine .done _ ⟨by simp only [PcOk] at hpc3; rw [hpc3]; simp only [retOf, hx30], ?_, ?_, ?_, hsv⟩
  · rw [run_ok hl]; exact hout
  · rw [run_ok hl]
    intro x s' h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine hts.with_proof hsv.2.2 hR' (fun x hx ↦ hs03 x fun h ↦ hx ?_) hslice
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro x hx
    refine hs03 x fun h ↦ hx ?_
    rcases h with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (inRange_of_touch hTn h))
    · exact Or.inl h

end

end NativeRustcVmArm.Transcript.BackDigest
