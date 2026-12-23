module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateNextScalar.Names
public import NativeRustcVmArm.Spec.Transcript
public import NativeRustcVmArm.Transcript.NextScalar.Exec
public import NativeRustcVm.Transcript.Bytes
public import NativeRustcVm.Transcript.Update
public meta import NativeRustcVmArm.Transcript.NextScalar.Exec

/-!
# `TState::next_scalar` on AArch64

**`nextScalar_spec`**: the `Option<EW>` at X0 becomes `nextScalar`'s element and the `TState` at X1
its state. A leaf with no frame. `b0` tests the ground challenge's tag: one waiting, `b3` stores the
tag `0`. `b1` takes `24` from the bytes' count: fewer, `b3`. Otherwise `b2` advances the front
cursor by `24` bytes, stores the count, and copies the scalar's three words, read byte by byte at the
old cursor (`le8_eval`), to the output with the tag `1`. Each block runs from a fresh environment
of the state it starts in.
-/

namespace NativeRustcVmArm.Transcript.NextScalar

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateNextScalar
open NativeRustcVm.Transcript NativeVm.Model NativeRustcArm

public section

/-! ## The model -/

theorem run_ground {s : TState} (h : s.sponge.ground.isSome) : nextScalar.run s = none := by
  simp [nextScalar, StateT.run, h, reject, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, pure]

theorem run_short {s : TState} (h : s.sponge.ground = none) (hl : s.proof.length < 24) :
    nextScalar.run s = none := by
  simp [nextScalar, StateT.run, h, reject, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, pure, show ¬ 24 ≤ s.proof.length by omega]

theorem run_ok {s : TState} (h : s.sponge.ground = none) (hl : 24 ≤ s.proof.length) :
    nextScalar.run s =
      some (⟨wordAt s.proof 0, wordAt s.proof 8, wordAt s.proof 16⟩, { s with proof := s.proof.drop 24 }) := by
  simp [nextScalar, StateT.run, h, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, pure, StateT.pure, set, StateT.set, MonadStateOf.set, hl]

theorem toNat_toUInt64 {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-- What a block keeps of the machine state it starts in. -/
structure Same (m m' : MachineData) : Prop where
  dmem : m'.dmem = m.dmem
  saved : Saved m m'
  x0 : m'.regs.X0 = m.regs.X0
  x1 : m'.regs.X1 = m.regs.X1
  x30 : m'.regs.X30 = m.regs.X30

variable [Host] {k : Nat}

/-- `b3`: the tag `0` stored at the output; the model's `none`. -/
theorem finish_none (hp : Placed code k) {a : NativeRustcVm.Region} {s : TState}
    {m0 : MachineData} (hom : Mapped m0.dmem m0.regs.X0.toBitVec 32)
    (hon : NativeRustcVm.NoWrap m0.regs.X0.toBitVec 32) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.TStateNextScalar.b3Offset))
    (hK : Same m0 st.data) (hr : nextScalar.run s = none) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ NextScalarPost a s m0 st'.data)
      st := by
  set o := m0.regs.X0.toBitVec
  have hwf : (Env.ofMachine st.data [(o, 32)]).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hK.saved.2.2 _ (hom i hi), hon⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data [(o, 32)]) noneS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨known_ptr rfl (by
      show st.data.regs.X0.toBitVec = _; rw [hK.x0]), trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf hpc hm fun st' hm' hpc' => ?_
  obtain ⟨hw, hws, hkeeps, h30⟩ := none_b3
  have hx30 : st'.data.regs.X30 = m0.regs.X30 := (Match.reg_eq hm hm' rfl h30).trans hK.x30
  have hsame : SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange o 32) :=
    sameOutside_region hwf hm' rfl hws
  refine .done _ ⟨by simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, hx30], ?_, ?_, ?_,
    hK.saved.trans (Match.saved hm hm' hwf rfl hkeeps)⟩
  · rw [hr]
    have := wordAt_write hm' (r := 0) (o := 0) rfl (by omega) fun i hi ↦ by
      rw [Nat.zero_add]; exact hw i hi
    rwa [off_zero] at this
  · rw [hr]; intro x s' h; cases h
  · intro q hq
    rw [hsame q fun h ↦ hq (Or.inl h), hK.dmem]

/-- **`TState::next_scalar` meets its contract.** -/
theorem nextScalar_spec (hp : Placed code k) (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.TStateNextScalar.entryLabel) (NextScalarPre a s)
      (NextScalarPost a s) := by
  rintro m0 ⟨-, hts, -, ⟨hom, hon, hoT, hoA, -, -⟩⟩
  set t := m0.regs.X1.toBitVec with htdef
  set o := m0.regs.X0.toBitVec with hodef
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, hTA⟩ := hts.footprint
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  have hon' : o.toNat + 32 ≤ 2 ^ 64 := hon
  have hoT' : o.toNat + 32 ≤ t.toNat ∨ t.toNat + 728 ≤ o.toNat := hoT
  have hend := hts.proof_end
  -- `b0`, `b1` run in the `TState`'s environment.
  have hwfT : ∀ d : MachineData, d.dmem = m0.dmem → (Env.ofMachine d [(t, 728)]).WF := fun d hd ↦
    Env.wf_of ⟨⟨fun i hi ↦ by
      show (d.dmem.get? _).isSome
      rw [hd]; exact hTm i hi, hTn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmT : ∀ d : MachineData, Same m0 d → Match (Env.ofMachine d [(t, 728)]) tsS d := fun d hd ↦
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨known_ptr rfl (by
      show d.regs.X1.toBitVec = _; rw [hd.x1]), trivial⟩ trivial trivial trivial
  have hK0 : Same m0 m0 := ⟨rfl, ⟨fun _ _ ↦ rfl, rfl, fun _ h ↦ h⟩, rfl, rfl, rfl⟩
  -- A block of `tsS` keeps what `Same` asks.
  have keep : ∀ {ds : List Directive} {d d' : MachineData} (hd : Same m0 d),
      Match (Env.ofMachine d [(t, 728)]) (after ds tsS) d' → (after ds tsS).mem = [] →
      keeps tsS (after ds tsS) = true →
      (∀ r ∈ allXRegs, r ≠ .X8 → (after ds tsS).reg r = tsS.reg r) → Same m0 d' := by
    intro ds d d' hd hm' hmem hk hr
    have hm := hmT d hd
    have hwf := hwfT d hd.dmem
    have hreg : ∀ r v, r ≠ .X8 → tsS.reg r = some v → d'.regs.getXReg r = d.regs.getXReg r :=
      fun r v hr8 hv ↦ Match.reg_eq hm hm' hv ((hr r (mem_allXRegs r) hr8).trans hv)
    exact ⟨(hm'.dmem_eq hwf hmem).trans hd.dmem, hd.saved.trans (Match.saved hm hm' hwf rfl hk),
      (hreg .X0 (.reg .X0) (by native_decide) (by native_decide)).trans hd.x0,
      (hreg .X1 (.ptr 0 0) (by native_decide) (by native_decide)).trans hd.x1,
      (hreg .X30 (.reg .X30) (by native_decide) (by native_decide)).trans hd.x30⟩
  -- `b0`: the ground challenge's tag.
  unfold NativeRustcVmArm.Vm.TStateNextScalar.entryLabel
  rw [hp.label NativeRustcVmArm.Vm.TStateNextScalar.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 (hwfT m0 rfl)
    (hmT m0 hK0) fun st1 hm1 hpc1 => ?_
  obtain ⟨hk1, hmem1, hr1⟩ := ok_b0
  have hK1 : Same m0 st1.data := keep hK0 hm1 hmem1 hk1 hr1
  have hgr := hts.sponge.ground
  simp only [PcOk] at hpc1
  cases hg : s.sponge.ground with
  | some c =>
    rw [hg] at hgr
    have htag : (Env.ofMachine m0 [(t, 728)]).load 0 336 8 = (1 : UInt64).toBitVec :=
      load_ofMachine (o := 336) rfl hgr.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, htag] at hpc1
    simp (config := { decide := true }) only [↓reduceIte] at hpc1
    exact finish_none hp hom hon
      (hpc1.trans (hp.label NativeRustcVmArm.Vm.TStateNextScalar.label_3_at)) hK1
      (run_ground (by rw [hg]; rfl))
  | none =>
  rw [hg] at hgr
  have htag : (Env.ofMachine m0 [(t, 728)]).load 0 336 8 = (0 : UInt64).toBitVec :=
    load_ofMachine (o := 336) rfl hgr
  simp only [SBool.eval, CmpOp.apply, Sym.eval, htag] at hpc1
  simp (config := { decide := true }) only [↓reduceIte] at hpc1
  -- `b1`: `24` taken from the bytes' count.
  obtain ⟨q, hq0, hqw, hlw, hqb, hqa⟩ := hts.proof
  rw [off_off] at hlw
  have hlen : s.proof.length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos s.proof.length with h | h
    · omega
    · have := hqa h; have := q.isLt; omega
  have hlen' : (Env.ofMachine st1.data [(t, 728)]).load 0 376 8 =
      s.proof.length.toUInt64.toBitVec :=
    load_ofMachine (o := 376) rfl (by rw [hK1.dmem]; exact hlw)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 (hwfT st1.data hK1.dmem) hpc1
    (hmT st1.data hK1) fun st2 hm2 hpc2 => ?_
  obtain ⟨hk2, hmem2, hx82, hr2⟩ := ok_b1
  have hK2 : Same m0 st2.data := keep hK1 hm2 hmem2 hk2 hr2
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, hlen', low_W64] at hpc2
  by_cases hl : s.proof.length < 24
  · have hc : (BitVec.ult s.proof.length.toUInt64.toBitVec (BitVec.ofNat 64 24)) = true := by
      simp only [BitVec.ult, UInt64.toNat_toBitVec, toNat_toUInt64 hlen, BitVec.toNat_ofNat]
      simp; omega
    simp only [hc, ↓reduceIte] at hpc2
    exact finish_none hp hom hon
      (hpc2.trans (hp.label NativeRustcVmArm.Vm.TStateNextScalar.label_3_at)) hK2 (run_short hg hl)
  have hc : (BitVec.ult s.proof.length.toUInt64.toBitVec (BitVec.ofNat 64 24)) = false := by
    simp only [BitVec.ult, UInt64.toNat_toBitVec, toNat_toUInt64 hlen, BitVec.toNat_ofNat]
    simp; omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc2
  have hx8 : (st2.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (s.proof.drop 24).length := by
    rw [hm2.regs .X8 _ hx82]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlen', List.length_drop]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, UInt64.toNat_toBitVec,
      toNat_toUInt64 hlen]
    dsimp only [MemWidth.bits]
    omega
  -- `b2`: the cursor advanced, the scalar copied.
  have hpos : 0 < s.proof.length := by omega
  obtain ⟨hqa1, hqa2⟩ := hqa hpos
  have hq16 : q.toNat + 24 ≤ 2 ^ 64 := by omega
  have hoA' : o.toNat + 32 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ o.toNat := hoA
  have hTA' : t.toNat + 728 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ t.toNat := hTA
  have hwf2 : (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ ?_, hTn⟩, ⟨fun i hi ↦ ?_, hon⟩, ⟨fun i hi ↦ ?_, hq16⟩, trivial⟩ ?_
    · show (st2.data.dmem.get? _).isSome
      rw [hK2.dmem]; exact hTm i hi
    · show (st2.data.dmem.get? _).isSome
      rw [hK2.dmem]; exact hom i hi
    · show (st2.data.dmem.get? (q + BitVec.ofNat 64 i)).isSome
      rw [hK2.dmem, hqb i (by omega)]; rfl
    · refine List.Pairwise.cons (fun e he ↦ ?_)
        (List.Pairwise.cons (fun e he ↦ ?_) (List.pairwise_singleton _ _))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · show t.toNat + 728 ≤ o.toNat ∨ o.toNat + 32 ≤ t.toNat
          omega
        · show t.toNat + 728 ≤ q.toNat ∨ q.toNat + 24 ≤ t.toNat
          omega
      · simp only [List.mem_singleton] at he
        subst he
        show o.toNat + 32 ≤ q.toNat ∨ q.toNat + 24 ≤ o.toNat
        omega
  have hm2' : Match (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]) bodyS st2.data := by
    refine match_ofMachine ⟨rfl, nofun, rfl, nofun, rfl, nofun, trivial⟩ rfl
      ⟨known_ptr rfl (by show st2.data.regs.X1.toBitVec = _; rw [hK2.x1]),
        known_ptr rfl (by show st2.data.regs.X0.toBitVec = _; rw [hK2.x0]), trivial⟩
      trivial trivial ⟨?_, trivial⟩
    show (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).load 0 368 8 =
      (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).base 2 + BitVec.ofInt 64 0
    rw [load_ofMachine (o := 368) rfl (by rw [hK2.dmem]; exact hqw),
      show (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).base 2 = q from rfl,
      ofInt_zero64, BitVec.add_zero]
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf2 hpc2 hm2'
    fun st3 hm3 hpc3 => ?_
  obtain ⟨hw328, hw336, hwt, hw0, hw1, hw2, hws, hkeeps, h30⟩ := body_b2
  have hx30 : st3.data.regs.X30 = m0.regs.X30 := (Match.reg_eq hm2' hm3 rfl h30).trans hK2.x30
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (fun x ↦
      Touch t 728 (fun j ↦ 368 ≤ j ∧ j < 384) x ∨ NativeRustcVm.InRange o 32 x) :=
    fun x hx ↦ hm3.get?_mem0 hwf2 fun hW ↦ hx (touch_of_written2 hwf2 rfl rfl (by omega) hws hW)
  have hs03 : SameOutside m0.dmem st3.data.dmem (fun x ↦
      Touch t tstateBytes (fun j ↦ 368 ≤ j ∧ j < 384) x ∨ NativeRustcVm.InRange o 32 x) :=
    fun x hx ↦ by rw [hs3 x hx, hK2.dmem]
  -- The words read and written.
  have hb0 := wordAt_of_bytesAt hqb (o := 0) (by omega)
  have hb8 := wordAt_of_bytesAt hqb (o := 8) (by omega)
  have hb16 := wordAt_of_bytesAt hqb (o := 16) (by omega)
  have hl0 : (le8 2 0).eval (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]) =
      (wordAt s.proof 0).toBitVec := le8_ofMachine rfl (by rw [hK2.dmem]; exact hb0)
  have hl8 : (le8 2 8).eval (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]) =
      (wordAt s.proof 8).toBitVec := le8_ofMachine rfl (by rw [hK2.dmem]; exact hb8)
  have hl16 : (le8 2 16).eval (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]) =
      (wordAt s.proof 16).toBitVec := le8_ofMachine rfl (by rw [hK2.dmem]; exact hb16)
  have hlq : (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).load 0 368 8 = q :=
    load_ofMachine (o := 368) rfl (by rw [hK2.dmem]; exact hqw)
  have hq' : NativeRustcVm.WordAt st3.data.dmem (off t 368) (UInt64.ofBitVec (off q 24)) := by
    have := wordAt_write hm3 (r := 0) (o := 368) rfl (by omega) hw328
    simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlq] using this
  have hl' : NativeRustcVm.WordAt st3.data.dmem (off (off t 368) 8)
      (s.proof.drop 24).length.toUInt64 := by
    have := wordAt_write hm3 (r := 0) (o := 376) rfl (by omega) hw336
    rw [off_off]
    rw [Sym.eval, Env.ofMachine_regs, hx8] at this
    exact this
  have hout : OptEWAt st3.data.dmem o (some ⟨wordAt s.proof 0, wordAt s.proof 8, wordAt s.proof 16⟩) := by
    refine ⟨?_, ewAt_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · have := wordAt_write hm3 (r := 1) (o := 0) rfl (by omega) fun i hi ↦ by
        rw [Nat.zero_add]; exact hwt i hi
      rwa [off_zero] at this
    · have := wordAt_write hm3 (r := 1) (o := 8) rfl (by omega) hw0
      rwa [hl0] at this
    · have := wordAt_write hm3 (r := 1) (o := 16) rfl (by omega) hw1
      rw [hl8] at this
      rwa [off_off]
    · have := wordAt_write hm3 (r := 1) (o := 24) rfl (by omega) hw2
      rw [hl16] at this
      rwa [off_off]
  have hq16' : (off q 24).toNat = q.toNat + 24 := toNat_off (by omega)
  have hslice : SliceAt st3.data.dmem (off t 368) a (s.proof.drop 24) := by
    refine ⟨off q 24, fun h ↦ by rw [h] at hq16'; simp at hq16', hq', hl', ?_, fun hp ↦ ?_⟩
    · have hd := bytesAt_drop hqb 24
      intro i hi
      rw [hs03 _ fun h ↦ ?_]
      · exact hd i hi
      · rw [List.length_drop] at hi
        have hin : NativeRustcVm.InRange a.addr a.size (off q 24 + BitVec.ofNat 64 i) := by
          rw [off_add, inRange_iff' hAn, toNat_off (by omega)]
          omega
        rcases h with h | h
        · exact not_inRange_of_apart hTA hTn hAn (inRange_of_touch hTn h) hin
        · exact not_inRange_of_apart hoA hon hAn h hin
    · rw [List.length_drop] at hp ⊢
      rw [hq16']
      omega
  have hsv : Saved m0 st3.data := hK2.saved.trans (Match.saved hm2' hm3 hwf2 rfl hkeeps)
  have hR' : ∀ x, NativeRustcVm.InRange o 32 x →
      ¬ NativeRustcVm.InRange t tstateBytes x ∧ ¬ NativeRustcVm.InRange a.addr a.size x :=
    fun x hx ↦ ⟨fun h ↦ not_inRange_of_apart hoT hon hTn hx h,
      fun h ↦ not_inRange_of_apart hoA hon hAn hx h⟩
  refine .done _ ⟨by simp only [PcOk] at hpc3; rw [hpc3]; simp only [retOf, hx30], ?_, ?_, ?_, hsv⟩
  · rw [run_ok hg (by omega)]; exact hout
  · rw [run_ok hg (by omega)]
    intro x s' h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact hts.with_proof hsv.2.2 hR' hs03 hslice
  · intro x hx
    refine hs03 x fun h ↦ hx ?_
    rcases h with h | h
    · exact Or.inr (Or.inl (inRange_of_touch hTn h))
    · exact Or.inl h

end

end NativeRustcVmArm.Transcript.NextScalar
