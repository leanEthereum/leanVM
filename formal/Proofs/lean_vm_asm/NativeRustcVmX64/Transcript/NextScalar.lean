module

public import NativeRustcVmX64.Transcript.NextScalar.Exec
public import NativeRustcVm.Transcript.Bytes
public import NativeRustcVm.Transcript.Update
public import NativeRustcVmX64.Spec.Transcript

/-!
# `TState::next_scalar` on x86-64

**`nextScalar_spec`**: the `Option<EW>` at RDI becomes `nextScalar`'s element and the `TState` at
RSI its state. `b0` tests the ground challenge's tag: one waiting, `b3` stores the tag `0`. `b1`
compares the bytes' count with `24`: fewer, `b3`. Otherwise `b2` advances the front cursor by `24`
bytes and copies the scalar’s three words, read at the old cursor, to the output with tag `1`.
Each block runs from a fresh environment of the state it starts in (`Transcript.Leaf`).
-/

namespace NativeRustcVmX64.Transcript.NextScalar

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateNextScalar
open NativeRustcVm.Transcript NativeVm.Model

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

variable [Host] {k : Nat}

/-- **`TState::next_scalar` meets its contract.** -/
theorem nextScalar_spec (hp : Placed code k) (a : NativeRustcVm.Region) (s : TState) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateNextScalar.entryLabel) (NextScalarPre a s)
      (NextScalarPost a s) := by
  rintro m0 ⟨hst, hts, ⟨hapT, hapA, -⟩, ⟨hom, hon, hoT, hoA, hoS, -⟩⟩
  set t := reg m0 .rsi with htdef
  set o := reg m0 .rdi with hodef
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, hTA⟩ := hts.footprint
  have hend := hts.proof_end
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  have hon' : o.toNat + 32 ≤ 2 ^ 64 := hon
  have hoT' : o.toNat + 32 ≤ t.toNat ∨ t.toNat + 728 ≤ o.toNat := hoT
  -- The output and the return address: apart, so the latter is kept.
  have hR : ∀ q, (NativeRustcVm.InRange o 32 q ∨ NativeRustcVm.InRange t tstateBytes q) →
      ¬ NativeRustcVm.InRange (stackBelow m0 0) (0 + 8) q := by
    have hfnw := frame_noWrap hst le_rfl
    rintro q (hq | hq) h
    · exact not_inRange_of_apart hoS hon hfnw hq h
    · exact not_inRange_of_apart hapT hTn hfnw hq h
  -- `b0`, `b1` run in the `TState`'s environment.
  have hwfT : ∀ d : MachineData, d.dmem = m0.dmem → (Env.ofMachine d [(t, 728)]).WF := fun d hd ↦
    Env.wf_of ⟨⟨fun i hi ↦ by rw [Env.ofMachine_mem0, hd]; exact hTm i hi, hTn⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hmT : ∀ d : MachineData, Same m0 d → Match (Env.ofMachine d [(t, 728)]) tsS d := fun d hd ↦
    match_ofMachine ⟨rfl, trivial⟩ ⟨known_ptr rfl hd.rsi, trivial⟩ trivial trivial trivial
  -- `b3`: the tag `0` stored, then the `ret`; the model's `none`.
  have finish_none : ∀ st : MachineState, st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateNextScalar.b3Offset) →
      Same m0 st.data → nextScalar.run s = none →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
        rspOf st'.data = rspOf m0 + 8#64 ∧ NextScalarPost a s m0 st'.data) st := by
    intro st hpc hK hr
    have hwf : (Env.ofMachine st.data [(o, 32)]).WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hK.saved.2 _ (hom i hi), hon⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm : Match (Env.ofMachine st.data [(o, 32)]) noneS st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨known_ptr rfl hK.rdi, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of ((infix_take b3 3).trans b3_in_code (by simp [b3])) (by simp [b3]) hp)
      run_b3 hwf nofun hpc hm fun st' hm' hpc' => ?_
    obtain ⟨hw, hws, hkeeps, hsp⟩ := after_eq run_b3 ▸ none_b3
    have hsame : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange o 32) :=
      sameOutside_region hwf hm' rfl hws
    have hs0 : NativeRustcVm.SameOutside m0.dmem st'.data.dmem (NativeRustcVm.InRange o 32) :=
      fun q hq ↦ by rw [hsame q hq, hK.dmem]
    have hout : NativeRustcVm.WordAt st'.data.dmem o 0 := by
      have := wordAt_write hm' (r := 0) (o := 0) rfl (by omega) fun i hi ↦ by
        rw [Nat.zero_add]; exact hw i hi
      rwa [off_zero] at this
    refine ret_done hp ((infix_drop b3 3).trans b3_in_code (by simp [b3])) (by simp [b3])
      (hpc'.trans (congrArg Host.addrOf (by simp [b3, Nat.add_assoc]))) ok_ret.2.1
      ok_ret.2.2.2.2.1 ok_ret.2.2.2.2.2 hst
      (hK.saved.trans (Match.saved hm hm' hwf rfl hkeeps))
      ((hm'.regs .rsp _ hsp).trans hK.rsp)
      (ret_kept hst hs0 fun q hq ↦ hR q (Or.inl hq)) fun d hd hsv ↦ ?_
    refine ⟨?_, ?_, ?_, hsv⟩
    · rw [hr, hd]; exact hout
    · rw [hr]; intro x s' h; cases h
    · intro q hq
      rw [hd]
      exact hs0 q fun h ↦ hq (Or.inl h)
  -- `b0`: the ground challenge's tag.
  unfold NativeRustcVmX64.Vm.TStateNextScalar.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.TStateNextScalar.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 (hwfT m0 rfl) nofun
    (hmT m0 (Same.refl m0)) fun st1 hm1 hpc1 => ?_
  obtain ⟨hk1, hmem1, hr1⟩ := ok_b0
  have hK1 : Same m0 st1.data :=
    Same.of_block (hwfT m0 rfl) (hmT m0 (Same.refl m0)) hm1 hk1 hmem1 fun r _ ↦
      ⟨hr1 r (mem_allRegs r), by revert r; decide⟩
  have hgr := hts.sponge.ground
  simp only [PcOk] at hpc1
  cases hg : s.sponge.ground with
  | some c =>
    rw [hg] at hgr
    have htag : (Env.ofMachine m0 [(t, 728)]).load 0 336 1 = BitVec.ofNat 64 1 :=
      load1_of_tag (Or.inr rfl) hgr.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, htag] at hpc1
    simp (config := { decide := true }) only [↓reduceIte] at hpc1
    exact finish_none st1 (hpc1.trans (hp.label NativeRustcVmX64.Vm.TStateNextScalar.label_2_at)) hK1
      (run_ground (by rw [hg]; rfl))
  | none =>
  rw [hg] at hgr
  have htag : (Env.ofMachine m0 [(t, 728)]).load 0 336 1 = BitVec.ofNat 64 0 :=
    load1_of_tag (Or.inl rfl) hgr
  simp only [SBool.eval, CmpOp.apply, Sym.eval, htag] at hpc1
  simp (config := { decide := true }) only [↓reduceIte] at hpc1
  -- `b1`: the bytes' count against `24`.
  obtain ⟨q, hq0, hqw, hlw, hqb, hqa⟩ := hts.proof
  rw [off_off] at hlw
  have hlen : s.proof.length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos s.proof.length with h | h
    · omega
    · have := hqa h; have := q.isLt; omega
  have hlen' : (Env.ofMachine st1.data [(t, 728)]).load 0 376 8 = s.proof.length.toUInt64.toBitVec :=
    load_ofMachine (o := 376) rfl (by rw [hK1.dmem]; exact hlw)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 (hwfT st1.data hK1.dmem) nofun
    (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b0_next))
    (hmT st1.data hK1) fun st2 hm2 hpc2 => ?_
  obtain ⟨hk2, hmem2, hax2, hr2⟩ := ok_b1
  have hK2 : Same m0 st2.data :=
    hK1.trans (Same.of_block (hwfT st1.data hK1.dmem) (hmT st1.data hK1) hm2 hk2 hmem2
      fun r hr ↦ ⟨hr2 r (mem_allRegs r) (by revert hr; revert r; decide), by revert hr; revert r; decide⟩)
  have hrax2 : reg st2.data .rax = s.proof.length.toUInt64.toBitVec :=
    (hm2.regs .rax _ hax2).trans hlen'
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, hlen'] at hpc2
  by_cases hl : s.proof.length < 24
  · have hc : (BitVec.ult (low .W64 s.proof.length.toUInt64.toBitVec)
        (low .W64 (BitVec.ofNat 64 24))) = true := by
      simp only [low_W64, BitVec.ult, UInt64.toNat_toBitVec, toNat_toUInt64 hlen,
        BitVec.toNat_ofNat]
      simp; omega
    simp only [hc, ↓reduceIte] at hpc2
    exact finish_none st2 (hpc2.trans (hp.label NativeRustcVmX64.Vm.TStateNextScalar.label_2_at)) hK2
      (run_short hg hl)
  have hc : (BitVec.ult (low .W64 s.proof.length.toUInt64.toBitVec)
      (low .W64 (BitVec.ofNat 64 24))) = false := by
    simp only [low_W64, BitVec.ult, UInt64.toNat_toBitVec, toNat_toUInt64 hlen,
      BitVec.toNat_ofNat]
    simp; omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc2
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
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨known_ptr rfl hK2.rsi, known_ptr rfl hK2.rdi, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).load 0 368 8 =
      (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).base 2 + BitVec.ofInt 64 0
    rw [load_ofMachine (o := 368) rfl (by rw [hK2.dmem]; exact hqw),
      show (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).base 2 = q from rfl,
      ofInt_zero64, BitVec.add_zero]
  refine exec_at (infix_of ((infix_take b2 13).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    run_b2 hwf2 nofun
    (hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b1_next))
    hm2' fun st3 hm3 hpc3 => ?_
  obtain ⟨hw328, hw336, hwt, hw0, hw1, hw2, hws, hkeeps, hsp⟩ := after_eq run_b2 ▸ body_b2
  have hs3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem (fun x ↦
      Touch t 728 (fun j ↦ 368 ≤ j ∧ j < 384) x ∨ Touch o 32 (fun _ ↦ True) x) :=
    sameOutside_W2 hwf2 hm3 (r := 0) (r' := 1) rfl rfl fun w hw ↦ by
      rcases hws w hw with ⟨hr, h1, h2⟩ | ⟨hr, h⟩
      · exact Or.inl ⟨hr, by omega, fun _ _ _ ↦ by omega⟩
      · exact Or.inr ⟨hr, h, fun _ _ _ ↦ trivial⟩
  have hs03 : NativeRustcVm.SameOutside m0.dmem st3.data.dmem (fun x ↦
      Touch t tstateBytes (fun j ↦ 368 ≤ j ∧ j < 384) x ∨ NativeRustcVm.InRange o 32 x) :=
    fun x hx ↦ by
      rw [hs3 x fun h ↦ hx (by
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (inRange_of_touch hon h)), hK2.dmem]
  -- The words read and written.
  have hb0 := wordAt_of_bytesAt hqb (o := 0) (by omega)
  have hb8 := wordAt_of_bytesAt hqb (o := 8) (by omega)
  have hl0 : (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).load 2 0 8 =
      (wordAt s.proof 0).toBitVec := load_ofMachine (o := 0) rfl (by rw [hK2.dmem]; exact hb0)
  have hl8 : (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).load 2 8 8 =
      (wordAt s.proof 8).toBitVec := load_ofMachine (o := 8) rfl (by rw [hK2.dmem]; exact hb8)
  have hb16 := wordAt_of_bytesAt hqb (o := 16) (by omega)
  have hl16 : (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).load 2 16 8 =
      (wordAt s.proof 16).toBitVec := load_ofMachine (o := 16) rfl (by rw [hK2.dmem]; exact hb16)
  have hlq : (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]).load 0 368 8 = q :=
    load_ofMachine (o := 368) rfl (by rw [hK2.dmem]; exact hqw)
  have hq' : NativeRustcVm.WordAt st3.data.dmem (off t 368) (UInt64.ofBitVec (off q 24)) := by
    have := wordAt_write hm3 (r := 0) (o := 368) rfl (by omega) hw328
    simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlq] using this
  have hl' : NativeRustcVm.WordAt st3.data.dmem (off (off t 368) 8)
      (s.proof.drop 24).length.toUInt64 := by
    have := wordAt_write hm3 (r := 0) (o := 376) rfl (by omega) hw336
    rw [off_off]
    have e : (Sym.bin .add .W64 (.lit 18446744073709551592) (.reg .rax)).eval
        (Env.ofMachine st2.data [(t, 728), (o, 32), (q, 24)]) =
        BitVec.ofNat 64 (s.proof.drop 24).length := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [show st2.data.regs.get64 .rax = _ from hrax2, List.length_drop]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, UInt64.toNat_toBitVec,
        toNat_toUInt64 hlen, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega
    rw [e] at this
    exact this
  have hout : OptEWAt st3.data.dmem o (some ⟨wordAt s.proof 0, wordAt s.proof 8, wordAt s.proof 16⟩) := by
    refine ⟨?_, ewAt_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · have := wordAt_write hm3 (r := 1) (o := 0) rfl (by omega) fun i hi ↦ by
        rw [Nat.zero_add]; exact hwt i hi
      rwa [off_zero] at this
    · have := wordAt_write hm3 (r := 1) (o := 8) rfl (by omega) hw0
      rwa [Sym.eval, hl0] at this
    · have := wordAt_write hm3 (r := 1) (o := 16) rfl (by omega) hw1
      rw [Sym.eval, hl8] at this
      rwa [off_off]
    · have := wordAt_write hm3 (r := 1) (o := 24) rfl (by omega) hw2
      rw [Sym.eval, hl16] at this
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
  refine ret_done hp ((infix_drop b2 13).trans b2_in_code (by simp [b2])) (by simp [b2])
    (hpc3.trans (congrArg Host.addrOf (by simp [b2, Nat.add_assoc]))) ok_ret.1
    ok_ret.2.2.1 ok_ret.2.2.2.1 hst
    (hK2.saved.trans (Match.saved hm2' hm3 hwf2 rfl hkeeps))
    ((hm3.regs .rsp _ hsp).trans hK2.rsp)
    (ret_kept hst hs03 fun x hx ↦ hR x (by
      rcases hx with h | h
      · exact Or.inr (inRange_of_touch hTn h)
      · exact Or.inl h)) fun d hd hsv ↦ ?_
  have hR' : ∀ x, NativeRustcVm.InRange o 32 x →
      ¬ NativeRustcVm.InRange t tstateBytes x ∧ ¬ NativeRustcVm.InRange a.addr a.size x :=
    fun x hx ↦ ⟨fun h ↦ not_inRange_of_apart hoT hon hTn hx h,
      fun h ↦ not_inRange_of_apart hoA hon hAn hx h⟩
  refine ⟨?_, ?_, ?_, hsv⟩
  · rw [run_ok hg (by omega), hd]; exact hout
  · rw [run_ok hg (by omega)]
    intro x s' h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [hd]
    exact hts.with_proof (hd ▸ hsv.2) hR' hs03 hslice
  · intro x hx
    rw [hd]
    refine hs03 x fun h ↦ hx ?_
    rcases h with h | h
    · exact Or.inr (Or.inl (inRange_of_touch hTn h))
    · exact Or.inl h

end

end NativeRustcVmX64.Transcript.NextScalar
