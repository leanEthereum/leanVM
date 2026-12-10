module

public import NativeRustcVmX64.Transcript.BackDigest.Exec
public import NativeRustcVm.Transcript.Bytes
public import NativeRustcVm.Transcript.Update
public import NativeRustcVmX64.Spec.Transcript

/-!
# `TState::back_digest` on x86-64

**`backDigest_spec`**: the `Option<Digest>` at RDI becomes `backDigest`'s digest and the `TState`
at RSI its state. `b0` compares the bytes' count with `31`: at most, `b1` stores the tag `0`.
Otherwise `b2` takes `32` from the count and copies the four words of the last `32` bytes to the
output with the tag `1`. Each block runs from a fresh environment of the state it starts in
(`Transcript.Leaf`).
-/

namespace NativeRustcVmX64.Transcript.BackDigest

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateBackDigest
open NativeRustcVm.Transcript NativeVm.Model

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

variable [Host] {k : Nat}

/-- **`TState::back_digest` meets its contract.** -/
theorem backDigest_spec (hp : Placed code k) (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmX64.Vm.TStateBackDigest.entryLabel) (BackDigestPre a s)
      (BackDigestPost a s) := by
  rintro m0 ⟨hst, hts, ⟨hapT, hapA, -⟩, ⟨hom, hon, hoT, hoA, hoS, -⟩⟩
  set t := reg m0 .rsi with htdef
  set o := reg m0 .rdi with hodef
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, hTA⟩ := hts.footprint
  have hend := hts.proof_end
  have hTn' : t.toNat + 688 ≤ 2 ^ 64 := hTn
  have hon' : o.toNat + 40 ≤ 2 ^ 64 := hon
  have hoT' : o.toNat + 40 ≤ t.toNat ∨ t.toNat + 688 ≤ o.toNat := hoT
  have hR : ∀ q, (NativeRustcVm.InRange o 40 q ∨ NativeRustcVm.InRange t tstateBytes q) →
      ¬ NativeRustcVm.InRange (stackBelow m0 0) (0 + 8) q := by
    have hfnw := frame_noWrap hst le_rfl
    rintro q (hq | hq) h
    · exact not_inRange_of_apart hoS hon hfnw hq h
    · exact not_inRange_of_apart hapT hTn hfnw hq h
  have hwfT : (Env.ofMachine m0 [(t, 688)]).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hTm i hi, hTn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmT : Match (Env.ofMachine m0 [(t, 688)]) tsS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  obtain ⟨q, hq0, hqw, hlw, hqb, hqa⟩ := hts.proof
  rw [off_off] at hlw
  have hlen : s.proof.length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos s.proof.length with h | h
    · omega
    · have := hqa h; have := q.isLt; omega
  have hlen' : (Env.ofMachine m0 [(t, 688)]).load 0 336 8 = s.proof.length.toUInt64.toBitVec :=
    load_ofMachine (o := 336) rfl hlw
  -- `b0`: the bytes' count against `31`.
  unfold NativeRustcVmX64.Vm.TStateBackDigest.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.TStateBackDigest.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwfT nofun hmT
    fun st1 hm1 hpc1 => ?_
  obtain ⟨hk1, hmem1, hax1, hr1⟩ := ok_b0
  have hK1 : Same m0 st1.data :=
    Same.of_block hwfT hmT hm1 hk1 hmem1
      fun r hr ↦ ⟨hr1 r (mem_allRegs r) (by revert hr; revert r; decide), by revert hr; revert r; decide⟩
  have hrax1 : reg st1.data .rax = s.proof.length.toUInt64.toBitVec :=
    (hm1.regs .rax _ hax1).trans hlen'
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
      Env.wf_of ⟨⟨fun i hi ↦ hK1.saved.2 _ (hom i hi), hon⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm : Match (Env.ofMachine st1.data [(o, 40)]) noneS st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨known_ptr rfl hK1.rdi, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of ((infix_take b1 2).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
      run_b1 hwf nofun
      (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b0_next))
      hm fun st' hm' hpc' => ?_
    obtain ⟨hw, hws, hkeeps, hsp⟩ := after_eq run_b1 ▸ none_b1
    have hsame : NativeRustcVm.SameOutside st1.data.dmem st'.data.dmem
        (NativeRustcVm.InRange o 40) := sameOutside_region hwf hm' rfl hws
    have hs0 : NativeRustcVm.SameOutside m0.dmem st'.data.dmem (NativeRustcVm.InRange o 40) :=
      fun x hx ↦ by rw [hsame x hx, hK1.dmem]
    have hout : NativeRustcVm.WordAt st'.data.dmem o 0 := by
      have := wordAt_write hm' (r := 0) (o := 0) rfl (by omega) fun i hi ↦ by
        rw [Nat.zero_add]; exact hw i hi
      rwa [off_zero] at this
    refine ret_done hp ((infix_drop b1 2).trans b1_in_code (by simp [b1])) (by simp [b1])
      (hpc'.trans (congrArg Host.addrOf (by simp [b1, Nat.add_assoc]))) ok_ret.2.1
      ok_ret.2.2.2.2.1 ok_ret.2.2.2.2.2 hst
      (hK1.saved.trans (Match.saved hm hm' hwf rfl hkeeps))
      ((hm'.regs .rsp _ hsp).trans hK1.rsp)
      (ret_kept hst hs0 fun x hx ↦ hR x (Or.inl hx)) fun d hd hsv ↦ ?_
    refine ⟨?_, ?_, ?_, hsv⟩
    · rw [hr, hd]; exact hout
    · rw [hr]; intro x s' h; cases h
    · intro x hx
      rw [hd]
      exact hs0 x fun h ↦ hx (Or.inl h)
  simp only [hl, decide_true, ↓reduceIte] at hpc1
  -- `b2`: the last 32 bytes.
  have hpos : 0 < s.proof.length := by omega
  obtain ⟨hqa1, hqa2⟩ := hqa hpos
  set L := s.proof.length with hL
  have hoA' : o.toNat + 40 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ o.toNat := hoA
  have hTA' : t.toNat + 688 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ t.toNat := hTA
  set e := off q (L - 32) with he
  have he' : e.toNat = q.toNat + (L - 32) := toNat_off (by omega)
  have hwf2 : (Env.ofMachine st1.data [(t, 688), (o, 40), (e, 32)]).WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ ?_, hTn⟩, ⟨fun i hi ↦ ?_, hon⟩, ⟨fun i hi ↦ ?_, ?_⟩, trivial⟩ ?_
    · show (st1.data.dmem.get? _).isSome
      rw [hK1.dmem]; exact hTm i hi
    · show (st1.data.dmem.get? _).isSome
      rw [hK1.dmem]; exact hom i hi
    · show (st1.data.dmem.get? (e + BitVec.ofNat 64 i)).isSome
      rw [hK1.dmem, he, off_add, hqb (L - 32 + i) (by omega)]; rfl
    · show e.toNat + 32 ≤ 2 ^ 64
      omega
    · refine List.Pairwise.cons (fun x hx ↦ ?_)
        (List.Pairwise.cons (fun x hx ↦ ?_) (List.pairwise_singleton _ _))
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
  have hlq : (Env.ofMachine st1.data [(t, 688), (o, 40), (e, 32)]).load 0 328 8 = q :=
    load_ofMachine (o := 328) rfl (by rw [hK1.dmem]; exact hqw)
  have hm2 : Match (Env.ofMachine st1.data [(t, 688), (o, 40), (e, 32)]) bodyS st1.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨known_ptr rfl hK1.rsi, known_ptr rfl hK1.rdi, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show (Sym.bin .add .W64 (.load 0 328 8) (.reg .rax)).eval
        (Env.ofMachine st1.data [(t, 688), (o, 40), (e, 32)]) =
      (Env.ofMachine st1.data [(t, 688), (o, 40), (e, 32)]).base 2 + BitVec.ofInt 64 32
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hlq]
    rw [show (Env.ofMachine st1.data [(t, 688), (o, 40), (e, 32)]).base 2 = e from rfl,
      show st1.data.regs.get64 .rax = _ from hrax1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, he',
      show L.toUInt64.toBitVec.toNat = L by rw [UInt64.toNat_toBitVec, toNat_toUInt64 hlen]]
    simp only [BitVec.toNat_ofInt, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
    omega
  refine exec_at (infix_of ((infix_take b2 14).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    run_b2 hwf2 nofun (hpc1.trans (hp.label NativeRustcVmX64.Vm.TStateBackDigest.label_3_at)) hm2
    fun st3 hm3 hpc3 => ?_
  obtain ⟨hw336, hwt, hww, hws, hkeeps, hsp⟩ := after_eq run_b2 ▸ body_b2
  have hs3 : NativeRustcVm.SameOutside st1.data.dmem st3.data.dmem (fun x ↦
      Touch t 688 (fun j ↦ 336 ≤ j ∧ j < 344) x ∨ Touch o 40 (fun _ ↦ True) x) :=
    sameOutside_W2 hwf2 hm3 (r := 0) (r' := 1) rfl rfl fun w hw ↦ by
      rcases hws w hw with ⟨hr, h1, h2⟩ | ⟨hr, h⟩
      · exact Or.inl ⟨hr, by omega, fun _ _ _ ↦ by omega⟩
      · exact Or.inr ⟨hr, h, fun _ _ _ ↦ trivial⟩
  have hs03 : NativeRustcVm.SameOutside m0.dmem st3.data.dmem (fun x ↦
      Touch t tstateBytes (fun j ↦ 328 ≤ j ∧ j < 344) x ∨ NativeRustcVm.InRange o 40 x) :=
    fun x hx ↦ by
      rw [hs3 x fun h ↦ hx (by
        rcases h with ⟨j, hj, hj', rfl⟩ | h
        · exact Or.inl ⟨j, hj, ⟨by omega, hj'.2⟩, rfl⟩
        · exact Or.inr (inRange_of_touch hon h)), hK1.dmem]
  -- The words read and written.
  have hd := bytesAt_drop hqb (L - 32)
  have hdl : (s.proof.drop (L - 32)).length = 32 := by rw [List.length_drop]; omega
  have hword : ∀ i < 4, (Env.ofMachine st1.data [(t, 688), (o, 40), (e, 32)]).load 2 (8 * i) 8 =
      (wordAt (s.proof.drop (L - 32)) (8 * i)).toBitVec := fun i hi ↦
    load_ofMachine (o := 8 * i) rfl (by rw [hK1.dmem]; exact wordAt_of_bytesAt hd (by omega))
  have hout : OptDigestAt st3.data.dmem o (some #v[wordAt (s.proof.drop (L - 32)) 0,
      wordAt (s.proof.drop (L - 32)) 8, wordAt (s.proof.drop (L - 32)) 16,
      wordAt (s.proof.drop (L - 32)) 24]) := by
    refine ⟨?_, ?_⟩
    · have := wordAt_write hm3 (r := 1) (o := 0) rfl (by omega) fun i hi ↦ by
        rw [Nat.zero_add]; exact hwt i hi
      rwa [off_zero] at this
    · rw [wordsAt_iff]
      intro i hi
      have hi4 : i < 4 := by simpa using hi
      have := wordAt_write hm3 (r := 1) (o := 8 + 8 * i) rfl (by omega) (hww i hi4)
      rw [Sym.eval, hword i hi4] at this
      rw [off_off]
      convert this using 2
      interval_cases i <;> rfl
  have hl' : NativeRustcVm.WordAt st3.data.dmem (off (off t 328) 8)
      (s.proof.take (L - 32)).length.toUInt64 := by
    have := wordAt_write hm3 (r := 0) (o := 336) rfl (by omega) hw336
    rw [off_off]
    have e2 : (Sym.bin .add .W64 (.reg .rax) (.lit 18446744073709551584)).eval
        (Env.ofMachine st1.data [(t, 688), (o, 40), (e, 32)]) =
        BitVec.ofNat 64 (s.proof.take (L - 32)).length := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      rw [show st1.data.regs.get64 .rax = _ from hrax1, List.length_take]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, UInt64.toNat_toBitVec,
        toNat_toUInt64 hlen, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega
    rw [e2] at this
    exact this
  have hslice : SliceAt st3.data.dmem (off t 328) a (s.proof.take (L - 32)) := by
    have hA : Agree st1.data.dmem st3.data.dmem t 688 (fun j ↦ 336 ≤ j ∧ j < 344) :=
      agree_of_sameOutside hTn (fun x hx h' ↦
        not_inRange_of_apart hoT hon hTn (inRange_of_touch hon hx) h') hs3
    have hq' : NativeRustcVm.WordAt st3.data.dmem (off t 328) (UInt64.ofBitVec q) :=
      wordAt_agree hA (o := 328) (by omega) (fun i hi h ↦ by omega)
        (by rw [hK1.dmem]; exact hqw)
    refine ⟨q, hq0, hq', hl', ?_, fun hp ↦ ?_⟩
    · have ht := bytesAt_take hqb (L - 32)
      intro i hi
      rw [hs03 _ fun h ↦ ?_]
      · exact ht i hi
      · rw [List.length_take] at hi
        have hin : NativeRustcVm.InRange a.addr a.size (q + BitVec.ofNat 64 i) := by
          rw [show q + BitVec.ofNat 64 i = off q i from rfl, inRange_iff' hAn, toNat_off (by omega)]
          omega
        rcases h with h | h
        · exact not_inRange_of_apart hTA hTn hAn (inRange_of_touch hTn h) hin
        · exact not_inRange_of_apart hoA hon hAn h hin
    · rw [List.length_take] at hp ⊢
      omega
  refine ret_done hp ((infix_drop b2 14).trans b2_in_code (by simp [b2])) (by simp [b2])
    (hpc3.trans (congrArg Host.addrOf (by simp [b2, Nat.add_assoc]))) ok_ret.1
    ok_ret.2.2.1 ok_ret.2.2.2.1 hst
    (hK1.saved.trans (Match.saved hm2 hm3 hwf2 rfl hkeeps))
    ((hm3.regs .rsp _ hsp).trans hK1.rsp)
    (ret_kept hst hs03 fun x hx ↦ hR x (by
      rcases hx with h | h
      · exact Or.inr (inRange_of_touch hTn h)
      · exact Or.inl h)) fun d hd' hsv ↦ ?_
  have hR' : ∀ x, NativeRustcVm.InRange o 40 x →
      ¬ NativeRustcVm.InRange t tstateBytes x ∧ ¬ NativeRustcVm.InRange a.addr a.size x :=
    fun x hx ↦ ⟨fun h ↦ not_inRange_of_apart hoT hon hTn hx h,
      fun h ↦ not_inRange_of_apart hoA hon hAn hx h⟩
  refine ⟨?_, ?_, ?_, hsv⟩
  · rw [run_ok hl, hd']; exact hout
  · rw [run_ok hl]
    intro x s' h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [hd']
    exact hts.with_proof (hd' ▸ hsv.2) hR' hs03 hslice
  · intro x hx
    rw [hd']
    refine hs03 x fun h ↦ hx ?_
    rcases h with h | h
    · exact Or.inr (Or.inl (inRange_of_touch hTn h))
    · exact Or.inl h

end

end NativeRustcVmX64.Transcript.BackDigest
