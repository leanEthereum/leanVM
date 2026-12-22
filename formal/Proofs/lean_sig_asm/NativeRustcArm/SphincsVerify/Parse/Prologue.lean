module

public import NativeRustcArm.SphincsVerify.Parse.Turn
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify.Part0

/-!
# The parse's prologue: `b0`

`b0` saves X29, X30, X28, ..., X19 at `SP₀ - 96`, probes the pages of the frame, copies `pk` to
`72` but its bytes `16 .. 20`, stores the message pointer at `64` and sets the openings' loop up
(`b0A`, with the key as region 1), copies `R` to `6888` and stores `pk`'s bytes `16 .. 20`, loaded
in `b0A` (`b0B`, with the raw signature as region 1): `AtOpen 0` at `b1`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

open NativeRustcArm.Sphincs.SphincsVerify

@[expose] public section

/-- `b0`'s first 35 directives: save, probe, allocate, copy `pk`, store the message pointer, set
registers. -/
def b0A : List Directive := b0.take 35

/-- `b0`'s other directives: copy `R`, store `pk`'s bytes `16 .. 20`. -/
def b0B : List Directive := b0.drop 35

/-- At the entry: the frame, SP its top, `pk` at region 1. -/
def entryS : SState := init [(16960, true), (40, false)] (.ptr 0 16960) [(.X0, .ptr 1 0)]

/-- At `b0B`: the frame, `R` at region 1. -/
def b0bS : SState := init [(16960, true), (6772, false)] (.ptr 0 0)
  [(.X29, .ptr 0 16864), (.X2, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0A := exec b0A entryS
sym_block run_b0B := exec b0B b0bS

public section

variable (r : Run)

theorem ofInt_ofNat (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  simp

theorem infix_take {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k) :
    (l.take n).IsInfixAt m k := by
  obtain ⟨t, ht⟩ := h
  refine ⟨l.drop n ++ t, ?_⟩
  rw [← List.append_assoc, List.take_append_drop, ht]

theorem infix_drop {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k) (hn : n ≤ l.length) :
    (l.drop n).IsInfixAt m (k + n) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length hn]

/-- **The frame and an input buffer** make a well-formed environment, before SP is the base. -/
theorem envG_wf0 [Labels] (hpre : r.Pre) {m : MachineData} (hK : Kept r.m0.dmem m.dmem) {p : BitVec 64}
    {n : Nat} (hmap : Mapped m.dmem p n) (hnw : NoWrap p n)
    (hA : Apart p n (stackBelow r.m0 sphincsStack) sphincsStack) : (r.envG m [(p, n)]).WF := by
  have h := frame_mapped0 r hpre hK (a := 0) (n := 16960) (by native_decide)
  rw [Run.off_zero] at h
  refine Env.wf_of ⟨h, ⟨hmap, hnw⟩, trivial⟩ ?_
  refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at he
  subst he
  have := r.apart_off_ext hpre (a := 0) (n := 16960) (by native_decide) hA
  rwa [Run.off_zero] at this

/-- Frame bytes are in the stack area. -/
theorem inRange_area [Labels] (hpre : r.Pre) {a n : Nat} (ha : a + n ≤ 16960) {p : BitVec 64}
    (h : InRange (r.off a) n p) : r.StackArea p := by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have ho := r.off_toNat hpre (a := a) (by omega)
  rw [Sym.inRange_iff (by rw [ho]; omega), ho] at h
  rw [r.stackArea_iff hpre]
  omega

variable [NativeRustcArm.Host]

/-- **`b0`**: the saved registers, the key, the message pointer's word and `R` copied, the loop's
registers set. -/
theorem b0_spec (hp : Placed code r.k) (hpre : r.Pre) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b1Offset ∧ r.AtOpen 0 st.data) ⟨r.m0, r.pc b0Offset⟩ := by
  have hka : b0A.IsInfixAt NativeRustcArm.Host.prog (r.k + b0Offset) :=
    (infix_take b0_in_code).trans hp.1 (by native_decide)
  obtain ⟨hpk, hpkw, hpkA⟩ := r.pre_pk hpre
  have hpm : Mapped r.m0.dmem r.pkPtr 40 := fun i hi ↦ by
    rw [hpk i (by rw [r.hpk]; exact hi)]; rfl
  have hwfa := envG_wf0 r hpre (Kept.refl _) hpm hpkw hpkA
  have hma : Match (r.envG r.m0 [(r.pkPtr, 40)]) entryS r.m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, ⟨rfl, fun h ↦ absurd h (by native_decide), trivial⟩⟩
      (by
        show _ = r.base + BitVec.ofInt 64 (16960 : Nat)
        rw [ofInt_ofNat]
        simp [Run.base, frameSize])
      ⟨by show (r.m0.regs.getXReg .X0).toBitVec = r.pkPtr + BitVec.ofInt 64 0; simp [Run.pkPtr]; rfl,
        trivial⟩ trivial trivial trivial
  refine exec_then hka run_b0A hwfa hma fun st1 hm1 hpc1 ↦ ?_
  have hb0 : (r.envG r.m0 [(r.pkPtr, 40)]).regions[0]? = some (r.base, 16960) := rfl
  have hout1 := sameOutside_hull hm1 hwfa hb0 (lo := 64) (hi := 16960) (by native_decide) (by native_decide)
  change SameOutside r.m0.dmem st1.data.dmem (InRange (r.off 64) (16960 - 64)) at hout1
  have hsv : BytesAt st1.data.dmem (r.off 16864) (savedBytes r.m0) := by
    refine bytesAt_words _ fun i hi ↦ ?_
    simp only [List.length_map, List.length_cons, List.length_nil] at hi
    rw [Run.off_add]
    interval_cases i
    · exact bytesAt_reg (x := .X29) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X30) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X28) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X27) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X26) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X25) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X24) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X23) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X22) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X21) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X20) hm1 hb0 (by native_decide) rfl
    · exact bytesAt_reg (x := .X19) hm1 hb0 (by native_decide) rfl
  have hF1 : r.Frame st1.data := by
    refine ⟨?_, ?_, hsv, hout1.mono fun p hp ↦ inRange_area r hpre (by native_decide) hp,
      hm1.kept hwfa⟩
    · exact hm1.sp.trans ((Run.eval_ptr0G r (m := r.m0) (rs := [(r.pkPtr, 40)]) 0).trans (Run.off_zero r))
    · exact (hm1.regs .X29 _ rfl).trans (Run.eval_ptr0G r 16864)
  have hpkLo : BytesAt st1.data.dmem (r.off 72) (r.pkBytes.take 16) := by
    have := copy hm1 hb0 (o := 72) (r' := 1) (o' := 0) (n := 16) (by native_decide) (by native_decide)
      (bs := r.pkBytes.take 16) (by simp [r.hpk]) (by
        show BytesAt r.m0.dmem (r.pkPtr + BitVec.ofNat 64 0) _
        rw [add_ofNat_zero]
        exact bytesAt_take hpk 16)
    exact this
  have hpkHi : BytesAt st1.data.dmem (r.off 92) (r.pkBytes.drop 20) := by
    have := copy hm1 hb0 (o := 92) (r' := 1) (o' := 20) (n := 20) (by native_decide) (by native_decide)
      (bs := r.pkBytes.drop 20) (by simp [r.hpk]) (by
        show BytesAt r.m0.dmem (r.pkPtr + BitVec.ofNat 64 20) _
        have := bytesAt_slice hpk 20 20 (by rw [r.hpk])
        rwa [List.take_of_length_le (by simp [r.hpk])] at this)
    exact this
  have hmsg : BytesAt st1.data.dmem (r.off 64) (wordBytes (UInt64.ofBitVec r.msgPtr)) := by
    have := bytesAt_reg hm1 hb0 (o := 64) (by native_decide) (x := .X1) (by native_decide)
    have e : (r.envG r.m0 [(r.pkPtr, 40)]).regs .X1 = r.msgPtr := rfl
    rwa [e] at this
  have g19 : (st1.data.regs.getXReg .X19).toBitVec = r.off 16056 :=
    (hm1.regs .X19 _ rfl).trans (Run.eval_ptr0G r 16056)
  have g20 : (st1.data.regs.getXReg .X20).toBitVec = r.sigPtr := hm1.regs .X20 _ rfl
  have g21 : (st1.data.regs.getXReg .X21).toBitVec = r.off 112 :=
    (hm1.regs .X21 _ rfl).trans (Run.eval_ptr0G r 112)
  have g22 : (st1.data.regs.getXReg .X22).toBitVec = r.sigPtr + BitVec.ofNat 64 (120 + 220 * 0) := by
    have e := hm1.regs .X22 _ rfl
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at e
    rw [e]
    rfl
  have g23 : (st1.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (220 * (0 + 1)) :=
    hm1.regs .X23 _ rfl
  have g24 : (st1.data.regs.getXReg .X24).toBitVec = r.off 7512 :=
    (hm1.regs .X24 _ rfl).trans (Run.eval_ptr0G r 7512)
  have g10 : (st1.data.regs.getXReg .X10).toBitVec = (r.envG r.m0 [(r.pkPtr, 40)]).load 1 16 4 :=
    hm1.regs .X10 _ rfl
  have g2 : (st1.data.regs.getXReg .X2).toBitVec = r.sigPtr := hm1.regs .X2 _ rfl
  -- part B
  have hkb : b0B.IsInfixAt NativeRustcArm.Host.prog (r.k + (b0Offset + 35)) := by
    have := (infix_drop b0_in_code (n := 35) (by native_decide)).trans hp.1 (by native_decide)
    rwa [← Nat.add_assoc] at this
  have hsigB : BytesAt st1.data.dmem r.sigPtr r.sigBytes := r.sig_bytesAt hpre hF1
  obtain ⟨hsm, hsw⟩ := r.sig_mapped hpre hF1
  have hwfb : (r.envG st1.data [(r.sigPtr, 6772)]).WF :=
    r.envG_wf hpre hF1 hsm hsw (r.pre_sig hpre).2.2
  have hmb : Match (r.envG st1.data [(r.sigPtr, 6772)]) b0bS st1.data :=
    r.match_frameG hpre hF1 (known := [(.X29, .ptr 0 16864), (.X2, .ptr 1 0)])
      ⟨hF1.2.1.trans (Run.eval_ptr0G r 16864).symm, by
        show _ = Sym.eval _ (.ptr 1 (0 : Nat))
        rw [Run.eval_ptr1G, g2]; simp, trivial⟩
      trivial trivial trivial
  have hpc1' : st1.pc = NativeRustcArm.Host.addrOf (r.k + (b0Offset + 35)) := by
    rw [show st1.pc = _ from hpc1, Nat.add_assoc]; rfl
  refine exec_at hkb run_b0B hwfb hpc1' hmb fun st2 hm2 hpc2 ↦ ?_
  have hb0B : (r.envG st1.data [(r.sigPtr, 6772)]).regions[0]? = some (r.base, 16960) := rfl
  have hF2 : r.Frame st2.data :=
    Run.Frame.of_matchG r hpre hF1 hm2 hwfb (by native_decide) (by native_decide) (by native_decide)
  have hR : BytesAt st2.data.dmem (r.off 6888) r.sig.randomizer := by
    have := copy hm2 hb0B (o := 6888) (r' := 1) (o' := 0) (n := 20) (by native_decide) (by native_decide)
      (bs := r.sig.randomizer) r.length_randomizer (by
        show BytesAt st1.data.dmem (r.sigPtr + BitVec.ofNat 64 0) _
        rw [add_ofNat_zero]
        exact bytesAt_take hsigB 20)
    exact this
  have hpkMid : BytesAt st2.data.dmem (r.off 88) ((r.pkBytes.drop 16).take 4) := by
    have h := hm2.bytesAt_write hb0B (o := 88) (n := 4) (by native_decide) (v := .reg .X10)
      (by native_decide)
    have e : (Sym.reg .X10).eval (r.envG st1.data [(r.sigPtr, 6772)]) =
        (r.envG r.m0 [(r.pkPtr, 40)]).load 1 16 4 := g10
    rw [e, Run.bytes_load1 r (bytesAt_slice hpk 16 4 (by rw [r.hpk]; native_decide)) (by simp [r.hpk]) (by native_decide)] at h
    exact h
  have kLo := r.bytesAt_keptG hpre hm2 hwfb (o := 72) (bs := r.pkBytes.take 16) (by simp [r.hpk])
    hpkLo (by native_decide) (by simp [r.hpk]; native_decide)
  have kHi := r.bytesAt_keptG hpre hm2 hwfb (o := 92) (bs := r.pkBytes.drop 20) (by simp [r.hpk])
    hpkHi (by native_decide) (by simp [r.hpk]; native_decide)
  have kMsg := r.bytesAt_keptG hpre hm2 hwfb (o := 64) (bs := wordBytes (UInt64.ofBitVec r.msgPtr))
    (by simp [length_wordBytes]) hmsg (by native_decide) (by simp [length_wordBytes]; native_decide)
  have kA : BytesAt st2.data.dmem (r.off 72) r.pkBytes := by
    have h1 := bytesAt_cat (r := r) (o := 72) (n := 16) (by simp [r.hpk]) kLo hpkMid
    have h2 := bytesAt_cat (r := r) (o := 72) (n := 20) (by simp [r.hpk]) h1 kHi
    have e : r.pkBytes.take 16 ++ (r.pkBytes.drop 16).take 4 ++ r.pkBytes.drop 20 = r.pkBytes := by
      rw [← List.take_add]
      exact List.take_append_drop 20 r.pkBytes
    rwa [e] at h2
  have hpc' : st2.pc = r.pc b1Offset := by
    have h := hpc2
    simp only [PcOk] at h
    rw [h]
    have e : r.k + (b0Offset + 35) + b0B.length = r.k + b1Offset := by
      have h1 : b0Offset = 0 := rfl
      have h2 : b1Offset = 41 := rfl
      have h3 : b0.length = 41 := rfl
      simp only [b0B, List.length_drop, h1, h2, h3]
    rw [e]; rfl
  refine .done _ ⟨hpc', hF2, ⟨kA, kMsg, hR, fun i hi ↦ by simp [Run.openPre] at hi⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hm2.regs .X19 _ rfl).trans g19
  · exact (hm2.regs .X20 _ rfl).trans g20
  · exact (hm2.regs .X21 _ rfl).trans g21
  · exact (hm2.regs .X22 _ rfl).trans g22
  · exact (hm2.regs .X23 _ rfl).trans g23
  · exact (hm2.regs .X24 _ rfl).trans g24

end

end Parse

end NativeRustcArm.SphincsVerifyProof
