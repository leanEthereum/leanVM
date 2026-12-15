module

public import NativeRustcArm.KeccakF.Spec
public import NativeRustcProverArm.Transcript.Proof.Rodata
public import NativeRustcProverArm.Transcript.Proof.AbsorbNonceInv

/-!
# `transcript_absorb_nonce` on AArch64

**`absorb_nonce_spec`**: rustc's `transcript_absorb_nonce`, placed anywhere in the program, meets
its contract (`AbsorbNoncePre`, `AbsorbNoncePost`) given the contract of `keccak_f`.

- `dispatch_spec`: the prologue (`b0`) saves X19, X20, X29 and X30 in its 32-byte frame and finds
  no grind's challenge waiting; `b1` reads the count. Four waiting scalars are permuted first
  (`b2`, `keccak_f`, then `b3` zeroes the rate and the count); fewer leave the lanes as they are
  (`b4`). Either way `.LAbsorbNonce_4` is reached with room for a scalar (`Mid`).
- `finish_spec`: `b5` writes the nonce and its tag over four lanes and calls `keccak_f`; `b6`
  keeps the challenge of the output in `ground`, zeroes the rate and the count, restores the
  registers and returns.

The bytes left are a state of `nonceBound` by `NativeProver.Transcript.holds_nonceBound`. The end
lemmas `absorb_nonce_confined` and `absorb_nonce_correct` are the contract on the statement's
hypotheses.
-/

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeProver.Transcript

namespace AbsorbNonce

open NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcArm.Sym NativeRustcArm.Hasher
open NativeRustcArm.Hasher.Update (toNat_sub_ofNat)

public section

/-! ## The entry state's bytes -/

/-- The entry state's bytes, as the values a state holds: no challenge, the lanes `L` and the
count `n`. -/
structure Entry (m0 : MachineData) (L : KeccakState) (n : UInt64) : Prop where
  tag : bytesOf m0.dmem (fsAt m0 + BitVec.ofNat 64 0) 8 = wordBytes 0
  lanes : bytesOf m0.dmem (fsAt m0 + BitVec.ofNat 64 32) 200 = lanesBytes L
  count : bytesOf m0.dmem (fsAt m0 + BitVec.ofNat 64 232) 8 = wordBytes n

theorem entry_of {m0 : MachineData} {L : KeccakState} {n : UInt64} {spare : List UInt8}
    (hB : bytesOf m0.dmem (fsAt m0) 240 = groundBytes none spare ++ lanesBytes L ++ wordBytes n)
    (hspare : spare.length = scalarSize) : Entry m0 L n := by
  have hG : (groundBytes none spare).length = 32 := length_groundBytes none hspare
  have hGL : (groundBytes none spare ++ lanesBytes L).length = 232 := by
    rw [List.length_append, hG, length_lanesBytes]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [bytesOf_add _ _ (n := 240) (by omega), hB, groundBytes_none, List.drop_zero,
      List.append_assoc, List.append_assoc, List.take_left' (length_wordBytes 0)]
  · rw [bytesOf_add _ _ (n := 240) (by omega), hB, List.append_assoc, List.drop_left' hG,
      List.take_left' (length_lanesBytes L)]
  · rw [bytesOf_add _ _ (n := 240) (by omega), hB, List.drop_left' hGL,
      List.take_of_length_le (length_wordBytes n).le]

/-- The lanes and the count of a state's bytes are those of every sponge they are a state of. -/
private theorem stateBytes_inj {bytes : List UInt8} {s s' : Sponge} (h : StateBytes bytes s)
    (h' : StateBytes bytes s') :
    duplexInput s = duplexInput s' ∧
      s.pending.length.toUInt64 = s'.pending.length.toUInt64 := by
  obtain ⟨-, spare, hspare, rfl⟩ := h
  obtain ⟨-, spare', hspare', heq⟩ := h'
  have hG := length_groundBytes s.ground hspare
  have hG' := length_groundBytes s'.ground hspare'
  obtain ⟨h1, hC⟩ := List.append_inj heq (by
    rw [List.length_append, List.length_append, hG, hG', length_lanesBytes, length_lanesBytes])
  obtain ⟨-, hL⟩ := List.append_inj h1 (hG.trans hG'.symm)
  rw [lanesBytes_eq_stateBytes, lanesBytes_eq_stateBytes] at hL
  have hL' := congrArg stateOf hL
  rw [stateOf_stateBytes, stateOf_stateBytes] at hL'
  have hC' := congrArg (littleEndianLane · 0) hC
  simp only [littleEndianLane_wordBytes] at hC'
  exact ⟨hL', hC'⟩

/-- A count below four, as a value. -/
private theorem count_cases {n : UInt64} (hn : n.toNat ≤ 4) (h4 : n ≠ 4) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  have h4' : n.toNat ≠ 4 := fun h => h4 (UInt64.toNat_inj.mp h)
  rcases (by omega : n.toNat = 0 ∨ n.toNat = 1 ∨ n.toNat = 2 ∨ n.toNat = 3) with h | h | h | h
  · exact Or.inl (UInt64.toNat_inj.mp h)
  · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
  · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
  · exact Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))

/-! ## The calls of `keccak_f` -/

variable [Host] {k : Nat}

/-- **A call of `keccak_f` on the lanes**: from a `bl keccak_f` with the lanes' address in X0, the
lanes are permuted and what every state keeps is kept. -/
theorem keccak_then
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m1 : MachineData} (hpre : AbsorbNoncePre m0) (hpro : Pro m0 m1) {env : Env} {next : Int64}
    {st : MachineState} (hpc : PcOk env (.call NativeRustcArm.Common.KeccakF.entryLabel) next st)
    (hfr : Fr m0 m1 st.data)
    (hx0 : (st.data.regs.getXReg .X0).toBitVec = fsAt m0 + BitVec.ofNat 64 32) {A : KeccakState}
    (hl : bytesOf st.data.dmem (fsAt m0 + BitVec.ofNat 64 32) 200 = lanesBytes A)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Fr m0 m1 st'.data →
      bytesOf st'.data.dmem (fsAt m0 + BitVec.ofNat 64 32) 200 = lanesBytes (keccakF1600 A) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have g := geo_of hpre
  have hs := g.s
  have hf := g.f
  have hsp : st.data.regs.SP.toBitVec = spAt m0 - 32#64 := hfr.sp
  have hspN : st.data.regs.SP.toNat = (spAt m0).toNat - 32 := by
    show st.data.regs.SP.toBitVec.toNat = _
    rw [hsp]
    exact toNat_sub_ofNat (by omega)
  have hsb : stackBelow st.data 192 = spAt m0 - 224#64 := by
    rw [stackBelow, hsp, sp_sub_sub]
  have hsbN : (spAt m0 - 224#64).toNat = (spAt m0).toNat - 224 := toNat_sub_ofNat g.s
  have hX0 : st.data.regs.X0.toBitVec = fsAt m0 + BitVec.ofNat 64 32 := hx0
  have hX0N : (fsAt m0 + BitVec.ofNat 64 32).toNat = (fsAt m0).toNat + 32 :=
    toNat_add_ofNat' (by omega)
  refine call_then hpc hkf ?pre fun st' hpc' hpost => ?_
  case pre =>
    simp only [KeccakFPre, keccakFStack]
    refine ⟨⟨by rw [hspN]; have := g.al; omega, by rw [hspN]; omega, fun i hi => ?_⟩,
      ⟨fun i hi => ?_, g.nw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
    · rw [show st.data.regs.SP.toBitVec - BitVec.ofNat 64 192 = stackBelow st.data 192 from rfl,
        hsb]
      exact hfr.kept _ (hpre.1.2.2 i (by show i < 224; omega))
    · have hrcl : rcBytes.length = 192 := by
        rw [rcBytes, List.length_flatMap]
        simp only [length_wordBytes]
        rfl
      rw [hrcl] at hi
      rw [rc_same g hpro hfr hi]
      exact hpre.2.1.1 i (by rw [hrcl]; exact hi)
    · show _ + 192 ≤ (stackBelow st.data 192).toNat ∨ (stackBelow st.data 192).toNat + 192 ≤ _
      rw [hsb, hsbN]
      have := g.rs
      omega
    · rw [hX0, add_ofNat_add]
      exact hfr.kept _ (hpre.2.2.2.1 (32 + i) (by omega))
    · show st.data.regs.X0.toBitVec.toNat + 200 ≤ _
      rw [hX0, hX0N]
      omega
    · show st.data.regs.X0.toBitVec.toNat + 200 ≤ (stackBelow st.data 192).toNat ∨
        (stackBelow st.data 192).toNat + 192 ≤ st.data.regs.X0.toBitVec.toNat
      rw [hX0, hX0N, hsb, hsbN]
      have := g.fs
      omega
    · show st.data.regs.X0.toBitVec.toNat + 200 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ st.data.regs.X0.toBitVec.toNat
      rw [hX0, hX0N]
      have := g.fr
      omega
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost
  have hX0' : st.data.regs.X0.toBitVec = _ := hX0
  rw [hX0', hl, keccakF_lanesBytes] at hbytesK
  rw [hX0', show keccakFStack = 192 from rfl, hsb] at hsameK
  refine cont st' hpc' (hfr.update (fun r hr => ?_) hsavedK.2.1
    (fun p hp => hsameK p fun hr => hp ?_) hsavedK.2.2) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hsavedK.1 _ rfl
  · rcases hr with hr | hr
    · rw [inRange_iff (by omega), hX0N] at hr
      exact Or.inl ((inRange_iff hf).mpr (by omega))
    · exact Or.inr hr
  · have := bytesOf_of_bytesAt hbytesK
    rwa [length_lanesBytes] at this

/-! ## The prologue and the count -/

/-- A state the entry's environment describes with the prologue's frame (`Framed`) is one after
the prologue that keeps what every later state does. -/
theorem pro_of {m0 m1 : MachineData} (g : Geo m0) {S : SState}
    (hwf : (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).WF)
    (hm : Match (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]) S m1)
    (hS : Framed S) : Pro m0 m1 ∧ Fr m0 m1 m1 := by
  obtain ⟨hmem, hsp, h19, h20, hregs⟩ := hS
  have hF32 : (spAt m0 - 32#64).toNat = (spAt m0).toNat - 32 :=
    toNat_sub_ofNat (by have := g.s; omega)
  have hbF : (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).base 0 = spAt m0 - 32#64 :=
    Env.base_ofMachine m0 _ _ rfl
  have hbS : (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).base 1 = fsAt m0 :=
    Env.base_ofMachine m0 _ _ rfl
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, ?_, ?_, ?_, fun r hr => ?_, fun _ _ => rfl,
    hm.kept hwf⟩
  · have hle : p.1 + 8 ≤ 32 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h | h <;> rw [h] <;> decide
    exact hm.bytesAt_write (r := 0) (o := p.1) (n := 8) (sz := 32) rfl hle
      (hmem ▸ b0_slots p hp)
  · exact hm.get?_mem0 hwf fun hw => hp ((inRange_iff (by
      rw [hF32]; have := (spAt m0).isLt; omega)).mpr
      (written_hasher (by rw [hmem]; exact b0_mem) hw))
  · rw [hm.regs .X19 _ h19]
    simp only [Sym.eval, hbS]
    simp
  · exact UInt64.toBitVec_inj.mp (hm.regs .X20 _ h20)
  · rw [hm.sp, hsp]
    simp only [Sym.eval, hbF]
    simp
  · exact Match.reg_atom hm (hregs r hr)

/-- **The prologue and the count**: `.LAbsorbNonce_4` is reached with room for a scalar, four
waiting ones permuted first. -/
theorem dispatch_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 : MachineData} (hpre : AbsorbNoncePre m0) {L : KeccakState} {n : UInt64}
    (hent : Entry m0 L n) (hn : n.toNat ≤ 4) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b5Offset) ∧ ∃ m1 A j, j < 4 ∧ Pro m0 m1 ∧
        Mid m0 m1 A j st.data ∧
        nonceInput L n m0.regs.X1 = writeScalar A j (nonceScalar m0) dsPowNonce.toUInt64)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hmapF : Mapped m0.dmem (spAt m0 - 32#64) 32 := fun i hi => by
    have := hpre.1.2.2 (192 + i) (by show 192 + i < 224; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 absorbNonceStackSize +
      BitVec.ofNat 64 (192 + i) = spAt m0 - 32#64 + BitVec.ofNat 64 i from stack_frame] at this
  have hF32 : (spAt m0 - 32#64).toNat = (spAt m0).toNat - 32 := toNat_sub_ofNat (by omega)
  have hwf0 : (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).WF :=
    Env.wf_of ⟨⟨hmapF, by show _ + 32 ≤ _; rw [hF32]; have := (spAt m0).isLt; omega⟩,
      ⟨hpre.2.2.2.1, g.f⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (spAt m0 - 32#64).toNat + 32 ≤ (fsAt m0).toNat ∨
          (fsAt m0).toNat + 240 ≤ (spAt m0 - 32#64).toNat
        rw [hF32]; have := g.fs; omega))
  have hbF : (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).base 0 = spAt m0 - 32#64 :=
    Env.base_ofMachine m0 _ _ rfl
  have hbS : (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).base 1 = fsAt m0 :=
    Env.base_ofMachine m0 _ _ rfl
  have hm0 : Match (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ => by rw [hF32]; have := g.al; omega, rfl, by simp, trivial⟩
      (by
        simp only [Sym.eval, hbF]
        show spAt m0 = spAt m0 - 32#64 + 32#64
        exact (BitVec.sub_add_cancel _ _).symm)
      ⟨by simp only [Sym.eval, hbS]; simp [fsAt]; rfl, trivial⟩ trivial trivial trivial
  -- The tag and the count, as the loads read them.
  have hld0 : (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).load 1 0 8 =
      (0 : UInt64).toBitVec := load_word hbS (N := 240) (by omega) hpre.2.2.2.1 hent.tag
  have hld232 : (Env.ofMachine m0 [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).load 1 232 8 =
      n.toBitVec := load_word hbS (N := 240) (by omega) hpre.2.2.2.1 hent.count
  have hl0 : ∀ {m : MachineData}, SameOutside m0.dmem m.dmem (InRange (spAt m0 - 32#64) 32) →
      bytesOf m.dmem (fsAt m0 + BitVec.ofNat 64 32) 200 = lanesBytes L := fun hsame => by
    rw [← hent.lanes]
    refine bytesOf_congr fun i hi => ?_
    rw [add_ofNat_add]
    exact hsame _ (by
      rw [frame_iff g, toNat_add_ofNat' (by have := g.f; omega)]
      have := g.fs
      omega)
  -- The prologue: no challenge waits.
  refine exec_then (hb0 hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 => ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hld0, Nat.add_assoc, b0_next]
    at hpc1
  rw [ite_neg' (by decide)] at hpc1
  -- The count.
  refine exec_at (hb1 hp) (exec_after run_b0 run_b1) hwf0 hpc1 hm1 fun st2 hm2 hpc2 => ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hld232, Nat.add_assoc, b1_next]
    at hpc2
  by_cases h4 : n = 4
  · -- Four scalars wait: they are permuted, and the rate and the count zeroed.
    subst h4
    rw [ite_neg' (by decide)] at hpc2
    refine exec_at (hb2 hp) (exec_after run_b1 run_b2) hwf0 hpc2 hm2 fun st3 hm3 hpc3 => ?_
    obtain ⟨hpro, hfr3⟩ := pro_of g hwf0 hm3 (after_eq run_b2 ▸ b2_framed)
    have hx3 : (st3.data.regs.getXReg .X0).toBitVec = fsAt m0 + BitVec.ofNat 64 32 := by
      rw [hm3.regs .X0 _ rfl]
      simp only [Sym.eval, hbS]
      rfl
    refine keccak_then hkf hpre hpro hpc3 hfr3 hx3 (hl0 hpro.same) fun st4 hpc4 hfr4 hl4 => ?_
    rw [Nat.add_assoc, b2_next] at hpc4
    have hwf4 : (Env.ofMachine st4.data [(fsAt m0, 240)]).WF :=
      Env.wf_of ⟨⟨fun i hi => hfr4.kept _ (hpre.2.2.2.1 i hi), g.f⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hb4 : (Env.ofMachine st4.data [(fsAt m0, 240)]).base 0 = fsAt m0 :=
      Env.base_ofMachine st4.data _ _ rfl
    have hm4 : Match (Env.ofMachine st4.data [(fsAt m0, 240)]) midS st4.data :=
      match_ofMachine ⟨rfl, by simp, trivial⟩ rfl
        ⟨by simp only [Sym.eval, hb4, hfr4.x19]; simp, trivial⟩ trivial trivial trivial
    refine exec_at (hb3 hp) run_b3 hwf4 hpc4 hm4 fun st5 hm5 hpc5 => ?_
    simp only [PcOk, lbl_4 hp] at hpc5
    have hmem := b3_mem
    rw [after_eq run_b3] at hmem
    have hrate := b3_rate
    rw [after_eq run_b3] at hrate
    have hfr5 : Fr m0 st3.data st5.data := by
      refine hfr4.update (fun r hr => ?_) (Match.sp_eq hm4 hm5 rfl)
        (fun p hp => hm5.get?_mem0 hwf4 fun hw =>
          hp (Or.inl ((inRange_iff g.f).mpr (written_hasher hmem hw)))) (hm5.kept hwf4)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hm4 hm5 rfl rfl
    refine Eventually.done _ ⟨hpc5, st3.data, duplexLanes L, 0, by omega, hpro,
      ⟨hfr5, ?_, rate_zeroed hm5 (r := 0) rfl hrate hl4⟩, ?_⟩
    · rw [hm5.regs .X0 _ rfl]
      rfl
    · rw [nonceInput, absorbLanes, ite_pos' (rfl : (4 : UInt64) = 4)]
      rfl
  · -- Fewer wait: the lanes are as they are.
    have hne : ¬n.toBitVec = BitVec.ofNat 64 4 := fun h => h4 (UInt64.toBitVec_inj.mp h)
    rw [ite_pos' (by simpa using hne), lbl_3 hp] at hpc2
    refine exec_at (hb4 hp) (exec_after run_b1 run_b4) hwf0 hpc2 hm2 fun st3 hm3 hpc3 => ?_
    obtain ⟨hpro, hfr3⟩ := pro_of g hwf0 hm3 (after_eq run_b4 ▸ b4_framed)
    have hc := count_cases hn h4
    have hx : UnOp.apply (.ubfm 62 61) .W64 n.toBitVec = BitVec.ofNat 64 (4 * n.toNat) := by
      rcases hc with rfl | rfl | rfl | rfl <;> decide
    have hlt : (BitVec.ofNat 64 (4 * n.toNat)).ult (BitVec.ofNat 64 22) = true := by
      rcases hc with rfl | rfl | rfl | rfl <;> decide
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hld232, hx, hlt, Nat.add_assoc,
      b4_next] at hpc3
    rw [ite_neg' (by decide)] at hpc3
    refine Eventually.done _ ⟨hpc3, st3.data, L, n.toNat, by
      rcases hc with rfl | rfl | rfl | rfl <;> decide, hpro, ⟨hfr3, ?_, hl0 hpro.same⟩, ?_⟩
    · rw [hm3.regs .X0 _ rfl]
      simp only [Sym.eval, hld232, hx]
    · rw [nonceInput, absorbLanes, ite_neg' h4]
      rfl

/-! ## The nonce absorbed -/

/-- **The nonce absorbed**: from `.LAbsorbNonce_4` the function returns with the challenge of the
permuted lanes in `ground`, their rate zeroed and nothing waiting. -/
theorem finish_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m1 m : MachineData} (hpre : AbsorbNoncePre m0) (hpro : Pro m0 m1) {A : KeccakState}
    {j : Nat} (hj : j < 4) (hmid : Mid m0 m1 A j m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧
        bytesOf st.data.dmem (fsAt m0) 240 =
          groundBytes (some (challengeOf (keccakF1600
              (writeScalar A j (nonceScalar m0) dsPowNonce.toUInt64)))) (List.replicate 24 0) ++
            lanesBytes (zeroRate (keccakF1600
              (writeScalar A j (nonceScalar m0) dsPowNonce.toUInt64))) ++ wordBytes 0 ∧
        SameOutside m0.dmem st.data.dmem (fun p ↦ InRange (fsAt m0) 240 p ∨
          InRange (stackBelow m0 absorbNonceStackSize) absorbNonceStackSize p) ∧
        Saved m0 st.data)
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hf := g.f
  have hfr := hmid.fr
  -- The nonce and its tag, over four lanes.
  have hwf5 : (Env.ofMachine m [(fsAt m0, 240)]).WF :=
    Env.wf_of ⟨⟨fun i hi => hfr.kept _ (hpre.2.2.2.1 i hi), g.f⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hb5 : (Env.ofMachine m [(fsAt m0, 240)]).base 0 = fsAt m0 := Env.base_ofMachine m _ _ rfl
  have hm5 : Match (Env.ofMachine m [(fsAt m0, 240)]) (absS j) m :=
    match_ofMachine ⟨rfl, by simp, trivial⟩ rfl
      ⟨by simp only [Sym.eval, hb5, hfr.x19]; simp, hmid.x0, trivial⟩ trivial trivial trivial
  refine exec_then (AbsorbNonce.hb5 hp) (run_b5 j hj) hwf5 hm5 fun st6 hm6 hpc6 => ?_
  obtain ⟨hr0, hrsp, hrr⟩ := b5_regs j hj
  have hfr6 : Fr m0 m1 st6.data := by
    refine hfr.update (fun r hr => ?_) (Match.sp_eq hm5 hm6 hrsp)
      (fun p hp => hm6.get?_mem0 hwf5 fun hw =>
        hp (Or.inl ((inRange_iff g.f).mpr (written_hasher (b5_mem j hj) hw)))) (hm6.kept hwf5)
    have hr' := hrr r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq hm5 hm6 rfl hr'
  have hx6 : (st6.data.regs.getXReg .X0).toBitVec = fsAt m0 + BitVec.ofNat 64 32 := by
    rw [hm6.regs .X0 _ hr0]
    simp only [Sym.eval, hb5]
    rfl
  have hl6 : bytesOf st6.data.dmem (fsAt m0 + BitVec.ofNat 64 32) 200 =
      lanesBytes (writeScalar A j (nonceScalar m0) dsPowNonce.toUInt64) := by
    have hsrc : (nonceScalar m0).toBytes ++ wordBytes dsPowNonce.toUInt64 =
        Native.Keccak.wordsBytes [m0.regs.X1, 0, 0, 4] := by
      rw [nonceScalar, toBytes_nonce]
      simp [Native.Keccak.wordsBytes, show wordBytes 0 = List.replicate 8 0 from rfl]
      rfl
    have hlen : (Native.Keccak.wordsBytes [m0.regs.X1, 0, 0, 4]).length = 32 := by
      rw [Native.Keccak.Proof.length_wordsBytes]
      rfl
    rw [lanesBytes_writeScalar A hj, hsrc]
    refine ext_getD (by
      rw [length_bytesOf, length_writeAt (by rw [hlen, length_lanesBytes]; show _ ≤ 200; omega),
        length_lanesBytes]) fun i hi => ?_
    rw [length_bytesOf] at hi
    rw [getD_bytesOf _ _ hi, add_ofNat_add, hm6.mem 0 (fsAt m0) 240 rfl (32 + i) (by omega),
      getD_writeAt _ _ _ _ (by rw [hlen, length_lanesBytes]; show _ ≤ 200; omega), hlen]
    unfold memByte
    rw [b5_lanes j hj i hi]
    by_cases h : 32 * j ≤ i ∧ i < 32 * j + 32
    · rw [ite_pos' h, ite_pos' h, Native.Keccak.Proof.getD_wordsBytes,
        ← byteOf_toBitVec _ (Nat.mod_lt _ (by decide))]
      have hq : (i - 32 * j) / 8 < 4 := by omega
      generalize (i - 32 * j) / 8 = q at hq
      have hx20 : (Env.ofMachine m [(fsAt m0, 240)]).regs .X20 = m0.regs.X1.toBitVec :=
        congrArg UInt64.toBitVec hfr.x20
      interval_cases q
      · simp only [nonceWords, List.getD_cons_zero, Option.getD_some, Sym.eval, hx20]
      · rfl
      · rfl
      · rfl
    · rw [ite_neg' h, ite_neg' h, ← hmid.lanes, getD_bytesOf _ _ hi, add_ofNat_add]
      rfl
  -- The permutation.
  refine keccak_then hkf hpre hpro hpc6 hfr6 hx6 hl6 fun st7 hpc7 hfr7 hl7 => ?_
  rw [Nat.add_assoc, b5_next] at hpc7
  generalize keccakF1600 (writeScalar A j (nonceScalar m0) dsPowNonce.toUInt64) = K at hl7 ⊢
  -- The challenge kept, the rate and the count zeroed, the epilogue.
  have hF32 : (spAt m0 - 32#64).toNat = (spAt m0).toNat - 32 := toNat_sub_ofNat (by omega)
  have hmapF : Mapped m0.dmem (spAt m0 - 32#64) 32 := fun i hi => by
    have := hpre.1.2.2 (192 + i) (by show 192 + i < 224; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 absorbNonceStackSize +
      BitVec.ofNat 64 (192 + i) = spAt m0 - 32#64 + BitVec.ofNat 64 i from stack_frame] at this
  have hmapS : Mapped st7.data.dmem (fsAt m0) 240 := fun i hi =>
    hfr7.kept _ (hpre.2.2.2.1 i hi)
  have hwf7 : (Env.ofMachine st7.data [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).WF :=
    Env.wf_of ⟨⟨fun i hi => hfr7.kept _ (hmapF i hi),
        by show _ + 32 ≤ _; rw [hF32]; have := (spAt m0).isLt; omega⟩, ⟨hmapS, g.f⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (spAt m0 - 32#64).toNat + 32 ≤ (fsAt m0).toNat ∨
          (fsAt m0).toNat + 240 ≤ (spAt m0 - 32#64).toNat
        rw [hF32]; have := g.fs; omega))
  have hbF : (Env.ofMachine st7.data [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).base 0 =
      spAt m0 - 32#64 := Env.base_ofMachine st7.data _ _ rfl
  have hbS : (Env.ofMachine st7.data [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).base 1 = fsAt m0 :=
    Env.base_ofMachine st7.data _ _ rfl
  have hm7 : Match (Env.ofMachine st7.data [(spAt m0 - 32#64, 32), (fsAt m0, 240)]) outS
      st7.data :=
    match_ofMachine ⟨rfl, fun _ => by rw [hF32]; have := g.al; omega, rfl, by simp, trivial⟩
      (by rw [hfr7.sp]; simp only [Sym.eval, hbF]; simp)
      ⟨by simp only [Sym.eval, hbS, hfr7.x19]; simp, trivial⟩ trivial trivial trivial
  -- The slots hold the registers at the entry.
  have hframe : ∀ i < 32, st7.data.dmem.get? (spAt m0 - 32#64 + BitVec.ofNat 64 i) =
      m1.dmem.get? (spAt m0 - 32#64 + BitVec.ofNat 64 i) := fun i hi =>
    hfr7.same _ (by
      rw [chg_iff g, toNat_add_ofNat' (by rw [hF32]; have := (spAt m0).isLt; omega), hF32]
      have := g.fs
      omega)
  have hslot : ∀ p ∈ slots,
      (Env.ofMachine st7.data [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).load 0 p.1 8 =
        (m0.regs.getXReg p.2).toBitVec := by
    intro p hpm
    have hle : p.1 + 8 ≤ 32 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h | h <;> rw [h] <;> decide
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
      (by simp) ?_, ofInt_ofBytes_byteOf]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbF, add_ofNat_add, Env.ofMachine_mem0, hframe _ (by omega), ← add_ofNat_add,
      hpro.slots p hpm i (by simp [hi])]
  -- The lanes the challenge is read from.
  have hlane : ∀ i < 25,
      (Env.ofMachine st7.data [(spAt m0 - 32#64, 32), (fsAt m0, 240)]).load 1 (32 + 8 * i) 8 =
        (Keccak.lane K i).toBitVec := fun i hi =>
    load_word hbS (N := 240) (by omega) hmapS (bytesOf_lane hl7 hi)
  refine exec_at (AbsorbNonce.hb6 hp) run_b6 hwf7 hpc7 hm7 fun st hm' hpc' => ?_
  have hmem := b6_mem
  rw [after_eq run_b6] at hmem
  have hground := b6_ground
  rw [after_eq run_b6] at hground
  have hrate := b6_rate
  rw [after_eq run_b6] at hrate
  have hcount := b6_count
  rw [after_eq run_b6] at hcount
  have hreg : ∀ p ∈ slots, st.data.regs.getXReg p.2 = m0.regs.getXReg p.2 := by
    intro p hpm
    apply UInt64.toBitVec_inj.mp
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl
    · rw [hm'.regs .X19 _ rfl]; exact hslot (24, .X19) (by simp [slots])
    · rw [hm'.regs .X20 _ rfl]; exact hslot (16, .X20) (by simp [slots])
    · rw [hm'.regs .X30 _ rfl]; exact hslot (8, .X30) (by simp [slots])
    · rw [hm'.regs .X29 _ rfl]; exact hslot (0, .X29) (by simp [slots])
  have hmem' : ∀ p, ¬((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) →
      st.data.dmem.get? p = st7.data.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf7 fun hw => hp (written_in (r := 1) rfl hmem hw)
  have hX30 : retOf st.data = retOf m0 := by
    unfold retOf
    rw [show st.data.regs.X30 = m0.regs.X30 from hreg (8, .X30) (by simp [slots])]
  -- `ground`: the tag, then the challenge.
  have hG : bytesOf st.data.dmem (fsAt m0) 32 = wordBytes 1 ++ (challengeOf K).toBytes := by
    have hws : wordBytes 1 ++ (challengeOf K).toBytes = Native.Keccak.wordsBytes
        [1, Keccak.lane K 0 ^^^ Keccak.lane K 3, Keccak.lane K 1 ^^^ Keccak.lane K 3,
          Keccak.lane K 2] := by
      rw [toBytes_challengeOf]
      simp [Native.Keccak.wordsBytes]
    rw [hws]
    refine ext_getD (by rw [length_bytesOf, Native.Keccak.Proof.length_wordsBytes]; rfl)
      fun i hi => ?_
    rw [length_bytesOf] at hi
    rw [getD_bytesOf _ _ hi, hm'.mem 1 (fsAt m0) 240 rfl i (by omega),
      Native.Keccak.Proof.getD_wordsBytes, ← byteOf_toBitVec _ (Nat.mod_lt _ (by decide))]
    unfold memByte
    rw [hground i hi]
    have hq : i / 8 < 4 := by omega
    generalize i / 8 = q at hq
    have h0 := hlane 0 (by omega)
    have h1 := hlane 1 (by omega)
    have h2 := hlane 2 (by omega)
    have h3 := hlane 3 (by omega)
    interval_cases q
    · rfl
    · simp only [groundWords, List.getD_cons_succ, List.getD_cons_zero, Option.getD_some,
        Sym.eval, BinOp.apply, low_W64, ext_W64, h0, h3, UInt64.toBitVec_xor]
      rw [BitVec.xor_comm]
    · simp only [groundWords, List.getD_cons_succ, List.getD_cons_zero, Option.getD_some,
        Sym.eval, BinOp.apply, low_W64, ext_W64, h1, h3, UInt64.toBitVec_xor]
    · simp only [groundWords, List.getD_cons_succ, List.getD_cons_zero, Option.getD_some,
        Sym.eval, h2]
  -- The count: nothing waits.
  have hC : bytesOf st.data.dmem (fsAt m0 + BitVec.ofNat 64 232) 8 = wordBytes 0 := by
    refine ext_getD (by rw [length_bytesOf, length_wordBytes]) fun i hi => ?_
    rw [length_bytesOf] at hi
    rw [getD_bytesOf _ _ hi, add_ofNat_add, hm'.mem 1 (fsAt m0) 240 rfl (232 + i) (by omega),
      getD_wordBytes _ hi, ← byteOf_toBitVec _ hi]
    unfold memByte
    rw [hcount i hi]
    rfl
  have hbytes : bytesOf st.data.dmem (fsAt m0) 240 =
      groundBytes (some (challengeOf K)) (List.replicate 24 0) ++ lanesBytes (zeroRate K) ++
        wordBytes 0 := by
    have hsplit : bytesOf st.data.dmem (fsAt m0) 240 = bytesOf st.data.dmem (fsAt m0) 32 ++
        bytesOf st.data.dmem (fsAt m0 + BitVec.ofNat 64 32) 200 ++
        bytesOf st.data.dmem (fsAt m0 + BitVec.ofNat 64 232) 8 :=
      (bytesOf_split _ _ (32 + 200) 8).trans (congrArg (· ++ _) (bytesOf_split _ _ 32 200))
    rw [hsplit, hG, rate_zeroed hm' (r := 1) rfl hrate hl7, hC, groundBytes_some]
  have hs224 : (stackBelow m0 absorbNonceStackSize).toNat = (spAt m0).toNat - 224 :=
    toNat_sub_ofNat (by show 224 ≤ (spAt m0).toNat; omega)
  refine Eventually.done _ ⟨by simpa [PcOk, hX30] using hpc', hbytes, ?_, ?_⟩
  · -- Memory outside the state and the stack.
    intro p hp
    change ¬(InRange (fsAt m0) 240 p ∨ InRange (stackBelow m0 absorbNonceStackSize) 224 p) at hp
    rw [inRange_iff g.f, inRange_iff (by rw [hs224]; have := (spAt m0).isLt; omega), hs224]
      at hp
    rw [hmem' p (by omega), hfr7.same p (by rw [chg_iff g]; omega),
      hpro.same p (by rw [frame_iff g]; omega)]
  · -- The registers kept.
    refine ⟨fun r hr => ?_, ?_, fun p hp => hm'.kept hwf7 p (hfr7.kept p hp)⟩
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hreg (24, .X19) (by simp [slots])
      · exact hreg (16, .X20) (by simp [slots])
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X21 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X22 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X23 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X24 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X25 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X26 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X27 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X28 (by simp))
      · exact hreg (0, .X29) (by simp [slots])
    · apply UInt64.toBitVec_inj.mp
      rw [hm'.sp]
      simp only [Sym.eval, hbF]
      exact BitVec.sub_add_cancel _ _

end

end AbsorbNonce

public section

open NativeRustcArm.Hasher AbsorbNonce

section
variable [Host]

/-- **`transcript_absorb_nonce` meets its contract.** -/
theorem absorb_nonce_spec {k : Nat} (hp : Placed Transcript.AbsorbNonce.code k)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label Transcript.AbsorbNonce.entryLabel) AbsorbNoncePre AbsorbNoncePost := by
  intro m0 hpre
  obtain ⟨s, hsb, hg⟩ := hpre.2.2.1
  obtain ⟨spare, hspare, hholds, hB⟩ := holds_of_stateBytes hsb
  rw [hg] at hB
  have hn : s.pending.length.toUInt64.toNat ≤ 4 := by
    rw [hholds.nPending]
    exact hholds.bound
  rw [lbl_entry hp]
  refine Eventually.bind (dispatch_spec hp hkf hpre (entry_of hB hspare) hn)
    fun st ⟨hpc, m1, A, j, hj, hpro, hmid, hA⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine (finish_spec hp hkf hpre hpro hj hmid).mono fun st ⟨hpc, hbytes, hsame, hsaved⟩ =>
    ⟨hpc, fun s' hs' _ => ?_, hsame, hsaved⟩
  -- The bytes left are a state of every sponge the entry's were a state of.
  obtain ⟨hL, hc⟩ := stateBytes_inj hsb hs'
  obtain ⟨-, -, hholds', -⟩ := holds_of_stateBytes hs'
  have hst := stateBytes_of_holds (holds_nonceBound hholds' m0.regs.X1)
    (spare := List.replicate 24 0) rfl
  rw [← hL, ← hc] at hst
  rw [← hA] at hbytes
  show StateBytes (bytesOf st.data.dmem (fsAt m0) 240) _
  rw [hbytes]
  exact hst

/-- `transcript_absorb_nonce` returns from an entry state that meets the statement's
hypotheses. -/
private theorem absorb_nonce_runs {kAbsorbNonce kKeccakF : Nat}
    (hAbsorbNonce : Placed Transcript.AbsorbNonce.code kAbsorbNonce)
    (hKeccakF : Placed Common.KeccakF.code kKeccakF) {sponge : Sponge} {nonce : UInt64}
    {m : MachineData} (hyps : AbsorbNonceHyps sponge nonce m) : AbsorbNonceRuns sponge nonce m := by
  obtain ⟨bytes, hb, hat⟩ := hyps.holds
  have hbytes : bytesOf m.dmem m.regs.X0.toBitVec 240 = bytes := by
    have := bytesOf_of_bytesAt hat
    rwa [length_stateBytes hb] at this
  have hrc : roundConstsSize = 192 := by
    show rcTable.length = 192
    rw [rcTable_eq]
    decide +kernel
  refine returns_of_spec (absorb_nonce_spec hAbsorbNonce (keccakF_spec hKeccakF))
    ⟨hyps.call.stackOk, rcAt_of_callHyps hyps.call, ⟨sponge, hbytes ▸ hb, hyps.noGround⟩,
      hyps.state.1, hyps.state.2.1, hyps.state.2.2.1, hrc ▸ hyps.state.2.2.2⟩
    fun m' ⟨hst, hsame, hsaved⟩ => ⟨⟨_, ?_, bytesAt_bytesOf fun i hi =>
      hsaved.2.2 _ (hyps.state.1 i hi)⟩, hsame, hsaved⟩
  rw [← hyps.nonce]
  exact hst sponge (hbytes ▸ hb) hyps.noGround

end

/-- `transcript_absorb_nonce` binds a grinding nonce, from an entry state with every byte outside
its regions unmapped. -/
theorem absorb_nonce_confined : AbsorbNonceConfined :=
  fun hAbsorbNonce hKeccakF sponge nonce m hyps =>
    ⟨unmapped_confine m (absorbNonceRegions m),
      absorb_nonce_runs hAbsorbNonce hKeccakF
        { call := callHyps_confine hyps.call (by simp) (by simp)
          state := writableBuf_confine hyps.state (by simp)
          holds := stateAt_confine hyps.holds (by simp)
          noGround := hyps.noGround
          nonce := hyps.nonce }⟩

/-- `transcript_absorb_nonce` binds a grinding nonce: `absorb_nonce_confined` on the whole memory,
by the frame of a restricted run. -/
theorem absorb_nonce_correct : AbsorbNonceCorrect :=
  fun hAbsorbNonce hKeccakF sponge nonce m hyps =>
    returns_of_frame (fun _ _ hsub hq => stateAt_mono hsub hq)
      (absorb_nonce_confined hAbsorbNonce hKeccakF sponge nonce m hyps).2

end

end NativeRustcProverArm.Transcript
