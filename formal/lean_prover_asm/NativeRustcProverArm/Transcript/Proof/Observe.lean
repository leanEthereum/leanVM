module

public import NativeRustcArm.Code.Common.KeccakF.Names
public import NativeRustcArm.KeccakF.Spec
public import NativeRustcProverArm.Transcript.Proof.Frame
public import NativeRustcProverArm.Transcript.Proof.ObserveInv

/-!
# `transcript_observe` on AArch64

**`observe_spec`**: rustc's `transcript_observe`, placed anywhere in the program, meets its
contract (`ObservePre`, `ObservePost`) given the contract of `keccak_f`. The prologue (`b0`) saves
the registers it uses in its 48-byte frame and tests the tag of `ground`; `b1` loads the scalar's
limbs and tests the count. With four scalars waiting, `b2` calls `keccak_f` on the lanes and `b3`
zeroes the rate and the count; else `b4` bounds the lane of the write. The tail (`b5`,
`tail_spec`) writes the limbs, the tag and the count, restores the registers and returns.

**`observe_confined`** and **`observe_correct`**: the end statements of
`ProverAsm.Statement.Transcript.Arm`, from `observe_spec` by the frame of a call.
-/

namespace NativeRustcProverArm.Transcript

namespace Observe

open NativeRustc NativeRustc.Keccak NativeRustcArm NativeRustcArm.Sym NativeRustcArm.Hasher
open LeanVM.Protocol.KeccakHash ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm

public section

/-- The value Kraken loads from a word's bytes. -/
private theorem ofBytes_wordBytes (w : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (wordBytes w)) = w.toBitVec := by
  rw [← ofInt_ofBytes_byteOf w.toBitVec, ← wordBytes_ofBitVec]

/-- A byte of a word's bytes. -/
private theorem getD_wordBytes (w : UInt64) {t : Nat} (ht : t < 8) :
    (wordBytes w).getD t 0 = byteOf w.toBitVec t := by
  rw [show wordBytes w = (List.range 8).map (byteOf w.toBitVec) from wordBytes_ofBitVec w.toBitVec]
  simp [List.getD_eq_getElem?_getD, ht]

/-- The environment's word at `off` in a region based at `a`, when its bytes are `w`'s. -/
private theorem load_word (env : Env) {r off N : Nat} {a : BitVec 64} {w : UInt64} (hb : env.base r = a)
    (hN : off + 8 ≤ N) (hmap : Mapped env.mem0 a N)
    (h : ((bytesOf env.mem0 a N).drop off).take 8 = wordBytes w) :
    env.load r off 8 = w.toBitVec := by
  rw [load_eq_bytesOf env hb hN hmap, h, ofBytes_wordBytes]

/-- A byte of two lists. -/
private theorem getD_append (l l' : List UInt8) (i : Nat) :
    (l ++ l').getD i 0 = if i < l.length then l.getD i 0 else l'.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

variable [Host] {k : Nat}

/-- **The tail**: from `.LObserve_4` with `c` scalars waiting, the limbs, the tag and the count
are written, and the call returns. -/
theorem tail_spec (hp : Placed code k) {m0 m : MachineData} (hpre : ObservePre m0) {c : Nat}
    {H : List UInt8} (ht : Tail m0 c H m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ stateOf m0 st.data = tailBytes H (scalarOf m0) c ∧
        SameOutside m0.dmem st.data.dmem (Chg m0) ∧ Saved m0 st.data)
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have g := geo_of hpre
  have hF48 : (spAt m0 - 48#64).toNat = (spAt m0).toNat - 48 := toNat_sp_sub g (by decide)
  have hs := g.s
  have hlenH : H.length = 240 := by rw [← ht.bytes]; exact length_bytesOf ..
  have hlenX : (scalarOf m0).length = 24 := length_bytesOf ..
  have hmapF : Mapped m.dmem (spAt m0 - 48#64) 48 := fun i hi => ht.kept _ (mapped_frame hpre i hi)
  have hmapS : Mapped m.dmem (fsAt m0) 240 := fun i hi => ht.kept _ (hpre.2.2.2.1 i hi)
  have hwf : (Env.ofMachine m [(spAt m0 - 48#64, 48), (fsAt m0, 240)]).WF :=
    Env.wf_of ⟨⟨hmapF, by show _ + 48 ≤ _; rw [hF48]; have := (spAt m0).isLt; omega⟩,
      ⟨hmapS, g.f⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (spAt m0 - 48#64).toNat + 48 ≤ (fsAt m0).toNat ∨
          (fsAt m0).toNat + 240 ≤ (spAt m0 - 48#64).toNat
        rw [hF48]; have := g.fs; omega))
  have hbF : (Env.ofMachine m [(spAt m0 - 48#64, 48), (fsAt m0, 240)]).base 0 = spAt m0 - 48#64 :=
    Env.base_ofMachine m _ _ rfl
  have hbS : (Env.ofMachine m [(spAt m0 - 48#64, 48), (fsAt m0, 240)]).base 1 = fsAt m0 :=
    Env.base_ofMachine m _ _ rfl
  have hm : Match (Env.ofMachine m [(spAt m0 - 48#64, 48), (fsAt m0, 240)]) (tailS c) m :=
    match_ofMachine ⟨rfl, fun _ => by rw [hF48]; have := g.al; omega, rfl, by simp, trivial⟩
      (by simp only [Sym.eval, hbF]; rw [ht.sp]; simp)
      ⟨by simp only [Sym.eval, hbS]; rw [ht.x19]; simp, by simp only [Sym.eval]; exact ht.x0,
        trivial⟩ trivial trivial trivial
  refine exec_then (hb5 hp) (run_b5 c ht.lt) hwf hm fun st hm' hpc' => ?_
  -- The slots hold the registers at the entry.
  have hslot : ∀ p ∈ slots, (Env.ofMachine m [(spAt m0 - 48#64, 48), (fsAt m0, 240)]).load 0 p.1 8 =
      (m0.regs.getXReg p.2).toBitVec := by
    intro p hpm
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
      (by simp) ?_, ofInt_ofBytes_byteOf]
    rw [hbF, Env.ofMachine_mem0]
    exact ht.frame p hpm
  have hreg : ∀ p ∈ slots, st.data.regs.getXReg p.2 = m0.regs.getXReg p.2 := by
    intro p hpm
    apply UInt64.toBitVec_inj.mp
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hm'.regs .X19 _ rfl]; exact hslot (40, .X19) (by simp [slots])
    · rw [hm'.regs .X20 _ rfl]; exact hslot (32, .X20) (by simp [slots])
    · rw [hm'.regs .X21 _ rfl]; exact hslot (24, .X21) (by simp [slots])
    · rw [hm'.regs .X22 _ rfl]; exact hslot (16, .X22) (by simp [slots])
    · rw [hm'.regs .X30 _ rfl]; exact hslot (8, .X30) (by simp [slots])
    · rw [hm'.regs .X29 _ rfl]; exact hslot (0, .X29) (by simp [slots])
  have hsp' : st.data.regs.SP = m0.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    rw [hm'.sp]
    show (Sym.ptr 0 48).eval _ = _
    simp only [Sym.eval, hbF]
    exact BitVec.sub_add_cancel _ _
  have hX30 : retOf st.data = retOf m0 := by
    unfold retOf
    rw [show st.data.regs.X30 = m0.regs.X30 from hreg (8, .X30) (by simp [slots])]
  -- The state's bytes.
  have hcnt : (Env.ofMachine m [(spAt m0 - 48#64, 48), (fsAt m0, 240)]).load 1 232 8 =
      BitVec.ofNat 64 c :=
    load_word _ hbS (N := 240) (by decide) hmapS (w := c.toUInt64) (by
      rw [Env.ofMachine_mem0, show bytesOf m.dmem (fsAt m0) 240 = H from ht.bytes,
        List.take_of_length_le (by rw [List.length_drop, hlenH]), ht.count])
  have hsrc : (scalarOf m0 ++ wordBytes 1).length = 32 := by
    rw [List.length_append, hlenX, length_wordBytes]
  have hlenW : (writeAt H (32 * c + 32) (scalarOf m0 ++ wordBytes 1)).length = 240 := by
    rw [length_writeAt (by have := ht.lt; omega), hlenH]
  have hmem : ∀ j < 240, (st.data.dmem.get? (fsAt m0 + BitVec.ofNat 64 j)).getD 0 =
      (tailBytes H (scalarOf m0) c).getD j 0 := by
    intro j hj
    have hc := ht.lt
    have hX : ∀ i, (scalarOf m0 ++ wordBytes 1).getD i 0 =
        if i < 24 then (scalarOf m0).getD i 0 else (wordBytes 1).getD (i - 24) 0 := fun i => by
      rw [getD_append, hlenX]
    rw [hm'.mem 1 _ 240 rfl j hj, tailBytes, getD_writeAt _ _ _ _ (by rw [hlenW, length_wordBytes]),
      length_wordBytes, getD_writeAt _ _ _ _ (by omega), hsrc]
    show (memByte _ (tailMem c) 1 _ j).getD 0 = _
    unfold memByte
    rw [findWrite_tail c hc j hj]
    by_cases h1 : 232 ≤ j
    · rw [ite_pos' h1, ite_pos' ⟨h1, by omega⟩, getD_wordBytes _ (by omega),
        show (c + 1).toUInt64.toBitVec = BitVec.ofNat 64 c + 1#64 from BitVec.ofNat_add ..]
      simp only [Option.getD_some, countS, Sym.eval, BinOp.apply, low_W64, ext_W64, hcnt]
    · rw [ite_neg' h1, ite_neg' (c := 232 ≤ j ∧ j < 232 + 8) (by omega)]
      by_cases h2 : 32 * c + 56 ≤ j ∧ j < 32 * c + 64
      · rw [ite_pos' h2, ite_pos' (c := 32 * c + 32 ≤ j ∧ j < 32 * c + 32 + 32) (by omega),
          hX, ite_neg' (c := j - (32 * c + 32) < 24) (by omega), getD_wordBytes _ (by omega),
          show j - (32 * c + 32) - 24 = j - (32 * c + 56) by omega]
        rfl
      · rw [ite_neg' h2]
        by_cases h3 : 32 * c + 32 ≤ j ∧ j < 32 * c + 56
        · rw [ite_pos' h3, ite_pos' (c := 32 * c + 32 ≤ j ∧ j < 32 * c + 32 + 32) (by omega),
            hX, ite_pos' (c := j - (32 * c + 32) < 24) (by omega)]
          simp only [Option.getD_some, Sym.eval, Env.ofMachine_regs]
          by_cases h4 : j < 32 * c + 40
          · rw [ite_pos' h4, ht.limbs (0, .X21) (by simp [limbRegs]) _ (Nat.mod_lt _ (by decide))]
            congr 1
            omega
          · rw [ite_neg' h4]
            by_cases h5 : j < 32 * c + 48
            · rw [ite_pos' h5, ht.limbs (8, .X22) (by simp [limbRegs]) _ (Nat.mod_lt _ (by decide))]
              congr 1
              omega
            · rw [ite_neg' h5, ht.limbs (16, .X20) (by simp [limbRegs]) _ (Nat.mod_lt _ (by decide))]
              congr 1
              omega
        · rw [ite_neg' h3, ite_neg' (c := 32 * c + 32 ≤ j ∧ j < 32 * c + 32 + 32) (by omega)]
          show (m.dmem.get? (fsAt m0 + BitVec.ofNat 64 j)).getD 0 = _
          rw [← ht.bytes, stateOf, getD_bytesOf _ _ hj]
  have hbytes : stateOf m0 st.data = tailBytes H (scalarOf m0) c :=
    ext_getD (by
      rw [stateOf, length_bytesOf, tailBytes, length_writeAt (by rw [hlenW, length_wordBytes]),
        hlenW]) fun j hj => by
      rw [stateOf, length_bytesOf] at hj
      rw [stateOf, getD_bytesOf _ _ hj, hmem j hj]
  refine Eventually.done _ ⟨by simpa [PcOk, hX30] using hpc', hbytes, fun p hp => ?_, ?_⟩
  · -- Memory outside the state and the stack.
    rw [hm'.get?_mem0 hwf fun hw => hp (Or.inl ((inRange_iff g.f).mpr
      (written_in (r := 1) rfl (tailMem_in c ht.lt) hw)))]
    exact ht.same p hp
  · -- The registers kept.
    refine ⟨fun r hr => ?_, hsp', fun p hp => hm'.kept hwf p (ht.kept p hp)⟩
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hreg (40, .X19) (by simp [slots])
    · exact hreg (32, .X20) (by simp [slots])
    · exact hreg (24, .X21) (by simp [slots])
    · exact hreg (16, .X22) (by simp [slots])
    · exact (Match.reg_atom hm' rfl).trans (ht.saved .X23 (by simp))
    · exact (Match.reg_atom hm' rfl).trans (ht.saved .X24 (by simp))
    · exact (Match.reg_atom hm' rfl).trans (ht.saved .X25 (by simp))
    · exact (Match.reg_atom hm' rfl).trans (ht.saved .X26 (by simp))
    · exact (Match.reg_atom hm' rfl).trans (ht.saved .X27 (by simp))
    · exact (Match.reg_atom hm' rfl).trans (ht.saved .X28 (by simp))
    · exact hreg (0, .X29) (by simp [slots])

/-- **Room for the scalar**: with fewer than four scalars waiting, `b4` bounds the lane of the
write and falls through to `.LObserve_4`. -/
theorem room_spec (hp : Placed code k) {m0 m : MachineData} (hpre : ObservePre m0)
    (hm : Match (entryEnv m0) (after b1 (after b0 entryS)) m)
    (hcount : (stateOf m0 m0).drop 232 = wordBytes (countOf (stateOf m0 m0)).toUInt64)
    (hroom : countOf (stateOf m0 m0) < 4) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b5Offset) ∧
        Tail m0 (countOf (stateOf m0 m0)) (stateOf m0 m0) st.data)
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wf_entry hpre
  have hbS : (entryEnv m0).base 1 = fsAt m0 := Env.base_ofMachine m0 _ _ rfl
  have hldn : (entryEnv m0).load 1 232 8 = BitVec.ofNat 64 (countOf (stateOf m0 m0)) :=
    load_word _ hbS (N := 240) (by decide) hpre.2.2.2.1 (w := (countOf (stateOf m0 m0)).toUInt64) (by
      show ((stateOf m0 m0).drop 232).take 8 = _
      rw [List.take_of_length_le (by rw [List.length_drop, stateOf, length_bytesOf]), hcount])
  refine exec_then (hb4 hp) run_b4 hwf hm fun st hm' hpc => ?_
  have hl := b4_mem
  rw [after_eq run_b4] at hl
  have hfr := framed_of_match hpre hm' hl rfl rfl rfl rfl rfl (by decide)
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hldn, ubfm_count _ hroom,
    Nat.add_assoc, b4_next] at hpc
  rw [ite_neg' (by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt, MemWidth.bits]
    omega)] at hpc
  refine Eventually.done _ ⟨hpc, hroom, ?_, hfr.x19, hfr.sp, hfr.limbs, hfr.saved, hfr.frame,
    hfr.chg g, hfr.kept, hfr.state g, hcount⟩
  rw [hm'.regs .X0 _ rfl]
  simp only [Sym.eval, hldn]
  exact ubfm_count _ hroom

/-- **A full queue**: with four scalars waiting, `b2` calls `keccak_f` on the lanes and `b3`
zeroes the rate and the count, then jumps to `.LObserve_4`. -/
theorem full_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m : MachineData} (hpre : ObservePre m0)
    (hm : Match (entryEnv m0) (after b1 (after b0 entryS)) m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b5Offset) ∧
        Tail m0 0 (duplexBytes (stateOf m0 m0)) st.data)
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hwf := wf_entry hpre
  have hbS : (entryEnv m0).base 1 = fsAt m0 := Env.base_ofMachine m0 _ _ rfl
  have h48 : (spAt m0 - 48#64).toNat = (spAt m0).toNat - 48 := toNat_sp_sub g (by decide)
  have h240 : (spAt m0 - 240#64).toNat = (spAt m0).toNat - 240 := toNat_sp_sub g (Nat.le_refl 240)
  have hlen0 : (stateOf m0 m0).length = 240 := length_bytesOf ..
  refine exec_then (hb2 hp) run_b2 hwf hm fun st3 hm3 hpc3 => ?_
  have hl := b2_mem
  rw [after_eq run_b2] at hl
  have hfr := framed_of_match hpre hm3 hl rfl rfl rfl rfl rfl (by decide)
  have hX0 : st3.data.regs.X0.toBitVec = fsAt m0 + BitVec.ofNat 64 32 := by
    show (st3.data.regs.getXReg .X0).toBitVec = _
    rw [hm3.regs .X0 _ rfl]
    simp only [Sym.eval, hbS]
    rfl
  have hX0N : (fsAt m0 + BitVec.ofNat 64 32).toNat = (fsAt m0).toNat + 32 :=
    toNat_add_ofNat' (by have := g.f; omega)
  have hspN : st3.data.regs.SP.toNat = (spAt m0).toNat - 48 := by
    show st3.data.regs.SP.toBitVec.toNat = _
    rw [hfr.sp, h48]
  have hsb : stackBelow st3.data 192 = spAt m0 - 240#64 := by
    rw [stackBelow, hfr.sp, BitVec.sub_sub]
    rfl
  refine call_then hpc3 hkf ?pre fun st' hpc' hpost => ?_
  case pre =>
    simp only [KeccakFPre, keccakFStack]
    refine ⟨⟨by rw [hspN]; have := g.al; omega, by rw [hspN]; omega, fun i hi => ?_⟩,
      ⟨fun i hi => ?_, g.r, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
    · rw [show st3.data.regs.SP.toBitVec - BitVec.ofNat 64 192 = stackBelow st3.data 192 from rfl,
        hsb]
      exact hfr.kept _ (hpre.1.2.2 i (by show i < 240; omega))
    · have hrc := hpre.2.1.1 i hi
      have hrcl : rcBytes.length = 192 := by
        rw [rcBytes, List.length_flatMap]
        simp only [length_wordBytes]
        rfl
      rw [hrcl] at hi
      rw [hfr.same _ (by
        rw [frame_iff g, toNat_add_ofNat' (by have := g.r; omega)]
        have := g.rs
        omega)]
      exact hrc
    · show _ + 192 ≤ (stackBelow st3.data 192).toNat ∨ (stackBelow st3.data 192).toNat + 192 ≤ _
      rw [hsb, h240]
      have := g.rs
      omega
    · rw [hX0, add_ofNat_add]
      exact hfr.kept _ (hpre.2.2.2.1 _ (by omega))
    · show st3.data.regs.X0.toBitVec.toNat + 200 ≤ _
      rw [hX0, hX0N]
      have := g.f
      omega
    · show st3.data.regs.X0.toBitVec.toNat + 200 ≤ (stackBelow st3.data 192).toNat ∨
        (stackBelow st3.data 192).toNat + 192 ≤ st3.data.regs.X0.toBitVec.toNat
      rw [hX0, hX0N, hsb, h240]
      have := g.fs
      omega
    · show st3.data.regs.X0.toBitVec.toNat + 200 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ st3.data.regs.X0.toBitVec.toNat
      rw [hX0, hX0N]
      have := g.fr
      omega
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost
  have hX0' : st3.data.regs.X0.toBitVec = _ := hX0
  rw [hX0', bytesOf_add _ _ (n := 240) (by decide),
    show bytesOf st3.data.dmem (fsAt m0) 240 = stateOf m0 m0 from hfr.state g] at hbytesK
  rw [hX0', show keccakFStack = 192 from rfl, hsb] at hsameK
  have hK : (keccakF (((stateOf m0 m0).drop 32).take 200)).length = 200 := by
    rw [keccakF, length_stateBytes]
  -- Outside the lanes and `keccak_f`'s stack, memory is as before the call.
  have hsame' : ∀ p : BitVec 64,
      ¬((fsAt m0).toNat + 32 ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 232) →
      ¬((spAt m0).toNat - 240 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 48) →
      st'.data.dmem.get? p = st3.data.dmem.get? p := fun p h1 h2 =>
    hsameK p (by
      show ¬(InRange _ 200 p ∨ InRange _ 192 p)
      rw [inRange_iff (by rw [hX0N]; have := g.f; omega),
        inRange_iff (by rw [h240]; have := (spAt m0).isLt; omega), hX0N, h240]
      omega)
  -- After the call.
  obtain ⟨d', pc'⟩ := st'
  simp only [Nat.add_assoc, b2_next] at hpc'
  subst hpc'
  have hwf3 : (Env.ofMachine d' [(fsAt m0, 240)]).WF :=
    Env.wf_of ⟨⟨fun i hi => hsavedK.2.2 _ (hfr.kept _ (hpre.2.2.2.1 i hi)), g.f⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hb3 : (Env.ofMachine d' [(fsAt m0, 240)]).base 0 = fsAt m0 := Env.base_ofMachine d' _ _ rfl
  have hm3' : Match (Env.ofMachine d' [(fsAt m0, 240)]) zeroS d' :=
    match_ofMachine ⟨rfl, by simp, trivial⟩ rfl
      ⟨by simp only [Sym.eval, hb3]; rw [hsavedK.1 .X19 rfl, hfr.x19]; simp, trivial⟩
      trivial trivial trivial
  refine exec_then (Observe.hb3 hp) run_b3 hwf3 hm3' fun st4 hm4 hpc4 => ?_
  simp only [PcOk] at hpc4
  rw [show Labels.label ".LObserve_4" = Labels.label label_4 from rfl, lbl_4 hp] at hpc4
  have hl3 := b3_mem
  rw [after_eq run_b3] at hl3
  have hnw4 : ∀ p : BitVec 64, ¬((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) →
      st4.data.dmem.get? p = d'.dmem.get? p := fun p hp =>
    hm4.get?_mem0 hwf3 fun hw => hp (written_in (r := 0) rfl (by rw [hl3]; exact zeroMem_in) hw)
  have hreg : ∀ r, calleeSaved r = true → st4.data.regs.getXReg r = st3.data.regs.getXReg r :=
    fun r hr => by
      rw [← hsavedK.1 r hr]
      cases r <;> first | exact Match.reg_eq hm3' hm4 rfl rfl | exact absurd hr (by decide)
  refine Eventually.done _ ⟨hpc4, by decide, hm4.regs .X0 _ rfl, ?_, ?_, fun p hp i hi => ?_,
    fun r hr => ?_, fun p hp i hi => ?_, fun p hp => ?_,
    fun p hp => hm4.kept hwf3 p (hsavedK.2.2 p (hfr.kept p hp)), ?_, drop_duplexBytes hlen0⟩
  · rw [hm4.regs .X19 _ rfl]
    simp only [Sym.eval, hb3]
    simp
  · rw [hm4.sp]
    show d'.regs.SP.toBitVec = _
    rw [hsavedK.2.1]
    exact hfr.sp
  · have := hfr.limbs p hp i hi
    simp only [limbRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rwa [← hreg _ rfl] at this
  · have := hfr.saved r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rwa [← hreg _ rfl] at this
  · -- The frame is above `keccak_f`'s stack.
    have hle : p.1 + 8 ≤ 48 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h | h | h | h <;> rw [h] <;> decide
    rw [List.length_map, List.length_range] at hi
    have hN : (spAt m0 - 48#64 + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat =
        (spAt m0).toNat - 48 + (p.1 + i) := by
      rw [add_ofNat_add, toNat_add_ofNat' (by rw [h48]; have := (spAt m0).isLt; omega), h48]
    rw [hnw4 _ (by rw [hN]; have := g.fs; omega),
      hsame' _ (by rw [hN]; have := g.fs; omega) (by rw [hN]; omega)]
    exact hfr.frame p hp i (by rw [List.length_map, List.length_range]; exact hi)
  · -- Memory outside the state and the stack.
    have hp' := hp
    rw [chg_iff g] at hp'
    rw [hnw4 p (by omega), hsame' p (by omega) (by omega)]
    exact hfr.chg g p hp
  · -- The state's bytes.
    refine ext_getD (by rw [stateOf, length_bytesOf, length_duplexBytes hlen0]) fun j hj => ?_
    rw [stateOf, length_bytesOf] at hj
    rw [stateOf, getD_bytesOf _ _ hj, getD_duplexBytes hlen0 hj, hm4.mem 0 _ 240 rfl j hj, hl3]
    unfold memByte
    rw [findWrite_zero j hj]
    by_cases hz : (32 ≤ j ∧ j < 160) ∨ 232 ≤ j
    · rw [ite_pos' hz, ite_pos' hz]
      simp [Sym.eval, byteOf]
    · rw [ite_neg' hz, ite_neg' hz]
      show (d'.dmem.get? (fsAt m0 + BitVec.ofNat 64 j)).getD 0 = _
      have hjN : (fsAt m0 + BitVec.ofNat 64 j).toNat = (fsAt m0).toNat + j :=
        toNat_add_ofNat' (by have := g.f; omega)
      by_cases h32 : 32 ≤ j
      · rw [ite_pos' h32, show fsAt m0 + BitVec.ofNat 64 j =
          fsAt m0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 (j - 32) by
            rw [add_ofNat_add, show 32 + (j - 32) = j by omega],
          hbytesK (j - 32) (by rw [hK]; omega), Option.getD_some, getElem_eq_getD]
      · rw [ite_neg' h32, hsame' _ (by rw [hjN]; omega) (by rw [hjN]; have := g.fs; omega),
          ← getD_bytesOf _ _ hj]
        exact congrArg (·.getD j 0) (hfr.state g)

/-- **`transcript_observe` on the state's bytes**: from the entry, the call returns with
`observeBytes` of the state and the scalar. -/
theorem bytes_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 : MachineData} (hpre : ObservePre m0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧
        stateOf m0 st.data = observeBytes (stateOf m0 m0) (scalarOf m0) ∧
        SameOutside m0.dmem st.data.dmem (Chg m0) ∧ Saved m0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wf_entry hpre
  have hbS : (entryEnv m0).base 1 = fsAt m0 := Env.base_ofMachine m0 _ _ rfl
  obtain ⟨sponge, hSB, hground⟩ := hpre.2.2.1
  obtain ⟨hlen0, htag, hle, hcount⟩ := ready_of_stateBytes (H := stateOf m0 m0) hSB hground
  have hld0 : (entryEnv m0).load 1 0 8 = 0#64 :=
    load_word _ hbS (N := 240) (by decide) hpre.2.2.2.1 (w := 0) (by
      rw [List.drop_zero]
      exact htag)
  have hldn : (entryEnv m0).load 1 232 8 = BitVec.ofNat 64 (countOf (stateOf m0 m0)) :=
    load_word _ hbS (N := 240) (by decide) hpre.2.2.2.1 (w := (countOf (stateOf m0 m0)).toUInt64) (by
      show ((stateOf m0 m0).drop 232).take 8 = _
      rw [List.take_of_length_le (by rw [List.length_drop, hlen0]), hcount])
  -- The prologue: the tag of `ground` is `0`.
  refine exec_then (hb0 hp) run_b0 hwf (match_entryS g) fun st1 hm1 hpc1 => ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hld0, Nat.add_assoc,
    b0_next] at hpc1
  rw [ite_neg' (by decide)] at hpc1
  -- The count's test.
  refine exec_at (hb1 hp) (exec_after run_b0 run_b1) hwf hpc1 hm1 fun st2 hm2 hpc2 => ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hldn, Nat.add_assoc,
    b1_next] at hpc2
  rw [ofNat_beq (by omega) (by decide)] at hpc2
  have hm2' : Match (entryEnv m0) (after b1 (after b0 entryS)) st2.data := by
    rw [after_eq run_b0, after_eq (exec_after run_b0 run_b1)]
    exact hm2
  obtain ⟨d2, pc2⟩ := st2
  -- The tail, from either path.
  have fin : ∀ {c : Nat} {H : List UInt8} (st : MachineState),
      st.pc = Host.addrOf (k + b5Offset) → Tail m0 c H st.data →
      observeBytes (stateOf m0 m0) (scalarOf m0) = tailBytes H (scalarOf m0) c →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m0 ∧
          stateOf m0 st.data = observeBytes (stateOf m0 m0) (scalarOf m0) ∧
          SameOutside m0.dmem st.data.dmem (Chg m0) ∧ Saved m0 st.data) st := by
    intro c H st hpc ht hb
    obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    exact Eventually.mono (tail_spec hp hpre ht) fun st' ⟨hpc', hb', hsame, hsaved⟩ =>
      ⟨hpc', hb'.trans hb.symm, hsame, hsaved⟩
  by_cases hfull : countOf (stateOf m0 m0) = 4
  · rw [ite_neg' (by simp [hfull])] at hpc2
    simp only at hpc2
    subst hpc2
    exact Eventually.bind (full_spec hp hkf hpre hm2') fun st ⟨hpc, ht⟩ =>
      fin st hpc ht (by rw [observeBytes, ite_pos' hfull])
  · rw [ite_pos' (by simp [hfull]), lbl_3 hp] at hpc2
    simp only at hpc2
    subst hpc2
    exact Eventually.bind (room_spec hp hpre hm2' hcount (by omega)) fun st ⟨hpc, ht⟩ =>
      fin st hpc ht (by rw [observeBytes, ite_neg' hfull])

end

end Observe

open NativeRustc NativeRustcArm ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Observe

public section

variable [Host]

/-- **`transcript_observe` meets its contract.** -/
theorem observe_spec {k : Nat} (hp : Placed Observe.code k)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label Observe.entryLabel) ObservePre ObservePost := by
  intro m0 hpre
  rw [lbl_entry hp]
  exact Eventually.mono (bytes_spec hp hkf hpre) fun st ⟨hpc, hb, hsame, hsaved⟩ =>
    ⟨hpc, fun sponge s hSB _ hs => by
      show StateBytes (stateOf m0 st.data) _
      rw [hb, show scalarOf m0 = s.toBytes from hs]
      exact stateBytes_observeBytes hSB s, hsame, hsaved⟩

end

/-- A buffer that holds bytes is data memory. -/
private theorem mapped_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) : Mapped d a bs.length := fun i hi => by
  rw [h i hi]
  rfl

/-- The hypotheses of the end statements give `transcript_observe`'s precondition. -/
private theorem observePre_of_hyps [Host] {sponge : Sponge} {x : E} {m : MachineData}
    (h : ObserveHyps sponge x m) : ObservePre m := by
  obtain ⟨bytes, hSB, hat⟩ := h.holds
  have hlen := NativeProver.Transcript.length_stateBytes hSB
  have hx : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
  have hrc : roundConstsSize = 192 := by
    show rcTable.length = 192
    rw [rcTable_eq]
    decide +kernel
  refine ⟨h.call.stackOk, rcAt_of_callHyps h.call, ⟨sponge, ?_, h.noGround⟩, h.state.1, h.state.2.1,
    hx ▸ mapped_of_bytesAt h.scalar.1, hx ▸ h.scalar.2.1, h.apart, h.state.2.2.1,
    hx ▸ h.scalar.2.2, hrc ▸ h.state.2.2.2⟩
  have hb := Hasher.bytesOf_of_bytesAt hat
  rw [hlen] at hb
  exact hb ▸ hSB

public section

/-- **`transcript_observe` absorbs a scalar**, from an entry state with every byte outside its
regions unmapped. -/
theorem observe_confined : ObserveConfined := by
  intro _ kObserve kKeccakF hObserve hKeccakF sponge x m hyps
  have hc : ObserveHyps sponge x (confine m (observeRegions m)) :=
    { call := callHyps_confine hyps.call (by simp) (by simp)
      state := writableBuf_confine hyps.state (by simp)
      holds := stateAt_confine hyps.holds (by simp)
      noGround := hyps.noGround
      scalar := readOnlyBuf_confine hyps.scalar (NativeProver.Transcript.length_toBytes x) (by simp)
      apart := hyps.apart }
  refine ⟨unmapped_confine _ _, ?_⟩
  have hpre := observePre_of_hyps hc
  refine returns_of_spec (observe_spec hObserve (keccakF_spec hKeccakF)) hpre fun m' hpost => ?_
  obtain ⟨bytes, hSB, hat⟩ := hc.holds
  have hlen := NativeProver.Transcript.length_stateBytes hSB
  have hx : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
  have hb := Hasher.bytesOf_of_bytesAt hat
  rw [hlen] at hb
  exact ⟨⟨_, hpost.1 sponge x (hb ▸ hSB) hyps.noGround (hx ▸ Hasher.bytesOf_of_bytesAt hc.scalar.1),
    Hasher.bytesAt_bytesOf fun i hi => hpost.2.2.2.2 _ (hc.state.1 i hi)⟩, hpost.2.1, hpost.2.2⟩

/-- **`transcript_observe` absorbs a scalar**: `observe_confined` on the whole memory, by the
frame of a restricted run. -/
theorem observe_correct : ObserveCorrect := by
  intro _ kObserve kKeccakF hObserve hKeccakF sponge x m hyps
  exact returns_of_frame (fun _ _ hsub h => stateAt_mono hsub h)
    (observe_confined hObserve hKeccakF sponge x m hyps).2

end

end NativeRustcProverArm.Transcript
