module

public import NativeRustcArm.KeccakF.Spec
public import NativeRustcProverArm.Transcript.Proof.Frame
public import NativeRustcProverArm.Transcript.Proof.Rodata
public import NativeRustcProverArm.Transcript.Proof.SampleInv

/-!
# `transcript_sample` on AArch64

**`sample_spec`**: rustc's `transcript_sample`, placed anywhere in the program, meets its contract
(`SamplePre`, `SamplePost`) given the contract of `keccak_f`. The prologue (`b0`) saves X19, X20,
X29 and X30 in its 32-byte frame, zeroes the tag of `ground` and branches on the tag it read
(`b0_spec`):
- a challenge waited (`taken_spec`): `b1` copies its three words out and returns;
- none waited (`drawn_spec`): `b2` calls `keccak_f` on the lanes, and `b3` writes the challenge
  out, zeroes the rate and the count and returns.

`sample_confined` is the run from the entry state with every byte outside `sampleRegions`
unmapped, and `sample_correct` the run from the entry state, by the frame of the confined run.
-/

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm NativeRustcArm.Sym NativeRustcArm.Hasher
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm NativeProver.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

public section

namespace Sample

open NativeRustcArm.Hasher.Update (toNat_sub_ofNat)

variable [Host] {k : Nat} {m0 : MachineData}

/-- The entry state in the regions. -/
theorem match_entry (hpre : SamplePre m0) :
    Match (Env.ofMachine m0 (regions m0)) entryS m0 := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hal := g.al
  refine match_ofMachine ⟨rfl, fun _ => by omega, rfl, by simp, rfl, by simp, trivial⟩ ?_
    ⟨?_, ?_, trivial⟩ trivial trivial trivial
  · simp only [Sym.eval, base_fr]
    exact (BitVec.sub_add_cancel _ _).symm
  · simp only [Sym.eval, base_fs]
    simp [fsAt]
    rfl
  · simp only [Sym.eval, base_o]
    simp [oAt]
    rfl

/-- **The prologue and the branch on the tag**: to `b1` where the tag is 1, else to `b2`. -/
theorem b0_spec (hp : Placed code k) (hpre : SamplePre m0) {t : UInt64}
    (ht : bytesOf m0.dmem (fsAt m0) 8 = wordBytes t) :
    Eventually (step1 Host.exe)
      (fun st => Match (Env.ofMachine m0 (regions m0)) (after b0 entryS) st.data ∧
        st.pc = Host.addrOf (k + if t = 1 then b1Offset else b2Offset))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hwf := wf_regions hpre (m := m0) fun _ h => h
  refine exec_then (hb0 hp) run_b0 hwf (match_entry hpre) fun st hm hpc => ?_
  have htag : (Env.ofMachine m0 (regions m0)).load 1 0 8 = t.toBitVec := by
    rw [← ofBytes_wordBytes]
    refine Env.load_of_bytesAt (length_wordBytes t) ?_
    rw [base_fs, BitVec.add_zero, ← ht]
    exact bytesAt_bytesOf fun i hi => hpre.2.2.2.1 i (by omega)
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag, Nat.add_assoc, b0_next] at hpc
  refine Eventually.done _ ⟨(after_eq run_b0).symm ▸ hm, ?_⟩
  by_cases h1 : t = 1
  · rw [hpc, ite_pos' h1, ite_neg' (by simp [h1])]
  · rw [hpc, ite_neg' h1, ite_pos' (by simpa [← UInt64.toBitVec_inj] using h1), lbl_2 hp]

/-- **A waiting challenge taken**: from a state whose tag is 1, the run returns with the tag
zeroed and the challenge's words at the output. -/
theorem taken_spec (hp : Placed code k) (hpre : SamplePre m0)
    (ht : bytesOf m0.dmem (fsAt m0) 8 = wordBytes 1) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ Taken m0 st.data ∧
        SameOutside m0.dmem st.data.dmem (Chg m0) ∧ Saved m0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wf_regions hpre (m := m0) fun _ h => h
  refine Eventually.bind (b0_spec hp hpre ht) fun st ⟨hm1, hpc⟩ => ?_
  rw [ite_pos' rfl] at hpc
  refine exec_at (hb1 hp) run_b1 hwf hpc hm1 fun st' hm' hpc' => ?_
  have hst := b1_state
  rw [after_eq run_b1] at hst
  have hout := b1_out
  rw [after_eq run_b1] at hout
  have hX30 : retOf st'.data = retOf m0 := by
    unfold retOf
    rw [show st'.data.regs.X30 = m0.regs.X30 from Match.reg_atom (r := .X30) hm' rfl]
  refine Eventually.done _ ⟨by simpa [PcOk, hX30] using hpc', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact bytesOf_zeros fun i hi => by rw [tag_zeroed hm' hst (by omega), ite_pos' hi]
  · intro i h8 hi
    rw [tag_zeroed hm' hst hi, ite_neg' (by omega)]
  · intro j hj
    rw [length_bytesOf] at hj
    rw [hm'.mem 2 (oAt m0) 24 rfl j hj]
    unfold memByte
    rw [hout j hj]
    simp only [Sym.eval]
    rw [byteOf_load (by omega) (by omega), base_fs, Env.ofMachine_mem0,
      show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega, getElem_eq_getD, getD_bytesOf _ _ hj,
      add_ofNat_add]
  · exact fun p hp => hm'.outside p (outside_of g _ hp)
  · exact Match.saved (match_entry hpre) hm' hwf rfl (after_eq run_b1 ▸ b1_keeps)

/-- **A challenge drawn**: from a state whose tag is not 1, the run returns with the lanes
permuted and their rate zeroed, the count zeroed and the permutation's challenge at the output. -/
theorem drawn_spec (hp : Placed code k)
    (hkf : Spec (Kraken.Labels.label! NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    (hpre : SamplePre m0) {t : UInt64} (ht : bytesOf m0.dmem (fsAt m0) 8 = wordBytes t)
    (ht1 : t ≠ 1) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ Drawn m0 st.data ∧
        SameOutside m0.dmem st.data.dmem (Chg m0) ∧ Saved m0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hsp := (spAt m0).isLt
  have hwf := wf_regions hpre (m := m0) fun _ h => h
  refine Eventually.bind (b0_spec hp hpre ht) fun st ⟨hm1, hpc⟩ => ?_
  rw [ite_neg' ht1] at hpc
  refine exec_at (hb2 hp) run_b2 hwf hpc hm1 fun st2 hm2 hpc2 => ?_
  have hsl := b2_slots
  rw [after_eq run_b2] at hsl
  have hst2 := b2_state
  rw [after_eq run_b2] at hst2
  have hkept2 : Kept m0.dmem st2.data.dmem := hm2.kept hwf
  have hsp2 : st2.data.regs.SP.toBitVec = frAt m0 := by
    rw [hm2.sp]
    simp only [Sym.eval, base_fr]
    simp
  have hx0 : st2.data.regs.X0.toBitVec = fsAt m0 + 32#64 := by
    show (st2.data.regs.getXReg .X0).toBitVec = _
    rw [hm2.regs .X0 _ rfl]
    simp only [Sym.eval, base_fs]
    rfl
  have hsb : stackBelow st2.data 192 = stackBelow m0 sampleStackSize := by
    rw [stackBelow, hsp2]
    exact frAt_sub
  have hsbN : (stackBelow m0 sampleStackSize).toNat = (spAt m0).toNat - 224 :=
    toNat_sub_ofNat hs
  have hx0N : (fsAt m0 + 32#64).toNat = (fsAt m0).toNat + 32 :=
    toNat_add_ofNat' (by have := g.fs; omega)
  -- `keccak_f` on the lanes.
  refine call_then hpc2 hkf ?pre fun st3 hpc3 hpost3 => ?_
  case pre =>
    simp only [KeccakFPre, keccakFStack]
    refine ⟨⟨?_, ?_, fun i hi => ?_⟩, ⟨fun i hi => ?_, g.rnw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
    · show st2.data.regs.SP.toBitVec.toNat % 16 = 0
      rw [hsp2, hf]
      have := g.al
      omega
    · show 192 ≤ st2.data.regs.SP.toBitVec.toNat
      rw [hsp2, hf]
      omega
    · rw [show st2.data.regs.SP.toBitVec - BitVec.ofNat 64 192 = stackBelow st2.data 192 from rfl,
        hsb]
      exact hkept2 _ (hpre.1.2.2 i (by show i < 224; omega))
    · rw [length_rcBytes] at hi
      rw [hm2.outside _ (outside_regions _
        (by rw [toNat_add_ofNat' (by have := g.rnw; omega), hf]; have := g.rs; omega)
        (by rw [toNat_add_ofNat' (by have := g.rnw; omega)]; have := g.fr; omega)
        (by rw [toNat_add_ofNat' (by have := g.rnw; omega)]; have := g.or; omega))]
      exact hpre.2.1.1 i (by rw [length_rcBytes]; exact hi)
    · show _ + 192 ≤ (stackBelow st2.data 192).toNat ∨ (stackBelow st2.data 192).toNat + 192 ≤ _
      rw [hsb, hsbN]
      have := g.rs
      omega
    · rw [hx0, add_ofNat_add]
      exact hkept2 _ (hpre.2.2.2.1 (32 + i) (by omega))
    · show st2.data.regs.X0.toBitVec.toNat + 200 ≤ _
      rw [hx0, hx0N]
      have := g.fs
      omega
    · show st2.data.regs.X0.toBitVec.toNat + 200 ≤ (stackBelow st2.data 192).toNat ∨
        (stackBelow st2.data 192).toNat + 192 ≤ st2.data.regs.X0.toBitVec.toNat
      rw [hx0, hx0N, hsb, hsbN]
      have := g.fss
      omega
    · show st2.data.regs.X0.toBitVec.toNat + 200 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ st2.data.regs.X0.toBitVec.toNat
      rw [hx0, hx0N]
      have := g.fr
      omega
  obtain ⟨hK, hsameK, hsavedK⟩ := hpost3
  have hx0' : st2.data.regs.X0.toBitVec = _ := hx0
  have hlanes2 : bytesOf st2.data.dmem (fsAt m0 + 32#64) 200 =
      bytesOf m0.dmem (fsAt m0 + 32#64) 200 :=
    bytesOf_same (c := 32) fun i h1 h2 => by
      rw [tag_zeroed hm2 hst2 (by omega), ite_neg' (by omega)]
  rw [hx0', hlanes2] at hK
  rw [hx0', show keccakFStack = 192 from rfl, hsb] at hsameK
  -- `keccak_f` changes the lanes and its stack only.
  have hsame3 : ∀ q : BitVec 64,
      ¬((fsAt m0).toNat + 32 ≤ q.toNat ∧ q.toNat < (fsAt m0).toNat + 232) →
      ¬((spAt m0).toNat - 224 ≤ q.toNat ∧ q.toNat < (spAt m0).toNat - 32) →
      st3.data.dmem.get? q = st2.data.dmem.get? q := fun q h1 h2 => hsameK q fun hr => by
    change InRange _ _ _ ∨ InRange _ _ _ at hr
    rw [inRange_iff (by rw [hx0N]; have := g.fs; omega), hx0N,
      inRange_iff (by rw [hsbN]; omega), hsbN] at hr
    omega
  have hfsN : ∀ i < 240, (fsAt m0 + BitVec.ofNat 64 i).toNat = (fsAt m0).toNat + i := fun i hi =>
    toNat_add_ofNat' (by have := g.fs; omega)
  have hfrN : ∀ i < 32, (frAt m0 + BitVec.ofNat 64 i).toNat = (spAt m0).toNat - 32 + i :=
    fun i hi => by rw [toNat_add_ofNat' (by omega), hf]
  -- The epilogue's state.
  have hk3 : Kept m0.dmem st3.data.dmem := fun p h => hsavedK.2.2 p (hkept2 p h)
  have hwf3 := wf_regions hpre hk3
  have hm3 : Match (Env.ofMachine st3.data (regions m0)) outS st3.data :=
    match_ofMachine
      ⟨rfl, fun _ => by have := g.al; omega, rfl, by simp, rfl, by simp, trivial⟩
      (by
        rw [hsavedK.2.1, hsp2]
        simp only [Sym.eval, base_fr]
        simp)
      ⟨by
        show (st3.data.regs.getXReg .X20).toBitVec = _
        rw [hsavedK.1 .X20 rfl, hm2.regs .X20 _ rfl]
        simp only [Sym.eval, base_fs], by
        show (st3.data.regs.getXReg .X19).toBitVec = _
        rw [hsavedK.1 .X19 rfl, hm2.regs .X19 _ rfl]
        simp only [Sym.eval, base_o], trivial⟩ trivial trivial trivial
  refine exec_at (hb3 hp) run_b3 hwf3 (by rw [hpc3, Nat.add_assoc, b2_next]) hm3
    fun st4 hm4 hpc4 => ?_
  have hst4 := b3_state
  rw [after_eq run_b3] at hst4
  have hout4 := b3_out
  rw [after_eq run_b3] at hout4
  -- The state's bytes after the epilogue.
  have hbyte4 : ∀ j < 240, st4.data.dmem.get? (fsAt m0 + BitVec.ofNat 64 j) =
      if (32 ≤ j ∧ j < 160) ∨ 232 ≤ j then some 0
      else st3.data.dmem.get? (fsAt m0 + BitVec.ofNat 64 j) := by
    intro j hj
    rw [hm4.mem 1 (fsAt m0) 240 rfl j hj]
    unfold memByte
    rw [hst4 j hj]
    by_cases h : (32 ≤ j ∧ j < 160) ∨ 232 ≤ j
    · rw [ite_pos' h, ite_pos' h]
      simp only [byteOf_lit_zero]
    · rw [ite_neg' h, ite_neg' h]
      rfl
  have hhead : ∀ i < 32, st4.data.dmem.get? (fsAt m0 + BitVec.ofNat 64 i) =
      if i < 8 then some 0 else m0.dmem.get? (fsAt m0 + BitVec.ofNat 64 i) := fun i hi => by
    rw [hbyte4 i (by omega), ite_neg' (by omega),
      hsame3 _ (by rw [hfsN i (by omega)]; omega)
        (by rw [hfsN i (by omega)]; have := g.fss; omega),
      tag_zeroed hm2 hst2 (by omega)]
  -- The slots hold the registers at the entry.
  have hslot : ∀ p ∈ slots, (Env.ofMachine st3.data (regions m0)).load 0 p.1 8 =
      (m0.regs.getXReg p.2).toBitVec := by
    intro p hpm
    have hle : p.1 + 8 ≤ 32 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h | h <;> rw [h] <;> decide
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
      (by simp) ?_, ofInt_ofBytes_byteOf]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [base_fr, add_ofNat_add, Env.ofMachine_mem0,
      hsame3 _ (by rw [hfrN _ (by omega)]; have := g.fss; omega)
        (by rw [hfrN _ (by omega)]; omega),
      hm2.mem 0 (frAt m0) 32 rfl (p.1 + i) (by omega)]
    unfold memByte
    rw [hsl p hpm i hi]
    simp [Sym.eval]
  have hreg : ∀ p ∈ slots, st4.data.regs.getXReg p.2 = m0.regs.getXReg p.2 := by
    intro p hpm
    apply UInt64.toBitVec_inj.mp
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl | rfl
    · rw [hm4.regs .X19 _ rfl]; exact hslot (24, .X19) (by simp [slots])
    · rw [hm4.regs .X20 _ rfl]; exact hslot (16, .X20) (by simp [slots])
    · rw [hm4.regs .X30 _ rfl]; exact hslot (8, .X30) (by simp [slots])
    · rw [hm4.regs .X29 _ rfl]; exact hslot (0, .X29) (by simp [slots])
  have hX30 : retOf st4.data = retOf m0 := by
    unfold retOf
    rw [show st4.data.regs.X30 = m0.regs.X30 from hreg (8, .X30) (by simp [slots])]
  refine Eventually.done _ ⟨by simpa [PcOk, hX30] using hpc4, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- The tag.
    exact bytesOf_zeros fun i hi => by rw [hhead i (by omega), ite_pos' hi]
  · -- The three words after it.
    intro i h8 hi
    rw [hhead i hi, ite_neg' (by omega)]
  · -- The lanes and the challenge.
    intro lanes hL
    rw [hL, keccakF_lanesBytes] at hK
    have hK200 : ∀ j < 200, st3.data.dmem.get? (fsAt m0 + BitVec.ofNat 64 (32 + j)) =
        some ((lanesBytes (keccakF1600 lanes)).getD j 0) := fun j hj => by
      rw [← add_ofNat_add, hK j (by rw [length_lanesBytes]; exact hj), getElem_eq_getD]
    refine ⟨?_, ?_⟩
    · refine ext_getD (by rw [length_bytesOf, length_lanesBytes]) fun j hj => ?_
      rw [length_bytesOf] at hj
      rw [getD_bytesOf _ _ hj, add_ofNat_add, hbyte4 (32 + j) (by omega), duplexLanes,
        getD_zeroRate _ hj]
      by_cases h : j < 128
      · rw [ite_pos' (.inl ⟨by omega, by omega⟩), ite_pos' h, Option.getD_some]
      · rw [ite_neg' (by omega), ite_neg' h, hK200 j hj, Option.getD_some]
    · have hlane : ∀ i < 25, (Env.ofMachine st3.data (regions m0)).load 1 (32 + 8 * i) 8 =
          (Keccak.lane (keccakF1600 lanes) i).toBitVec := fun i hi =>
        load_lane (by rw [base_fs]; exact hK) hi
      have hword : ∀ i < 3, BytesAt st4.data.dmem (oAt m0 + BitVec.ofNat 64 (8 * i))
          ((List.range 8).map
            (byteOf ((challengeW i).eval (Env.ofMachine st3.data (regions m0))))) := fun i hi =>
        hm4.bytesAt_write (r := 2) rfl (by omega) (hout4 i hi)
      have h0 := hword 0 (by omega)
      have h1 := hword 1 (by omega)
      have h2 := hword 2 (by omega)
      simp only [challengeW, Sym.eval, BinOp.apply, low_W64, ext_W64] at h0 h1 h2
      rw [hlane 3 (by omega), hlane 0 (by omega), BitVec.xor_comm, ← UInt64.toBitVec_xor,
        ← wordBytes_toBitVec] at h0
      rw [hlane 1 (by omega), hlane 3 (by omega), ← UInt64.toBitVec_xor,
        ← wordBytes_toBitVec] at h1
      rw [hlane 2 (by omega), ← wordBytes_toBitVec] at h2
      rw [toBytes_challengeOf]
      refine bytesAt_append (bytesAt_append (by simpa using h0) ?_) ?_
      · rw [length_wordBytes]
        exact h1
      · rw [List.length_append, length_wordBytes, length_wordBytes]
        exact h2
  · -- The count.
    exact bytesOf_zeros fun i hi => by
      rw [add_ofNat_add, hbyte4 (232 + i) (by omega), ite_pos' (.inr (by omega))]
  · -- Memory outside the state, the output and the stack.
    intro p hp
    have hp' := hp
    rw [chg_iff g] at hp'
    rw [hm4.outside p (outside_of g _ hp), Env.ofMachine_mem0, hsame3 p (by omega) (by omega),
      hm2.outside p (outside_of g _ hp)]
    rfl
  · -- The registers kept.
    refine ⟨fun r hr => ?_, ?_, fun p h => hm4.kept hwf3 p (hk3 p h)⟩
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hreg (24, .X19) (by simp [slots])
      · exact hreg (16, .X20) (by simp [slots])
      all_goals first
        | exact hreg (0, .X29) (by simp [slots])
        | exact (Match.reg_atom hm4 rfl).trans ((hsavedK.1 _ rfl).trans (Match.reg_atom hm2 rfl))
    · apply UInt64.toBitVec_inj.mp
      rw [hm4.sp]
      simp only [Sym.eval, base_fr]
      exact BitVec.sub_add_cancel _ _

end Sample

open Sample

/-- **`transcript_sample` meets its contract.** -/
theorem sample_spec [Host] {k : Nat} (hp : Placed Sample.code k)
    (hkf : Spec (Kraken.Labels.label! NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Kraken.Labels.label! Sample.entryLabel) SamplePre SamplePost := by
  intro m0 hpre
  obtain ⟨sponge₀, hs₀⟩ := hpre.2.2.1
  rw [lbl_entry hp]
  rcases tag_of_stateBytes hs₀ with ht | ht
  · exact (taken_spec hp hpre ht).mono fun st ⟨hpc, htk, hsame, hsaved⟩ =>
      ⟨hpc, fun _ hs => stateBytes_taken hs ht htk.tag htk.rest htk.out, hsame, hsaved⟩
  · exact (drawn_spec hp hkf hpre ht (by decide)).mono fun st ⟨hpc, hd, hsame, hsaved⟩ =>
      ⟨hpc, fun _ hs => stateBytes_drawn hs ht hd.tag hd.spare hd.lanes hd.count, hsame, hsaved⟩

/-- The hypotheses of a call of `transcript_sample` give its precondition. -/
private theorem samplePre_of_hyps [Host] {sponge : Sponge} {m : MachineData}
    (hyps : SampleHyps sponge m) : SamplePre m := by
  obtain ⟨bytes, hbytes, hat⟩ := hyps.holds
  have h192 : roundConstsSize = 192 := roundConstsSize_eq
  have hfr := hyps.state.2.2.2
  have hor := hyps.out.2.2.2
  rw [h192] at hfr hor
  refine ⟨hyps.call.stackOk, rcAt_of_callHyps hyps.call, ⟨sponge, ?_⟩, hyps.state.1,
    hyps.state.2.1, hyps.out.1, hyps.out.2.1, hyps.apart, hyps.state.2.2.1, hyps.out.2.2.1, hfr,
    hor⟩
  have := bytesOf_of_bytesAt hat
  rw [length_stateBytes hbytes] at this
  rwa [this]

/-- `transcript_sample` returns from an entry state that meets its hypotheses. -/
private theorem sample_runs [Host] {kSample kKeccakF : Nat}
    (hSample : Placed Sample.code kSample) (hKeccakF : Placed Common.KeccakF.code kKeccakF)
    {sponge : Sponge} {m : MachineData} (hyps : SampleHyps sponge m) : SampleRuns sponge m := by
  have hpre := samplePre_of_hyps hyps
  refine returns_of_spec (sample_spec hSample (keccakF_spec hKeccakF)) hpre
    fun m' ⟨hpost, hsame, hsaved⟩ => ⟨?_, fun p hp => hsame p fun h => hp (or_assoc.mpr h), hsaved⟩
  obtain ⟨hout, hstate⟩ := hpost sponge (by
    obtain ⟨bytes, hbytes, hat⟩ := hyps.holds
    have := bytesOf_of_bytesAt hat
    rw [length_stateBytes hbytes] at this
    rwa [this])
  exact ⟨hout, _, hstate, bytesAt_bytesOf fun i hi => hsaved.2.2 _ (hyps.state.1 i hi)⟩

/-- **`transcript_sample` draws a challenge**, from an entry state with every byte outside its
regions unmapped. -/
theorem sample_confined : SampleConfined := by
  intro _ kSample kKeccakF hSample hKeccakF sponge m hyps
  exact ⟨unmapped_confine _ _, sample_runs hSample hKeccakF
    { call := callHyps_confine hyps.call (by simp) (by simp)
      state := writableBuf_confine hyps.state (by simp)
      holds := stateAt_confine hyps.holds (by simp)
      out := writableBuf_confine hyps.out (by simp)
      apart := hyps.apart }⟩

/-- **`transcript_sample` draws a challenge**: `sample_confined` on the whole memory, by the frame
of a restricted run. -/
theorem sample_correct : SampleCorrect := by
  intro _ kSample kKeccakF hSample hKeccakF sponge m hyps
  exact returns_of_frame
    (fun _ _ hsub hq => ⟨bytesAt_mono hsub hq.1, stateAt_mono hsub hq.2⟩)
    (sample_confined hSample hKeccakF sponge m hyps).2

end

end NativeRustcProverArm.Transcript
