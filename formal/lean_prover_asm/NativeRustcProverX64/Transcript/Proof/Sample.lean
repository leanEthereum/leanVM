module

public import NativeRustcProverX64.Transcript.Proof.SampleInv
public import NativeRustcX64.KeccakF.Spec
public import NativeRustcX64.Rodata

/-!
# `transcript_sample` on x86-64

**`sample_spec`**: rustc's `transcript_sample`, placed anywhere in the program, meets its contract
(`SamplePre`, `SamplePost`) given the contract of `keccak_f`. `b0` pushes R14, RBX and RAX, reads
the tag of `ground` and zeroes it. With the tag 1 (`ground_spec`) `b1` reads the waiting
challenge and `b4` stores it, pops the registers and returns. Else (`fresh_spec`) `b2` calls
`keccak_f` on the lanes, `b3` reads the challenge from them (lanes 0 and 1, each XORed with
lane 3, and lane 2) and zeroes the rate and the count, and `b4` ends as before.

**`sample_confined`**, **`sample_correct`**: the end lemmas of
`ProverAsm.Statement.Transcript.X64`, from `sample_spec` by the frame of a call (`Frame.lean`).
-/

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash NativeProver.Transcript

public section

namespace Sample

variable [Host] {k : Nat}

/-- **A waiting challenge returned**: from `b1`, with the tag 1, `b1` and `b4` copy the three
words after the tag to the output and return. -/
theorem ground_spec (hp : Placed code k) {m0 : MachineData} (hpre : SamplePre m0)
    {st : MachineState} (hm : Match (envAt k m0) (after b0 entryS) st.data)
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (ht : (envAt k m0).load 1 0 8 = 1#64) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ SamplePost m0 st'.data) st := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hwf : (envAt k m0).WF := wf_regions hpre (fun _ h => h) _ _
  refine exec_at (hb1 hp) run_b1 hwf nofun hpc hm fun st1 hm1 hpc1 => ?_
  have hpc1 : st1.pc = Host.addrOf (k + b4Offset) := hpc1.trans (lbl_3 hp)
  refine exec_at (hb4 hp) (exec_after run_b1 run_b4g) hwf nofun hpc1 hm1 fun st4 hm4 hpc4 => ?_
  have hmG : Match (envAt k m0) groundS st4.data := by
    rw [groundS, after_eq run_b4g]
    exact hm4
  -- The state: the tag zeroed.
  have hfs : ∀ j < 240, st4.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) =
      if j < 8 then some 0 else m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) :=
    fun j hj => get?_zeroed hmG (r := 1) rfl groundS_state hj
  have hState : bytesOf st4.data.dmem (reg m0 .rdi) 240 =
      wordBytes 0 ++ (bytesOf m0.dmem (reg m0 .rdi) 240).drop 8 := by
    show NativeRustcX64.bytesOf _ _ (8 + 232) = _
    rw [TreeFold.bytesOf_append, bytesOf_zero fun i hi => by rw [hfs i (by omega), ite_pos' hi],
      bytesOf_congr (d := m0.dmem) fun i hi => by
        rw [add_ofNat_add, hfs _ (by omega), ite_neg' (by omega)],
      bytesOf_add m0.dmem _ (c := 8) (t := 232) (n := 240) (by omega),
      List.take_of_length_le (by simp [length_bytesOf])]
    rfl
  -- The output: the three words after the tag.
  have hOut : BytesAt st4.data.dmem (reg m0 .rsi)
      (((bytesOf m0.dmem (reg m0 .rdi) 240).drop 8).take 24) := by
    intro i hi
    have hi : i < 24 := by simpa [length_bytesOf] using hi
    rw [hmG.mem 2 _ 24 rfl i hi]
    unfold memByte
    rw [groundS_out i hi]
    simp only [Sym.eval]
    rw [byteOf_load (by omega) (by omega), getElem_eq_getD, Native.Keccak.Proof.getD_take,
      ite_pos' hi, Native.Keccak.Proof.getD_drop, getD_bytesOf _ _ (by omega),
      show 8 + 8 * (i / 8) + i % 8 = 8 + i by omega]
    rfl
  have hsb : (stackBelow m0 320).toNat = (rspOf m0).toNat - 320 := Finalize.stackBelow_toNat hs
  simp only [PcOk, Sym.eval] at hpc4
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc4]
    exact load_retOf (r := 0) (off := 32) (frAt_add m0) (fun _ _ => rfl) (mapped_ret hpre)
  · show st4.data.regs.get64 .rsp = _
    rw [hm4.regs .rsp _ rfl]
    exact frAt_add m0 8
  · intro sponge hsp
    cases hg : sponge.ground with
    | none => exact absurd (ht.symm.trans (load_tag hpre (stateBytes_fresh hsp hg).1)) (by decide)
    | some c =>
      obtain ⟨-, ho, hst⟩ := stateBytes_ground hsp hg
      exact ⟨ho ▸ hOut, hState ▸ hst⟩
  · intro p hp
    refine hmG.get?_mem0 hwf fun hw => hp ?_
    rcases written_regions groundS_mem hw with h | h | h
    · refine .inr ((inRange_iff (x := stackBelow m0 320) (n := 320) (by rw [hsb]; omega)).mpr ?_)
      change _ ∧ p.toNat < _ + 32 at h
      rw [hsb]
      omega
    · refine .inl (.inl ((inRange_iff g.f).mpr ?_))
      change _ ∧ p.toNat < _ + 8 at h
      omega
    · exact .inl (.inr ((inRange_iff g.o).mpr h))
  · exact Match.saved (match_entry g) hmG hwf rfl groundS_keeps

/-- **A challenge of its own permutation**: from `.LSample_2`, with the tag not 1, `b2` calls
`keccak_f` on the lanes, and `b3` and `b4` read the challenge from them, zero the rate and the
count, store the challenge and return. -/
theorem fresh_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 : MachineData} (hpre : SamplePre m0) {st : MachineState}
    (hm : Match (envAt k m0) (after b0 entryS) st.data)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (ht : (envAt k m0).load 1 0 8 ≠ 1#64) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ SamplePost m0 st'.data) st := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hwf : (envAt k m0).WF := wf_regions hpre (fun _ h => h) _ _
  have hsb : (stackBelow m0 320).toNat = (rspOf m0).toNat - 320 := Finalize.stackBelow_toNat hs
  have hfsj : ∀ j < 240, (reg m0 .rdi + BitVec.ofNat 64 j).toNat = (reg m0 .rdi).toNat + j :=
    fun j hj => toNat_add_ofNat' (by have := g.f; omega)
  refine exec_at (hb2 hp) run_b2 hwf (fun _ _ => rfl) hpc hm fun st2 hm2 hpc2 => ?_
  have hmC : Match (envAt k m0) callS st2.data := by
    rw [callS, after_eq run_b2]
    exact hm2
  -- The state at the call: RSP at the frame, RDI at the lanes, memory the entry's but the pushes
  -- and the tag.
  have hrsp2 : rspOf st2.data = frAt m0 := by
    rw [rspOf, hm2.regs .rsp _ rfl]
    exact BitVec.add_zero _
  have hrdi2 : reg st2.data .rdi = reg m0 .rdi + BitVec.ofNat 64 32 := hm2.regs .rdi _ rfl
  have h02 : ∀ p, ¬((frAt m0).toNat ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + 32) →
      ¬((reg m0 .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 8) →
      st2.data.dmem.get? p = m0.dmem.get? p := fun p h1 h2 =>
    hmC.get?_mem0 hwf fun hw => by
      rcases written_regions callS_mem hw with h | h | h
      · exact h1 h
      · exact h2 h
      · change _ ∧ p.toNat < _ + 0 at h
        omega
  have hk2 : Kept m0.dmem st2.data.dmem := hmC.kept hwf
  have hfs2 : ∀ j < 240, st2.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) =
      if j < 8 then some 0 else m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) :=
    fun j hj => get?_zeroed hmC (r := 1) rfl callS_state hj
  have hsb2 : stackBelow st2.data keccakFStack = stackBelow m0 320 := by
    apply BitVec.eq_of_toNat_eq
    rw [hsb, Finalize.stackBelow_toNat (by rw [hrsp2, hf]; show 288 ≤ _; omega), hrsp2, hf]
    show _ - 32 - 288 = _
    omega
  have hlanes : bytesOf st2.data.dmem (reg m0 .rdi + BitVec.ofNat 64 32) 200 =
      ((bytesOf m0.dmem (reg m0 .rdi) 240).drop 32).take 200 := by
    rw [bytesOf_congr (d := m0.dmem) fun i hi => by
        rw [add_ofNat_add, hfs2 _ (by omega), ite_neg' (by omega)],
      bytesOf_add m0.dmem _ (c := 32) (t := 200) (n := 240) (by omega)]
  refine call_then hpc2 hkf ?pre fun st3 hpc3 hrsp3 hpost => ?_
  case pre =>
    refine ⟨⟨by rw [hrsp2, hf]; show 288 ≤ _; omega, by rw [hrsp2, hf]; omega, fun i hi => ?_⟩,
      ⟨fun i hi => ?_, g.rc, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
    · show (st2.data.dmem.get? (stackBelow st2.data keccakFStack + _)).isSome
      rw [hsb2]
      exact hk2 _ (hpre.1.2.2 i (by have : i < 288 + 8 := hi; show i < 320 + 8; omega))
    · have hi' : i < 192 := by
        rwa [rcBytes, List.length_flatMap, List.map_congr_left (g := fun _ => 8)
          (fun w _ => length_wordBytes w)] at hi
      have hrc := toNat_add_ofNat' (a := rcAddr) (i := i) (by have := g.rc; omega)
      rw [h02 _ (by rw [hrc, hf]; have := g.rcs; omega) (by rw [hrc]; have := g.frc; omega)]
      exact hpre.2.1.1 i hi
    · show _ + 192 ≤ (stackBelow st2.data keccakFStack).toNat ∨
        (stackBelow st2.data keccakFStack).toNat + (288 + 8) ≤ _
      rw [hsb2, hsb]
      have := g.rcs
      omega
    · rw [hrdi2, add_ofNat_add]
      exact hk2 _ (hpre.2.2.1 _ (by omega))
    · show (reg st2.data .rdi).toNat + 200 ≤ _
      rw [hrdi2, hfsj _ (by omega)]
      have := g.f
      omega
    · show (reg st2.data .rdi).toNat + 200 ≤ (stackBelow st2.data keccakFStack).toNat ∨
        (stackBelow st2.data keccakFStack).toNat + (288 + 8) ≤ (reg st2.data .rdi).toNat
      rw [hrdi2, hsb2, hsb, hfsj _ (by omega)]
      have := g.fs
      omega
    · show (reg st2.data .rdi).toNat + 200 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ (reg st2.data .rdi).toNat
      rw [hrdi2, hfsj _ (by omega)]
      have := g.frc
      omega
  obtain ⟨hK, hsame3, hsaved3⟩ := hpost
  rw [hrdi2, hlanes] at hK
  rw [hrdi2, hsb2, show keccakFStack = 288 from rfl] at hsame3
  have h23 : ∀ p, ¬((reg m0 .rdi).toNat + 32 ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 232) →
      ¬((rspOf m0).toNat - 320 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 32) →
      st3.data.dmem.get? p = st2.data.dmem.get? p := fun p h1 h2 => hsame3 p fun h => by
    rcases h with h | h
    · rw [inRange_iff (by rw [hfsj _ (by omega)]; have := g.f; omega), hfsj _ (by omega)] at h
      omega
    · rw [inRange_iff (x := stackBelow m0 320) (by rw [hsb]; omega), hsb] at h
      show False
      omega
  have hk3 : Kept m0.dmem st3.data.dmem := fun p h => hsaved3.2 p (hk2 p h)
  -- After `keccak_f`: RSP past the return address, the state in R14, the output in RBX.
  have hwf3 : (Env.ofMachine st3.data (regions m0)).WF := wf_regions hpre hk3 _ _
  have hm3 : Match (Env.ofMachine st3.data (regions m0)) outS st3.data :=
    match_ofMachine (sregions := [40, 240, 24])
      (known := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 2 0)]) (labels := [])
      (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by
          show rspOf st3.data = frAt m0 + BitVec.ofInt 64 8
          rw [hrsp3, hrsp2]
          rfl,
        by
          show st3.data.regs.get64 .r14 = reg m0 .rdi + BitVec.ofInt 64 0
          rw [hsaved3.1 .r14 rfl, hm2.regs .r14 _ rfl]
          rfl,
        by
          show st3.data.regs.get64 .rbx = reg m0 .rsi + BitVec.ofInt 64 0
          rw [hsaved3.1 .rbx rfl, hm2.regs .rbx _ rfl]
          rfl, trivial⟩ trivial trivial trivial
  have hpc3 : st3.pc = Host.addrOf (k + b3Offset) := by
    rw [hpc3, Nat.add_assoc, b2_next]
  refine exec_at (hb3 hp) run_b3 hwf3 nofun hpc3 hm3 fun st4 hm4 hpc4 => ?_
  have hpc4 : st4.pc = Host.addrOf (k + b4Offset) := by
    simp only [PcOk] at hpc4
    rw [hpc4, Nat.add_assoc, b3_next]
  refine exec_at (hb4 hp) (exec_after run_b3 run_b4) hwf3 nofun hpc4 hm4 fun st5 hm5 hpc5 => ?_
  have hmF : Match (Env.ofMachine st3.data (regions m0)) freshS st5.data := by
    rw [freshS, after_eq run_b4]
    exact hm5
  have h35 : ∀ p, ¬((reg m0 .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 240) →
      ¬((reg m0 .rsi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rsi).toNat + 24) →
      st5.data.dmem.get? p = st3.data.dmem.get? p := fun p h1 h2 =>
    hmF.get?_mem0 hwf3 fun hw => by
      rcases written_regions freshS_mem hw with h | h | h
      · change _ ∧ p.toNat < _ + 0 at h
        omega
      · exact h1 h
      · exact h2 h
  have hfs5 : ∀ j < 240, st5.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) =
      if (32 ≤ j ∧ j < 160) ∨ 232 ≤ j then some 0
      else st3.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j) :=
    fun j hj => get?_zeroed hmF (r := 1) rfl freshS_state hj
  -- The frame's pushed registers and return address are the entry's.
  have hfr3 : ∀ j < 40, 16 ≤ j → st3.data.dmem.get? (frAt m0 + BitVec.ofNat 64 j) =
      st2.data.dmem.get? (frAt m0 + BitVec.ofNat 64 j) := fun j hj h16 => by
    have hfj := toNat_add_ofNat' (a := frAt m0) (i := j) (by rw [hf]; omega)
    exact h23 _ (by rw [hfj, hf]; have := g.fs; omega) (by rw [hfj, hf]; omega)
  have hslot : ∀ q ∈ slots, (Env.ofMachine st3.data (regions m0)).load 0 q.1 8 = reg m0 q.2 := by
    intro q hq
    have hle : 16 ≤ q.1 ∧ q.1 + 8 ≤ 32 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h <;> rw [h] <;> decide
    refine load_slot fun i hi => ?_
    show st3.data.dmem.get? (frAt m0 + _) = _
    rw [hfr3 _ (by omega) (by omega), hmC.mem 0 (frAt m0) 40 rfl _ (by omega)]
    unfold memByte
    rw [callS_slots q hq i hi]
    rfl
  -- The state: the tag, the rate and the count zeroed, the capacity `keccak_f`'s.
  have hState : bytesOf st5.data.dmem (reg m0 .rdi) 240 =
      wordBytes 0 ++ bytesOf st5.data.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 24 ++
        (List.replicate 128 0 ++ (Keccak.keccakF
          (((bytesOf m0.dmem (reg m0 .rdi) 240).drop 32).take 200)).drop 128) ++ wordBytes 0 := by
    have hcap : bytesOf st5.data.dmem (reg m0 .rdi + BitVec.ofNat 64 160) 72 =
        (Keccak.keccakF (((bytesOf m0.dmem (reg m0 .rdi) 240).drop 32).take 200)).drop 128 := by
      refine ext_getD (by simp [length_bytesOf, Keccak.keccakF, Keccak.length_stateBytes])
        fun j hj => ?_
      rw [length_bytesOf] at hj
      have := hK (128 + j) (by rw [Keccak.keccakF, Keccak.length_stateBytes]; omega)
      rw [add_ofNat_add, show 32 + (128 + j) = 160 + j by omega] at this
      rw [getD_bytesOf _ _ hj, add_ofNat_add, hfs5 _ (by omega), ite_neg' (by omega), this,
        Native.Keccak.Proof.getD_drop, getElem_eq_getD, Option.getD_some]
    rw [show wordBytes 0 = List.replicate 8 0 from rfl, bytesOf_state, hcap,
      bytesOf_zero fun i hi => by
        rw [hfs5 i (by omega), ite_neg' (by omega),
          h23 _ (by rw [hfsj _ (by omega)]; omega)
            (by rw [hfsj _ (by omega)]; have := g.fs; omega),
          hfs2 i (by omega), ite_pos' hi],
      bytesOf_zero (n := 128) fun i hi => by
        rw [add_ofNat_add, hfs5 _ (by omega), ite_pos' (by omega)],
      bytesOf_zero (n := 8) (a := _ + BitVec.ofNat 64 232) fun i hi => by
        rw [add_ofNat_add, hfs5 _ (by omega), ite_pos' (by omega)]]
  simp only [PcOk, Sym.eval] at hpc5
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc5]
    refine load_retOf (r := 0) (off := 32) (frAt_add m0) (fun i hi => ?_) (mapped_ret hpre)
    have hsi := toNat_add_ofNat' (a := rspOf m0) (i := i) (by omega)
    show st3.data.dmem.get? _ = _
    rw [← frAt_add, hfr3 _ (by omega) (by omega), frAt_add,
      h02 _ (by rw [hsi, hf]; omega) (by rw [hsi]; have := g.fs; omega)]
  · show st5.data.regs.get64 .rsp = _
    rw [hm5.regs .rsp _ rfl]
    exact frAt_add m0 8
  · intro sponge hsp
    cases hg : sponge.ground with
    | some c => exact absurd (load_tag hpre (stateBytes_ground hsp hg).1) ht
    | none =>
      obtain ⟨-, a, hka, hch, hst⟩ := stateBytes_fresh hsp hg
      rw [hka] at hK hState
      refine ⟨?_, hState ▸ hst _ (length_bytesOf ..)⟩
      have hl : ∀ i < 25, (Env.ofMachine st3.data (regions m0)).load 1 (32 + 8 * i) 8 =
          (Keccak.lane a i).toBitVec := fun i hi => load_lane (r := 1) (off := 32) hK hi
      have h0 := hmF.bytesAt_write (r := 2) (o := 0) (n := 8) (sz := 24) rfl (by omega)
        (freshS_out _ List.mem_cons_self)
      have h1 := hmF.bytesAt_write (r := 2) (o := 8) (n := 8) (sz := 24) rfl (by omega)
        (freshS_out _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h2 := hmF.bytesAt_write (r := 2) (o := 16) (n := 8) (sz := 24) rfl (by omega)
        (freshS_out _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ← wordBytes_ofBitVec] at h0 h1 h2
      have l0 : Env.load _ 1 32 8 = (Keccak.lane a 0).toBitVec := hl 0 (by decide)
      have l1 : Env.load _ 1 40 8 = (Keccak.lane a 1).toBitVec := hl 1 (by decide)
      have l2 : Env.load _ 1 48 8 = (Keccak.lane a 2).toBitVec := hl 2 (by decide)
      have l3 : Env.load _ 1 56 8 = (Keccak.lane a 3).toBitVec := hl 3 (by decide)
      rw [l0, l3, BitVec.add_zero] at h0
      rw [l3, l1] at h1
      rw [l2] at h2
      rw [hch, UInt64.xor_comm (Keccak.lane a 1)]
      exact TreeFold.bytesAt_append (TreeFold.bytesAt_append h0 h1) h2
  · intro p hp
    have hp1 : ¬((reg m0 .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 240) :=
      fun h => hp (.inl (.inl ((inRange_iff g.f).mpr h)))
    have hp2 : ¬((reg m0 .rsi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rsi).toNat + 24) :=
      fun h => hp (.inl (.inr ((inRange_iff g.o).mpr h)))
    have hp3 : ¬((rspOf m0).toNat - 320 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat) := fun h =>
      hp (.inr ((inRange_iff (x := stackBelow m0 320) (n := 320) (by rw [hsb]; omega)).mpr
        (by rw [hsb]; omega)))
    rw [h35 p hp1 hp2, h23 p (by omega) (by omega), h02 p (by rw [hf]; omega) (by omega)]
  · refine ⟨fun r hr => ?_, fun p hp => hmF.kept hwf3 p (hk3 p hp)⟩
    have hkeep : ∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r := hsaved3.1
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm5.regs .rbx _ rfl).trans (hslot (16, .rbx) (by simp [slots]))
    · exact ((hm5.regs .rbp _ rfl).trans (hkeep .rbp rfl)).trans (hm2.regs .rbp _ rfl)
    · exact ((hm5.regs .r12 _ rfl).trans (hkeep .r12 rfl)).trans (hm2.regs .r12 _ rfl)
    · exact ((hm5.regs .r13 _ rfl).trans (hkeep .r13 rfl)).trans (hm2.regs .r13 _ rfl)
    · exact (hm5.regs .r14 _ rfl).trans (hslot (24, .r14) (by simp [slots]))
    · exact ((hm5.regs .r15 _ rfl).trans (hkeep .r15 rfl)).trans (hm2.regs .r15 _ rfl)

end Sample

/-- **`transcript_sample` meets its contract.** -/
theorem sample_spec [Host] {k : Nat} (hp : Placed Sample.code k)
    (hkf : Spec (label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (label Sample.entryLabel) SamplePre SamplePost := by
  intro m0 hpre
  rw [Sample.lbl_entry hp]
  refine exec_then (env := Sample.envAt k m0) (Sample.hb0 hp) Sample.run_b0
    (Sample.wf_regions hpre (fun _ h => h) _ _) nofun (Sample.match_entry (Sample.geo_of hpre))
    fun st hm hpc => ?_
  have hm' : Match (Sample.envAt k m0) (Sample.after Sample.b0 Sample.entryS) st.data := by
    rw [Sample.after_eq Sample.run_b0]
    exact hm
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Nat.add_assoc, Sample.b0_next,
    Sample.lbl_2 hp] at hpc
  by_cases ht : (Sample.envAt k m0).load 1 0 8 = 1#64
  · exact Sample.ground_spec hp hpre hm' (by simpa [ht] using hpc) ht
  · exact Sample.fresh_spec hp hkf hpre hm' (by simpa [ht] using hpc) ht

/-- The round constants' table is 192 bytes. -/
private theorem roundConstsSize_eq : roundConstsSize = 192 := by
  show rcTable.length = 192
  rw [rcTable_eq]
  decide +kernel

/-- `transcript_sample` draws a challenge, from an entry state with every byte outside its regions
unmapped. -/
theorem sample_confined : SampleConfined := by
  intro host kSample kKeccakF hSample hKeccakF sponge m retAddr hyps
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  have hspec := @sample_spec (stripZmmsDfHost host) kSample
    (hSample.toStripZmmsDf Sample.code_noZmmsDf)
    (@keccakF_spec (stripZmmsDfHost host) _
      (hKeccakF.toStripZmmsDf Common.KeccakF.code_noZmmsDf))
  rw [hL] at hspec
  have hcall := callHyps_confine (regions := sampleRegions m) hyps.call (by simp) (by simp)
  have hstate := writableBuf_confine (regions := sampleRegions m) hyps.state (by simp)
  have hout := writableBuf_confine (regions := sampleRegions m) hyps.out (by simp)
  obtain ⟨bytes, hbytes, hat⟩ := stateAt_confine (regions := sampleRegions m) hyps.holds (by simp)
  refine ⟨unmapped_confine _ _, returns_of_post hspec hcall ?_ fun m' ⟨hfun, hsame, hsaved⟩ => ?_⟩
  · exact ⟨hcall.stackOk, rcAt_of_callHyps hcall, hstate.1, hstate.2.1, hout.1, hout.2.1,
      hyps.apart, hstate.2.2.1, hout.2.2.1, roundConstsSize_eq ▸ hstate.2.2.2⟩
  · have hb : bytesOf (confine m (sampleRegions m)).dmem (reg m .rdi) 240 = bytes := by
      have := bytesOf_of_bytesAt hat
      rwa [length_stateBytes hbytes] at this
    obtain ⟨ho, hst⟩ := hfun sponge (hb ▸ hbytes)
    exact ⟨⟨ho, _, hst, bytesAt_bytesOf fun i hi => hsaved.2 _ (hstate.1 i hi)⟩, hsame, hsaved⟩

/-- `transcript_sample` draws a challenge: `sample_confined` on the whole memory, by the frame of
a restricted run. -/
theorem sample_correct : SampleCorrect := fun hSample hKeccakF sponge m retAddr hyps =>
  returns_of_frame (fun _ _ hsub h ↦ ⟨bytesAt_of_memSub hsub h.1, stateAt_of_memSub hsub h.2⟩)
    (sample_confined hSample hKeccakF sponge m retAddr hyps).2

end

end NativeRustcProverX64.Transcript
