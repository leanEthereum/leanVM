module

public import NativeRustcVmArm.Whir.SampleQueries.Tail

/-! Read one window of the challenge and append it to the verified prefix. -/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm hiding InRange Apart Mapped NoWrap SameOutside BytesAt
open NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.SampleQueries NativeRustcVm
open NativeRustcVm.Transcript NativeRustcVm.Whir NativeVm.Model

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {m : MachineData} {k : Nat}

omit [Host] in
private theorem memExtend3 (x : BitVec 64) :
    BitVec.ofInt 64 (x.apply_mem_extend ⟨.UXTX, .E3⟩) = BitVec.ofNat 64 (8 * x.toNat) := by
  simp only [BitVec.apply_mem_extend, BitVec.unsigned, Int.shiftLeft_eq]
  rw [show ((x.toNat : Int) * 2 ^ 3) = ((8 * x.toNat : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast]

private abbrev pushEnv (m st : MachineData) (c : Nat) : Env :=
  Env.ofMachine st [(oA m, 8), (bufSlot (oA m) c, 8)]

private theorem push_wf (h : SampleQueriesPre a s0 m) {st : MachineData} (hf : SFr m st) {c : Nat}
    (hc : c < queryCap) : (pushEnv m st c).WF := by
  obtain ⟨⟨hmo, hno, -, -, -, -⟩, -⟩ := h.2.2.2
  have hm : Mapped m.dmem (oA m) queryBufBytes := hmo
  have hn : NoWrap (oA m) queryBufBytes := hno
  have hq : queryBufBytes = 8 + 8 * queryCap := rfl
  have hsub : 8 + 8 * c + 8 ≤ queryBufBytes := by omega
  refine Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ (hmo i (by have := eight_le; omega)), hn.mono eight_le⟩,
    ⟨fun i hi ↦ hf.kept _ ((hm.sub hsub) i hi), hn.sub hsub⟩, trivial⟩ ?_
  refine List.pairwise_pair.mpr (Or.inl ?_)
  change (oA m).toNat + 8 ≤ (bufSlot (oA m) c).toNat
  have hn : (oA m).toNat + queryBufBytes ≤ 2 ^ 64 := hno
  rw [NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

private theorem push_match {st : MachineData} {c : Nat}
    (ho : st.regs.X19 = m.regs.X3) (hc : st.regs.X29.toNat = c + 1) :
    Match (pushEnv m st c) pushS st := by
  refine match_ofMachine ⟨rfl, by simp, rfl, by simp, trivial⟩ rfl ⟨?_, trivial⟩
    trivial trivial ⟨?_, trivial⟩
  · change st.regs.X19.toBitVec = oA m + BitVec.ofInt 64 0
    rw [ho]; simp
  · simp only [slotAddr, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64,
      Env.base_ofMachine_eq, Env.ofMachine_regs]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    rw [memExtend3, UInt64.toNat_toBitVec, show (st.regs.getXReg .X29).toNat = c + 1 from hc]
    simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
    change oA m + BitVec.ofNat 64 (8 * (c + 1)) = oA m + BitVec.ofNat 64 (8 + 8 * c)
    rw [show 8 * (c + 1) = 8 + 8 * c by omega]

omit [Host] in
private theorem push_written {st : MachineData} {c : Nat} (hwf : (pushEnv m st c).WF) {q : BitVec 64}
    (hq : Written (pushEnv m st c) (after b12 pushS) q) :
    InRange (oA m) 8 q ∨ InRange (bufSlot (oA m) c) 8 q := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hq
  have hrs : ∀ w ∈ (after b12 pushS).mem, (w.r = 0 ∨ w.r = 1) ∧ w.off + w.n ≤ 8 := by native_decide
  obtain ⟨hr | hr, hl⟩ := hrs w hw
  · rw [hr] at hb
    have hb' : (pushEnv m st c).regions[0]? = some (oA m, 8) := rfl
    rw [hb'] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    exact .inl ((Sym.inRange_iff (hwf.noWrap _ _ _ hb') (a := q)).mpr ⟨by omega, by omega⟩)
  · rw [hr] at hb
    have hb' : (pushEnv m st c).regions[1]? = some (bufSlot (oA m) c, 8) := rfl
    rw [hb'] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    exact .inr ((Sym.inRange_iff (hwf.noWrap _ _ _ hb') (a := q)).mpr ⟨by omega, by omega⟩)

omit [Host] in
private theorem spill_load [Labels] {st : MachineData} (hw : WordAt st.dmem (fA m) m.regs.X0) :
    (frameEnv m st).load 0 0 8 = m.regs.X0.toBitVec := by
  apply Top.load_wordAt
  change WordAt st.dmem (fA m + BitVec.ofNat 64 0) m.regs.X0
  rwa [addr_add_zero]

/-- Finish the chunk after the final b12 store. X29 still counts one past the next slot. -/
private theorem reload (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b13Offset)) {j r n : Nat} {s : TState} {qs : List UInt64}
    (hf : SFr m st.data) (hfixed : Fixed m st.data)
    (h22 : st.data.regs.X22.toNat = n) (h25 : st.data.regs.X25.toNat = j)
    (h27 : st.data.regs.X27.toNat = r) (h29 : st.data.regs.X29.toNat = qs.length + 1)
    (hspill : WordAt st.data.dmem (fA m) m.regs.X0)
    (hj : j < cnt m) (hn : n ≤ r) (hlen : qs.length + (r - n) = cnt m)
    (ht : TStateAt st.data.dmem (tA m) a s) (hb : BufWordsAt st.data.dmem (oA m) queryCap qs)
    (hmodel : Prefix s0 m (j + 1) (r - n) s qs) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b5Offset) ∧
      Advance a s0 m j r n s qs u.data) st := by
  refine hf.regsBlock (b13_in_code.trans hp.1 (by simp [b13])) run_b13 hpc rfl rfl rfl
    fun st1 hf1 hd1 hm1 hp1 ↦ ?_
  have hp4 : st1.pc = Host.addrOf (k + b4Offset) := hp1.trans (hp.label label_4_at)
  have hwf := frame_wf h hf1
  have hm := frame_match h hf1
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf hp4 hm fun st2 hm2 hp2 ↦ ?_
  have hf2 := Fr.ofBlock hf1 hm hm2 hwf rfl rfl rfl (by simp)
  have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf rfl).trans hd1
  have hk1 (x : XReg) : st1.data.regs.getXReg x = st.data.regs.getXReg x :=
    reg_of hm1 (r := x) (v := .reg x) (by cases x <;> rfl) rfl
  have hk2 {x : XReg} (hx : (after b4 frameS).reg x = some (.reg x)) :
      st2.data.regs.getXReg x = st.data.regs.getXReg x := (reg_of hm2 hx rfl).trans (hk1 x)
  have e4 : k + b4Offset + b4.length = k + b5Offset := by rw [Nat.add_assoc, b4_next]
  change st2.pc = Host.addrOf (k + b4Offset + b4.length) at hp2
  have e29 : st2.data.regs.X29 = st1.data.regs.X29 - 1 := reg_of hm2 (r := .X29) rfl (by
    sym_simp; exact UInt64.toBitVec_sub.symm)
  have h29' : st1.data.regs.X29.toNat = qs.length + 1 :=
    (congrArg UInt64.toNat (hk1 .X29)).trans h29
  have htptr : st2.data.regs.X23 = m.regs.X0 := reg_of hm2 (r := .X23) (v := .load 0 0 8) rfl
    (spill_load (hd1.symm ▸ hspill))
  refine .done _ ⟨e4 ▸ hp2, hf2, hfixed.move (hk2 (x := .X19) rfl) (hk2 (x := .X20) rfl)
    (hk2 (x := .X21) rfl) (hk2 (x := .X24) rfl),
    (congrArg UInt64.toNat (hk2 (x := .X22) rfl)).trans h22, htptr,
    (congrArg UInt64.toNat (hk2 (x := .X25) rfl)).trans h25,
    congrArg UInt64.toNat (reg_of hm2 (r := .X26) (w := 226) rfl rfl),
    (congrArg UInt64.toNat (hk2 (x := .X27) rfl)).trans h27, ?_, hd2.symm ▸ hspill,
    hj, hn, hlen, hd2.symm ▸ ht, hd2.symm ▸ hb, hmodel⟩
  rw [e29, word_toNat_sub (by rw [h29']; change 1 ≤ qs.length + 1; omega), h29']
  rfl

/-- Either write one window and repeat, or restore the transcript for the next challenge. -/
theorem inner_step (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    (hqb : Spec (Labels.label NativeRustcVmArm.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost)
    {j r n i : Nat} {s : TState} {qs : List UInt64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b10Offset)) (hi : Inner a s0 m j r s qs n i st.data) :
    Eventually (step1 Host.exe) (fun u ↦
      (u.pc = Host.addrOf (k + b10Offset) ∧ Inner a s0 m j r s qs n (i + 1) u.data) ∨
      (u.pc = Host.addrOf (k + b5Offset) ∧
        Advance a s0 m j r n (sq s).2 (qs ++ (chunk (dep m) (sq s).1 n).toList) u.data)) st := by
  have hc := cnt_le h
  have hnr : n ≤ r := hi.chunk_len ▸ Nat.min_le_right _ _
  have hli : qs.length + i < queryCap := by have := hi.len; have := hi.ilt; omega
  have hqc : queryCap = 226 := rfl
  have hdiff : st.data.regs.X26.toBitVec ≠ 0#64 := by
    intro he
    rw [hi.capDiff] at he
    have hv := congrArg (· + BitVec.ofNat 64 queryCap) he
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at hv
    have := congrArg BitVec.toNat hv
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : qs.length + i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : queryCap < 2 ^ 64)] at this
    omega
  refine hi.fr.regsBlock (b10_in_code.trans hp.1 (by simp [b10])) run_b10 hpc rfl rfl rfl
    fun st1 hf1 hd1 hm1 hp1 ↦ ?_
  have k1 (x : XReg) : st1.data.regs.getXReg x = st.data.regs.getXReg x :=
    reg_of hm1 (r := x) (v := .reg x) (by cases x <;> rfl) rfl
  have e10 : k + b10Offset + b10.length = k + b11Offset := by rw [Nat.add_assoc, b10_next]
  simp only [PcOk] at hp1
  sym_simp at hp1
  have hp11 : st1.pc = Host.addrOf (k + b11Offset) := by
    simpa [show (st.data.regs.getXReg .X26).toBitVec ≠ 0#64 from hdiff, e10] using hp1
  have hwf := frame_wf h hf1
  have hm := frame_match h hf1
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) run_b11 hwf hp11 hm fun st2 hm2 hp2 ↦ ?_
  have hf2 := Fr.ofBlock hf1 hm hm2 hwf rfl rfl rfl (by simp)
  have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf rfl).trans hd1
  have k2 (x : XReg) (hx : calleeSaved x = true) : st2.data.regs.getXReg x = st.data.regs.getXReg x :=
    (reg_of hm2 (r := x) (v := .reg x) (by cases x <;> first | rfl | simp [calleeSaved] at hx) rfl).trans (k1 x)
  have e11 : k + b11Offset + b11.length = k + b12Offset := by rw [Nat.add_assoc, b11_next]
  rw [e11] at hp2
  have e0 : st2.data.regs.X0.toBitVec = off (fA m) 8 := reg_val hm2 (r := .X0) (v := .ptr 0 8) rfl
  have hloc := (context h).localOk hf2 (N' := 0) (by simpa using frame_le) (o := 8) (n := 24) (by native_decide)
  have hpre : QueryBitsPre st2.data := by unfold QueryBitsPre; rw [e0]; exact ⟨hloc.1, hloc.2.1⟩
  refine call_then hp2 hqb hpre fun st3 hp3 hq ↦ ?_
  have hsv := hq.2.2
  have hd3 : st3.data.dmem = st.data.dmem := hq.2.1.trans hd2
  have hf3 : SFr m st3.data := hf2.step (W := fun _ ↦ False) hsv.2.1 (by simp)
    (fun p hp ↦ hq.2.1.symm ▸ hp) (fun p _ ↦ by rw [hq.2.1]) (by simp) (by simp)
  have k3 (x : XReg) (hx : calleeSaved x = true) : st3.data.regs.getXReg x = st.data.regs.getXReg x :=
    (hsv.1 x hx).trans (k2 x hx)
  have e1 : st2.data.regs.X1 = st.data.regs.X23 := (reg_of hm2 (r := .X1) rfl rfl).trans (k1 .X23)
  have e2 : st2.data.regs.X2 = m.regs.X1 := (reg_of hm2 (r := .X2) rfl rfl).trans ((k1 .X21).trans hi.regs.depth)
  have hqv : st3.data.regs.X0 = queryBits (sq s).1 (i * dep m) (dep m) := by
    rw [hq.1, e0, e1, e2, hi.shift, hd2, ewOf_of_ewAt hi.challenge]
  let c := qs.length + i
  have hcount : st3.data.regs.X29.toNat = c + 1 :=
    (congrArg UInt64.toNat (k3 .X29 rfl)).trans hi.count
  have hwf3 := push_wf h hf3 hli
  have hmat := push_match (m := m) ((k3 .X19 rfl).trans hi.regs.out) hcount
  refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) run_b12 hwf3 hp3 hmat fun st4 hm4 hp4 ↦ ?_
  have hs : SameOutside st3.data.dmem st4.data.dmem
      (fun q ↦ InRange (oA m) 8 q ∨ InRange (bufSlot (oA m) c) 8 q) :=
    NativeRustcVm.SameOutside.mono (hm4.sameOutside hwf3) (fun _ q ↦ push_written hwf3 q)
  have hout := h.2.2.2.1
  have hN := pre_N h
  have hnF : NoWrap (fA m) 128 := base_noWrap (by have := frame_le; omega)
  have hnO : NoWrap (oA m) queryBufBytes := hout.2.1
  have hsub : 8 + 8 * c + 8 ≤ queryBufBytes := by
    change 8 + 8 * c + 8 ≤ 8 + 8 * queryCap
    change c < queryCap at hli
    omega
  have ho : ∀ q, (InRange (oA m) 8 q ∨ InRange (bufSlot (oA m) c) 8 q) →
      InRange (oA m) queryBufBytes q := by
    rintro q (hq | hq)
    · exact InRange.mono hq (hnO.mono eight_le) hnO le_rfl (Nat.add_le_add_left eight_le _)
    · exact InRange.of_sub hq hnO hsub
  have notF : ∀ q, InRange (oA m) queryBufBytes q → ¬InRange (fA m) 128 q :=
    fun _ hq ↦ Apart.not_inRange (NativeRustcVmArm.Ring.apart_frame hN frame_le hout.2.2.2.2.1) hnO hnF hq
  have hsl : ∀ p ∈ slots, p.1 + 8 ≤ 128 := by native_decide
  have hf4 : SFr m st4.data := hf3.step (Match.sp_eq hmat hm4 rfl) (by simp) (hm4.kept hwf3) hs
    (fun q hq ↦ .inr (.inl (ho q hq))) (fun p hp t ht hq ↦ notF _ (ho _ hq) (by
      rw [addr_add_add]; exact inRange_add (by have := hsl p hp; omega) (by native_decide)))
  have hlen : ((chunk (dep m) (sq s).1 n).toList.take i).length = i := by
    simp only [List.length_take, Array.length_toList, chunk_size, Nat.min_eq_left (Nat.le_of_lt hi.ilt)]
  have hb : BufWordsAt st4.data.dmem (oA m) queryCap
      (qs ++ (chunk (dep m) (sq s).1 n).toList.take (i + 1)) := by
    have hbuf : BufWordsAt st3.data.dmem (oA m) queryCap
        (qs ++ (chunk (dep m) (sq s).1 n).toList.take i) := hd3.symm ▸ hi.buf
    have hcountAt := Match.wordAt_write hm4 (r := 0) (o := 0) (b := oA m) rfl (by native_decide)
      (v := .reg .X29) (by native_decide)
    have hwordAt := Match.wordAt_write hm4 (r := 1) (o := 0) (b := bufSlot (oA m) c) rfl (by native_decide)
      (v := .reg .X0) (by native_decide)
    rw [chunk_take_succ _ _ hi.ilt, ← List.append_assoc]
    refine hbuf.push (by simpa [hlen] using hli) hnO ?_ ?_ (by rw [List.length_append, hlen]; exact hs)
    · have h29 : st3.data.regs.X29 = (c + 1).toUInt64 := by rw [← hcount]; simp
      rw [List.length_append, hlen]
      change WordAt st4.data.dmem (oA m) (c + 1).toUInt64
      rw [← h29]
      change WordAt st4.data.dmem (oA m + BitVec.ofNat 64 0) (UInt64.ofBitVec st3.data.regs.X29.toBitVec) at hcountAt
      rwa [addr_add_zero, UInt64.ofBitVec_toBitVec] at hcountAt
    · rw [List.length_append, hlen, ← hqv]
      change WordAt st4.data.dmem (bufSlot (oA m) c + BitVec.ofNat 64 0)
        (UInt64.ofBitVec st3.data.regs.X0.toBitVec) at hwordAt
      rwa [addr_add_zero, UInt64.ofBitVec_toBitVec] at hwordAt
  have hts : TStateAt st4.data.dmem (tA m) a (sq s).2 := by
    have ht := hd3.symm ▸ hi.ts
    have hfp := ht.footprint
    exact ht.frame (hm4.kept hwf3) (fun q hq ↦ ⟨Apart.not_inRange hout.2.2.1 hnO hfp.1.2 (ho q hq),
      Apart.not_inRange hout.2.2.2.1 hnO hfp.2.1.2 (ho q hq)⟩) hs
  have hw : WordAt st3.data.dmem (fA m) m.regs.X0 := hd3.symm ▸ hi.spill
  have hew : BytesAt st3.data.dmem (off (fA m) 8) (ewBytes (sq s).1) := hd3.symm ▸ hi.challenge
  have hspill : WordAt st4.data.dmem (fA m) m.regs.X0 :=
    hw.of_sameOutside hs fun z hz hq ↦
      notF _ (ho _ hq) (inRange_add (by rw [NativeRustcVm.length_wordBytes] at hz; omega) (by native_decide))
  have hchallenge : EWAt st4.data.dmem (off (fA m) 8) (sq s).1 :=
    hew.of_sameOutside hs fun z hz hq ↦
      notF _ (ho _ hq) (by rw [show (off (fA m) 8 + BitVec.ofNat 64 z) = fA m + BitVec.ofNat 64 (8 + z)
        from addr_add_add _ _ _]; exact inRange_add (by rw [length_ewBytes] at hz; omega) (by native_decide))
  have k4 {x : XReg} (hx : (after b12 pushS).reg x = some (.reg x)) (hsv : calleeSaved x = true) :
      st4.data.regs.getXReg x = st.data.regs.getXReg x := (reg_of hm4 hx rfl).trans (k3 x hsv)
  have k19 : st4.data.regs.X19 = m.regs.X3 := reg_of hm4 (r := .X19) (v := .ptr 0 0) rfl (by
    simp [Sym.eval, Env.base_ofMachine_eq])
  have hf4regs : Fixed m st4.data := ⟨k19, (k4 (x := .X20) rfl rfl).trans hi.regs.count,
    (k4 (x := .X21) rfl rfl).trans hi.regs.depth,
    (congrArg UInt64.toNat (k4 (x := .X24) rfl rfl)).trans hi.regs.per⟩
  have h22 : st4.data.regs.X22.toNat = n := (congrArg UInt64.toNat (k4 (x := .X22) rfl rfl)).trans hi.chunkCount
  have h25 : st4.data.regs.X25.toNat = j := (congrArg UInt64.toNat (k4 (x := .X25) rfl rfl)).trans hi.iterations
  have h27 : st4.data.regs.X27.toNat = r := (congrArg UInt64.toNat (k4 (x := .X27) rfl rfl)).trans hi.remaining
  have h29 : st4.data.regs.X29.toNat = qs.length + (i + 1) + 1 := by
    rw [show st4.data.regs.X29 = st3.data.regs.X29 + 1 from reg_of hm4 (r := .X29) rfl (by
        sym_simp; exact UInt64.toBitVec_add.symm),
      word_toNat_add (by rw [hcount]; change c + 1 + 1 < 2 ^ 64; change c < queryCap at hli; omega), hcount]
    change c + 1 + 1 = _
    dsimp [c]; omega
  have h28' : st3.data.regs.X28.toNat = n - i := (congrArg UInt64.toNat (k3 .X28 rfl)).trans hi.chunkLeft
  have ev : st3.data.regs.X28.toBitVec = 1#64 ↔ i + 1 = n := by
    have := hi.ilt
    constructor
    · intro he; have hh : st3.data.regs.X28.toNat = 1 := congrArg BitVec.toNat he; omega
    · intro he; exact word_bits (by omega : st3.data.regs.X28.toNat = 1)
  simp only [PcOk] at hp4
  sym_simp at hp4
  change st4.pc = (if (!(st3.data.regs.X28.toBitVec == 1#64)) = true then Labels.label ".LSampleQueries_9"
    else Host.addrOf (k + b12Offset + b12.length)) at hp4
  have etest : (st3.data.regs.X28.toBitVec == 1#64) = decide (i + 1 = n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, ev]
  rw [etest] at hp4
  by_cases hdone : i + 1 = n
  · have e12 : k + b12Offset + b12.length = k + b13Offset := by rw [Nat.add_assoc, b12_next]
    have hp13 : st4.pc = Host.addrOf (k + b13Offset) := by simpa [hdone, e12] using hp4
    rw [hdone, chunk_take_all] at hb
    rw [hdone] at h29
    have hl : (qs ++ (chunk (dep m) (sq s).1 n).toList).length = qs.length + n := by simp [chunk_size]
    exact Eventually.mono (reload hp h hp13 hf4 hf4regs h22 h25 h27 (hl.symm ▸ h29) hspill hi.jlt hnr
      (by rw [hl]; have := hi.len; omega) hts hb (hi.chunk_len ▸ auxP_next hi.model hi.jlt hi.nonzero))
      (fun _ hh ↦ .inr hh)
  · have hp10 : st4.pc = Host.addrOf (k + b10Offset) := by
      simpa [hdone, hp.label (j := b10Offset) label_9_at] using hp4
    have hd := hi.dle
    have hl := hi.ilt
    have h23 : st4.data.regs.X23.toNat = (i + 1) * dep m := by
      have h23' : st3.data.regs.X23.toNat = i * dep m := (congrArg UInt64.toNat (k3 .X23 rfl)).trans hi.shift
      have h21' : st3.data.regs.X21.toNat = dep m := congrArg UInt64.toNat ((k3 .X21 rfl).trans hi.regs.depth)
      rw [show st4.data.regs.X23 = st3.data.regs.X23 + st3.data.regs.X21 from reg_of hm4 (r := .X23) rfl (by
          sym_simp; exact UInt64.toBitVec_add.symm),
        word_toNat_add (by rw [h23', h21']; have hh := Nat.mul_le_mul_left i hd; omega),
        h23', h21', Nat.add_mul, Nat.one_mul]
    have h26 : st4.data.regs.X26.toBitVec = BitVec.ofNat 64 (qs.length + (i + 1)) - BitVec.ofNat 64 queryCap := by
      have hv := reg_val hm4 (r := .X26) rfl
      sym_simp at hv
      change st4.data.regs.X26.toBitVec = st3.data.regs.X26.toBitVec + 1#64 at hv
      have ea : BitVec.ofNat 64 (qs.length + (i + 1)) = BitVec.ofNat 64 (qs.length + i) + 1#64 := by
        rw [← Nat.add_assoc, BitVec.ofNat_add]
      rw [hv, show st3.data.regs.X26 = st.data.regs.X26 from k3 .X26 rfl, hi.capDiff, ea,
        BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      ac_rfl
    have h28 : st4.data.regs.X28.toNat = n - (i + 1) := by
      rw [show st4.data.regs.X28 = st3.data.regs.X28 - 1 from reg_of hm4 (r := .X28) rfl (by
          sym_simp; exact UInt64.toBitVec_sub.symm),
        word_toNat_sub (by rw [h28']; change 1 ≤ n - i; omega), h28']
      change n - i - 1 = n - (i + 1)
      omega
    exact .done _ (.inl ⟨hp10, hf4, hf4regs, h22, h23, h25, h26, h27, h28, h29, hspill,
      hchallenge, hi.jlt, hi.len, hi.nonzero, hi.dpos, hi.dle, hi.chunk_len, by omega, hts, hb, hi.model⟩)

end

end NativeRustcVmArm.Whir.SampleQueries
