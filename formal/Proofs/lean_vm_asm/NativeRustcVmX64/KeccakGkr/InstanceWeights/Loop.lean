module

public import NativeRustcVmX64.KeccakGkr.InstanceWeights.Items

/-! Read one `RMFE_EMBED` mask and write one cubic element per turn of the outer loop. -/

namespace NativeRustcVmX64.KeccakGkr.InstanceWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.InstanceWeights
open NativeRustcVm.Transcript (off off_add off_off off_zero toNat_off bytesAt_congr Mapped.keeps
  inRange_off_self not_inRange_of_apart)

@[expose] public section

abbrev weightsOff : Nat := 24
abbrev weightsN : Nat := 384

/-- The two loop inputs and the frame at the start of the outer loop. -/
structure LoopInput [Labels] (d : MachineData) (f : BitVec 64) (s : EW) : Prop where
  frameMap : NativeRustcVm.Mapped d.dmem f 1032
  frameNw : NativeRustcVm.NoWrap f 1032
  embedMap : NativeRustcVm.Mapped d.dmem embedRegion.addr 128
  embedNw : NativeRustcVm.NoWrap embedRegion.addr 128
  embedApart : NativeRustcVm.Apart f 1032 embedRegion.addr 128
  embedding : EmbedAt d
  powers : NativeRustcVm.EWsAt d.dmem (off f powOff) (powers s 24).toList
  rax : reg d .rax = off f (powOff + 16)
  rcx : reg d .rcx = embedRegion.addr
  r14 : reg d .r14 = off f weightsOff

/-- The prefix already written, together with the exact write footprint. -/
structure LoopHead (d : MachineData) (f : BitVec 64) (s : EW) (e : Nat) (st : MachineData) : Prop where
  same : NativeRustcVm.SameOutside d.dmem st.dmem (NativeRustcVm.InRange (off f weightsOff) weightsN)
  kept : Kept d.dmem st.dmem
  stable : ∀ r ∈ outerRegs, reg st r = reg d r
  count : reg st .r12 = BitVec.ofNat 64 e
  rows : ElemsAt st.dmem (off f weightsOff) (fun i ↦ (keccakInstanceWeights s).getD i 0) e

end

public section

private theorem embed_size : rmfeEmbedW.size = 16 := by
  simp [rmfeEmbedW, NativeVm.Equiv.rmfeEmbed_length]

variable [Host] {k : Nat} {d : MachineData} {f : BitVec 64} {s : EW}

private theorem mask_start (hp : Placed code k) (hc : LoopInput d f s) {e : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (he : e < 16) (hI : LoopHead d f s e st.data) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (k + b10Offset) ∧
      t.data.dmem = st.data.dmem ∧ (∀ r ∈ outerRegs ++ [.r12], reg t.data r = reg st.data r) ∧
      reg t.data .r8 = (rmfeEmbedW.getD e 0).toBitVec ∧ BitHead t.data (off f powOff) s e 0 t.data) st := by
  let a := embedRegion.addr
  let env := Env.ofMachine st.data [(a, 128)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨Mapped.keeps hc.embedMap hI.kept, hc.embedNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hrcx : reg st.data .rcx = a := (hI.stable .rcx (by simp [outerRegs])).trans hc.rcx
  have hcnt : (reg st.data .r12).toNat < 16 := by
    rw [hI.count, toNat_ofNat_lt (by omega)]; exact he
  have hmatch : Match env maskS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by change reg st.data .rcx = a + 0#64; rwa [BitVec.add_zero],
      trivial⟩ trivial ⟨hcnt, trivial⟩ trivial
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf nofun hpc hmatch fun t hm hpc' ↦ ?_
  obtain ⟨hmem, hat, hcx, h9, h10, hdx, hsi, hdi, h8⟩ := ok_b6
  have hr (r : Reg64) (hr : r ∈ outerRegs ++ [.r12]) : reg t.data r = reg st.data r := by
    change r ∈ [Reg64.rsp, .rax, .rbx, .rcx, .r14, .rbp, .r12] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact atoms_eq hm hat (by simp)
    · exact atoms_eq hm hat (by simp)
    · exact atoms_eq hm hat (by simp)
    · exact (hm.regs _ _ hcx).trans (by change a + 0#64 = _; rw [BitVec.add_zero, hrcx])
    · exact atoms_eq hm hat (by simp)
    · exact atoms_eq hm hat (by simp)
    · exact atoms_eq hm hat (by simp)
  have hw : NativeRustcVm.WordAt st.data.dmem (off a (8 * e)) (rmfeEmbedW.getD e 0) := by
    have he' : e < rmfeEmbedW.toList.length := by simpa [embed_size] using he
    have hw := (NativeRustcVm.Transcript.wordsAt_iff.mp hc.embedding) e he'
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem he', Option.getD_some]
    refine bytesAt_congr hw fun i hi ↦ hI.same _ fun hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    apply not_inRange_of_apart (Apart.symm' hc.embedApart) hc.embedNw hc.frameNw _
      (off_in hc.frameNw (by decide : weightsOff + weightsN ≤ 1032) hq)
    rw [off_add]
    exact inRange_off_self (by omega) (by native_decide)
  have hl := load_of_wordAt (env := env) (r := 0) (o := 8 * e) hw
  refine .done _ ⟨hpc'.trans (label_of_infix hp b10_in_code rfl), hm.dmem_eq hwf hmem, hr, ?_, ?_⟩
  · rw [show reg t.data .r8 = _ from hm.regs _ _ h8]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Nat.zero_add]
    rw [show env.regs .r12 = _ from hI.count]
    rw [show (BitVec.ofNat 64 e * 8#64).toNat = 8 * e by
      rw [BitVec.toNat_mul, toNat_ofNat_lt (by omega), show (8#64).toNat = 8 from rfl]
      omega, hl]
  · refine ⟨rfl, fun _ _ ↦ rfl, ?_, hm.regs _ _ h10, ?_, ?_, ?_⟩
    · exact (hm.regs _ _ h9).trans ((hI.stable .rax (by simp [outerRegs])).trans (hc.rax.trans (by rw [off_off])))
    · rw [partialWeight_zero]; exact hm.regs _ _ hdx
    · rw [partialWeight_zero]; exact hm.regs _ _ hsi
    · rw [partialWeight_zero]; exact hm.regs _ _ hdi

private theorem store_weight (hp : Placed code k) (hc : LoopInput d f s) {e : Nat} {st : MachineState}
    (he : e < 16) (hpc : st.pc = Host.addrOf (k + b5Offset)) (hI : LoopHead d f s e st.data)
    (hdx : reg st.data .rdx = ((keccakInstanceWeights s).getD e 0).c0.toBitVec)
    (hsi : reg st.data .rsi = ((keccakInstanceWeights s).getD e 0).c1.toBitVec)
    (hdi : reg st.data .rdi = ((keccakInstanceWeights s).getD e 0).c2.toBitVec) :
    Eventually (step1 Host.exe) (fun u ↦ ((e + 1 < 16 ∧ u.pc = Host.addrOf (k + b6Offset)) ∨
        (e + 1 = 16 ∧ u.pc = Host.addrOf (k + b12Offset))) ∧ LoopHead d f s (e + 1) u.data) st := by
  let b := off (off f weightsOff) (24 * e)
  let env := Env.ofMachine st.data [(b, 24)] (fun _ ↦ 0) 0
  have hf := hc.frameNw
  change f.toNat + 1032 ≤ 2 ^ 64 at hf
  have hb : b = off f (weightsOff + 24 * e) := off_off _ _ _
  have hbound : weightsOff + 24 * e + 24 ≤ 1032 := by change 24 + 24 * e + 24 ≤ 1032; omega
  have hn : b.toNat = f.toNat + (weightsOff + 24 * e) := by rw [hb, toNat_off (by omega)]
  have hbase : (off f weightsOff).toNat = f.toNat + 24 := toNat_off (by omega)
  have hbmap : NativeRustcVm.Mapped st.data.dmem b 24 := by
    rw [hb]; exact mapped_off (Mapped.keeps hc.frameMap hI.kept) hbound
  have hbn : NativeRustcVm.NoWrap b 24 := by change b.toNat + 24 ≤ 2 ^ 64; rw [hn]; omega
  have hwf : env.WF := Env.wf_of ⟨⟨hbmap, hbn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hidx : (weightOffS.eval env) = BitVec.ofNat 64 (24 * e) := by
    apply BitVec.eq_of_toNat_eq
    simp only [weightOffS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
      show env.regs .r12 = _ from hI.count, toNat_ofNat_lt (show e < 2 ^ 64 by omega),
      show (2#64).toNat = 2 from rfl, show (8#64).toNat = 8 from rfl]
    rw [Nat.mod_eq_of_lt (show e * 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show e + e * 2 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (e + e * 2) * 8 < 2 ^ 64 by omega), toNat_ofNat_lt (show 24 * e < 2 ^ 64 by omega)]
    omega
  have hmatch : Match env storeS st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by
      change reg st.data .r14 + weightOffS.eval env = b + 0#64
      rw [(hI.stable .r14 (by simp [outerRegs])).trans hc.r14, hidx, BitVec.add_zero], trivial⟩
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf nofun hpc hmatch fun t hm hpc' ↦ ?_
  obtain ⟨hat, h12, hws, hw⟩ := ok_b5
  have hs : NativeRustcVm.SameOutside st.data.dmem t.data.dmem (NativeRustcVm.InRange b 24) :=
    sameOutside_region hwf hm (r := 0) rfl fun w hw' ↦ ⟨(hws w hw').1, Nat.zero_le _, (hws w hw').2⟩
  have hrow := Match.ewAt_write hm (r := 0) (o := 0) rfl (by native_decide)
    (fun i hi ↦ by rw [Nat.zero_add]; exact (hw i hi).1)
    (fun i hi ↦ (hw i hi).2.1) (fun i hi ↦ (hw i hi).2.2)
  simp only [off_zero, Sym.eval, show env.regs .rdx = _ from hdx, show env.regs .rsi = _ from hsi,
    show env.regs .rdi = _ from hdi, UInt64.ofBitVec_toBitVec] at hrow
  have hrows : ElemsAt t.data.dmem (off f weightsOff) (fun i ↦ (keccakInstanceWeights s).getD i 0) (e + 1) := by
    refine ElemsAt.grow hI.rows (by rw [hbase]; omega) hs fun j hj ↦ ?_
    rw [show j = 0 by omega, Nat.add_zero]; exact hrow
  have hcount : reg t.data .r12 = BitVec.ofNat 64 (e + 1) := by
    rw [show reg t.data .r12 = _ from hm.regs _ _ h12]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env.regs .r12 = _ from hI.count, add_ofNat']
  have hnew : LoopHead d f s (e + 1) t.data := ⟨fun q hq ↦
    (hs q (fun h ↦ hq (off_in (N := weightsN) (o := 24 * e)
      (by change (off f weightsOff).toNat + 384 ≤ 2 ^ 64; rw [hbase]; omega)
      (by change 24 * e + 24 ≤ 384; omega) h))).trans
      (hI.same q hq), kept_trans hI.kept (hm.kept hwf),
    fun r hr ↦ (atoms_eq hm hat hr).trans (hI.stable r hr), hcount, hrows⟩
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hpc'
  rw [show env.regs .r12 = _ from hI.count, add_ofNat', beq_ofNat (by omega) (by omega)] at hpc'
  by_cases h : e + 1 = 16
  · rw [decide_eq_true h] at hpc'
    exact .done _ ⟨Or.inr ⟨h, hpc'.trans (label_of_infix hp b12_in_code rfl)⟩, hnew⟩
  · rw [decide_eq_false h] at hpc'
    simp only [Bool.false_eq_true, ite_false] at hpc'
    exact .done _ ⟨Or.inl ⟨by omega, hpc'.trans (by rw [Nat.add_assoc, b5_next])⟩, hnew⟩

private theorem item_step (hp : Placed code k) (hc : LoopInput d f s) {e : Nat} {st : MachineState}
    (he : e < 16) (hpc : st.pc = Host.addrOf (k + b6Offset)) (hI : LoopHead d f s e st.data) :
    Eventually (step1 Host.exe) (fun u ↦ ((e + 1 < 16 ∧ u.pc = Host.addrOf (k + b6Offset)) ∨
        (e + 1 = 16 ∧ u.pc = Host.addrOf (k + b12Offset))) ∧ LoopHead d f s (e + 1) u.data) st := by
  have hpow : NativeRustcVm.EWsAt st.data.dmem (off f powOff) (powers s 24).toList := by
    refine bytesAt_congr hc.powers fun i hi ↦ hI.same _ fun hq ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, powers_size] at hi
    rw [off_add] at hq
    exact off_disj (hN := hc.frameNw) (o := weightsOff) (n := weightsN) (o' := powOff) (n' := 576)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide) (Or.inl (by native_decide)) hq
      (by rw [← off_off]; exact inRange_off_self hi (by native_decide))
  have hfn := hc.frameNw
  change f.toNat + 1032 ≤ 2 ^ 64 at hfn
  have hn : NativeRustcVm.NoWrap (off f powOff) 576 := by
    change (off f powOff).toNat + 576 ≤ 2 ^ 64
    rw [toNat_off (show f.toNat + 408 < 2 ^ 64 by omega)]; omega
  refine (mask_start hp hc hpc he hI).bind fun t ⟨hpc, htd, htr, ht8, ht⟩ ↦ ?_
  have hpT : NativeRustcVm.EWsAt t.data.dmem (off f powOff) (powers s 24).toList := by rw [htd]; exact hpow
  have hmT : NativeRustcVm.Mapped t.data.dmem (off f powOff) 576 := by
    rw [htd]; exact mapped_off (Mapped.keeps hc.frameMap hI.kept) (by native_decide)
  refine (bit_loop hp hpc ht ht8 hpT hmT hn).bind fun u ⟨hpc', hu⟩ ↦ ?_
  have hd := hu.same.trans htd
  have hstable (r : Reg64) (hr : r ∈ outerRegs ++ [.r12]) : reg u.data r = reg st.data r :=
    (hu.stable r (by
      rw [show [Reg64.r12, .r8] = [.r12] ++ [.r8] from rfl, ← List.append_assoc]
      exact List.mem_append_left _ hr)).trans (htr r hr)
  have hi : LoopHead d f s e u.data := ⟨by rw [hd]; exact hI.same, by rw [hd]; exact hI.kept,
    fun r hr ↦ (hstable r (List.mem_append_left _ hr)).trans (hI.stable r hr),
    (hstable .r12 (by simp)).trans hI.count, by rw [hd]; exact hI.rows⟩
  exact store_weight hp hc he hpc' hi
    (by simpa only [partialWeight_done s he] using hu.rdx)
    (by simpa only [partialWeight_done s he] using hu.rsi)
    (by simpa only [partialWeight_done s he] using hu.rdi)

/-- Fill the sixteen weights; no byte outside the weights is modified in this loop. -/
theorem items_loop (hp : Placed code k) (hc : LoopInput d f s) {st : MachineState} (hd : st.data = d)
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (hzero : reg st.data .r12 = 0#64) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = Host.addrOf (k + b12Offset) ∧ LoopHead d f s 16 t.data) st :=
  loop (fun n t ↦ ∃ e, n = 16 - e ∧ e < 16 ∧ t.pc = Host.addrOf (k + b6Offset) ∧ LoopHead d f s e t.data)
    (fun _ _ ⟨e, hn, he, hpc, hI⟩ ↦ (item_step hp hc he hpc hI).mono fun _ ⟨h, hI⟩ ↦ by
      rcases h with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
      · exact Or.inr ⟨16 - (e + 1), by omega, e + 1, rfl, hlt, hpc, hI⟩
      · exact Or.inl ⟨hpc, heq ▸ hI⟩)
    ⟨0, rfl, by native_decide, hpc, hd.symm ▸ ⟨fun _ _ ↦ rfl, fun _ h ↦ h, fun _ _ ↦ rfl,
      hd ▸ hzero, fun _ h ↦ absurd h (by omega)⟩⟩

end

end NativeRustcVmX64.KeccakGkr.InstanceWeights
