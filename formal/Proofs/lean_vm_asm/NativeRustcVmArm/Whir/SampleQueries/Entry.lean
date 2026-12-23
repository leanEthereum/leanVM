module

public import NativeRustcVmArm.Whir.SampleQueries.Calls
public meta import NativeRustcVm.Whir.Rep
public meta import NativeRustcVmArm.Whir.SampleQueries.Exec

/-!
# `sample_queries`: the entry

The prologue reserves 128 bytes and clears the query count, then reads the depth table only
when the depth is in its domain.
-/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.SampleQueries
open NativeRustcVm (BufWordsAt WordsAt WordAt)

public section

variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {m0 : MachineData}

/-- The entry's environment: the frame, the output's count word. -/
abbrev entryEnv (m0 : MachineData) : Env :=
  Env.ofMachine m0 [(fA m0, 128), (oA m0, 8)]

omit [Labels] in
theorem eight_le : 8 ≤ queryBufBytes := by native_decide

theorem entry_wf (h : SampleQueriesPre a s0 m0) : (entryEnv m0).WF := by
  have hN := pre_N h
  have hNv := frame_le
  obtain ⟨⟨hmo, hno, hot, hod, hos, hor⟩, -⟩ := h.2.2.2
  refine Env.wf_of ⟨⟨?_, base_noWrap (by omega)⟩, ⟨?_, ?_⟩, trivial⟩ ?_
  · have hmap := (pre_stack h).2.2
    intro i hi
    have := hmap (sampleQueriesStack - 128 + i) (by omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 sampleQueriesStack +
      BitVec.ofNat 64 (sampleQueriesStack - 128 + i) = fA m0 + BitVec.ofNat 64 i by
      change base m0 sampleQueriesStack + BitVec.ofNat 64 (sampleQueriesStack - 128 + i) =
        base m0 128 + BitVec.ofNat 64 i
      rw [← base_add (F := 128) hNv hN, NativeRustcVm.addr_add_add]] at this
  · exact NativeRustcVm.Mapped.mono hmo eight_le
  · exact NativeRustcVm.NoWrap.mono hno eight_le
  · refine List.pairwise_pair.mpr ?_
    have e1 := base_toNat (m0 := m0) (F := 128) (by omega)
    have e2 := base_toNat (m0 := m0) (F := sampleQueriesStack) hN
    have := hos
    unfold Apart at this ⊢
    simp only [stackBelow] at this
    show (fA m0).toNat + 128 ≤ m0.regs.X3.toBitVec.toNat ∨
      m0.regs.X3.toBitVec.toNat + 8 ≤ (fA m0).toNat
    rw [show m0.regs.SP.toBitVec - BitVec.ofNat 64 sampleQueriesStack = base m0 sampleQueriesStack
      from rfl, e2] at this
    have := eight_le
    change (fA m0).toNat = m0.regs.SP.toNat - 128 at e1
    rw [e1]
    omega

/-- **The frame after the prologue**, from the entry's environment: the slots written, the other
writes in the frame or the count word. -/
theorem fr_entry (h : SampleQueriesPre a s0 m0) {S : SState} {st : MachineData}
    (hm : Match (entryEnv m0) S st) (hsp : S.sp = .ptr 0 0) (hok : slotsOk S slots = true)
    (hmem : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 128) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8)) :
    SFr m0 st where
  sp := by rw [hm.sp, hsp]; simp [Sym.eval]
  keep r hr := by cases hr
  slots p hp := by
    have hw := hm.bytesAt_write (r := 0) (o := p.1) (n := 8) (b := fA m0) (sz := 128) rfl
      (by simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            native_decide)
      (v := .reg p.2) fun i hi ↦ slotsOk_iff hok p hp i hi
    rw [wordBytes_reg] at hw
    exact hw
  same q hq := by
    have hN := pre_N h
    have hwf := entry_wf h
    obtain ⟨⟨hmo, hno, -⟩, -⟩ := h.2.2.2
    refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq ?_
    rcases hmem w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩
    · rw [hr] at hb
      cases hb
      left
      have hF := frame_le
      have e1 := base_toNat (m0 := m0) (F := 128) (by omega)
      rw [Sym.inRange_iff (base_noWrap hN), base_toNat hN]
      rw [e1] at h1 h2
      omega
    · rw [hr] at hb
      cases hb
      right; left
      rw [Sym.inRange_iff hno]
      have := eight_le
      change (oA m0).toNat + w.off ≤ q.toNat at h1
      change q.toNat < (oA m0).toNat + w.off + w.n at h2
      show (oA m0).toNat ≤ q.toNat ∧ q.toNat < (oA m0).toNat + queryBufBytes
      omega
  kept := hm.kept (entry_wf h)

/-- The first loop's dispatch, before either returning for count zero or setting up its counters. -/
structure Ready (a : NativeRustcVm.Region) (s : TState) (m st : MachineData) : Prop where
  fr : SFr m st
  regs : Fixed m st
  transcript : st.regs.X23 = m.regs.X0
  ts : TStateAt st.dmem (tA m) a s
  buf : BufWordsAt st.dmem (oA m) queryCap []

omit [Labels] in
private theorem byteVal (v : Nat) (hv : v < 256) :
    BitVec.ofInt 64 (Int.ofBytes [UInt8.ofNat v]) = BitVec.ofNat 64 v := by
  rw [ofBytes_natCast, BitVec.ofInt_natCast, ofBytes_eq_leNat]
  simp only [NativeRustcVm.leNat, List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
  rw [show (UInt8.ofNat v).toNat = v from UInt8.toNat_ofNat_of_lt hv]

private abbrev perEnv (st : MachineData) : Env := Env.ofMachine st [(rodataAddr .perChallenge, 193)]

private theorem tableValue {st : MachineData} (hf : SFr m0 st) (h : SampleQueriesPre a s0 m0)
    {i : Nat} (hi : i < 193) :
    (perEnv st).load 0 i 1 = BitVec.ofNat 64 (192 / i) := by
  rw [Env.load_of_bytesAt (env := perEnv st) (r := 0)
    (n := 1) (bs := [UInt8.ofNat (192 / i)]) rfl (perChallenge_byte (per_at h hf) hi),
    byteVal _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by native_decide))]

omit [Labels] in
private theorem proWrites : ∀ w ∈ (after b0 entryS).mem,
    (w.r = 0 ∧ w.off + w.n ≤ 128) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8) := by
  native_decide

private theorem afterPrologue (h : SampleQueriesPre a s0 m0) {st : MachineData}
    (hm : Match (entryEnv m0) (after b0 entryS) st) :
    SFr m0 st ∧ TStateAt st.dmem (tA m0) a s0 ∧ BufWordsAt st.dmem (oA m0) queryCap [] := by
  have hwf := entry_wf h
  have hf := fr_entry h hm rfl (by native_decide) proWrites
  have hcnt := Match.wordAt_write hm (r := 1) (o := 0) rfl (by native_decide) (v := .lit 0) (by native_decide)
  have hts := h.2.1
  have hout := h.2.2.2.1
  have hloc : OutOk st (tA m0) a (fA m0 + BitVec.ofNat 64 0) 128 0 :=
    (context h).localOk hf (by simpa using frame_le) (o := 0) (n := 128) (by native_decide)
  have hfr : OutOk st (tA m0) a (fA m0) 128 0 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hloc
  refine ⟨hf, ?_, ⟨by simp, ?_, by intro i hi; cases hi⟩⟩
  · refine hts.frame hf.kept ?_ (hm.sameOutside hwf)
    rintro q ⟨w, hw, b, sz, hb, h1, h2⟩
    rcases proWrites w hw with ⟨hr, hle⟩ | ⟨hr, hle⟩
    · rw [hr] at hb
      have he : (entryEnv m0).regions[0]? = some (fA m0, 128) := rfl
      rw [he] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      have hi : InRange (fA m0) 128 q := (Sym.inRange_iff hfr.2.1).mpr ⟨by omega, by omega⟩
      exact ⟨NativeRustcVm.Apart.not_inRange hfr.2.2.1 hfr.2.1 hts.footprint.1.2 hi,
        NativeRustcVm.Apart.not_inRange hfr.2.2.2.1 hfr.2.1 hts.footprint.2.1.2 hi⟩
    · rw [hr] at hb
      have he : (entryEnv m0).regions[1]? = some (oA m0, 8) := rfl
      rw [he] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      change m0.regs.X3.toBitVec.toNat + w.off ≤ q.toNat at h1
      change q.toNat < m0.regs.X3.toBitVec.toNat + w.off + w.n at h2
      have hi : InRange (oA m0) queryBufBytes q :=
        (Sym.inRange_iff hout.2.1).mpr ⟨by omega, by have := eight_le; omega⟩
      exact ⟨NativeRustcVm.Apart.not_inRange hout.2.2.1 hout.2.1 hts.footprint.1.2 hi,
        NativeRustcVm.Apart.not_inRange hout.2.2.2.1 hout.2.1 hts.footprint.2.1.2 hi⟩
  · change WordAt st.dmem (oA m0) (UInt64.ofBitVec 0#64)
    simpa only [Sym.eval, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hcnt

private theorem tableWf {st : MachineData} (h : SampleQueriesPre a s0 m0) (hf : SFr m0 st) :
    (perEnv st).WF := by
  have hb := per_at h hf
  have hn := h.1.2.2.1.noWrap .perChallenge
  rw [perChallenge_length] at hn
  refine Env.wf_of ⟨⟨fun i hi ↦ ?_, hn⟩, trivial⟩ (List.pairwise_singleton _ _)
  change (st.dmem.get? (rodataAddr .perChallenge + BitVec.ofNat 64 i)).isSome
  rw [hb i (by rw [perChallenge_length]; exact hi)]
  rfl

private theorem tableMatch {st : MachineData} (hi : st.regs.X21.toNat < 193) :
    Match (perEnv st) perS st :=
  match_ofMachine ⟨rfl, by simp, trivial⟩ rfl trivial ⟨rfl, trivial⟩ ⟨hi, trivial⟩ trivial

end

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {m0 : MachineData} {k : Nat}

/-- Clear the query buffer's length, leaving the machine ready to sample at b2. -/
public theorem enter (hp : Placed code k) (h : SampleQueriesPre a s0 m0) :
    Eventually (step1 Host.exe) (fun u ↦
      u.pc = Host.addrOf (k + b2Offset) ∧ Ready a s0 m0 u.data) ⟨m0, Labels.label entryLabel⟩ := by
  rw [hp.label (j := b0Offset) entry_at]
  have hwf := entry_wf h
  have hm : Match (entryEnv m0) entryS m0 := by
    refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned (pre_stack h) frame_le rfl, rfl, by simp,
      trivial⟩ ?_ ?_ trivial trivial trivial
    · change m0.regs.SP.toBitVec = (m0.regs.SP.toBitVec - 128#64) + 128#64
      rw [BitVec.sub_add_cancel]
    · exact ⟨by change (oA m0) = (oA m0) + BitVec.ofInt 64 0; simp, trivial⟩
  have inf : ∀ {ds : List Directive} {i : Nat}, ds.IsInfixAt code i → ds ≠ [] →
      ds.IsInfixAt Host.prog (k + i) := fun h hn ↦ h.trans hp.1 hn
  refine exec_then (inf b0_in_code (by simp [b0])) run_b0 hwf hm fun u hu hpu ↦ ?_
  obtain ⟨hf, ht, hb⟩ := afterPrologue h hu
  have ho : u.data.regs.X19 = m0.regs.X3 := by
    apply UInt64.toBitVec_inj.mp
    have he := hu.regs .X19 (.ptr 1 0) rfl
    change u.data.regs.X19.toBitVec = (oA m0) + BitVec.ofInt 64 0 at he
    simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using he
  have hn : u.data.regs.X20 = m0.regs.X2 := UInt64.toBitVec_inj.mp (hu.regs .X20 (.reg .X2) rfl)
  have hd : u.data.regs.X21 = m0.regs.X1 := UInt64.toBitVec_inj.mp (hu.regs .X21 (.reg .X1) rfl)
  have htptr : u.data.regs.X23 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hu.regs .X23 (.reg .X0) rfl)
  have e0 : k + b0Offset + b0.length = k + b1Offset := by rw [Nat.add_assoc, b0_next]
  simp only [PcOk] at hpu
  sym_simp at hpu
  change u.pc = (if (!m0.regs.X1.toBitVec.ult 192#64 && !(m0.regs.X1.toBitVec == 192#64)) = true
    then Labels.label ".LSampleQueries_2" else _) at hpu
  rw [bv_ult_toNat, bv_beq_toNat, UInt64.toNat_toBitVec] at hpu
  by_cases hd' : dep m0 ≤ 192
  · have hb1 : u.pc = Host.addrOf (k + b1Offset) := by
      by_cases hh : dep m0 < 192
      · simpa only [dep] using (show u.pc = Host.addrOf (k + b1Offset) from by
          simpa [dep, show m0.regs.X1.toNat < 192 from hh, e0] using hpu)
      · simpa [show m0.regs.X1.toNat = 192 by change dep m0 = 192; omega, e0] using hpu
    have hi : u.data.regs.X21.toNat < 193 := by rw [hd]; change dep m0 < 193; omega
    have hmat := tableMatch hi
    have hwp := tableWf h hf
    refine exec_at (inf b1_in_code (by simp [b1])) run_b1 hwp hb1 hmat fun st hm' hpc ↦ ?_
    have hdmem := hm'.dmem_eq hwp rfl
    have hfr : SFr m0 st.data := Fr.ofBlock hf hmat hm' hwp rfl rfl rfl (by simp)
    have hv := hm'.regs .X24 _ rfl
    sym_simp at hv
    have hl := tableValue hf h (i := dep m0) (by omega)
    have e1 : k + b1Offset + b1.length = k + b2Offset := by rw [Nat.add_assoc, b1_next]
    change st.pc = Host.addrOf (k + b1Offset + b1.length) at hpc
    rw [e1] at hpc
    have get (r : XReg) (hreg : (after b1 perS).reg r = some (.reg r))
        (hin : perS.reg r = some (.reg r)) : st.data.regs.getXReg r = u.data.regs.getXReg r :=
      Match.reg_eq hmat hm' hin hreg
    refine .done _ ⟨hpc, hfr, ⟨(get .X19 rfl rfl).trans ho, (get .X20 rfl rfl).trans hn,
      (get .X21 rfl rfl).trans hd, ?_⟩, (get .X23 rfl rfl).trans htptr,
      hdmem.symm ▸ ht, hdmem.symm ▸ hb⟩
    have hnext : st.data.regs.X24.toBitVec = (perEnv u.data).load 0 (dep m0) 1 := by
      rw [show st.data.regs.X24.toBitVec = _ from hv]
      congr 1
      simp [BitVec.apply_mem_extend, BitVec.unsigned]
      exact congrArg UInt64.toNat hd
    rw [hl] at hnext
    have hh := congrArg BitVec.toNat hnext
    simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := Nat.div_le_self 192 (dep m0); omega : 192 / dep m0 < 2 ^ 64)] using hh
  · have hpc : u.pc = Host.addrOf (k + b2Offset) := by
      have hh : ¬m0.regs.X1.toNat < 192 := by change ¬dep m0 < 192; omega
      have he : m0.regs.X1.toNat ≠ 192 := by change dep m0 ≠ 192; omega
      simpa [hh, he, hp.label (j := b2Offset) label_2_at] using hpu
    have hper : u.data.regs.X24 = 0 := UInt64.toBitVec_inj.mp (hu.regs .X24 (.lit 0) rfl)
    exact .done _ ⟨hpc, hf, ⟨ho, hn, hd, by
      rw [hper, Nat.div_eq_of_lt (by omega : 192 < dep m0)]
      rfl⟩, htptr, ht, hb⟩

end

end NativeRustcVmArm.Whir.SampleQueries
