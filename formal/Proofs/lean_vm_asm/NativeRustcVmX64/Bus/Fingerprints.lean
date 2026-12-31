module

public import NativeRustcVmX64.Bus.Fingerprints.Dot
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names

namespace NativeRustcVmX64.Bus.Fingerprints

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Fingerprints
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (EWAt EWsAt ewOf ewsOf)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable [Host]

private abbrev Goal (m : MachineData) (st : MachineState) :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ FingerprintsPost m st.data

private abbrev DotSpec := Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost

private theorem weight_prefix (m : MachineData) (n : Nat) (hn : n ≤ 6) :
    slice m (reg m .rsi) (BitVec.ofNat 64 n) = (ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 n := by
  have hnum : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold slice
  rw [hnum]
  apply Array.ext (by simp; omega)
  intro i h1 h2
  simp

private theorem apart_weight {m : MachineData} {n : Nat} (h : NativeRustcVm.Apart (out m) 96 (reg m .rsi) 144)
    (hn : n ≤ 6) : NativeRustcVm.Apart (out m) 96 (reg m .rsi) (24 * n) := Arrays.apart_mono h (by omega)

private theorem external_result {m d : MachineData} (hf : BF m 0 d) (hst : StackOk m N)
    (ho : EWsOk m (out m) 4 N) {j : Nat} (hj : j + 24 ≤ 96) :
    Readable d (off (out m) j) 24 ∧ OffStack d (off (out m) j) 24 dotStack :=
  ⟨sub_readable ⟨Mapped.keeps ho.1.1 hf.frame.kept, ho.1.2⟩ hj (by decide),
    apart_callee (apart_sub_left ho.2 ho.1.2 hj (by decide)) hf.sp0 hst.1 dot_le⟩

private theorem call_dot {m : MachineData} {st : MachineState} {ev : Env} {next : Int64}
    {a : BitVec 64} {j n : Nat} {xs : List EW} {R : MachineState → Prop}
    (hdot : DotSpec) (hpc : PcOk ev (.call NativeRustcVmX64.Vm.Dot.entryLabel) next st)
    (hf : BF m 0 st.data) (hst : StackOk m N) (ho : EWsOk m (out m) 4 N)
    (hw : EWsOk m (reg m .rsi) 6 N) (how : NativeRustcVm.Apart (out m) 96 (reg m .rsi) 144)
    (hn : n ≤ 6) (hn0 : 0 < n) (hj : 8 ≤ j) (hend : j + 24 * n ≤ F)
    (e1 : reg st.data .rdi = a) (e2 : reg st.data .rsi = reg m .rsi)
    (e3 : reg st.data .rdx = BitVec.ofNat 64 n) (e4 : reg st.data .rcx = off (base m) j)
    (e5 : reg st.data .r8 = BitVec.ofNat 64 n) (hlen : xs.length = n)
    (hxs : EWsAt st.data.dmem (off (base m) j) xs)
    (ha : Readable st.data a 24 ∧ OffStack st.data a 24 dotStack)
    (haw : NativeRustcVm.Apart a 24 (reg m .rsi) (24 * n))
    (hax : NativeRustcVm.Apart a 24 (off (base m) j) (24 * n))
    (cont : ∀ st', st'.pc = next → rspOf st'.data = rspOf st.data + 8#64 →
      EWAt st'.data.dmem a (dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 n) xs.toArray) →
      Changes st.data st'.data dotStack a 24 → Saved st.data st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hnum : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hap := apart_weight how hn
  have hpre : DotPre st.data := by
    unfold DotPre EWResultOk EWResultApart
    rw [e1, e2, e3, e4, e5, hnum]
    exact ⟨stackOk_callee hst hf.frame.kept hf.sp0 dot_le, hf.weights hst hw hn,
      hf.local_slice hst hj hend hn0, ha, haw, hax, by simpa using hn0⟩
  refine call_then hpc hdot hpre fun st' hp hr ⟨hd, hc, hsv⟩ ↦ ?_
  rw [e1, e2, e3, e4, e5] at hd
  have hw' : SliceOk m (reg m .rsi) (BitVec.ofNat 64 n) N := by
    unfold SliceOk
    rw [hnum]
    exact ⟨⟨NativeRustcVm.Mapped.mono hw.1.1 (by omega), NativeRustcVm.NoWrap.mono hw.1.2 (by omega)⟩,
      Arrays.apart_symm (Arrays.apart_mono (Arrays.apart_symm hw.2) (by omega))⟩
  have hap' : NativeRustcVm.Apart (out m) 96 (reg m .rsi) (24 * (BitVec.ofNat 64 n).toNat) := by
    rw [hnum]; exact hap
  rw [hf.keep_slice hst ho hw' hap', weight_prefix m n hn, slice_of_ewsAt hxs (hnum.trans hlen.symm)] at hd
  exact cont st' hp hr hd (e1 ▸ hc) hsv

private theorem output_pair {d : DataMem} {a : BitVec 64} {x y : EW}
    (hx : EWAt d a x) (hy : EWAt d (off a 24) y) : EWsAt d a [x,y] := by
  rw [← off_zero (b := a)] at hx ⊢
  exact append_ew hx (append_ew hy (empty_ews _ _))

private theorem read_words {m d : MachineData} {rs : List (BitVec 64 × Nat)} {r j : Nat}
    {a : BitVec 64} {n : Nat} (hr : (env m d rs).regions[r]? = some (a,n)) {x : EW}
    (hx : EWAt d.dmem (off a j) x) :
    (env m d rs).load r j 8 = x.c0.toBitVec ∧ (env m d rs).load r (j + 8) 8 = x.c1.toBitVec ∧
      (env m d rs).load r (j + 16) 8 = x.c2.toBitVec := by
  rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off] at hx
  exact ⟨load_ofMachine hr hx.1, load_ofMachine hr hx.2.1, load_ofMachine hr hx.2.2⟩

/-- **The share**, added to the bytecode tuple's sum, and the epilogue. -/
private theorem finish {m : MachineData} {st : MachineState} {k : Nat} (hp : Placed code k)
    (h : FingerprintsPre m) (hf : BF m 8 st.data) (hpc : st.pc = Host.addrOf (k + b4Offset))
    {x y w z : EW} (hxy : EWsAt st.data.dmem (out m) [x,y,w])
    (hz : EWAt st.data.dmem (off (base m) 8) z)
    (hr : ∀ d', EWsAt d'.dmem (out m) [x,y,w,z + ewOf m.dmem (stackArg m 1)] →
      Changes m d' N (out m) 96 → Saved m d' → FingerprintsPost m d') :
    Eventually (step1 Host.exe) (Goal m) st := by
  obtain ⟨hst, hargs, -, -, -, -, -, ha, ho, -, -, -, -, -, hosa, hoa⟩ := h
  have wf := wf_args hst frame_le hf.frame.kept hargs (by decide) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of ((infix_take b4 3).trans b4_in_code (by simp [b4])) (by simp [b4]) hp)
    exit_share wf nofun hpc (args_match hf) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hs1, eax, ecx, esi⟩ := share_ok
  have hf1 := hf.advance hst wf hm1 hs1 (by simp)
  have hzw := read_words (rs := [(rspOf m + 8#64, 48)]) (r := 0) (j := 8) (n := F + 8) rfl hz
  have rax : reg st1.data .rax = z.c0.toBitVec := (hm1.regs _ _ eax).trans hzw.1
  have rcx : reg st1.data .rcx = z.c1.toBitVec := (hm1.regs _ _ ecx).trans hzw.2.1
  have rsi : reg st1.data .rsi = stackArg m 1 :=
    (hm1.regs _ _ esi).trans (hf.keep_arg hst hargs ho hosa (i := 1) (by decide))
  have hxy1 := keep_output_block hst ho wf hm1 hs1 (by simp) hxy
  have hz1 := BF.keep_local wf hm1 hs1 (j := 8) (by decide) (by decide) (.inr (by decide)) hz
  have hsh := ha 1 (by decide)
  have hosh := hoa 1 (by decide)
  let rs := [(stackArg m 1, 24), (out m, 96)]
  let e := env m st1.data rs
  have hwf : e.WF := frame_wf ⟨Mapped.keeps (frame_mapped hst frame_le) hf1.frame.kept, frame_noWrap hst frame_le⟩
    (fun p hh ↦ by
      rcases List.mem_cons.mp hh with rfl | hh
      · exact ⟨Mapped.keeps hsh.1 hf1.frame.kept, hsh.2.1⟩
      · rw [List.mem_singleton] at hh; subst p; exact ⟨Mapped.keeps ho.1.1 hf1.frame.kept, ho.1.2⟩)
    (.cons (by
      intro p hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact Arrays.apart_symm (apart_frame hsh.2.2 hst.1 frame_le)
      · rw [List.mem_singleton] at hh; subst p; exact Arrays.apart_symm (apart_out_frame hst ho))
      (List.pairwise_pair.mpr (Arrays.apart_symm hosh)))
  have hm : Match e finalS st1.data := match_ofMachine ⟨rfl,rfl,rfl,trivial⟩
    ⟨hf1.frame.rsp_eval, known_ptr rfl rsi, known_ptr rfl hf1.bx, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of ((infix_drop b4 3).trans b4_in_code (by simp [b4])) (by simp [b4]) hp)
    exit_final hwf nofun hp1 hm fun st2 hm' hpc2 ↦ ?_
  obtain ⟨hepi, hmem, hwr⟩ := final_ok
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf1.frame hwf hm' hepi
  have hout : ∀ q, Written e (after (b4.drop 3) finalS) q → NativeRustcVm.InRange (out m) 96 q ∧
      ∃ i, 72 ≤ i ∧ i < 96 ∧ q = off (out m) i := by
    intro q hq
    obtain ⟨w, hw, b, sz, hb, j, hj1, hj2, rfl⟩ := written_off hwf hq
    obtain ⟨hw1, hw2, hw3⟩ := hmem w hw
    rw [hw1] at hb
    have hb' : (e.regions[2]? : Option (BitVec 64 × Nat)) = some (out m,96) := rfl
    rw [hb'] at hb
    cases hb
    exact ⟨inRange_off_self (by omega) (by decide), j, by omega, by omega, rfl⟩
  have hxy' : EWsAt st2.data.dmem (out m) [x,y,w] := by
    apply bytesAt_congr hxy1
    intro i hi
    refine hm'.get?_mem0 hwf fun hw ↦ ?_
    obtain ⟨-, j, hj, hj', eq⟩ := hout _ hw
    have hi' : i < 72 := by rw [NativeRustcVm.length_ewsBytes] at hi; exact hi
    change off (out m) i = off (out m) j at eq
    have eq' := congrArg BitVec.toNat eq
    have hn : (out m).toNat + 96 ≤ 2 ^ 64 := ho.1.2
    rw [toNat_off (by omega), toNat_off (by omega)] at eq'
    omega
  have hsum : EWAt st2.data.dmem (off (out m) 72) (z + ewOf m.dmem (stackArg m 1)) := by
    have e1 := read_words (rs := rs) (r := 0) (j := 8) (n := F + 8) rfl hz1
    have e2 := Arrays.ewOf_loads e 1 0
    change ewOf st1.data.dmem (off (stackArg m 1) 0) = _ at e2
    have keep := hf1.keep_ew hst ho (ha := (show EWsOk m (stackArg m 1) 1 N from ⟨⟨hsh.1,hsh.2.1⟩,hsh.2.2⟩)) hosh (i := 0) (by decide)
    simp only [Nat.mul_zero, off_zero] at keep e2
    rw [← keep, e2]
    have he := write_ew (r := 2) (j := 72) (a := out m) (n := 96) hm' rfl (by decide) hwr (fun _ hp ↦ hp)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
    change e.load 0 8 8 = _ ∧ e.load 0 16 8 = _ ∧ e.load 0 24 8 = _ at e1
    rw [show e.regs .rax = z.c0.toBitVec from rax, show e.regs .rcx = z.c1.toBitVec from rcx,
      e1.2.2] at he
    exact he
  have hres : EWsAt st2.data.dmem (out m) [x,y,w,z + ewOf m.dmem (stackArg m 1)] := by
    have hxy := NativeRustcVm.Transcript.ewsAt_iff.mp hxy'
    rw [← off_zero (b := out m)]
    exact append_ew (j := 0) (hxy 0 (by simp)) (append_ew (j := 24) (hxy 1 (by simp))
      (append_ew (j := 48) (hxy 2 (by simp)) (append_ew hsum (empty_ews _ _))))
  simp only [PcOk, Sym.eval] at hpc2
  refine .done _ ⟨hpc2.trans (hf1.frame.load_ret hst frame_le), hrsp, hr _ hres ?_ hsv⟩
  intro q hq
  exact (hm'.get?_mem0 hwf (fun h ↦ hq (.inl (hout _ h).1))).trans (hf1.change q hq)

/-- **The bytecode tuple's sum**, into the frame. -/
private theorem bytecode {m : MachineData} {st : MachineState} {k : Nat} (hp : Placed code k)
    (hdot : DotSpec) (h : FingerprintsPre m) (hf : BF m 8 st.data)
    (hpc : st.pc = Host.addrOf (k + b3Offset)) {x y w : EW}
    (hxy : EWsAt st.data.dmem (out m) [x,y,w])
    (hr : ∀ d' z, z = dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 3)
        #[sepBytecodeW, ewOf m.dmem (stackArg m 0), ewOf m.dmem (stackArg m 5)] →
      EWsAt d'.dmem (out m) [x,y,w,z + ewOf m.dmem (stackArg m 1)] →
      Changes m d' N (out m) 96 → Saved m d' → FingerprintsPost m d') :
    Eventually (step1 Host.exe) (Goal m) st := by
  have hpre := h
  obtain ⟨hst, hargs, hw, -, -, -, -, ha, ho, how, -, -, -, -, hosa, hoa⟩ := hpre
  have hbi := ha 0 (by decide)
  have hc := ha 5 (by decide)
  have wf := wf_args hst frame_le hf.frame.kept hargs (by decide) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of ((infix_take b3 4).trans b3_in_code (by simp [b3])) (by simp [b3]) hp)
    exit_bc_arg wf nofun hpc (args_match hf) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hs1, hw1, e1⟩ := bc_arg_ok
  have hf1 := hf.advance hst wf hm1 hs1 (by simp)
  have ei : reg st1.data .rdx = stackArg m 0 := (hm1.regs _ _ e1).trans (hf.keep_arg hst hargs ho hosa (i := 0) (by decide))
  have hsep := base_written (j := 104) (k := 4) hm1 hw1 (fun _ hp ↦ hp) (by decide)
  have hxy1 := keep_output_block hst ho wf hm1 hs1 (by simp) hxy
  have wf1 := Bus.wf1 hst frame_le hf1.frame.kept ⟨hbi.1,hbi.2.1⟩ hbi.2.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b3.drop 4) 6).trans (infix_drop b3 4) (by simp [b3])).trans b3_in_code (by simp [b3])) (by simp [b3]) hp)
    exit_bc_index wf1 nofun hp1 (input_match hf1 ei) fun st2 hm2 hp2 ↦ ?_
  obtain ⟨hs2, hw2⟩ := bc_index_ok
  have hf2 := hf1.advance_input hst wf1 hm2 hs2 (by simp)
  have hidx := copied (j := 128) (i := 0) hm2 hw2 (fun _ hp ↦ hp) (by decide)
  rw [hf1.keep_ew hst ho (show EWsOk m (stackArg m 0) 1 N from ⟨⟨hbi.1,hbi.2.1⟩,hbi.2.2⟩) (hoa 0 (by decide)) (i := 0) (by decide)] at hidx
  have hxy2 := keep_output_block hst ho wf1 hm2 hs2 (by simp) hxy1
  have wf2 := wf_args hst frame_le hf2.frame.kept hargs (by decide) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b3.drop 10) 1).trans (infix_drop b3 10) (by simp [b3])).trans b3_in_code (by simp [b3])) (by simp [b3]) hp)
    exit_bc_arg2 wf2 nofun hp2 (args_match hf2) fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hs3, e3⟩ := bc_arg2_ok
  have hf3 := hf2.advance hst wf2 hm3 hs3 (by simp)
  have ec : reg st3.data .rdx = stackArg m 5 := (hm3.regs _ _ e3).trans (hf2.keep_arg hst hargs ho hosa (i := 5) (by decide))
  have hxy3 := keep_output_block hst ho wf2 hm3 hs3 (by simp) hxy2
  have wf3 := Bus.wf1 hst frame_le hf3.frame.kept ⟨hc.1,hc.2.1⟩ hc.2.2 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b4Offset)).toBitVec)
  refine exec_at (infix_of ((infix_drop b3 11).trans b3_in_code (by simp [b3])) (by simp [b3]) hp)
    exit_bc_count wf3 (fun _ _ ↦ rfl) hp3 (input_match hf3 ec) fun st4 hm4 hp4 ↦ ?_
  obtain ⟨hs4, hw4, d1, d2, d3, d4, d5⟩ := bc_count_ok
  have hf4 := hf3.advance_input hst wf3 hm4 hs4 (by simp)
  have kc := copied (j := 152) (i := 0) hm4 hw4 (fun _ hp ↦ hp) (by decide)
  rw [hf3.keep_ew hst ho (show EWsOk m (stackArg m 5) 1 N from ⟨⟨hc.1,hc.2.1⟩,hc.2.2⟩) (hoa 5 (by decide)) (i := 0) (by decide)] at kc
  have ks := BF.keep_local wf3 hm4 hs4 (j := 104) (by decide) (by decide) (.inl (by decide))
    (BF.keep_local wf2 hm3 hs3 (j := 104) (by decide) (by decide) (.inr (by decide))
      (BF.keep_local wf1 hm2 hs2 (j := 104) (by decide) (by decide) (.inl (by decide)) hsep))
  have ki := BF.keep_local wf3 hm4 hs4 (j := 128) (by decide) (by decide) (.inl (by decide))
    (BF.keep_local wf2 hm3 hs3 (j := 128) (by decide) (by decide) (.inr (by decide)) hidx)
  have hsepEq : (⟨UInt64.ofNat 4, 0, 0⟩ : EW) = sepBytecodeW := by decide +kernel
  rw [hsepEq] at ks
  simp only [Nat.mul_zero, off_zero] at kc ki
  have hxs : EWsAt st4.data.dmem (off (base m) 104)
      [sepBytecodeW, ewOf m.dmem (stackArg m 0), ewOf m.dmem (stackArg m 5)] :=
    append_ew (j := 104) ks (append_ew (j := 128) ki (append_ew (j := 152) kc (empty_ews _ _)))
  have hxy4 := keep_output_block hst ho wf3 hm4 hs4 (by simp) hxy3
  have hloc := hf4.local_slice hst (j := 8) (n := 1) (by decide) (by decide) (by decide)
  have hap1 : NativeRustcVm.Apart (off (base m) 8) 24 (reg m .rsi) 72 :=
    apart_sub_left (Arrays.apart_symm (apart_frame (show OffStack m (reg m .rsi) 72 N from
      Arrays.apart_symm (Arrays.apart_mono (Arrays.apart_symm hw.2) (by decide))) hst.1 frame_le))
      (frame_noWrap hst frame_le) (by decide) (by decide)
  have hap2 : NativeRustcVm.Apart (off (base m) 8) 24 (off (base m) 104) 72 := by
    have hw := frame_noWrap hst frame_le
    change (base m).toNat + 520 ≤ 2 ^ 64 at hw
    unfold NativeRustcVm.Apart
    rw [toNat_off (by omega), toNat_off (by omega)]
    omega
  refine call_dot hdot hp4 hf4 hst ho hw how (n := 3) (j := 104) (by decide) (by decide) (by decide) (by decide)
    ((hm4.regs _ _ d1).trans (eval_ptr0 8)) ((hm4.regs _ _ d2).trans hf3.r14) (hm4.regs _ _ d3)
    ((hm4.regs _ _ d4).trans (eval_ptr0 104)) (hm4.regs _ _ d5) rfl hxs hloc hap1 hap2
    fun st5 hp5 hr5 hz hc5 hsv5 ↦ ?_
  have hf5 := hf4.dot_frame hst hsv5 hr5 hc5 (fun _ ↦ dot_local_change hst)
  have hxy5 := keep_output_dot hf4 hst ho hc5 (by simp) (fun i hi hq ↦
    NativeRustcVm.Apart.not_inRange_add (apart_out_frame hst ho) ho.1.2 (frame_noWrap hst frame_le)
      (by change i < 72 at hi; omega) (inRange_of_off (frame_noWrap hst frame_le) (by decide) hq)) hxy4
  obtain ⟨d5', pc5⟩ := st5
  simp only at hp5
  subst pc5
  exact finish hp h hf5 rfl hxy5 hz (fun d' ↦ hr d' _ rfl)

/-- **The public input reads' sum**, into `out + 24`. -/
private theorem input {m : MachineData} {st : MachineState} {k : Nat} (hp : Placed code k)
    (hdot : DotSpec) (h : FingerprintsPre m) (hf : BF m 8 st.data)
    (hpc : st.pc = Host.addrOf (k + b1Offset)) {x : EW}
    (hx : EWsAt st.data.dmem (out m) [x])
    (cont : ∀ (st' : MachineState) (v : EW), v = dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 6)
        (#[sepMemW, ewOf m.dmem (reg m .rcx), ewOf m.dmem (stackArg m 3)] ++ (ewsOf m.dmem (reg m .rdx) 3).toArray) →
      BF m 8 st'.data → st'.pc = Host.addrOf (k + b2Offset) →
      EWsAt st'.data.dmem (out m) [x, v] → Eventually (step1 Host.exe) (Goal m) st') :
    Eventually (step1 Host.exe) (Goal m) st := by
  have hpre := h
  obtain ⟨hst, hargs, hw, hin, hii, hmem, hmi, ha, ho, how, hoin, hoii, homem, homi, hosa, hoa⟩ := hpre
  have vecMatch : ∀ {d : MachineData} (b : BF m 8 d) {ret},
      Match (inputEnv m d (reg m .rdx) 72 ret) (inputS .r13 72) d := fun b ↦ input_match b b.r13
  have wf := wf1 hst frame_le hf.frame.kept hin.1 hin.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of ((infix_take b1 15).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_in_tail wf nofun hpc (vecMatch hf) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hs1, hw1⟩ := in_tail_ok
  have hf1 := hf.advance_input hst wf hm1 hs1 (fun _ e ↦ by cases e; exact hf.r13.symm)
  have hs := base_written (j := 176) (k := 2) hm1 hw1 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) (by decide)
  have hm1a := copied (j := 272) (i := 24) hm1 hw1 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)) (by decide)
  have hm1b := copied (j := 296) (i := 48) hm1 hw1 (fun _ hp ↦ List.mem_append_right _ hp) (by decide)
  rw [hf.keep_ew hst ho hin hoin (i := 1) (by decide)] at hm1a
  rw [hf.keep_ew hst ho hin hoin (i := 2) (by decide)] at hm1b
  have hx1 := keep_output_block hst ho wf hm1 hs1 (by simp) hx
  have wf1 := Bus.wf1 hst frame_le hf1.frame.kept ⟨hii.1,hii.2.1⟩ hii.2.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b1.drop 15) 6).trans (infix_drop b1 15) (by simp [b1])).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_in_index wf1 nofun hp1 (input_match hf1 hf1.bp) fun st2 hm2 hp2 ↦ ?_
  obtain ⟨hs2, hw2⟩ := in_index_ok
  have hf2 := hf1.advance_input hst wf1 hm2 hs2 (fun _ e ↦ by cases e; exact hf1.bp.symm)
  have hi := copied (j := 200) (i := 0) hm2 hw2 (fun _ hp ↦ hp) (by decide)
  rw [hf1.keep_ew hst ho (show EWsOk m (reg m .rcx) 1 N from ⟨⟨hii.1,hii.2.1⟩,hii.2.2⟩) hoii (i := 0) (by decide)] at hi
  have hx2 := keep_output_block hst ho wf1 hm2 hs2 (by simp) hx1
  have wf2 := wf_args hst frame_le hf2.frame.kept hargs (by decide) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b1.drop 21) 1).trans (infix_drop b1 21) (by simp [b1])).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_in_arg wf2 nofun hp2 (args_match hf2) fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hs3, e3⟩ := in_arg_ok
  have hf3 := hf2.advance hst wf2 hm3 hs3 (by simp)
  have ec : reg st3.data .rcx = stackArg m 3 := (hm3.regs _ _ e3).trans (hf2.keep_arg hst hargs ho hosa (i := 3) (by decide))
  have ha1 := ha 3 (by decide)
  have hx3 := keep_output_block hst ho wf2 hm3 hs3 (by simp) hx2
  have wf3 := Bus.wf1 hst frame_le hf3.frame.kept ⟨ha1.1,ha1.2.1⟩ ha1.2.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b1.drop 22) 6).trans (infix_drop b1 22) (by simp [b1])).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_in_count wf3 nofun hp3 (input_match hf3 ec) fun st4 hm4 hp4 ↦ ?_
  obtain ⟨hs4, hw4⟩ := in_count_ok
  have hf4 := hf3.advance_input hst wf3 hm4 hs4 (by simp)
  have hc := copied (j := 224) (i := 0) hm4 hw4 (fun _ hp ↦ hp) (by decide)
  rw [hf3.keep_ew hst ho (show EWsOk m (stackArg m 3) 1 N from ⟨⟨ha1.1,ha1.2.1⟩,ha1.2.2⟩) (hoa 3 (by decide)) (i := 0) (by decide)] at hc
  have hx4 := keep_output_block hst ho wf3 hm4 hs4 (by simp) hx3
  have wf4 := Bus.wf1 hst frame_le hf4.frame.kept hin.1 hin.2 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b2Offset)).toBitVec)
  refine exec_at (infix_of ((infix_drop b1 28).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_in_first wf4 (fun _ _ ↦ rfl) hp4 (vecMatch hf4) fun st5 hm5 hp5 ↦ ?_
  obtain ⟨hs5, hw5, e1, e2, e3, e4, e5⟩ := in_first_ok
  have hf5 := hf4.advance_input hst wf4 hm5 hs5 (fun _ e ↦ by cases e; exact hf4.r13.symm)
  have hm0 := copied (j := 635) (i := 0) hm5 hw5 (fun _ hp ↦ hp) (by decide)
  rw [hf4.keep_ew hst ho hin hoin (i := 0) (by decide)] at hm0
  have ks := BF.keep_local wf4 hm5 hs5 (j := 176) (by decide) (by decide) (.inl (by decide))
    (BF.keep_local wf3 hm4 hs4 (j := 176) (by decide) (by decide) (.inl (by decide))
      (BF.keep_local wf2 hm3 hs3 (j := 176) (by decide) (by decide) (.inr (by decide))
        (BF.keep_local wf1 hm2 hs2 (j := 176) (by decide) (by decide) (.inl (by decide)) hs)))
  have ki := BF.keep_local wf4 hm5 hs5 (j := 200) (by decide) (by decide) (.inl (by decide))
    (BF.keep_local wf3 hm4 hs4 (j := 200) (by decide) (by decide) (.inl (by decide))
      (BF.keep_local wf2 hm3 hs3 (j := 200) (by decide) (by decide) (.inr (by decide)) hi))
  have kc := BF.keep_local wf4 hm5 hs5 (j := 224) (by decide) (by decide) (.inl (by decide)) hc
  have kma := BF.keep_local wf4 hm5 hs5 (j := 272) (by decide) (by decide) (.inr (by decide))
    (BF.keep_local wf3 hm4 hs4 (j := 272) (by decide) (by decide) (.inr (by decide))
      (BF.keep_local wf2 hm3 hs3 (j := 272) (by decide) (by decide) (.inr (by decide))
        (BF.keep_local wf1 hm2 hs2 (j := 272) (by decide) (by decide) (.inr (by decide)) hm1a)))
  have kmb := BF.keep_local wf4 hm5 hs5 (j := 296) (by decide) (by decide) (.inr (by decide))
    (BF.keep_local wf3 hm4 hs4 (j := 296) (by decide) (by decide) (.inr (by decide))
      (BF.keep_local wf2 hm3 hs3 (j := 296) (by decide) (by decide) (.inr (by decide))
        (BF.keep_local wf1 hm2 hs2 (j := 296) (by decide) (by decide) (.inr (by decide)) hm1b)))
  have hsEq : (⟨UInt64.ofNat 2, 0, 0⟩ : EW) = sepMemW := by decide +kernel
  rw [hsEq] at ks
  simp only [Nat.mul_zero, off_zero] at ki hc kc
  have words : ewsOf m.dmem (reg m .rdx) 3 = [ewOf m.dmem (off (reg m .rdx) 0),
      ewOf m.dmem (off (reg m .rdx) 24), ewOf m.dmem (off (reg m .rdx) 48)] := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hb : i < 3 := by simpa using hi
    interval_cases i <;> simp only [NativeRustcVm.getElem_ewsOf, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.reduceMul]
  have hxs : EWsAt st5.data.dmem (off (base m) 176)
      ([sepMemW, ewOf m.dmem (reg m .rcx), ewOf m.dmem (stackArg m 3)] ++ ewsOf m.dmem (reg m .rdx) 3) := by
    rw [words]
    exact append_ew (j := 176) ks (append_ew (j := 200) ki (append_ew (j := 224) kc
      (append_ew (j := 635) hm0 (append_ew (j := 272) kma (append_ew (j := 296) kmb
        (empty_ews _ _))))))
  have ex : reg st5.data .rdi = off (out m) 24 := by
    have eq := hm5.regs _ _ e1
    change reg st5.data .rdi = BinOp.add.apply .W64 (reg st4.data .rbx) 24#64 at eq
    simpa [BinOp.apply, low_W64, ext_W64, hf4.bx] using eq
  have hx5 := keep_output_block hst ho wf4 hm5 hs5 (by simp) hx4
  refine call_dot hdot hp5 hf5 hst ho hw how (n := 6) (j := 176) (by decide) (by decide) (by decide) (by decide)
    ex ((hm5.regs _ _ e2).trans hf4.r14) (hm5.regs _ _ e3) ((hm5.regs _ _ e4).trans (eval_ptr0 176))
    (hm5.regs _ _ e5) (by simp) hxs (external_result hf5 hst ho (by decide))
    (apart_sub_left how ho.1.2 (by decide) (by decide))
    (apart_sub_left (Arrays.apart_symm (apart_sub_left (Arrays.apart_symm (apart_out_frame hst ho))
      (frame_noWrap hst frame_le) (by decide) (by decide))) ho.1.2 (by decide) (by decide))
    fun st6 hp6 hr6 hy hc6 hsv6 ↦ ?_
  have hf6 := hf5.dot_frame hst hsv6 hr6 hc6 (fun _ ↦ dot_external_change hst ho (by decide))
  have hx6 := keep_output_dot hf5 hst ho hc6 (by simp) (fun i hi hq ↦ by
    change NativeRustcVm.InRange (off (out m) 24) 24 (off (out m) i) at hq
    change i < 24 at hi
    rw [inRange_off_iff (by omega) (by decide)] at hq
    omega) hx5
  have hx6' := NativeRustcVm.Transcript.ewsAt_iff.mp hx6
  have hres : EWsAt st6.data.dmem (out m) [x, dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 6)
      (#[sepMemW, ewOf m.dmem (reg m .rcx), ewOf m.dmem (stackArg m 3)] ++ (ewsOf m.dmem (reg m .rdx) 3).toArray)] := by
    have e : ([sepMemW, ewOf m.dmem (reg m .rcx), ewOf m.dmem (stackArg m 3)] ++ ewsOf m.dmem (reg m .rdx) 3).toArray =
        #[sepMemW, ewOf m.dmem (reg m .rcx), ewOf m.dmem (stackArg m 3)] ++ (ewsOf m.dmem (reg m .rdx) 3).toArray := by simp
    rw [e] at hy
    rw [← off_zero (b := out m)]
    exact append_ew (j := 0) (hx6' 0 (by simp)) (append_ew hy (empty_ews _ _))
  exact cont st6 _ rfl hf6 hp6 hres

/-- **The memory cell's sum**, into `out + 48`. -/
private theorem memory {m : MachineData} {st : MachineState} {k : Nat} (hp : Placed code k)
    (hdot : DotSpec) (h : FingerprintsPre m) (hf : BF m 8 st.data)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) {x y : EW}
    (hx : EWsAt st.data.dmem (out m) [x, y])
    (cont : ∀ (st' : MachineState) (v : EW), v = dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 6)
        (#[sepMemW, ewOf m.dmem (reg m .r9), ewOf m.dmem (stackArg m 4)] ++ (ewsOf m.dmem (reg m .r8) 3).toArray) →
      BF m 8 st'.data → st'.pc = Host.addrOf (k + b3Offset) →
      EWsAt st'.data.dmem (out m) [x, y, v] → Eventually (step1 Host.exe) (Goal m) st') :
    Eventually (step1 Host.exe) (Goal m) st := by
  have hpre := h
  obtain ⟨hst, hargs, hw, hin, hii, hmem, hmi, ha, ho, how, hoin, hoii, homem, homi, hosa, hoa⟩ := hpre
  have vecMatch : ∀ {d : MachineData} (b : BF m 8 d) {ret},
      Match (inputEnv m d (reg m .r8) 72 ret) (inputS .r15 72) d := fun b ↦ input_match b b.r15
  have wf := wf1 hst frame_le hf.frame.kept hmem.1 hmem.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of ((infix_take b2 15).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    exit_mem_tail wf nofun hpc (vecMatch hf) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hs1, hw1⟩ := mem_tail_ok
  have hf1 := hf.advance_input hst wf hm1 hs1 (fun _ e ↦ by cases e; exact hf.r15.symm)
  have hs := base_written (j := 320) (k := 2) hm1 hw1 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) (by decide)
  have hm1a := copied (j := 416) (i := 24) hm1 hw1 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)) (by decide)
  have hm1b := copied (j := 440) (i := 48) hm1 hw1 (fun _ hp ↦ List.mem_append_right _ hp) (by decide)
  rw [hf.keep_ew hst ho hmem homem (i := 1) (by decide)] at hm1a
  rw [hf.keep_ew hst ho hmem homem (i := 2) (by decide)] at hm1b
  have hx1 := keep_output_block hst ho wf hm1 hs1 (by simp) hx
  have wf1 := Bus.wf1 hst frame_le hf1.frame.kept ⟨hmi.1,hmi.2.1⟩ hmi.2.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b2.drop 15) 6).trans (infix_drop b2 15) (by simp [b2])).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    exit_mem_index wf1 nofun hp1 (input_match hf1 hf1.r12) fun st2 hm2 hp2 ↦ ?_
  obtain ⟨hs2, hw2⟩ := mem_index_ok
  have hf2 := hf1.advance_input hst wf1 hm2 hs2 (fun _ e ↦ by cases e; exact hf1.r12.symm)
  have hi := copied (j := 344) (i := 0) hm2 hw2 (fun _ hp ↦ hp) (by decide)
  rw [hf1.keep_ew hst ho (show EWsOk m (reg m .r9) 1 N from ⟨⟨hmi.1,hmi.2.1⟩,hmi.2.2⟩) homi (i := 0) (by decide)] at hi
  have hx2 := keep_output_block hst ho wf1 hm2 hs2 (by simp) hx1
  have wf2 := wf_args hst frame_le hf2.frame.kept hargs (by decide) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b2.drop 21) 1).trans (infix_drop b2 21) (by simp [b2])).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    exit_mem_arg wf2 nofun hp2 (args_match hf2) fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hs3, e3⟩ := mem_arg_ok
  have hf3 := hf2.advance hst wf2 hm3 hs3 (by simp)
  have ec : reg st3.data .rcx = stackArg m 4 := (hm3.regs _ _ e3).trans (hf2.keep_arg hst hargs ho hosa (i := 4) (by decide))
  have ha1 := ha 4 (by decide)
  have hx3 := keep_output_block hst ho wf2 hm3 hs3 (by simp) hx2
  have wf3 := Bus.wf1 hst frame_le hf3.frame.kept ⟨ha1.1,ha1.2.1⟩ ha1.2.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b2.drop 22) 6).trans (infix_drop b2 22) (by simp [b2])).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    exit_mem_count wf3 nofun hp3 (input_match hf3 ec) fun st4 hm4 hp4 ↦ ?_
  obtain ⟨hs4, hw4⟩ := mem_count_ok
  have hf4 := hf3.advance_input hst wf3 hm4 hs4 (by simp)
  have hc := copied (j := 368) (i := 0) hm4 hw4 (fun _ hp ↦ hp) (by decide)
  rw [hf3.keep_ew hst ho (show EWsOk m (stackArg m 4) 1 N from ⟨⟨ha1.1,ha1.2.1⟩,ha1.2.2⟩) (hoa 4 (by decide)) (i := 0) (by decide)] at hc
  have hx4 := keep_output_block hst ho wf3 hm4 hs4 (by simp) hx3
  have wf4 := Bus.wf1 hst frame_le hf4.frame.kept hmem.1 hmem.2 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b3Offset)).toBitVec)
  refine exec_at (infix_of ((infix_drop b2 28).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    exit_mem_first wf4 (fun _ _ ↦ rfl) hp4 (vecMatch hf4) fun st5 hm5 hp5 ↦ ?_
  obtain ⟨hs5, hw5, e1, e2, e3, e4, e5⟩ := mem_first_ok
  have hf5 := hf4.advance_input hst wf4 hm5 hs5 (fun _ e ↦ by cases e; exact hf4.r15.symm)
  have hm0 := copied (j := 392) (i := 0) hm5 hw5 (fun _ hp ↦ hp) (by decide)
  rw [hf4.keep_ew hst ho hmem homem (i := 0) (by decide)] at hm0
  have ks := BF.keep_local wf4 hm5 hs5 (j := 320) (by decide) (by decide) (.inl (by decide))
    (BF.keep_local wf3 hm4 hs4 (j := 320) (by decide) (by decide) (.inl (by decide))
      (BF.keep_local wf2 hm3 hs3 (j := 320) (by decide) (by decide) (.inr (by decide))
        (BF.keep_local wf1 hm2 hs2 (j := 320) (by decide) (by decide) (.inl (by decide)) hs)))
  have ki := BF.keep_local wf4 hm5 hs5 (j := 344) (by decide) (by decide) (.inl (by decide))
    (BF.keep_local wf3 hm4 hs4 (j := 344) (by decide) (by decide) (.inl (by decide))
      (BF.keep_local wf2 hm3 hs3 (j := 344) (by decide) (by decide) (.inr (by decide)) hi))
  have kc := BF.keep_local wf4 hm5 hs5 (j := 368) (by decide) (by decide) (.inl (by decide)) hc
  have kma := BF.keep_local wf4 hm5 hs5 (j := 416) (by decide) (by decide) (.inr (by decide))
    (BF.keep_local wf3 hm4 hs4 (j := 416) (by decide) (by decide) (.inr (by decide))
      (BF.keep_local wf2 hm3 hs3 (j := 416) (by decide) (by decide) (.inr (by decide))
        (BF.keep_local wf1 hm2 hs2 (j := 416) (by decide) (by decide) (.inr (by decide)) hm1a)))
  have kmb := BF.keep_local wf4 hm5 hs5 (j := 440) (by decide) (by decide) (.inr (by decide))
    (BF.keep_local wf3 hm4 hs4 (j := 440) (by decide) (by decide) (.inr (by decide))
      (BF.keep_local wf2 hm3 hs3 (j := 440) (by decide) (by decide) (.inr (by decide))
        (BF.keep_local wf1 hm2 hs2 (j := 440) (by decide) (by decide) (.inr (by decide)) hm1b)))
  have hsEq : (⟨UInt64.ofNat 2, 0, 0⟩ : EW) = sepMemW := by decide +kernel
  rw [hsEq] at ks
  simp only [Nat.mul_zero, off_zero] at ki hc kc
  have words : ewsOf m.dmem (reg m .r8) 3 = [ewOf m.dmem (off (reg m .r8) 0),
      ewOf m.dmem (off (reg m .r8) 24), ewOf m.dmem (off (reg m .r8) 48)] := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hb : i < 3 := by simpa using hi
    interval_cases i <;> simp only [NativeRustcVm.getElem_ewsOf, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.reduceMul]
  have hxs : EWsAt st5.data.dmem (off (base m) 320)
      ([sepMemW, ewOf m.dmem (reg m .r9), ewOf m.dmem (stackArg m 4)] ++ ewsOf m.dmem (reg m .r8) 3) := by
    rw [words]
    exact append_ew (j := 320) ks (append_ew (j := 344) ki (append_ew (j := 368) kc
      (append_ew (j := 392) hm0 (append_ew (j := 416) kma (append_ew (j := 440) kmb
        (empty_ews _ _))))))
  have ex : reg st5.data .rdi = off (out m) 48 := by
    have eq := hm5.regs _ _ e1
    change reg st5.data .rdi = BinOp.add.apply .W64 (reg st4.data .rbx) 48#64 at eq
    simpa [BinOp.apply, low_W64, ext_W64, hf4.bx] using eq
  have hx5 := keep_output_block hst ho wf4 hm5 hs5 (by simp) hx4
  refine call_dot hdot hp5 hf5 hst ho hw how (n := 6) (j := 320) (by decide) (by decide) (by decide) (by decide)
    ex ((hm5.regs _ _ e2).trans hf4.r14) (hm5.regs _ _ e3) ((hm5.regs _ _ e4).trans (eval_ptr0 320))
    (hm5.regs _ _ e5) (by simp) hxs (external_result hf5 hst ho (by decide))
    (apart_sub_left how ho.1.2 (by decide) (by decide))
    (apart_sub_left (Arrays.apart_symm (apart_sub_left (Arrays.apart_symm (apart_out_frame hst ho))
      (frame_noWrap hst frame_le) (by decide) (by decide))) ho.1.2 (by decide) (by decide))
    fun st6 hp6 hr6 hy hc6 hsv6 ↦ ?_
  have hf6 := hf5.dot_frame hst hsv6 hr6 hc6 (fun _ ↦ dot_external_change hst ho (by decide))
  have hx6 := keep_output_dot hf5 hst ho hc6 (by simp) (fun i hi hq ↦ by
    change NativeRustcVm.InRange (off (out m) 48) 24 (off (out m) i) at hq
    change i < 48 at hi
    rw [inRange_off_iff (by omega) (by decide)] at hq
    omega) hx5
  have hx6' := NativeRustcVm.Transcript.ewsAt_iff.mp hx6
  have hres : EWsAt st6.data.dmem (out m) [x, y, dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 6)
      (#[sepMemW, ewOf m.dmem (reg m .r9), ewOf m.dmem (stackArg m 4)] ++ (ewsOf m.dmem (reg m .r8) 3).toArray)] := by
    have e : ([sepMemW, ewOf m.dmem (reg m .r9), ewOf m.dmem (stackArg m 4)] ++ ewsOf m.dmem (reg m .r8) 3).toArray =
        #[sepMemW, ewOf m.dmem (reg m .r9), ewOf m.dmem (stackArg m 4)] ++ (ewsOf m.dmem (reg m .r8) 3).toArray := by simp
    rw [e] at hy
    rw [← off_zero (b := out m)]
    exact append_ew (j := 0) (hx6' 0 (by simp)) (append_ew (j := 24) (hx6' 1 (by simp)) (append_ew (j := 48) hy (empty_ews _ _)))
  exact cont st6 _ rfl hf6 hp6 hres

public theorem fingerprints_spec {k : Nat} (hp : Placed code k)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost := by
  intro m h
  have hpre := h
  obtain ⟨hst, hargs, hw, -, -, -, -, ha, ho, how, -, -, -, -, -, hoa⟩ := hpre
  have wf := wf_args hst frame_le (fun _ e ↦ e) hargs (by decide) (vars := fun _ ↦ 0) (ret := 0)
  unfold NativeRustcVmX64.Vm.Fingerprints.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.Fingerprints.entry_at]
  refine exec_then (infix_of ((infix_take b0 15).trans b0_in_code (by simp [b0])) (by simp [b0]) hp)
    exit_entry wf nofun (match_ofMachine ⟨rfl,rfl,trivial⟩ ⟨match_rsp,trivial⟩ trivial trivial args_alias)
    fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hpro, hmem, hax, hbx, hbp, h12, h13, h14, h15⟩ := entry_ok
  have b := Body.of_prologue hst frame_le wf hm1 hpro hmem slots_le (by decide)
  have hf1 : BF m 8 st1.data := ⟨b.fr, fun _ hq ↦ b.same _ fun e ↦ hq (.inr e),
    hm1.regs _ _ hbx, hm1.regs _ _ hbp, hm1.regs _ _ h12, hm1.regs _ _ h13, hm1.regs _ _ h14, hm1.regs _ _ h15⟩
  have ea : reg st1.data .rax = stackArg m 2 := (hm1.regs _ _ hax).trans (load_arg hst hargs (fun _ _ ↦ rfl) (i := 2) (by decide))
  have hb := ha 2 (by decide)
  have wf1 := Bus.wf1 hst frame_le hf1.frame.kept ⟨hb.1,hb.2.1⟩ hb.2.2 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b1Offset)).toBitVec)
  refine exec_at (infix_of ((infix_drop b0 15).trans b0_in_code (by simp [b0])) (by simp [b0]) hp)
    exit_state wf1 (fun _ _ ↦ rfl) hp1 (input_match hf1 ea) fun st2 hm2 hp2 ↦ ?_
  obtain ⟨hs2, hw2, e1, e2, e3, e4, e5⟩ := state_ok
  have hf2 := hf1.advance_input hst wf1 hm2 hs2 (by simp)
  have hsep := base_written (j := 32) (k := 1) hm2 hw2 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) (by decide)
  have hpc := copied (j := 56) (i := 0) hm2 hw2 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)) (by decide)
  have hg := base_written (j := 80) (k := 1) hm2 hw2 (fun _ hp ↦ List.mem_append_right _ hp) (by decide)
  rw [hf1.keep_ew hst ho (show EWsOk m (stackArg m 2) 1 N from ⟨⟨hb.1,hb.2.1⟩,hb.2.2⟩) (hoa 2 (by decide)) (i := 0) (by decide)] at hpc
  have hsepEq : (⟨UInt64.ofNat 1, 0, 0⟩ : EW) = sepStateW := by decide +kernel
  have hgEq : (⟨UInt64.ofNat 1, 0, 0⟩ : EW) = gpow 0 := by decide +kernel
  rw [hsepEq] at hsep
  rw [hgEq] at hg
  simp only [Nat.mul_zero, off_zero] at hpc
  have hxs : EWsAt st2.data.dmem (off (base m) 32) [sepStateW, ewOf m.dmem (stackArg m 2), gpow 0] :=
    append_ew (j := 32) hsep (append_ew (j := 56) hpc (append_ew (j := 80) hg (empty_ews _ _)))
  have xdi : reg st2.data .rdi = out m := (hm2.regs _ _ e1).trans (
    show reg st1.data .rdi = out m from hm1.regs .rdi (.reg .rdi) (by decide))
  have xsi : reg st2.data .rsi = reg m .rsi := (hm2.regs _ _ e2).trans (
    show reg st1.data .rsi = reg m .rsi from hm1.regs .rsi (.reg .rsi) (by decide))
  refine call_dot hdot hp2 hf2 hst ho hw how (n := 3) (j := 32) (by decide) (by decide) (by decide) (by decide)
    (a := off (out m) 0) (by rwa [off_zero]) xsi (hm2.regs _ _ e3) ((hm2.regs _ _ e4).trans (eval_ptr0 32)) (hm2.regs _ _ e5)
    rfl hxs (external_result hf2 hst ho (by decide)) (apart_sub_left (apart_weight how (n := 3) (by decide)) ho.1.2 (by decide) (by decide))
    (apart_sub_left (Arrays.apart_symm (apart_sub_left (Arrays.apart_symm (apart_out_frame hst ho))
      (frame_noWrap hst frame_le) (by decide) (by decide))) ho.1.2 (by decide) (by decide))
    fun st3 hp3 hr3 hx hc hsv ↦ ?_
  have hf3 := hf2.dot_frame hst hsv hr3 hc (fun _ ↦ dot_external_change hst ho (by decide))
  have hx1 : EWsAt st3.data.dmem (out m) [dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 3)
      #[sepStateW, ewOf m.dmem (stackArg m 2), gpow 0]] := by
    have hx' : EWAt st3.data.dmem (off (out m) 0) (dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 3)
      #[sepStateW, ewOf m.dmem (stackArg m 2), gpow 0]) := by simpa using hx
    rw [← off_zero (b := out m)]
    exact append_ew hx' (empty_ews _ _)
  refine input hp hdot h hf3 hp3 hx1 fun st4 y hy hf4 hp4 hx2 ↦ ?_
  refine memory hp hdot h hf4 hp4 hx2 fun st5 w hw' hf5 hp5 hx3 ↦ ?_
  exact bytecode hp hdot h hf5 hp5 hx3 fun d' z hz hxyz hch hsv' ↦ by
    subst hy hw' hz
    exact ⟨hxyz, hch, hsv'⟩

end NativeRustcVmX64.Bus.Fingerprints
