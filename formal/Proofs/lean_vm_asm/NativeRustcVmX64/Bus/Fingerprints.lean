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

private theorem apart_weight {m : MachineData} {n : Nat} (h : NativeRustcVm.Apart (out m) 72 (reg m .rsi) 144)
    (hn : n ≤ 6) : NativeRustcVm.Apart (out m) 72 (reg m .rsi) (24 * n) := Arrays.apart_mono h (by omega)

private theorem external_result {m d : MachineData} (hf : BF m 0 d) (hst : StackOk m N)
    (ho : EWsOk m (out m) 3 N) {j : Nat} (hj : j + 24 ≤ 72) :
    Readable d (off (out m) j) 24 ∧ OffStack d (off (out m) j) 24 dotStack :=
  ⟨sub_readable ⟨Mapped.keeps ho.1.1 hf.frame.kept, ho.1.2⟩ hj (by native_decide),
    apart_callee (apart_sub_left ho.2 ho.1.2 hj (by native_decide)) hf.sp0 hst.1 dot_le⟩

private theorem call_dot {m : MachineData} {st : MachineState} {ev : Env} {next : Int64}
    {a : BitVec 64} {j n : Nat} {xs : List EW} {R : MachineState → Prop}
    (hdot : DotSpec) (hpc : PcOk ev (.call NativeRustcVmX64.Vm.Dot.entryLabel) next st)
    (hf : BF m 0 st.data) (hst : StackOk m N) (ho : EWsOk m (out m) 3 N)
    (hw : EWsOk m (reg m .rsi) 6 N) (how : NativeRustcVm.Apart (out m) 72 (reg m .rsi) 144)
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
  have hap' : NativeRustcVm.Apart (out m) 72 (reg m .rsi) (24 * (BitVec.ofNat 64 n).toNat) := by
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

private theorem finish {m d : MachineData} {k : Nat} (hp : Placed code k)
    (hf : BF m 8 d) (hst : StackOk m N) (ho : EWsOk m (out m) 3 N)
    (hsh : EWArgOk m (reg m .r9) N) (hos : NativeRustcVm.Apart (out m) 72 (reg m .r9) 24)
    {x y z : EW} (hxy : EWsAt d.dmem (out m) [x,y]) (hz : EWAt d.dmem (off (base m) 8) z)
    (hr : ∀ d', EWsAt d'.dmem (out m) [x,y,z + ewOf m.dmem (reg m .r9)] →
      Changes m d' N (out m) 72 → Saved m d' → FingerprintsPost m d') :
    Eventually (step1 Host.exe) (Goal m) ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  let rs := [(reg m .r9, 24), (out m, 72)]
  let e := env m d rs
  have hwf : e.WF := frame_wf ⟨Mapped.keeps (frame_mapped hst frame_le) hf.frame.kept, frame_noWrap hst frame_le⟩
    (fun p hh ↦ by
      rcases List.mem_cons.mp hh with rfl | hh
      · exact ⟨Mapped.keeps hsh.1 hf.frame.kept, hsh.2.1⟩
      · rw [List.mem_singleton] at hh; subst p; exact ⟨Mapped.keeps ho.1.1 hf.frame.kept, ho.1.2⟩)
    (.cons (by
      intro p hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact Arrays.apart_symm (apart_frame hsh.2.2 hst.1 frame_le)
      · rw [List.mem_singleton] at hh; subst p; exact Arrays.apart_symm (apart_out_frame hst ho))
      (List.pairwise_pair.mpr (Arrays.apart_symm hos)))
  have hm : Match e finalS d := match_ofMachine ⟨rfl,rfl,rfl,trivial⟩
    ⟨hf.frame.rsp_eval, known_ptr rfl hf.bx, known_ptr rfl hf.r14, trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b3_in_code (by simp [b3]) hp) exit_final hwf nofun hm fun st hm' hpc ↦ ?_
  obtain ⟨hepi, hmem, hwr⟩ := final_ok
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf.frame hwf hm' hepi
  have hout : ∀ q, Written e (after b3 finalS) q → NativeRustcVm.InRange (out m) 72 q ∧
      ∃ i, 48 ≤ i ∧ i < 72 ∧ q = off (out m) i := by
    intro q hq
    obtain ⟨w, hw, b, sz, hb, j, hj1, hj2, rfl⟩ := written_off hwf hq
    obtain ⟨hw1, hw2, hw3⟩ := hmem w hw
    rw [hw1] at hb
    have hb' : (e.regions[2]? : Option (BitVec 64 × Nat)) = some (out m,72) := rfl
    rw [hb'] at hb
    cases hb
    exact ⟨inRange_off_self (by omega) (by native_decide), j, by omega, by omega, rfl⟩
  have hxy' : EWsAt st.data.dmem (out m) [x,y] := by
    apply bytesAt_congr hxy
    intro i hi
    refine hm'.get?_mem0 hwf fun hw ↦ ?_
    obtain ⟨-, j, hj, hj', eq⟩ := hout _ hw
    have hi' : i < 48 := by rw [NativeRustcVm.length_ewsBytes] at hi; exact hi
    change off (out m) i = off (out m) j at eq
    have eq' := congrArg BitVec.toNat eq
    have hn : (out m).toNat + 72 ≤ 2 ^ 64 := ho.1.2
    rw [toNat_off (by omega), toNat_off (by omega)] at eq'
    omega
  have hsum : EWAt st.data.dmem (off (out m) 48) (z + ewOf m.dmem (reg m .r9)) := by
    have e1 := read_words (rs := rs) (r := 0) (j := 8) (n := 376) rfl hz
    have e2 := Arrays.ewOf_loads e 1 0
    change ewOf d.dmem (off (reg m .r9) 0) = _ at e2
    have keep := hf.keep_ew hst ho (ha := (show EWsOk m (reg m .r9) 1 N from ⟨⟨hsh.1,hsh.2.1⟩,hsh.2.2⟩)) hos (i := 0) (by native_decide)
    simp only [Nat.mul_zero, off_zero] at keep e2
    rw [← keep, e2]
    have he := write_ew (r := 2) (j := 48) (a := out m) (n := 72) hm' rfl (by native_decide) hwr (fun _ hp ↦ hp)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
    change e.load 0 8 8 = _ ∧ e.load 0 16 8 = _ ∧ e.load 0 24 8 = _ at e1
    rw [e1.1, e1.2.1, e1.2.2] at he
    exact he
  have hres : EWsAt st.data.dmem (out m) [x,y,z + ewOf m.dmem (reg m .r9)] := by
    have hxy := NativeRustcVm.Transcript.ewsAt_iff.mp hxy'
    rw [← off_zero (b := out m)]
    exact append_ew (j := 0) (hxy 0 (by simp)) (append_ew (j := 24) (hxy 1 (by simp))
      (append_ew hsum (empty_ews _ _)))
  simp only [PcOk, Sym.eval] at hpc
  refine .done _ ⟨hpc.trans (hf.frame.load_ret hst frame_le), hrsp, hr _ hres ?_ hsv⟩
  intro q hq
  exact (hm'.get?_mem0 hwf (fun h ↦ hq (.inl (hout _ h).1))).trans (hf.change q hq)

private theorem third {m : MachineData} {st : MachineState} {k : Nat} (hp : Placed code k)
    (hdot : DotSpec) (h : FingerprintsPre m) (hf : BF m 8 st.data)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) {x y : EW}
    (hxy : EWsAt st.data.dmem (out m) [x,y])
    (hr : ∀ d' z, z = dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 3)
        #[sepBytecodeW, ewOf m.dmem (reg m .r8), ewOf m.dmem (stackArg m 2)] →
      EWsAt d'.dmem (out m) [x,y,z + ewOf m.dmem (reg m .r9)] →
      Changes m d' N (out m) 72 → Saved m d' → FingerprintsPost m d') :
    Eventually (step1 Host.exe) (Goal m) st := by
  obtain ⟨hst, hargs, hw, -, -, hbi, hsh, ha, ho, how, -, -, hobi, hosh, hosa, hoa⟩ := h
  have wf := wf1 hst frame_le hf.frame.kept ⟨hbi.1,hbi.2.1⟩ hbi.2.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of ((infix_take b2 9).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    exit_bc_index wf nofun hpc (input_match hf hf.r12) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hs1, hw1⟩ := bc_index_ok
  have hf1 := hf.advance_input hst wf hm1 hs1 (fun _ e ↦ by cases e; exact hf.r12.symm)
  have hsep := base_written (j := 104) (k := 4) hm1 hw1 (fun _ hp ↦ List.mem_append_left _ hp) (by native_decide)
  have hidx := copied (j := 128) (i := 0) hm1 hw1 (fun _ hp ↦ List.mem_append_right _ hp) (by native_decide)
  rw [hf.keep_ew hst ho (show EWsOk m (reg m .r8) 1 N from ⟨⟨hbi.1,hbi.2.1⟩,hbi.2.2⟩) hobi (i := 0) (by native_decide)] at hidx
  have hxy1 := keep_output_block hst ho wf hm1 hs1 (by simp) hxy
  have wf1 := wf_args hst frame_le hf1.frame.kept hargs (by native_decide) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b2.drop 9) 1).trans (infix_drop b2 9) (by simp [b2])).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    exit_bc_arg wf1 nofun hp1 (args_match hf1) fun st2 hm2 hp2 ↦ ?_
  obtain ⟨hs2, he2⟩ := bc_arg_ok
  have hf2 := hf1.advance hst wf1 hm2 hs2 (by simp)
  have ec : reg st2.data .rdx = stackArg m 2 := (hm2.regs _ _ he2).trans (hf1.keep_arg hst hargs ho hosa (i := 2) (by native_decide))
  have hc := ha 2 (by native_decide)
  have hxy2 := keep_output_block hst ho wf1 hm2 hs2 (by simp) hxy1
  have wf2 := Bus.wf1 hst frame_le hf2.frame.kept ⟨hc.1,hc.2.1⟩ hc.2.2 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b3Offset)).toBitVec)
  refine exec_at (infix_of ((infix_drop b2 10).trans b2_in_code (by simp [b2])) (by simp [b2]) hp)
    exit_bc_count wf2 (fun _ _ ↦ rfl) hp2 (input_match hf2 ec) fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hs3, hw3, e1, e2, e3, e4, e5⟩ := bc_count_ok
  have hf3 := hf2.advance_input hst wf2 hm3 hs3 (by simp)
  have kc := copied (j := 152) (i := 0) hm3 hw3 (fun _ hp ↦ hp) (by native_decide)
  rw [hf2.keep_ew hst ho (show EWsOk m (stackArg m 2) 1 N from ⟨⟨hc.1,hc.2.1⟩,hc.2.2⟩) (hoa 2 (by native_decide)) (i := 0) (by native_decide)] at kc
  have keep : ∀ {j z}, 8 ≤ j → j + 24 ≤ 152 → EWAt st1.data.dmem (off (base m) j) z →
      EWAt st3.data.dmem (off (base m) j) z := fun hj hk hz ↦
    BF.keep_local wf2 hm3 hs3 hj (Nat.le_trans hk (by native_decide)) (.inl hk)
      (BF.keep_local wf1 hm2 hs2 hj (Nat.le_trans hk (by native_decide)) (.inr (by omega)) hz)
  have hsepEq : (⟨UInt64.ofNat 4, 0, 0⟩ : EW) = sepBytecodeW := by native_decide
  rw [hsepEq] at hsep
  simp only [Nat.mul_zero, off_zero] at kc hidx
  have hxs : EWsAt st3.data.dmem (off (base m) 104)
      [sepBytecodeW, ewOf m.dmem (reg m .r8), ewOf m.dmem (stackArg m 2)] :=
    append_ew (j := 104) (keep (j := 104) (by native_decide) (by native_decide) hsep)
      (append_ew (j := 128) (keep (j := 128) (by native_decide) (by native_decide) hidx)
        (append_ew (j := 152) kc (empty_ews _ _)))
  have hxy3 := keep_output_block hst ho wf2 hm3 hs3 (by simp) hxy2
  have hloc := hf3.local_slice hst (j := 8) (n := 1) (by native_decide) (by native_decide) (by native_decide)
  have hap1 : NativeRustcVm.Apart (off (base m) 8) 24 (reg m .rsi) 72 :=
    apart_sub_left (Arrays.apart_symm (apart_frame (show OffStack m (reg m .rsi) 72 N from
      Arrays.apart_symm (Arrays.apart_mono (Arrays.apart_symm hw.2) (by native_decide))) hst.1 frame_le))
      (frame_noWrap hst frame_le) (by native_decide) (by native_decide)
  have hap2 : NativeRustcVm.Apart (off (base m) 8) 24 (off (base m) 104) 72 := by
    have hw := frame_noWrap hst frame_le
    change (base m).toNat + 376 ≤ 2 ^ 64 at hw
    unfold NativeRustcVm.Apart
    rw [toNat_off (by omega), toNat_off (by omega)]
    omega
  refine call_dot hdot hp3 hf3 hst ho hw how (n := 3) (j := 104) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    ((hm3.regs _ _ e1).trans (eval_ptr0 8)) ((hm3.regs _ _ e2).trans hf2.r15) (hm3.regs _ _ e3)
    ((hm3.regs _ _ e4).trans (eval_ptr0 104)) (hm3.regs _ _ e5) rfl hxs hloc hap1 hap2
    fun st4 hp4 hr4 hz hc4 hsv4 ↦ ?_
  have hf4 := hf3.dot_frame hst hsv4 hr4 hc4 (fun _ ↦ dot_local_change hst)
  have hxy4 := keep_output_dot hf3 hst ho hc4 (by simp) (fun i hi hq ↦
    NativeRustcVm.Apart.not_inRange_add (apart_out_frame hst ho) ho.1.2 (frame_noWrap hst frame_le)
      (by change i < 48 at hi; omega) (inRange_of_off (frame_noWrap hst frame_le) (by native_decide) hq)) hxy3
  obtain ⟨d4, pc4⟩ := st4
  simp only at hp4
  subst pc4
  exact finish hp hf4 hst ho hsh hosh hxy4 hz (fun d' ↦ hr d' _ rfl)

private theorem second {m : MachineData} {st : MachineState} {k : Nat} (hp : Placed code k)
    (hdot : DotSpec) (h : FingerprintsPre m) (hf : BF m 8 st.data)
    (hpc : st.pc = Host.addrOf (k + b1Offset)) {x : EW} (hx : EWAt st.data.dmem (out m) x)
    (hr : ∀ d' y z, y = dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 6)
        (#[sepMemW, ewOf m.dmem (reg m .rcx), ewOf m.dmem (stackArg m 1)] ++ (ewsOf m.dmem (reg m .rdx) 3).toArray) →
        z = dot ((ewsOf m.dmem (reg m .rsi) 6).toArray.extract 0 3)
          #[sepBytecodeW, ewOf m.dmem (reg m .r8), ewOf m.dmem (stackArg m 2)] →
      EWsAt d'.dmem (out m) [x,y,z + ewOf m.dmem (reg m .r9)] →
      Changes m d' N (out m) 72 → Saved m d' → FingerprintsPost m d') :
    Eventually (step1 Host.exe) (Goal m) st := by
  have hpre := h
  obtain ⟨hst, hargs, hw, hmem, hmi, -, -, ha, ho, how, hom, homi, -, -, hosa, hoa⟩ := hpre
  have hmemMatch : ∀ {d : MachineData} (b : BF m 8 d) {ret},
      Match (inputEnv m d (reg m .rdx) 72 ret) (inputS .r13 72) d := fun b ↦ input_match b b.r13
  have wf := wf1 hst frame_le hf.frame.kept hmem.1 hmem.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of ((infix_take b1 15).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_mem_tail wf nofun hpc (hmemMatch hf) fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hs1, hw1⟩ := mem_tail_ok
  have hf1 := hf.advance_input hst wf hm1 hs1 (fun _ e ↦ by cases e; exact hf.r13.symm)
  have hs := base_written (j := 176) (k := 2) hm1 hw1 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) (by native_decide)
  have hm1a := copied (j := 272) (i := 24) hm1 hw1 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)) (by native_decide)
  have hm1b := copied (j := 296) (i := 48) hm1 hw1 (fun _ hp ↦ List.mem_append_right _ hp) (by native_decide)
  rw [hf.keep_ew hst ho hmem hom (i := 1) (by native_decide)] at hm1a
  rw [hf.keep_ew hst ho hmem hom (i := 2) (by native_decide)] at hm1b
  have hx1 := keep_output_block hst ho wf hm1 hs1 (by simp) (show EWsAt st.data.dmem (out m) [x] from by
    rw [← off_zero (b := out m)] at hx ⊢; exact append_ew hx (empty_ews _ _))
  have wf1 := Bus.wf1 hst frame_le hf1.frame.kept ⟨hmi.1,hmi.2.1⟩ hmi.2.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b1.drop 15) 6).trans (infix_drop b1 15) (by simp [b1])).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_mem_index wf1 nofun hp1 (input_match hf1 hf1.bp) fun st2 hm2 hp2 ↦ ?_
  obtain ⟨hs2, hw2⟩ := mem_index_ok
  have hf2 := hf1.advance_input hst wf1 hm2 hs2 (fun _ e ↦ by cases e; exact hf1.bp.symm)
  have hi := copied (j := 200) (i := 0) hm2 hw2 (fun _ hp ↦ hp) (by native_decide)
  rw [hf1.keep_ew hst ho (show EWsOk m (reg m .rcx) 1 N from ⟨⟨hmi.1,hmi.2.1⟩,hmi.2.2⟩) homi (i := 0) (by native_decide)] at hi
  have hx2 := keep_output_block hst ho wf1 hm2 hs2 (by simp) hx1
  have wf2 := wf_args hst frame_le hf2.frame.kept hargs (by native_decide) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b1.drop 21) 1).trans (infix_drop b1 21) (by simp [b1])).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_mem_arg wf2 nofun hp2 (args_match hf2) fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hs3, e3⟩ := mem_arg_ok
  have hf3 := hf2.advance hst wf2 hm3 hs3 (by simp)
  have ec : reg st3.data .rcx = stackArg m 1 := (hm3.regs _ _ e3).trans (hf2.keep_arg hst hargs ho hosa (i := 1) (by native_decide))
  have ha1 := ha 1 (by native_decide)
  have hx3 := keep_output_block hst ho wf2 hm3 hs3 (by simp) hx2
  have wf3 := Bus.wf1 hst frame_le hf3.frame.kept ⟨ha1.1,ha1.2.1⟩ ha1.2.2 (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of (((infix_take (b1.drop 22) 6).trans (infix_drop b1 22) (by simp [b1])).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_mem_count wf3 nofun hp3 (input_match hf3 ec) fun st4 hm4 hp4 ↦ ?_
  obtain ⟨hs4, hw4⟩ := mem_count_ok
  have hf4 := hf3.advance_input hst wf3 hm4 hs4 (by simp)
  have hc := copied (j := 224) (i := 0) hm4 hw4 (fun _ hp ↦ hp) (by native_decide)
  rw [hf3.keep_ew hst ho (show EWsOk m (stackArg m 1) 1 N from ⟨⟨ha1.1,ha1.2.1⟩,ha1.2.2⟩) (hoa 1 (by native_decide)) (i := 0) (by native_decide)] at hc
  have hx4 := keep_output_block hst ho wf3 hm4 hs4 (by simp) hx3
  have wf4 := Bus.wf1 hst frame_le hf4.frame.kept hmem.1 hmem.2 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b2Offset)).toBitVec)
  refine exec_at (infix_of ((infix_drop b1 28).trans b1_in_code (by simp [b1])) (by simp [b1]) hp)
    exit_mem_first wf4 (fun _ _ ↦ rfl) hp4 (hmemMatch hf4) fun st5 hm5 hp5 ↦ ?_
  obtain ⟨hs5, hw5, e1, e2, e3, e4, e5⟩ := mem_first_ok
  have hf5 := hf4.advance_input hst wf4 hm5 hs5 (fun _ e ↦ by cases e; exact hf4.r13.symm)
  have hm0 := copied (j := 248) (i := 0) hm5 hw5 (fun _ hp ↦ hp) (by native_decide)
  rw [hf4.keep_ew hst ho hmem hom (i := 0) (by native_decide)] at hm0
  let k2 {j : Nat} {z : EW} := BF.keep_local wf1 hm2 hs2 (j := j) (x := z)
  let k3 {j : Nat} {z : EW} := BF.keep_local wf2 hm3 hs3 (j := j) (x := z)
  let k4 {j : Nat} {z : EW} := BF.keep_local wf3 hm4 hs4 (j := j) (x := z)
  let k5 {j : Nat} {z : EW} := BF.keep_local wf4 hm5 hs5 (j := j) (x := z)
  have ks := k5 (j := 176) (by native_decide) (by native_decide) (by native_decide) (k4 (j := 176) (by native_decide) (by native_decide) (by native_decide)
    (k3 (j := 176) (by native_decide) (by native_decide) (by native_decide) (k2 (j := 176) (by native_decide) (by native_decide) (by native_decide) hs)))
  have ki := k5 (j := 200) (by native_decide) (by native_decide) (by native_decide) (k4 (j := 200) (by native_decide) (by native_decide) (by native_decide)
    (k3 (j := 200) (by native_decide) (by native_decide) (by native_decide) hi))
  have kc := k5 (j := 224) (by native_decide) (by native_decide) (by native_decide) hc
  have kma := k5 (j := 272) (by native_decide) (by native_decide) (by native_decide) (k4 (j := 272) (by native_decide) (by native_decide) (by native_decide)
    (k3 (j := 272) (by native_decide) (by native_decide) (by native_decide) (k2 (j := 272) (by native_decide) (by native_decide) (by native_decide) hm1a)))
  have kmb := k5 (j := 296) (by native_decide) (by native_decide) (by native_decide) (k4 (j := 296) (by native_decide) (by native_decide) (by native_decide)
    (k3 (j := 296) (by native_decide) (by native_decide) (by native_decide) (k2 (j := 296) (by native_decide) (by native_decide) (by native_decide) hm1b)))
  have hsEq : (⟨UInt64.ofNat 2, 0, 0⟩ : EW) = sepMemW := by native_decide
  rw [hsEq] at ks
  simp only [Nat.mul_zero, off_zero] at ki kc
  let xs := [sepMemW, ewOf m.dmem (reg m .rcx), ewOf m.dmem (stackArg m 1)] ++ ewsOf m.dmem (reg m .rdx) 3
  have memWords : ewsOf m.dmem (reg m .rdx) 3 = [ewOf m.dmem (off (reg m .rdx) 0),
      ewOf m.dmem (off (reg m .rdx) 24), ewOf m.dmem (off (reg m .rdx) 48)] := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hb : i < 3 := by simpa using hi
    interval_cases i <;> simp only [NativeRustcVm.getElem_ewsOf, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.reduceMul]
  have hxs : EWsAt st5.data.dmem (off (base m) 176) xs := by
    unfold xs
    rw [memWords]
    apply NativeRustcVm.Transcript.ewsAt_iff.mpr
    intro i hi
    have hb : i < 6 := by simpa using hi
    interval_cases i <;> rw [off_off] <;>
      simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
    · exact ks
    · exact ki
    · exact kc
    · exact hm0
    · exact kma
    · exact kmb
  have ex : reg st5.data .rdi = off (out m) 24 := by
    have eq := hm5.regs _ _ e1
    change reg st5.data .rdi = BinOp.add.apply .W64 (reg st4.data .r14) 24#64 at eq
    simpa [BinOp.apply, low_W64, ext_W64, hf4.r14] using eq
  have hx5 := keep_output_block hst ho wf4 hm5 hs5 (by simp) hx4
  refine call_dot hdot hp5 hf5 hst ho hw how (n := 6) (j := 176) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    ex ((hm5.regs _ _ e2).trans hf4.r15) (hm5.regs _ _ e3) ((hm5.regs _ _ e4).trans (eval_ptr0 176))
    (hm5.regs _ _ e5) (by simp [xs]) hxs (external_result hf5 hst ho (by native_decide))
    (apart_sub_left how ho.1.2 (by native_decide) (by native_decide))
    (apart_sub_left (Arrays.apart_symm (apart_sub_left (Arrays.apart_symm (apart_out_frame hst ho))
      (frame_noWrap hst frame_le) (by native_decide) (by native_decide))) ho.1.2 (by native_decide) (by native_decide))
    fun st6 hp6 hr6 hy hc6 hsv6 ↦ ?_
  have hf6 := hf5.dot_frame hst hsv6 hr6 hc6 (fun _ ↦ dot_external_change hst ho (by native_decide))
  have hx6 := keep_output_dot hf5 hst ho hc6 (by simp) (fun i hi hq ↦ by
    change NativeRustcVm.InRange (off (out m) 24) 24 (off (out m) i) at hq
    rw [inRange_off_iff (by change i < 24 at hi; omega) (by native_decide)] at hq
    change i < 24 at hi
    omega) hx5
  have hx6' : EWAt st6.data.dmem (out m) x := by
    have he := NativeRustcVm.Transcript.ewsAt_iff.mp hx6 0 (by simp)
    rw [Nat.mul_zero, off_zero] at he
    change EWAt st6.data.dmem (out m) x at he
    exact he
  have hxy := output_pair hx6' hy
  exact third hp hdot h hf6 hp6 hxy (fun d' z hz ↦ hr d' _ z (by simp [xs]) hz)

public theorem fingerprints_spec {k : Nat} (hp : Placed code k)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost := by
  intro m h
  have hpre := h
  obtain ⟨hst, hargs, hw, -, -, -, -, ha, ho, how, -, -, -, -, -, hoa⟩ := hpre
  have wf := wf_args hst frame_le (fun _ e ↦ e) hargs (by native_decide) (vars := fun _ ↦ 0) (ret := 0)
  unfold NativeRustcVmX64.Vm.Fingerprints.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.Fingerprints.entry_at]
  refine exec_then (infix_of ((infix_take b0 15).trans b0_in_code (by simp [b0])) (by simp [b0]) hp)
    exit_entry wf nofun (match_ofMachine ⟨rfl,rfl,trivial⟩ ⟨match_rsp,trivial⟩ trivial trivial args_alias)
    fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hpro, hmem, hax, hbx, hbp, h12, h13, h14, h15⟩ := entry_ok
  have b := Body.of_prologue hst frame_le wf hm1 hpro hmem slots_le (by native_decide)
  have hf1 : BF m 8 st1.data := ⟨b.fr, fun _ hq ↦ b.same _ fun e ↦ hq (.inr e),
    hm1.regs _ _ hbx, hm1.regs _ _ hbp, hm1.regs _ _ h12, hm1.regs _ _ h13, hm1.regs _ _ h14, hm1.regs _ _ h15⟩
  have ea : reg st1.data .rax = stackArg m 0 := (hm1.regs _ _ hax).trans (load_arg hst hargs (fun _ _ ↦ rfl) (i := 0) (by native_decide))
  have hb := ha 0 (by native_decide)
  have wf1 := Bus.wf1 hst frame_le hf1.frame.kept ⟨hb.1,hb.2.1⟩ hb.2.2 (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b1Offset)).toBitVec)
  refine exec_at (infix_of ((infix_drop b0 15).trans b0_in_code (by simp [b0])) (by simp [b0]) hp)
    exit_state wf1 (fun _ _ ↦ rfl) hp1 (input_match hf1 ea) fun st2 hm2 hp2 ↦ ?_
  obtain ⟨hs2, hw2, e1, e2, e3, e4, e5⟩ := state_ok
  have hf2 := hf1.advance_input hst wf1 hm2 hs2 (by simp)
  have hsep := base_written (j := 32) (k := 1) hm2 hw2 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_left _ hp)) (by native_decide)
  have hpc := copied (j := 56) (i := 0) hm2 hw2 (fun _ hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)) (by native_decide)
  have hg := base_written (j := 80) (k := 1) hm2 hw2 (fun _ hp ↦ List.mem_append_right _ hp) (by native_decide)
  rw [hf1.keep_ew hst ho (show EWsOk m (stackArg m 0) 1 N from ⟨⟨hb.1,hb.2.1⟩,hb.2.2⟩) (hoa 0 (by native_decide)) (i := 0) (by native_decide)] at hpc
  have hsepEq : (⟨UInt64.ofNat 1, 0, 0⟩ : EW) = sepStateW := by native_decide
  have hgEq : (⟨UInt64.ofNat 1, 0, 0⟩ : EW) = gpow 0 := by native_decide
  rw [hsepEq] at hsep
  rw [hgEq] at hg
  simp only [Nat.mul_zero, off_zero] at hpc
  have hxs : EWsAt st2.data.dmem (off (base m) 32) [sepStateW, ewOf m.dmem (stackArg m 0), gpow 0] :=
    append_ew (j := 32) hsep (append_ew (j := 56) hpc (append_ew (j := 80) hg (empty_ews _ _)))
  have xdi : reg st2.data .rdi = out m := (hm2.regs _ _ e1).trans (
    show reg st1.data .rdi = out m from hm1.regs .rdi (.reg .rdi) (by native_decide))
  have xsi : reg st2.data .rsi = reg m .rsi := (hm2.regs _ _ e2).trans (
    show reg st1.data .rsi = reg m .rsi from hm1.regs .rsi (.reg .rsi) (by native_decide))
  refine call_dot hdot hp2 hf2 hst ho hw how (n := 3) (j := 32) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (a := off (out m) 0) (by rwa [off_zero]) xsi (hm2.regs _ _ e3) ((hm2.regs _ _ e4).trans (eval_ptr0 32)) (hm2.regs _ _ e5)
    rfl hxs (external_result hf2 hst ho (by native_decide)) (apart_sub_left (apart_weight how (n := 3) (by native_decide)) ho.1.2 (by native_decide) (by native_decide))
    (apart_sub_left (Arrays.apart_symm (apart_sub_left (Arrays.apart_symm (apart_out_frame hst ho))
      (frame_noWrap hst frame_le) (by native_decide) (by native_decide))) ho.1.2 (by native_decide) (by native_decide))
    fun st3 hp3 hr3 hx hc hsv ↦ ?_
  have hf3 := hf2.dot_frame hst hsv hr3 hc (fun _ ↦ dot_external_change hst ho (by native_decide))
  exact second hp hdot h hf3 hp3 (by simpa only [off_zero] using hx) (fun d' y z hy hz hxyz hch hsv' ↦
    ⟨by simpa only [hy, hz] using hxyz, hch, hsv'⟩)

end NativeRustcVmX64.Bus.Fingerprints
