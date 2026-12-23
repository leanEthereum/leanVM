module

public import ProverAsm.Runtime.LibcWitness.Core

/-!
# `malloc` and `free` meet their contracts

`malloc_spec`: `malloc` sets the mode to `0`, runs the core (`core`) and returns from the
dispatch (`disp`). `free_spec`: `free` is `retq`; the block leaves the live blocks and the runtime
keeps its memory as it was (`HeapInv.sub`).

The shared lemmas: `disp`, the dispatch on the mode in R8 after the core; `ret1`, a `retq` whose
return address the run left unchanged; `slot_not_own`, the return address is not the runtime's.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- The block the dispatch goes to for mode `md`. -/
@[expose] def dispTarget : Nat → Nat
  | 1 => 33
  | 2 => 38
  | 3 => 43
  | _ => 29

/-- The return address's bytes are on the call's own stack. -/
theorem slot_scratchRet {S : Nat} {m : MachineData} (hs : StackOk m S) {i : Nat} (hi : i < 8) :
    scratchRet m S (rspOf m + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, -⟩ := hs
  simp only [scratchRet, InRange]
  have e : rspOf m + BitVec.ofNat 64 i - (rspOf m - BitVec.ofNat 64 S) =
      BitVec.ofNat 64 S + BitVec.ofNat 64 i := by
    bv_omega
  rw [e, toNat_add_ofNat _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The return address's bytes are not the runtime's. -/
theorem slot_not_own [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData}
    (hpre : RtPre rt S σ m) : ∀ i < 8, ¬ σ.own (rspOf m + BitVec.ofNat 64 i) :=
  fun _ hi => hpre.2.2.2.1 _ (slot_scratchRet hpre.1 hi)

theorem aligned16 {q : BitVec 64} {j : Nat} (h : q.toNat % 16 = 0) (hj : j ≤ 4) :
    q.toNat % 2 ^ j = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hj : 2 ^ j ∣ 2 ^ 4)
    (Nat.dvd_of_mod_eq_zero h))

/-- The heap's state survives dropping live blocks. -/
theorem HeapInv.sub {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h)
    {l : List (BitVec 64 × Nat)} (hl : ∀ b ∈ l, b ∈ σ.live) : HeapInv ⟨σ.own, l⟩ d h :=
  { hi with live := fun b hb => hi.live b (hl b hb), ext := hi.ext.mono (fun _ _ h => h) fun _ _ => rfl }

theorem liveApart_sub {σ : RtState} {d : DataMem} (h : LiveApart σ d)
    {l : List (BitVec 64 × Nat)} (hl : l.Sublist σ.live) : LiveApart ⟨σ.own, l⟩ d :=
  ⟨fun b hb => h.1 b (hl.subset hb), List.Pairwise.sublist hl h.2.1,
    fun b hb => h.2.2 b (hl.subset hb)⟩

theorem gotSlots_sub [Kraken.Labels] {σ : RtState} {d : DataMem} (h : GotSlots σ d)
    {l : List (BitVec 64 × Nat)} (hl : l.Sublist σ.live) : GotSlots ⟨σ.own, l⟩ d :=
  ⟨h.1, fun b hb => h.2.1 b (hl.subset hb), h.2.2⟩

section
variable [Host] {k S : Nat}

/-- A `retq` block from a state at the entry's RSP whose return address is unchanged. -/
theorem ret1 (hp : Placed libc k) {i : Nat} {b : List Directive} (hb : blocks[i]? = some b)
    (hne : b ≠ []) {S' : SState} (hx : exec b sRet = some (S', .ret (.load 0 0 8)))
    (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hrax : S'.reg .rax = some (.reg .rax))
    (hmem : S'.mem = []) (hk : keeps sRet S' = true) {m : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + off i)) (hstk : StackOk m 0)
    (hsp : reg st.data .rsp = rspOf m)
    (hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧
      rspOf st'.data = rspOf m + 8#64 ∧ st'.data.dmem = st.data.dmem ∧
      reg st'.data .rax = reg st.data .rax ∧ Saved st.data st'.data) st :=
  ret_then (blk hp hb hne) hx hrsp hrax hmem hk hpc hstk hsp hslot

/-- **The dispatch on the mode** in R8: to `dispTarget md`, registers and memory kept. -/
theorem disp (hp : Placed libc k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + off 26))
    {md : Nat} (hmd : (reg st.data .r8).toNat = md) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + off (dispTarget md)) → KeepR st.data st'.data →
      reg st'.data .rax = reg st.data .rax → st'.data.dmem = st.data.dmem →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hc : ∀ (env : Env) (c : Nat), env.regs .r8 = reg st.data .r8 → c < 2 ^ 64 →
      (SBool.cmp .eq .W64 (.reg .r8) (.lit c)).eval env = decide (md = c) := by
    intro env c he hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, he]
    rw [toNat_eq_iff, hmd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  refine run0 hp rfl (by simp [di0]) e_di0 (fun _ h => nomatch h) hpc fun st1 hm1 hpc1 => ?_
  have hk1 := KeepR.run0 hm1 rfl rfl rfl rfl (by decide)
  have ha1 : reg st1.data .rax = reg st.data .rax := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hd1 := hm1.dmem_eq (Env.wf_nil _) rfl
  have hpc1 := pc_cond (P := md = 1) hpc1 (hc _ 1 rfl (by decide))
  by_cases h1 : md = 1
  · rw [ite_eq_left h1, lbl hp (i := 33) rfl] at hpc1
    exact cont st1 (by rw [h1]; exact hpc1) hk1 ha1 hd1
  rw [ite_eq_right h1] at hpc1
  refine run0 hp rfl (by simp [di1]) e_di1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  have hk2 := hk1.trans (KeepR.run0 hm2 rfl rfl rfl rfl (by decide))
  have ha2 : reg st2.data .rax = reg st.data .rax := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans ha1
  have hd2 := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have hpc2 := pc_cond (P := md = 2) hpc2 (hc _ 2 hk1.r8 (by decide))
  by_cases h2 : md = 2
  · rw [ite_eq_left h2, lbl hp (i := 38) rfl] at hpc2
    exact cont st2 (by rw [h2]; exact hpc2) hk2 ha2 hd2
  rw [ite_eq_right h2] at hpc2
  refine run0 hp rfl (by simp [di2]) e_di2 (fun _ h => nomatch h) hpc2 fun st3 hm3 hpc3 => ?_
  have hk3 := hk2.trans (KeepR.run0 hm3 rfl rfl rfl rfl (by decide))
  have ha3 : reg st3.data .rax = reg st.data .rax := (Match.reg_eq (match_nil _) hm3 rfl rfl).trans ha2
  have hd3 := (hm3.dmem_eq (Env.wf_nil _) rfl).trans hd2
  have hpc3 := pc_cond (P := md = 3) hpc3 (hc _ 3 hk2.r8 (by decide))
  by_cases h3 : md = 3
  · rw [ite_eq_left h3, lbl hp (i := 43) rfl] at hpc3
    exact cont st3 (by rw [h3]; exact hpc3) hk3 ha3 hd3
  rw [ite_eq_right h3] at hpc3
  exact cont st3 (by
    rw [hpc3]
    match md, h1, h2, h3 with
    | 0, _, _, _ => rfl
    | n + 4, _, _, _ => rfl) hk3 ha3 hd3

/-- A byte of a block handed out was the runtime's. -/
theorem AllocOk.inRange_own {σ : RtState} {m : MachineData} {d : DataMem} {q : BitVec 64}
    {n : Nat} (hA : AllocOk σ m d q n) {p : BitVec 64} (h : InRange q n p) : σ.own p := by
  have e : p = q + BitVec.ofNat 64 (p - q).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  rw [e]
  exact hA.own _ (by unfold InRange at h; omega)

/-- A prefix of a block handed out is apart from the return address. -/
theorem AllocOk.apart_slot' {S : Nat} {σ : RtState} {m : MachineData} {d : DataMem}
    {q : BitVec 64} {n l : Nat} (hA : AllocOk σ m d q n) (hpre : RtPre wrt S σ m) (hl : l ≤ n) :
    Apart q l (rspOf m) 8 :=
  apart_of_disjoint (by have := hA.nowrap; unfold NoWrap at this ⊢; omega)
    (by have := hpre.1.2.1; unfold NoWrap; omega) (by decide)
    fun i hi j hj he => slot_not_own hpre j hj (he ▸ hA.own i (by omega))

/-- A block handed out is apart from the return address. -/
theorem AllocOk.apart_slot {S : Nat} {σ : RtState} {m : MachineData} {d : DataMem}
    {q : BitVec 64} {n : Nat} (hA : AllocOk σ m d q n) (hpre : RtPre wrt S σ m) :
    Apart q n (rspOf m) 8 :=
  hA.apart_slot' hpre (Nat.le_refl _)

omit [Host] in
/-- The return address's 8 bytes stay mapped. -/
theorem StackOk.of_kept {m m' : MachineData} (h : StackOk m 0) (hr : reg m' .rsp = rspOf m)
    (hk : Kept m.dmem m'.dmem) : StackOk m' 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.zero_le _, ?_, fun i hi => hk _ ?_⟩
  · show (reg m' .rsp).toNat + 8 ≤ _
    rw [hr]
    exact h2
  · have := h3 i hi
    rwa [show rspOf m' = rspOf m from hr]

/-- The slot keeps the return address across a call that changed only the runtime's memory. -/
theorem slot_same {σ : RtState} {m : MachineData} {d : DataMem} (hpre : RtPre wrt S σ m)
    (h : SameOutside m.dmem d σ.own) :
    ∀ i < 8, d.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) :=
  fun i hi => h _ (slot_not_own hpre i hi)

/-- **`malloc` meets its contract**, for the witness's runtime. -/
theorem malloc_spec (hp : Placed libc k) (hdf : DfKept) : MallocSpec wrt S := by
  intro σ
  refine spec_df' hdf (fun _ h => h.2.2) fun m ⟨hpre, hpos, _⟩ => ?_
  rw [lbl hp (i := 22) rfl]
  refine run0 hp rfl (by simp [ma0]) e_ma0 (fun _ h => nomatch h) rfl fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hdi1 : reg st1.data .rdi = reg m .rdi := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hr81 : (reg st1.data .r8).toNat = 0 := by
    show (st1.data.regs.get64 .r8).toNat = 0
    rw [hm1.regs .r8 _ rfl]
    rfl
  refine Eventually.bind (core hp hpre hpc1 hd1 (by rw [hdi1]; exact hpos))
    fun st2 ⟨hpc2, hk2, hres⟩ => ?_
  rw [hdi1] at hres
  refine disp hp hpc2 (by rw [hk2.r8, hr81]) fun st3 hpc3 hk3 ha3 hd3 => ?_
  have hsame : SameOutside m.dmem st2.data.dmem σ.own := by
    rcases hres with ⟨-, h⟩ | h
    · exact fun _ _ => by rw [h]
    · exact h.same
  refine Eventually.mono (ret1 hp (i := 29) rfl (by simp [di3]) e_di3 rfl rfl rfl (by decide) hpc3
    (stackOk_zero hpre.1) (hk3.rsp.trans (hk2.rsp.trans hsp1))
    (by rw [hd3]; exact slot_same hpre hsame)) fun st4 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
  have hs4 : Saved m st4.data := hs1.trans (hk2.saved.trans (hk3.saved.trans h5))
  have hd4 : st4.data.dmem = st2.data.dmem := h3.trans hd3
  rw [h4, ha3]
  rcases hres with ⟨h0, hd⟩ | hA
  · exact ⟨σ, rtPost_same hpre hs4 (hd4.trans hd) _, .inl ⟨h0, rfl⟩, holeKept_of_eq (hd4.trans hd)⟩
  · rw [← hd4] at hA
    exact ⟨_, hA.rtPost hs4 _, .inr ⟨hA.ne, hA.handed hpre _ (fun _ h => h), fun j hj _ =>
      aligned16 hA.al hj, rfl⟩, hA.holeKept fun _ _ => rfl⟩

/-- **`free` meets its contract**, for the witness's runtime: the block leaves the live blocks. -/
theorem free_spec (hp : Placed libc k) (hdf : DfKept) : FreeSpec wrt S := by
  intro σ n
  refine spec_df hdf fun m hpre _ => ?_
  rw [lbl hp (i := 47) rfl]
  refine Eventually.mono (ret0 hp rfl (by simp [fr]) e_fr rfl rfl rfl (by decide) (st := ⟨m, _⟩) rfl
    (stackOk_zero hpre.1.1) rfl rfl) fun st ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, ?_⟩
  by_cases h0 : reg m .rdi = 0
  · exact ⟨σ, .inl ⟨h0, rtPost_same hpre.1 h5 h3 _, rfl⟩, holeKept_of_eq h3⟩
  · obtain ⟨h, hi⟩ := hpre.1.2.1
    have hsub : (σ.live.erase (reg m .rdi, n)).Sublist σ.live := List.erase_sublist
    exact ⟨⟨σ.own, σ.live.erase (reg m .rdi, n)⟩, .inr ⟨h0, ⟨h5, ⟨h, by rw [h3]; exact hi.sub fun _ hb => hsub.subset hb⟩,
      by rw [h3]; exact liveApart_sub hpre.1.2.2.1 hsub, fun _ _ => by rw [h3], fun _ h => .inl h,
      by rw [h3]; exact gotSlots_sub hpre.1.2.2.2.2.1 hsub⟩, rfl⟩, holeKept_of_eq h3⟩

/-- **`__cxa_thread_atexit_impl` meets its contract**, for the witness's runtime: it records
nothing, and the runtime's state is unchanged. -/
theorem cxaThreadAtexit_spec (hp : Placed libc k) (hdf : DfKept) : CxaThreadAtexitSpec wrt S := by
  intro σ
  refine spec_df hdf fun m hpre _ => ?_
  rw [lbl hp (i := 56) rfl]
  exact Eventually.mono (ret0 hp rfl (by simp [cxa]) e_cxa rfl rfl rfl (by decide)
    (st := ⟨m, _⟩) rfl (stackOk_zero hpre.1) rfl rfl) fun _ ⟨h1, h2, h3, _, h5⟩ =>
    ⟨h1, h2, σ, rtPost_same hpre h5 h3 _, rfl, holeKept_of_eq h3⟩

omit [Host] in
/-- `MUL`'s carry: the product overflows. -/
theorem mulC_eq (x y : BitVec 64) :
    (BitVec.unsigned (x * y) != BitVec.unsigned x * BitVec.unsigned y) =
      decide (2 ^ 64 ≤ x.toNat * y.toNat) := by
  simp only [BitVec.unsigned, BitVec.toNat_mul, ← Int.natCast_mul]
  generalize x.toNat * y.toNat = P
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]
  omega

omit [Host] in
/-- `ret` goes to the same place from two states with one RSP and one return address. -/
theorem retOf_eq {m m' : MachineData} (hr : rspOf m' = rspOf m)
    (hslot : ∀ i < 8, m'.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i)) : retOf m' = retOf m := by
  unfold retOf
  rw [hr, loadInt_congr hslot]

/-- **`calloc` meets its contract**, for the witness's runtime, with `memset`'s contract. -/
theorem calloc_spec (hp : Placed libc k) (hdf : DfKept)
    (hmemset : Spec (Kraken.label! "memset") MemsetPre MemsetPost) : CallocSpec wrt S := by
  intro σ
  refine spec_df' hdf (fun _ h => h.2.2) fun m ⟨hpre, hpos, _⟩ => ?_
  have hstk0 := stackOk_zero hpre.1
  rw [lbl hp (i := 31) rfl]
  refine run0 hp rfl (by simp [ca0]) e_ca0 (fun _ h => nomatch h) rfl fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hrax1 : reg st1.data .rax = reg m .rdi * reg m .rsi := by
    show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    simp [Sym.eval, BinOp.apply]
  have hpc1 := pc_cond (P := 2 ^ 64 ≤ (reg m .rdi).toNat * (reg m .rsi).toNat) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    exact mulC_eq _ _)
  by_cases hov : 2 ^ 64 ≤ (reg m .rdi).toNat * (reg m .rsi).toNat
  · rw [ite_eq_left hov, lbl hp (i := 35) rfl] at hpc1
    refine run0 hp rfl (by simp [ca4]) e_ca4 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
    simp only [PcOk] at hpc2
    have hd2 := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
    have hs2 := hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
    have hrax2 : reg st2.data .rax = 0 := hm2.regs .rax _ rfl
    refine Eventually.mono (ret0 hp (i := 36) rfl (by simp [ca5]) e_ca5 rfl rfl rfl (by decide) hpc2
      hstk0 ((Match.reg_eq (match_nil _) hm2 rfl rfl).trans hsp1) hd2)
      fun st3 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
    exact ⟨σ, ⟨rtPost_same hpre (hs2.trans h5) h3 _, .inl ⟨by rw [h4, hrax2], rfl⟩, holeKept_of_eq h3⟩,
      fun h => absurd (by rw [h4, hrax2]) h⟩
  rw [ite_eq_right hov] at hpc1
  have hn64 : (reg m .rdi).toNat * (reg m .rsi).toNat < 2 ^ 64 := by omega
  refine run0 hp rfl (by simp [ca1]) e_ca1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [lbl hp (i := 23) rfl] at hpc2
  have hd2 := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have hs2 := hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hsp1
  have hprod : (reg st1.data .rax).toNat = (reg m .rdi).toNat * (reg m .rsi).toNat := by
    rw [hrax1, BitVec.toNat_mul, Nat.mod_eq_of_lt hn64]
  have hrdi2 : (reg st2.data .rdi).toNat = (reg m .rdi).toNat * (reg m .rsi).toNat := by
    show (st2.data.regs.get64 .rdi).toNat = _
    rw [hm2.regs .rdi _ rfl]
    exact hprod
  have hr92 : (reg st2.data .r9).toNat = (reg m .rdi).toNat * (reg m .rsi).toNat := by
    show (st2.data.regs.get64 .r9).toNat = _
    rw [hm2.regs .r9 _ rfl]
    exact hprod
  have hr82 : (reg st2.data .r8).toNat = 1 := by
    show (st2.data.regs.get64 .r8).toNat = _
    rw [hm2.regs .r8 _ rfl]
    rfl
  refine Eventually.bind (core hp hpre hpc2 hd2 (by rw [hrdi2]; exact hpos))
    fun st3 ⟨hpc3, hk3, hres⟩ => ?_
  rw [hrdi2] at hres
  refine disp hp hpc3 (by rw [hk3.r8, hr82]) fun st4 hpc4 hk4 ha4 hd4 => ?_
  have hs4 := hs2.trans (hk3.saved.trans hk4.saved)
  have hsp4 : reg st4.data .rsp = rspOf m := hk4.rsp.trans (hk3.rsp.trans hsp2)
  refine run0 hp (i := 33) rfl (by simp [ca2]) e_ca2 (fun _ h => nomatch h) hpc4
    fun st5 hm5 hpc5 => ?_
  have hd5 := (hm5.dmem_eq (Env.wf_nil _) rfl).trans hd4
  have hs5 := hs4.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))
  have hsp5 : reg st5.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans hsp4
  have ha5 : reg st5.data .rax = reg st3.data .rax := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans ha4
  have hpc5 := pc_cond (P := reg st3.data .rax = 0) hpc5 (by
    rw [eval_test_self]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st4.data.regs.get64 .rax = reg st3.data .rax from ha4, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff]
    rfl)
  by_cases h0 : reg st3.data .rax = 0
  · rw [ite_eq_left h0, lbl hp (i := 36) rfl] at hpc5
    have hd3 : st3.data.dmem = m.dmem := by
      rcases hres with ⟨_, h⟩ | hA
      · exact h
      · exact absurd h0 hA.ne
    refine Eventually.mono (ret0 hp (i := 36) rfl (by simp [ca5]) e_ca5 rfl rfl rfl (by decide) hpc5
      hstk0 hsp5 (hd5.trans hd3)) fun st6 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
    exact ⟨σ, ⟨rtPost_same hpre (hs5.trans h5) h3 _,
      .inl ⟨by rw [h4, ha5, h0], rfl⟩, holeKept_of_eq h3⟩, fun h => absurd (by rw [h4, ha5, h0]) h⟩
  rw [ite_eq_right h0] at hpc5
  obtain ⟨h0', -⟩ | hA := hres
  · exact absurd h0' h0
  let N := (reg m .rdi).toNat * (reg m .rsi).toNat
  let q := reg st3.data .rax
  refine run0 hp (i := 34) rfl (by simp [ca3]) e_ca3 (fun _ h => nomatch h) hpc5
    fun st6 hm6 hpc6 => ?_
  simp only [PcOk] at hpc6
  have hd6 : st6.data.dmem = st3.data.dmem := (hm6.dmem_eq (Env.wf_nil _) rfl).trans hd5
  have hs6 := hs5.trans (Match.saved (match_nil _) hm6 (Env.wf_nil _) rfl (by decide))
  have hsp6 : reg st6.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm6 rfl rfl).trans hsp5
  have hdi6 : reg st6.data .rdi = q := by
    show st6.data.regs.get64 .rdi = _
    rw [hm6.regs .rdi _ rfl]
    exact ha5
  have hsi6 : reg st6.data .rsi = 0 := hm6.regs .rsi _ rfl
  have hdx6 : (reg st6.data .rdx).toNat = N := by
    show (st6.data.regs.get64 .rdx).toNat = _
    rw [hm6.regs .rdx _ rfl]
    show (reg st5.data .r9).toNat = _
    show (st5.data.regs.get64 .r9).toNat = _
    rw [Match.reg_eq (r := .r9) (match_nil _) hm5 rfl rfl]
    show (reg st4.data .r9).toNat = _
    rw [hk4.r9, hk3.r9, hr92]
  have hslot := slot_same hpre hA.same
  have hpre6 : MemsetPre st6.data := by
    refine ⟨StackOk.of_kept hstk0 hsp6 (fun p hp' => by rw [hd6]; exact hA.kept p hp'), ?_, ?_, ?_⟩ <;>
      simp only [hdi6, hdx6]
    · rw [hd6]; exact hA.mapped
    · exact hA.nowrap
    · rw [show rspOf st6.data = rspOf m from hsp6]
      exact hA.apart_slot hpre
  refine Eventually.mono (Spec.apply hmemset hpc6 hpre6) fun st7 ⟨h1, h2, h3⟩ => ?_
  obtain ⟨h3a, h3b, h3c, h3d⟩ := h3
  have hret : retOf st6.data = retOf m := retOf_eq hsp6 (by rw [hd6]; exact hslot)
  have hs7 : Saved m st7.data := hs6.trans h3d
  have hsame7 : ∀ p, ¬ InRange q N p → st7.data.dmem.get? p = st3.data.dmem.get? p :=
    fun p hp' => by rw [h3c p (by simp only [hdi6, hdx6]; exact hp'), hd6]
  have hk37 : Kept st3.data.dmem st7.data.dmem := fun p hp' => h3d.2 p (by rw [hd6]; exact hp')
  refine ⟨by rw [h1, hret], by rw [h2, show rspOf st6.data = rspOf m from hsp6], ?_⟩
  unfold CallocPost
  dsimp only
  rw [show reg st7.data .rax = q from h3a.trans hdi6]
  refine ⟨_, ⟨ ⟨hs7, wrt.inv_frame _ _ _ hA.inv fun p hp' => hsame7 p hp'.2, LiveApart.kept hA.apart hk37,
    fun p hp' => ?_, fun _ h => .inl h.1, hA.got_frame hsame7⟩, .inr ⟨hA.ne, hA.handed hpre _ hk37,
      fun j hj _ => aligned16 hA.al hj, rfl⟩, hA.holeKept fun p hu => hsame7 p
        (not_inRange_of_unm hA.mapped (by rw [hA.unm p hu]; exact hu))⟩, fun _ => ⟨hn64, ?_⟩⟩
  · have hno : ¬ σ.own p := fun h => hp' (.inl h)
    rw [hsame7 p (fun hr => hno (hA.inRange_own hr))]
    exact hA.same p hno
  · have := h3b
    simp only [hdi6, hdx6, hsi6] at this
    exact this

end

end

end ProverAsm.Runtime.LibcWitness
