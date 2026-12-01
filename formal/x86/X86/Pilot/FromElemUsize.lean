module

public import X86.Pilot.FromElemUsizeWalks
public import X86.Sym.ByteChain

/-!
# Pilot: `vec::from_elem_global::<usize>`, `vec![e; n]` for `e` zero or `usize::MAX`

`from_elem_global(e, n)` (`vec![usize::MAX; n]` and `vec![0; n]` in `coverage::sorted_firsts`, `Region::plan` and
`cpu::execute::execute_scalars`; LTO kept the element's zero test and wrote `usize::MAX` on the other side): for
`n = 0` the dangling `Vec { cap: 0, ptr: 8, len: 0 }`; for `e = 0` `__rust_alloc_zeroed(8 n, 8)`; else
`__rust_alloc(8 n, 8)` and a loop writing `usize::MAX` into each element; a trap on null. The callees' contracts with a
nonnull result (`MallocKit.NonNull`); the fill loop's head `Head`, its element a region of its own each turn.
-/

namespace X86.Pilot.FromElemUsize

open X86.Sym X86.Code.F.Vec_from_elem_global_420bc056 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ZeroedKit
  X86.Pilot.RustAllocKit

@[expose] public section

/-- `usize::MAX`. -/
def ones : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- A word of zero bytes is zero. -/
theorem word_zero {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8)
    (hz : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) : word d a = 0 := by
  rw [word_eq hm, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
    hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), Option.getD_some]
  rfl

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def elOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- The vector's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r14), (48, word m.dmem (rspOf m))]

/-- The precondition: the element zero or `usize::MAX` (its callers'); `8 n ≤ isize::MAX - 7` (a `Layout`'s, which the
binary does not test); the stack both callees and the pushes use (`ZStk 48`); `out`'s 24 bytes data memory, not
wrapping, apart from the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : ZStk 48 m
  el : elOf m = 0 ∨ elOf m = ones
  n8 : 8 * nOf m ≤ 9223372036854775800
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (WZ 48 m) (stack + 88)
  oZ : Apart (outOf m) 24 (ZZ 48 m) 48
  oG : Apart (outOf m) 24 base size

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }`, `ptr` dangling (8) for `n = 0`, else a fresh 8-byte
aligned block in the registry whose `n` words are the element; every byte outside `out`, the block, the registry, the
stack below the return address and the red zone as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = reg m .rdx ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rdx ∧
    (nOf m = 0 → blk m m' = BitVec.ofNat 64 8 ∧ Same m.dmem m'.dmem) ∧
    (nOf m ≠ 0 → blk m m' ≠ 0 ∧ (blk m m').toNat % 8 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (8 * nOf m) ∧
      (∀ i < nOf m, word m'.dmem (blk m m' + BitVec.ofNat 64 (8 * i)) = elOf m) ∧
      Adds m.dmem m'.dmem (blk m m') (8 * nOf m)) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') (8 * nOf m) q ∨
      InRange base size q ∨ InRange (WZ 48 m) (stack + 80) q ∨ InRange (ZZ 48 m) 40 q) ∧ Saved m m'

/-- `__rust_alloc`'s stack within `__rust_alloc_zeroed`'s. -/
theorem rstk {m : MachineData} (h : ZStk 48 m) : RStk 48 m := ⟨h.sp, h.wMap, h.wNw, h.wG, h.df⟩

/-- The frame's place: mapped, not wrapping, apart from the registry and `out`. -/
theorem Pre.geo {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (R 48 m) 56 ∧ NoWrap (R 48 m) 56 ∧ Apart (R 48 m) 56 base size ∧ Apart (R 48 m) 56 (outOf m) 24 := by
  have hs := hpre.stk
  obtain ⟨hW, hR, -⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hs0 := hs.sp
  have w0 := hs.wNw
  have oW := hpre.oW
  unfold NoWrap at w0
  unfold Apart at oW
  exact ⟨hRm, hRn, hRG, by unfold Apart; omega⟩

variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The environment of a walk from a machine `d` of this function: the frame, `out`. -/
abbrev EB (k i : Nat) (d m : MachineData) : Env :=
  Env.ofMachine d [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + i)).toBitVec

/-- At the element's test (directive `j`): the pushes made, `out` in RBX, `n` in R14. -/
structure At0 (j k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = R 48 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = reg m .rdx
  ks : ∀ r ∈ kept4, reg st.data r = reg m r
  cf : CallFrame m (R 48 m) (ws m) st.data
  frame : SameOutside m.dmem st.data.dmem (InRange (R 48 m) 48)

theorem EB_wf {j k i : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (h0 : At0 j k m st) :
    (EB k i st.data m).WF := by
  obtain ⟨hRm, hRn, -, aRo⟩ := hpre.geo
  exact Env.wf_of ⟨⟨hRm.of_kept h0.cf.kept, hRn⟩, ⟨hpre.oMap.of_kept h0.cf.kept, hpre.oNw⟩, trivial⟩
    (List.pairwise_pair.mpr aRo)

omit [AllocModel] in
theorem EB_match {j k i : Nat} {m : MachineData} {st : MachineState} (h0 : At0 j k m st) :
    Match (EB k i st.data m) SB st.data :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h0.rsp.trans (eval_ptr rfl 8).symm, h0.rbx.trans (ptr0 rfl).symm, trivial⟩
    trivial trivial trivial

/-- **A return of `n = 0`**: `out` written `(0, 8, 0)`, the pushes popped. -/
theorem ret0 {j k : Nat} {m : MachineData} (hpre : Pre m) {st st' : MachineState} (h0 : At0 j k m st)
    (hn : nOf m = 0) {ret : BitVec 64} {S : SState}
    (hm' : Match (Env.ofMachine st.data [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) ret) S st'.data)
    (hwf : (Env.ofMachine st.data [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 56)) (hpop : popsOk S 0 [(.rbx, 32), (.r14, 40)] = true)
    (hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (R 48 m) 48 q ∨ InRange (outOf m) 24 q))
    (hw0 : word st'.data.dmem (outOf m) = 0) (hw8 : word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = 8)
    (hw16 : word st'.data.dmem (outOf m + BitVec.ofNat 64 16) = 0)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval
      (Env.ofMachine st.data [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) ret))) : Ret m st' := by
  obtain ⟨hRm, hRn, hRG, -⟩ := hpre.geo
  have hs := hpre.stk
  obtain ⟨hW, hR, -⟩ := hs.nat
  have hs0 := hs.sp
  have w0 := hs.wNw
  have r0 := hRn
  unfold NoWrap at w0 r0
  have hRm1 : Mapped st.data.dmem (R 48 m) 56 := hRm.of_kept h0.cf.kept
  have hdx : reg m .rdx = 0 := BitVec.eq_of_toNat_eq hn
  have hft := h0.frame.trans hf
  refine ⟨exit_ret (r := 0) rfl hRm1 (o := 48) (by decide) (h0.cf.word_at (by simp [ws])) hpc,
    exit_rsp hm' rfl hsp (k := 56) (by rw [← r_add 48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    by rw [hw0, hdx], by rw [hw16, hdx], fun _ => ⟨hw8, live_eq hft fun i hi hx => ?_⟩, fun h => absurd hn h,
    hft.mono fun q hq => ?_, exit_saved hm' rfl hRm1 hpop (fun p hp => ?_) (fun q hq hq' => ?_),
    h0.cf.kept.trans (hm'.kept hwf), hm'.df.trans h0.cf.df⟩
  · rcases hx with hx | hx | hx
    · exact not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw (hRn.mono (by omega)) hi hx
    · exact not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw (hRn.mono (by omega)) hi hx
    · exact not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi hx
  · rcases hq with hq | hq | hq
    · rw [r_eqZ] at hq
      exact .inr (.inr (.inr (.inl (hq.widen (by omega) (hs.wNw.mono (by omega)) (by decide)))))
    · rw [r_eqZ] at hq
      exact .inr (.inr (.inr (.inl (hq.widen (by omega) (hs.wNw.mono (by omega)) (by decide)))))
    · exact .inl hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, h0.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, h0.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hq'
    · exact h0.ks _ (by simp [kept4])
    · exact h0.ks _ (by simp [kept4])
    · exact h0.ks _ (by simp [kept4])
    · exact absurd (by simp) hq'
    · exact h0.ks _ (by simp [kept4])

/-- At a callee's entry: RSP at the frame's base, `8 n` and 8 in RDI and RSI. -/
structure AtCall (m d : MachineData) : Prop where
  rsp : rspOf d = R 48 m
  di : (reg d .rdi).toNat = 8 * nOf m
  si : (reg d .rsi).toNat = 8
  rbx : reg d .rbx = outOf m
  r14 : reg d .r14 = reg m .rdx
  ks : ∀ r ∈ kept4, reg d r = reg m r
  cf : CallFrame m (R 48 m) (ws m) d
  frame : SameOutside m.dmem d.dmem (InRange (R 48 m) 48)

/-- A call leaf's facts, from `wZ`'s or `wR`'s decided state. -/
theorem atCall {j k i : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} {S : SState} {st1 : MachineState}
    (h0 : At0 j k m st) (hm1 : Match (EB k i st.data m) S st1.data) (hdi : S.reg .rdi = some m8)
    (hsi : S.reg .rsi = some (.lit 8)) (hsp : S.reg .rsp = some (.ptr 0 0)) (hbx : S.reg .rbx = some (.ptr 1 0))
    (h14 : S.reg .r14 = some (.reg .r14)) (hk : kept4.all (fun q => S.reg q == some (.reg q)) = true)
    (hww : writesWithin S [(0, 0, 8)] = true) : AtCall m st1.data := by
  obtain ⟨hRm, hRn, -, -⟩ := hpre.geo
  have hwf := EB_wf (i := i) hpre h0
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 48 m) 8) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hr14 : reg st1.data .r14 = reg m .rdx := (hm1.regs .r14 _ h14).trans h0.r14
  refine ⟨(hm1.regs .rsp _ hsp).trans (ptr0 rfl), ?_, ?_, (hm1.regs .rbx _ hbx).trans (ptr0 rfl), hr14,
    fun r hr => (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk r hr))).trans (h0.ks r hr),
    h0.cf.walk hm1 hwf hww (r := 0) (sz := 56) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne,
    (h0.frame.trans hf1).mono fun q h => h.elim id fun h => h.mono (by omega)⟩
  · rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi]
    show (BinOp.apply .mul .W64 (reg st.data .r14) (BitVec.ofNat 64 8)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [h0.r14]
    have := hpre.n8
    unfold nOf at this ⊢
    omega
  · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi]; rfl

omit [AllocModel] in
/-- The test of a register against zero, as the walks branch on it. -/
theorem zero_test {E : Env} (x : Reg64) (b : Bool)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0)).eval E = b) :
    b = true ↔ E.regs x = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq]
  rfl

/-- **The zeroed block**: `__rust_alloc_zeroed(8 n, 8)`, then `out`. -/
theorem zCall {k : Nat} (hp : Placed code k)
    (hz : Spec (Labels.label azL) AllocZeroed.Pre (NonNull AllocZeroed.Post)) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hA : AtCall m st1.data) (hpc1 : st1.pc = Labels.label azL ∧
      retOf st1.data = Host.addrOf (k + 32)) (hn : nOf m ≠ 0) (hel : elOf m = 0) :
    Eventually (stepX) (Ret m) st1 := by
  have hs := hpre.stk
  obtain ⟨hW, hR, hZ⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRo⟩ := hpre.geo
  have hs0 := hs.sp
  have hz0 := hs.zLo
  have w0 := hs.wNw
  have o0 := hpre.oNw
  unfold NoWrap at w0 o0
  have hk1 : Kept m.dmem st1.data.dmem := hA.cf.kept
  have hpre1 := zeroedPre hs (by decide) hA.rsp hk1 hA.cf.df (by unfold AllocZeroed.alignOf; rw [hA.si]; rfl)
    (by unfold AllocZeroed.sizeOf; rw [hA.di]; omega)
  refine call_leaf (env := EB k 32 st1.data m) (k := k) (i := 32) hpc1 hz hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, hal8, hz0', hadd, hfr, hfr1, hsv⟩ := afterZeroed hs hA.rsp hk1 hA.frame hq
  rw [hA.di] at hF hz0' hadd hfr hfr1
  rw [hA.si] at hal8
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 48 m) (ws m) st2.data := hA.cf.call hsv hfr1 fun p hp j hj hx => by
    have ho : 32 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eqZ, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
    · revert hx
      have z0 := hs.zNw
      unfold NoWrap at z0
      unfold NoWrap at hRn
      range_omega
  have hsp2' : rspOf st2.data = R 48 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hA.rsp])
  have hbx2 : reg st2.data .rbx = outOf m := (hsv.1 .rbx rfl).trans hA.rbx
  have h142 : reg st2.data .r14 = reg m .rdx := (hsv.1 .r14 rfl).trans hA.r14
  have hRm2 : Mapped st2.data.dmem (R 48 m) 56 := hRm.of_kept hk2
  have hom2 := hpre.oMap.of_kept hk2
  let EC := Env.ofMachine st2.data [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) 0
  have hwfC : EC.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hom2, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hmC : Match EC SB st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with hspC hpopC hwo0 hwo8 hwo16 hwwC hrC
  refine walk_then hp wC hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_,
    fun st3 ⟨_, hc, _⟩ => ?_, trivial⟩
  rotate_left
  · -- The callee returned null: excluded.
    exfalso
    have h : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval EC = false :=
      hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at h
    exact hp0 ((zero_test .rax true h).mp rfl)
  have hfC : SameOutside st2.data.dmem st3.data.dmem (InRange (outOf m) 24) := by
    have h := hm3.sameOutside_range hwfC hwwC (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hWC : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 1 o 8).eval EC := fun o ho => hm3.word hwfC (r := 1) (sz := 24) (by rw [hrC]; rfl) rfl ho
  have hb8 : blk m st3.data = reg st2.data .rax := by unfold blk; rw [hWC 8 (by decide), hwo8]; rfl
  have aop : Apart (reg st2.data .rax) (8 * nOf m) (outOf m) 24 :=
    AllocZeroed.fresh_apart hF (by omega) hpre.oMap (by decide) hpre.oNw
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfC fun i hi h =>
    not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwfC
  refine ⟨exit_ret (r := 0) rfl hRm2 (o := 48) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspC (k := 56) (by rw [← r_add 48 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post
  rw [hb8]
  refine ⟨?_, by rw [hWC 16 (by decide), hwo16]; exact h142, fun h => absurd h hn,
    fun _ => ⟨hp0, hal8, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, fun i hi => ?_,
      ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq), hadd.3⟩⟩,
    (hfr.trans hfC).mono fun q hq => ?_,
    exit_saved hm3 rfl hRm2 hpopC (fun p hp => ?_) (fun q hq hq' => ?_), hk2.trans hk3, hm3.df.trans hcf2.df⟩
  · have h := hWC 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, hwo0]
    exact h142
  · rw [hel]
    have hFn := hF.1
    unfold NoWrap at hFn
    refine word_zero ((hF.2.2.1.shift (o := 8 * i) (n' := 8) (by omega)).of_kept hk3) fun t ht => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hfC _ (not_inRange_of_apart aop hF.1 hpre.oNw (by omega))]
    exact hz0' _ (by omega)
  · rcases hq with (hq | hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inl hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
  · have hk : ∀ r ∈ kept4, reg st2.data r = reg m r := fun r hr => (hsv.1 r (by
      simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans (hA.ks r hr)
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hq'
    · exact hk _ (by simp [kept4])
    · exact hk _ (by simp [kept4])
    · exact hk _ (by simp [kept4])
    · exact absurd (by simp) hq'
    · exact hk _ (by simp [kept4])

/-- **From the zero element's test**: the dangling vector, or the zeroed block. -/
theorem fromZ {k : Nat} (hp : Placed code k)
    (hz : Spec (Labels.label azL) AllocZeroed.Pre (NonNull AllocZeroed.Post)) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (h0 : At0 26 k m st) (hel : elOf m = 0) : Eventually (stepX) (Ret m) st := by
  have hwf := EB_wf (i := 32) hpre h0
  ok_split wZ_ok with hsp0 hpop0 hl0 hl8 hl16 hww0 hr0 hdi1 hsi1 hsp1 hbx1 h141 hk1 hww1 hr1
  have hn0 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval
      (EB k 32 st.data m) = b → (b = true ↔ nOf m = 0) := fun b hb => by
    rw [zero_test .r14 b hb, show (EB k 32 st.data m).regs .r14 = reg st.data .r14 from rfl, h0.r14]
    exact ⟨fun h => by unfold nOf; rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  refine walk_then hp wZ hwf (by walk_ret) h0.pc (EB_match h0) ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => zCall hp hz hpre (atCall hpre h0 hm1 hdi1 hsi1 hsp1 hbx1 h141 hk1 hww1) hpc1
      (fun h => absurd ((hn0 _ hc.1).mpr h) (by decide)) hel, trivial⟩
  have hn := (hn0 _ hc.1).mp rfl
  obtain ⟨hRm, hRn, -, -⟩ := hpre.geo
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 24) := by
    have h := hm'.sameOutside_range hwf hww0 (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hW : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wZ.S0.mem 1 o 8).eval (EB k 32 st.data m) := fun o ho =>
    hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
  refine ret0 hpre h0 hn hm' hwf hsp0 hpop0 (hf.mono fun q h => .inr h) ?_ (by rw [hW 8 (by decide), hl8]; rfl)
    (by rw [hW 16 (by decide), hl16]; exact h0.r14.trans (BitVec.eq_of_toNat_eq hn)) hpc'
  have h := hW 0 (by decide)
  rw [BitVec.add_zero] at h
  rw [h, hl0]
  rfl

/-- At the fill loop's head, elements `0..i` written. -/
structure Head (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 19)
  lt : i < nOf m
  rax : reg st.data .rax = p
  rcx : reg st.data .rcx = BitVec.ofNat 64 i
  r14 : reg st.data .r14 = reg m .rdx
  rbx : reg st.data .rbx = outOf m
  ks : ∀ r ∈ kept4, reg st.data r = reg m r
  rsp : rspOf st.data = R 48 m + BitVec.ofNat 64 8
  cf : CallFrame m (R 48 m) (ws m) st.data
  l8 : word st.data.dmem (R 48 m + BitVec.ofNat 64 8) = reg m .rdx
  l16 : word st.data.dmem (R 48 m + BitVec.ofNat 64 16) = p
  p0 : p ≠ 0
  al : p.toNat % 8 = 0
  fresh : Fresh m.dmem st.data.dmem p (8 * nOf m)
  adds : Adds m.dmem st.data.dmem p (8 * nOf m)
  done : ∀ t < i, word st.data.dmem (p + BitVec.ofNat 64 (8 * t)) = ones
  frame : SameOutside m.dmem st.data.dmem (fun q => InRange p (8 * nOf m) q ∨ InRange base size q ∨
    InRange (WZ 48 m) (stack + 80) q)

/-- **The block**: `__rust_alloc(8 n, 8)`, then the loop's head. -/
theorem rCall {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hA : AtCall m st1.data) (hpc1 : st1.pc = Labels.label raL ∧
      retOf st1.data = Host.addrOf (k + 13)) (hn : nOf m ≠ 0) :
    Eventually (stepX) (fun st => ∃ p, Head k m p 0 st) st1 := by
  have hs := hpre.stk
  have hr := rstk hs
  obtain ⟨hW, hR⟩ := hr.nat
  obtain ⟨hRm, hRn, hRG, aRo⟩ := hpre.geo
  have hs0 := hs.sp
  have w0 := hr.wNw
  have o0 := hpre.oNw
  unfold NoWrap at w0 o0
  have hk1 : Kept m.dmem st1.data.dmem := hA.cf.kept
  have hpre1 := rustAllocPre hr hA.rsp hk1 hA.cf.df (by unfold RustAlloc.alignOf; rw [hA.si]; rfl)
  refine call_leaf (env := EB k 13 st1.data m) (k := k) (i := 13) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, hal8, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hr hA.rsp hk1 hA.frame hq
  rw [hA.di] at hF hadd hfr hfr1
  rw [hA.si] at hal8
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 48 m) (ws m) st2.data := hA.cf.call hsv hfr1 fun p hp j hj hx => by
    have ho : 32 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eqR, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold NoWrap at hRn
      range_omega
  have hsp2' : rspOf st2.data = R 48 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hA.rsp])
  have hbx2 : reg st2.data .rbx = outOf m := (hsv.1 .rbx rfl).trans hA.rbx
  have h142 : reg st2.data .r14 = reg m .rdx := (hsv.1 .r14 rfl).trans hA.r14
  have hRm2 : Mapped st2.data.dmem (R 48 m) 56 := hRm.of_kept hk2
  have hom2 := hpre.oMap.of_kept hk2
  let EC := Env.ofMachine st2.data [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) 0
  have hwfC : EC.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hom2, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hmC : Match EC SB st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hspB hbxB hcxB haxB h14B hkB hw8 hw16 hw24 hwwB hrB
  refine walk_then hp wB hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  have hfB : SameOutside st2.data.dmem st3.data.dmem (InRange (R 48 m + BitVec.ofNat 64 8) 24) :=
    hm3.sameOutside_range hwfC hwwB (r := 0) (sz := 56) (lo := 8) (hi := 32) rfl (hRn.mono (by omega)) (by decide)
  have hW3 : ∀ o, o + 8 ≤ 56 → word st3.data.dmem (R 48 m + BitVec.ofNat 64 o) =
      (loadSym wB.S1.mem 0 o 8).eval EC := fun o ho => hm3.word hwfC (r := 0) (sz := 56) (by rw [hrB]; rfl) rfl ho
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwfC
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfB fun i hi h => by
    have r0 := hRn
    have g := hRG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at r0 b0
    unfold Apart at g
    revert h
    range_omega
  have hn8 := hpre.n8
  refine ⟨hpc3, by omega, hm3.regs .rax _ haxB, (hm3.regs .rcx _ hcxB).trans rfl, (hm3.regs .r14 _ h14B).trans h142,
    (hm3.regs .rbx _ hbxB).trans (ptr0 rfl),
    fun r hr' => (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hkB r hr'))).trans ((hsv.1 r (by
      simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl <;> rfl)).trans (hA.ks r hr')),
    (hm3.regs .rsp _ hspB).trans (eval_ptr rfl 8),
    hcf2.walk hm3 hwfC hwwB (r := 0) (sz := 56) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne,
    by rw [hW3 8 (by decide), hw8]; exact h142, by rw [hW3 16 (by decide), hw16]; rfl, hp0, hal8,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq), hadd.3⟩, fun t ht => absurd ht (by omega),
    (hfr.trans hfB).mono fun q hq => ?_⟩
  rcases hq with (hq | hq | hq) | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr ((show InRange (WZ 48 m) (stack + 32 + 48) q from hq).mono (by omega)))
  · rw [r_eqZ, BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    exact .inr (.inr (hq.widen (by omega) (hs.wNw.mono (by omega)) (by decide)))

/-- **A turn**: `usize::MAX` into element `i`; the head with `i + 1`, or `out` and the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hel : elOf m = ones) {p : BitVec 64}
    {i : Nat} (st : MachineState) (hH : Head k m p i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p (i + 1) st') st := by
  have hs := hpre.stk
  obtain ⟨hW, hR, hZ⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRo⟩ := hpre.geo
  have hs0 := hs.sp
  have w0 := hs.wNw
  have o0 := hpre.oNw
  have r0 := hRn
  have hlt := hH.lt
  have hn8 := hpre.n8
  have hF := hH.fresh
  have hFn := hF.1
  unfold NoWrap at w0 o0 hFn r0
  have hn : 0 < 8 * nOf m := by omega
  have aRp : Apart p (8 * nOf m) (R 48 m) 56 := AllocZeroed.fresh_apart hF hn hRm (by decide) hRn
  have aop : Apart p (8 * nOf m) (outOf m) 24 := AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw
  have hk := hH.cf.kept
  have hsm : Mapped st.data.dmem (p + BitVec.ofNat 64 (8 * i)) 8 := hF.2.2.1.shift (by omega)
  have hsn : NoWrap (p + BitVec.ofNat 64 (8 * i)) 8 := hF.1.shift (by omega) (by decide)
  have hpe : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  have aRe : Apart (R 48 m) 56 (p + BitVec.ofNat 64 (8 * i)) 8 := by unfold Apart at aRp ⊢; omega
  have aoe : Apart (outOf m) 24 (p + BitVec.ofNat 64 (8 * i)) 8 := by unfold Apart at aop ⊢; omega
  have aGe : Apart base size (p + BitVec.ofNat 64 (8 * i)) 8 := by
    have g := hF.2.2.2
    unfold Apart at g ⊢
    omega
  have hRm1 : Mapped st.data.dmem (R 48 m) 56 := hRm.of_kept hk
  let E := Env.ofMachine st.data [(R 48 m, 56), (outOf m, 24), (p + BitVec.ofNat 64 (8 * i), 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    have a1 := aRo
    have a2 := aRe
    have a3 := aoe
    unfold Apart at a1 a2 a3
    show (Env.ofMachine st.data [(R 48 m, 56), (outOf m, 24), (p + BitVec.ofNat 64 (8 * i), 8)] (fun _ => 0) 0).WF
    exact Env.wf_of ⟨⟨hRm1, hRn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hsm, hsn⟩, trivial⟩ (by pairwise_apart)
  have hm : Match E SL st.data := by
    have h0 : Match E (init [56, 24, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨hH.rsp.trans (eval_ptr rfl 8).symm, hH.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show BinOp.apply .add .W64 (reg st.data .rax) (BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 8)) =
      E.base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := p + BitVec.ofNat 64 (8 * i)) (n := 8) rfl, hH.rax, hH.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  ok_split wL_ok with hsp0 hbx0 hcx0 hax0 h140 hk0 hw0 hww0 hr0 hsp1 hpop1 hl0 hl8 hl16 hw1 hww1 hr1
  have hc0 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval E =
      b → (b = true ↔ i + 1 ≠ nOf m) := by
    intro b hb
    have e : (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval E =
        !(reg m .rdx == BitVec.ofNat 64 i + BitVec.ofNat 64 1) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
      rw [show E.regs .r14 = reg st.data .r14 from rfl, show E.regs .rcx = reg st.data .rcx from rfl, hH.r14,
        hH.rcx]
    rw [← hb, e, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold nOf
    omega
  -- Elements `0..i+1` after a turn whose other writes miss them.
  have after : ∀ (S : SState) (st' : MachineState) (X : BitVec 64 → Prop), Match E S st'.data →
      loadSym S.mem 2 0 8 = .lit 18446744073709551615 → S.regions = [56, 24, 8] →
      SameOutside st.data.dmem st'.data.dmem (fun q => X q ∨ InRange (p + BitVec.ofNat 64 (8 * i)) 8 q) →
      (∀ t < nOf m, ∀ j < 8, ¬X (p + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 j)) →
      ∀ t < i + 1, word st'.data.dmem (p + BitVec.ofNat 64 (8 * t)) = ones := by
    intro S st' X hm' hw hr hf hX t ht
    rcases Nat.lt_or_ge t i with h | h
    · rw [hf.word fun j hj hx => hx.elim (hX t (by omega) j hj) fun hx => ?_]
      · exact hH.done t h
      · revert hx
        range_omega
    · obtain rfl : t = i := by omega
      rw [show p + BitVec.ofNat 64 (8 * t) = p + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 0 from
        (BitVec.add_zero _).symm, hm'.word hwf (r := 2) (sz := 8) (by rw [hr]; rfl) rfl (by decide), hw]
      rfl
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Back to the head.
    have hne := (hc0 _ hc.1).mp rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (p + BitVec.ofNat 64 (8 * i)) 8) := by
      have h := hm'.sameOutside_range hwf hww0 (r := 2) (sz := 8) (lo := 0) (hi := 8) rfl hsn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk' := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj h =>
      not_inRange_of_apart aGe base_nw hsn hj h
    have hRw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (R 48 m + BitVec.ofNat 64 o) =
        word st.data.dmem (R 48 m + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj hx => by
      unfold Apart at aRe
      revert hx
      range_omega
    refine ⟨hpc', by omega, (hm'.regs .rax _ hax0).trans hH.rax, ?_, (hm'.regs .r14 _ h140).trans hH.r14,
      (hm'.regs .rbx _ hbx0).trans (ptr0 rfl),
      fun r hr => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr))).trans (hH.ks r hr),
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 8),
      hH.cf.walk hm' hwf hww0 (r := 0) (sz := 56) rfl rfl fun q hq hne b sz' hb => ?_,
      (hRw 8 (by decide)).trans hH.l8, (hRw 16 (by decide)).trans hH.l16, hH.p0, hH.al,
      ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩,
      after _ st' (fun _ => False) hm' hw0 hr0 (hf.mono fun q h => .inr h) (fun _ _ _ _ h => h),
      (hH.frame.trans hf).mono fun q h => h.elim id fun h => .inl (h.widen (by omega) hF.1 (by decide))⟩
    · rw [show reg st'.data .rcx = _ from hm'.regs .rcx _ hcx0]
      show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rcx, ← BitVec.ofNat_add]
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      exact aRe.symm
  · -- The last element: `out` and the return.
    have hlast : i + 1 = nOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => (InRange (R 48 m + BitVec.ofNat 64 24) 8 q ∨
        InRange (outOf m) 24 q) ∨ InRange (p + BitVec.ofNat 64 (8 * i)) 8 q) :=
      (hm'.sameOutside_within hwf hww1).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl (.inl ((inRange_iff (hRn.shift (by omega) (by decide))).mpr
            ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl (.inr ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff hsn).mpr ⟨by omega, by omega⟩)
    have hk' := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj h => by
      have g := hRG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      unfold Apart at g
      rcases h with (h | h) | h
      · revert h
        range_omega
      · exact not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hj h
      · exact not_inRange_of_apart aGe base_nw hsn hj h
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wL.S1.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr1]; rfl) rfl ho
    have hL : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 48 m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hRm1 ho
    have hb8 : blk m st'.data = p := by unfold blk; rw [hWo 8 (by decide), hl8, hL 16 (by decide), hH.l16]
    refine ⟨exit_ret (r := 0) rfl hRm1 (o := 48) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 56) (by rw [← r_add 48 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, by rw [hWo 16 (by decide), hl16]; exact hH.r14, fun h => absurd h (by omega),
      fun _ => ⟨hH.p0, hH.al, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩, fun t ht => ?_,
        ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩⟩,
      (hH.frame.trans hf).mono fun q hq => ?_,
      exit_saved hm' rfl hRm1 hpop1 (fun p hp => ?_) (fun q hq hq' => ?_), hk.trans hk', hm'.df.trans hH.cf.df⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hl0, hL 8 (by decide), hH.l8]
    · rw [hel]
      refine after _ st' _ hm' hw1 hr1 hf (fun t' ht' j hj hx => ?_) t (by omega)
      rcases hx with hx | hx
      · unfold Apart at aRp
        revert hx
        range_omega
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        exact not_inRange_of_apart (i := 8 * t' + j) aop hF.1 hpre.oNw (by omega) hx
    · rcases hq with (hq | hq | hq) | ((hq | hq) | hq)
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · rw [r_eqZ, BitVec.add_assoc, ← BitVec.ofNat_add] at hq
        exact .inr (.inr (.inr (.inl (hq.widen (by omega) (hs.wNw.mono (by omega)) (by decide)))))
      · exact .inl hq
      · exact .inr (.inl (hq.widen (by omega) hF.1 (by decide)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp) hq'
      · exact hH.ks _ (by simp [kept4])
      · exact hH.ks _ (by simp [kept4])
      · exact hH.ks _ (by simp [kept4])
      · exact absurd (by simp) hq'
      · exact hH.ks _ (by simp [kept4])

/-- **From the nonzero element's test**: the dangling vector, or the block and the fill loop. -/
theorem fromR {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (h0 : At0 8 k m st) (hel : elOf m = ones) : Eventually (stepX) (Ret m) st := by
  have hwf := EB_wf (i := 13) hpre h0
  ok_split wR_ok with hsp0 hpop0 hl0 hl8 hl16 hww0 hr0 hdi1 hsi1 hsp1 hbx1 h141 hk1 hww1 hr1
  have hn0 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval
      (EB k 13 st.data m) = b → (b = true ↔ nOf m = 0) := fun b hb => by
    rw [zero_test .r14 b hb, show (EB k 13 st.data m).regs .r14 = reg st.data .r14 from rfl, h0.r14]
    exact ⟨fun h => by unfold nOf; rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  refine walk_then hp wR hwf (by walk_ret) h0.pc (EB_match h0) ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.bind (rCall hp hra hpre
      (atCall hpre h0 hm1 hdi1 hsi1 hsp1 hbx1 h141 hk1 hww1) hpc1
      (fun h => absurd ((hn0 _ hc.1).mpr h) (by decide))) fun st2 ⟨p, hH⟩ =>
        Sym.loop (Q := Ret m) (fun n st => ∃ i, n = nOf m - i ∧ Head k m p i st)
          (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp hpre hel st hH) fun st' h =>
            h.elim .inl fun hH' => .inr ⟨nOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
          ⟨0, rfl, hH⟩, trivial⟩
  have hn := (hn0 _ hc.1).mp rfl
  obtain ⟨hRm, hRn, -, -⟩ := hpre.geo
  have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (R 48 m) 48 q ∨ InRange (outOf m) 24 q) :=
    (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff (hRn.mono (by omega))).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
  have hW : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wR.S0.mem 1 o 8).eval (EB k 13 st.data m) := fun o ho =>
    hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
  refine ret0 hpre h0 hn hm' hwf hsp0 hpop0 hf ?_ (by rw [hW 8 (by decide), hl8]; rfl)
    (by rw [hW 16 (by decide), hl16]; rfl) hpc'
  have h := hW 0 (by decide)
  rw [BitVec.add_zero] at h
  rw [h, hl0]
  rfl

/-- **The contract**: placed anywhere, `vec![e; n]` returns a vector of `n` copies of `e`. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hz : Spec (Labels.label azL) AllocZeroed.Pre (NonNull AllocZeroed.Post))
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hRm, hRn, hRG, aRo⟩ := hpre.geo
  let EA := Env.ofMachine m [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) 0
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 48).trans (r_add 48 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hbx0 h140 hk0 hw32 hw40 hw48 hww0 hr0
  have hat : ∀ (j : Nat) (st : MachineState), Match EA wA.S0 st.data → st.pc = Host.addrOf (k + j) →
      At0 j k m st := by
    intro j st hm1 hpc
    have hW1 : ∀ o, o + 8 ≤ 56 → word st.data.dmem (R 48 m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 56) (by rw [hr0]; rfl) rfl ho
    refine ⟨hpc, (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 8), (hm1.regs .rbx _ hbx0).trans (ptr0 rfl),
      hm1.regs .r14 _ h140, fun r hr => hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr)),
      ⟨fun p hp => ?_, hm1.df, hm1.kept hwf⟩, ?_⟩
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact (hW1 32 (by decide)).trans (by rw [hw32]; rfl)
      · exact (hW1 40 (by decide)).trans (by rw [hw40]; rfl)
      · refine (hW1 48 (by decide)).trans ?_
        rw [hw48]
        show EA.load 0 48 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hRm (by decide), r_add]
    · exact (hm1.sameOutside_range hwf hww0 (r := 0) (sz := 56) (lo := 32) (hi := 48) rfl (hRn.mono (by omega))
        (by decide)).mono fun q h => h.widen (by omega) (hRn.mono (by omega)) (by decide)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨hm1, hc, hpc⟩ =>
    fromZ hp hz hpre st (hat 26 st hm1 hpc) ((zero_test .rsi _ hc.1).mp rfl), fun st ⟨hm1, hc, hpc⟩ =>
    fromR hp hra hpre st (hat 8 st hm1 hpc) (hpre.el.resolve_left fun h =>
      absurd ((zero_test .rsi _ hc.1).mpr h) (by decide)), trivial⟩

end

end

end X86.Pilot.FromElemUsize
