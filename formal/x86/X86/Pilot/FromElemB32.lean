module

public import X86.Pilot.FromElemB32Walks
public import X86.Pilot.FromElemUsize

/-!
# Pilot: `vec::from_elem_global::<[u8; 32]>`, `vec![e; n]` for a 32-byte `e`

`from_elem_global(e, n)` (`lean_xmss`, its element passed by pointer): a trap when `32 n` exceeds `isize::MAX`; for
`n = 0` the dangling `Vec { cap: 0, ptr: 1, len: 0 }`; else `__rust_alloc(32 n, 1)`, a trap on null, and a loop
copying the element into each slot (one 32-byte YMM load and store, four words), `Vec { cap: n, ptr, len: n }`. The
callee's contract with a nonnull result (`MallocKit.NonNull`); the copy loop's head `Head`, its slot a region of its
own each turn.
-/

namespace X86.Pilot.FromElemB32

open X86.Sym X86.Code.F.Vec_from_elem_global_e0acb8c1 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

/-- The overflow test passes for `32 n ≤ isize::MAX`. -/
theorem ovf_true [Labels] {env : Env} (h : 32 * (env.regs .rdx).toNat < 9223372036854775808) :
    ovf.eval env = true := by
  have hx : (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 5)).toNat = 32 * (env.regs .rdx).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hu : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 5))
      (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 5)))).msb = false := by
    rw [low_W64, show BinOp.apply .and .W64 (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 5))
      (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 5)) =
      BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 5) by
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], BitVec.msb_eq_decide, hx]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (env.regs .rdx) (BitVec.ofNat 64 59))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 59) = 59 from rfl]
    rw [show (env.regs .rdx).ushiftRight 59 = env.regs .rdx >>> 59 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [ovf, s32, SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- The vector's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- Slot `t` of the block at `p` in `d` holds the element's four words. -/
def Slot (m : MachineData) (d : DataMem) (p : BitVec 64) (t : Nat) : Prop :=
  ∀ j < 4, word d (p + BitVec.ofNat 64 (32 * t + 8 * j)) = word m.dmem (srcOf m + BitVec.ofNat 64 (8 * j))

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, reg m .rbx), (48, reg m .r14), (56, reg m .r15), (64, word m.dmem (rspOf m))]

/-- The precondition: `32 n ≤ isize::MAX` (the Rust panics otherwise); the stack `__rust_alloc` and the pushes use
(`RStk 64`); `out`'s 24 bytes and the element's 32 data memory, not wrapping, apart from each other, the stack and the
registry. -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 64 m
  n32 : 32 * nOf m < 9223372036854775808
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (WR 64 m) (stack + 104)
  oG : Apart (outOf m) 24 base size
  sMap : Mapped m.dmem (srcOf m) 32
  sNw : NoWrap (srcOf m) 32
  sW : Apart (srcOf m) 32 (WR 64 m) (stack + 104)
  sG : Apart (srcOf m) 32 base size
  os : Apart (outOf m) 24 (srcOf m) 32

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }`, `ptr` dangling (1) for `n = 0`, else a fresh block of
`32 n` bytes in the registry whose `n` slots hold the element; every byte outside `out`, the block, the registry and
the stack below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = reg m .rdx ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rdx ∧
    (nOf m = 0 → blk m m' = BitVec.ofNat 64 1 ∧ Same m.dmem m'.dmem) ∧
    (nOf m ≠ 0 → blk m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (blk m m') (32 * nOf m) ∧
      (∀ t < nOf m, Slot m m'.dmem (blk m m') t) ∧ Adds m.dmem m'.dmem (blk m m') (32 * nOf m)) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') (32 * nOf m) q ∨
      InRange base size q ∨ InRange (WR 64 m) (stack + 96) q) ∧ Saved m m'

/-- The frame's place: mapped, not wrapping, apart from the registry, `out` and the element. -/
theorem Pre.geo {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (R 64 m) 72 ∧ NoWrap (R 64 m) 72 ∧ Apart (R 64 m) 72 base size ∧
      Apart (R 64 m) 72 (outOf m) 24 ∧ Apart (R 64 m) 72 (srcOf m) 32 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hs0 := hs.sp
  have w0 := hs.wNw
  have oW := hpre.oW
  have sW := hpre.sW
  unfold NoWrap at w0
  unfold Apart at oW sW
  exact ⟨hRm, hRn, hRG, by unfold Apart; omega, by unfold Apart; omega⟩

variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At the copy loop's head, slots `0..i` written. -/
structure Head (k : Nat) (m : MachineData) (p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 38)
  lt : i < nOf m
  rax : reg st.data .rax = p + BitVec.ofNat 64 (32 * i)
  rcx : reg st.data .rcx = BitVec.ofNat 64 i
  r14 : reg st.data .r14 = reg m .rdx
  r15 : reg st.data .r15 = srcOf m
  rbx : reg st.data .rbx = outOf m
  ks : ∀ r ∈ kept3, reg st.data r = reg m r
  rsp : rspOf st.data = R 64 m + BitVec.ofNat 64 8
  cf : CallFrame m (R 64 m) (ws m) st.data
  l16 : word st.data.dmem (R 64 m + BitVec.ofNat 64 16) = reg m .rdx
  l24 : word st.data.dmem (R 64 m + BitVec.ofNat 64 24) = p
  p0 : p ≠ 0
  fresh : Fresh m.dmem st.data.dmem p (32 * nOf m)
  adds : Adds m.dmem st.data.dmem p (32 * nOf m)
  done : ∀ t < i, Slot m st.data.dmem p t
  frame : SameOutside m.dmem st.data.dmem (fun q => InRange p (32 * nOf m) q ∨ InRange base size q ∨
    InRange (WR 64 m) (stack + 96) q)

omit [XHostV] in
/-- The element's words, kept by changes in a fresh block, the registry and the stack. -/
theorem src_word {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {N : Nat}
    (hF : Fresh m.dmem d p N) (hf : SameOutside m.dmem d (fun q => InRange p N q ∨ InRange base size q ∨
      InRange (WR 64 m) (stack + 96) q)) {o : Nat} (ho : o + 8 ≤ 32) :
    word d (srcOf m + BitVec.ofNat 64 o) = word m.dmem (srcOf m + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  rcases hx with hx | hx | hx
  · exact RustAlloc.not_fresh hF (hpre.sMap _ (by omega)) hx
  · exact not_inRange_of_apart hpre.sG hpre.sNw base_nw (by omega) hx
  · exact not_inRange_of_apart (hpre.sW.mono (Nat.le_refl _) (by omega)) hpre.sNw
      (hpre.stk.wNw.mono (by omega)) (by omega) hx

/-- **The block**: `__rust_alloc(32 n, 1)`, then the loop's head. -/
theorem rCall {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hm1 : Match (Env.ofMachine m [(R 64 m, 72), (outOf m, 24), (srcOf m, 32)] (fun _ => 0)
      (Host.addrOf (k + 24)).toBitVec) wA.S2 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 24)) (hn : nOf m ≠ 0) :
    Eventually (stepX) (fun st => ∃ p, Head k m p 0 st) st1 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRo, aRs⟩ := hpre.geo
  have hs0 := hs.sp
  have w0 := hs.wNw
  have o0 := hpre.oNw
  have hn32 := hpre.n32
  unfold NoWrap at w0 o0
  let EA := Env.ofMachine m [(R 64 m, 72), (outOf m, 24), (srcOf m, 32)] (fun _ => 0)
    (Host.addrOf (k + 24)).toBitVec
  have hwf : EA.WF := by
    have a1 := aRo
    have a2 := aRs
    have a3 := hpre.os
    unfold Apart at a1 a2 a3
    show (Env.ofMachine m [(R 64 m, 72), (outOf m, 24), (srcOf m, 32)] (fun _ => 0) _).WF
    exact Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.sMap, hpre.sNw⟩, trivial⟩ (by pairwise_apart)
  ok_split wA_ok with a0 a1 a2 a3 a4 a5 a6 hdi1 hsi1 hsp1 hbx1 h141 h151 hkk hw40 hw48 hw56 hw64 hww1 hr1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1' : rspOf st1.data = R 64 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 72 → word st1.data.dmem (R 64 m + BitVec.ofNat 64 o) =
      (loadSym wA.S2.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 72) (by rw [hr1]; rfl) rfl ho
  have hcf1 : CallFrame m (R 64 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hW1 40 (by decide)).trans (by rw [hw40]; rfl)
    · exact (hW1 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [hw56]; rfl)
    · refine (hW1 64 (by decide)).trans ?_
      rw [hw64]
      show EA.load 0 64 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  have hdi : (reg st1.data .rdi).toNat = 32 * nOf m := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]
    show (BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 5)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    unfold nOf at hn32 ⊢
    omega
  have hsi : (reg st1.data .rsi).toNat = 1 := by rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi1]; rfl
  have hpre1 := rustAllocPre hs hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA) (k := k) (i := 24) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs hsp1' hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 64 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eqR, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold NoWrap at hRn
      range_omega
  have hsp2' : rspOf st2.data = R 64 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have hbx2 : reg st2.data .rbx = outOf m := (hreg .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans (ptr0 rfl))
  have h152 : reg st2.data .r15 = srcOf m := (hreg .r15 rfl).trans ((hm1.regs .r15 _ h151).trans (ptr0 rfl))
  have h142 : reg st2.data .r14 = reg m .rdx := (hreg .r14 rfl).trans (hm1.regs .r14 _ h141)
  have hRm2 : Mapped st2.data.dmem (R 64 m) 72 := hRm.of_kept hk2
  let EC := Env.ofMachine st2.data [(R 64 m, 72), (outOf m, 24), (srcOf m, 32)] (fun _ => 0) 0
  have hwfC : EC.WF := by
    have a1 := aRo
    have a2 := aRs
    have a3 := hpre.os
    unfold Apart at a1 a2 a3
    show (Env.ofMachine st2.data [(R 64 m, 72), (outOf m, 24), (srcOf m, 32)] (fun _ => 0) 0).WF
    exact Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hpre.oMap.of_kept hk2, hpre.oNw⟩, ⟨hpre.sMap.of_kept hk2, hpre.sNw⟩, trivial⟩
      (by pairwise_apart)
  have hmC : Match EC SB st2.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2.trans (ptr0 rfl).symm, h152.trans (ptr0 rfl).symm, trivial⟩
    trivial trivial trivial
  ok_split wB_ok with hspB hbxB hcxB haxB h14B h15B hkB hw16 hw24 hw32 hwwB hrB
  refine walk_then hp wB hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨_, hc, _⟩ => ?_, fun st3 ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  · exfalso
    have h := (zero_test .r14 true hc.1).mp rfl
    rw [show EC.regs .r14 = reg st2.data .r14 from rfl, h142] at h
    exact hn (by unfold nOf; rw [h]; rfl)
  have hfB : SameOutside st2.data.dmem st3.data.dmem (InRange (R 64 m + BitVec.ofNat 64 16) 24) :=
    hm3.sameOutside_range hwfC hwwB (r := 0) (sz := 72) (lo := 16) (hi := 40) rfl (hRn.mono (by omega)) (by decide)
  have hW3 : ∀ o, o + 8 ≤ 72 → word st3.data.dmem (R 64 m + BitVec.ofNat 64 o) =
      (loadSym wB.S2.mem 0 o 8).eval EC := fun o ho => hm3.word hwfC (r := 0) (sz := 72) (by rw [hrB]; rfl) rfl ho
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwfC
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfB fun i hi h => by
    have r0 := hRn
    have g := hRG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at r0 b0
    unfold Apart at g
    revert h
    range_omega
  refine ⟨hpc3, by omega, (hm3.regs .rax _ haxB).trans (by rw [Nat.mul_zero, BitVec.add_zero]; rfl),
    (hm3.regs .rcx _ hcxB).trans rfl, (hm3.regs .r14 _ h14B).trans h142, (hm3.regs .r15 _ h15B).trans (ptr0 rfl),
    (hm3.regs .rbx _ hbxB).trans (ptr0 rfl),
    fun r hr' => (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hkB r hr'))).trans ((hreg r (by
      simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl <;> rfl)).trans
        (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hkk r hr')))),
    (hm3.regs .rsp _ hspB).trans (eval_ptr rfl 8),
    hcf2.walk hm3 hwfC hwwB (r := 0) (sz := 72) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne,
    by rw [hW3 16 (by decide), hw16]; exact h142, by rw [hW3 24 (by decide), hw24]; rfl, hp0,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq), hadd.3⟩, fun t ht => absurd ht (by omega),
    (hfr.trans hfB).mono fun q hq => ?_⟩
  rcases hq with (hq | hq | hq) | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr ((show InRange (WR 64 m) (stack + 32 + 64) q from hq).mono (by omega)))
  · rw [r_eqR, BitVec.add_assoc, ← BitVec.ofNat_add] at hq
    exact .inr (.inr (hq.widen (by omega) (hs.wNw.mono (by omega)) (by decide)))

/-- **A turn**: the element into slot `i`; the head with `i + 1`, or `out` and the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p : BitVec 64} {i : Nat}
    (st : MachineState) (hH : Head k m p i st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m p (i + 1) st') st := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRo, aRs⟩ := hpre.geo
  have hs0 := hs.sp
  have w0 := hs.wNw
  have o0 := hpre.oNw
  have r0 := hRn
  have hlt := hH.lt
  have hn32 := hpre.n32
  have hF := hH.fresh
  have hFn := hF.1
  unfold NoWrap at w0 o0 hFn r0
  have hn : 0 < 32 * nOf m := by omega
  have aRp : Apart p (32 * nOf m) (R 64 m) 72 := AllocZeroed.fresh_apart hF hn hRm (by decide) hRn
  have aop : Apart p (32 * nOf m) (outOf m) 24 := AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw
  have asp : Apart p (32 * nOf m) (srcOf m) 32 := AllocZeroed.fresh_apart hF hn hpre.sMap (by decide) hpre.sNw
  have hk := hH.cf.kept
  have hsm : Mapped st.data.dmem (p + BitVec.ofNat 64 (32 * i)) 32 := hF.2.2.1.shift (by omega)
  have hsn : NoWrap (p + BitVec.ofNat 64 (32 * i)) 32 := hF.1.shift (by omega) (by decide)
  have hpe : (p + BitVec.ofNat 64 (32 * i)).toNat = p.toNat + 32 * i := toNat_add_ofNat _ _ (by omega)
  have aGe : Apart base size (p + BitVec.ofNat 64 (32 * i)) 32 := by
    have g := hF.2.2.2
    unfold Apart at g ⊢
    omega
  have hRm1 : Mapped st.data.dmem (R 64 m) 72 := hRm.of_kept hk
  have hsrc1 : Mapped st.data.dmem (srcOf m) 32 := hpre.sMap.of_kept hk
  let E := Env.ofMachine st.data [(R 64 m, 72), (outOf m, 24), (srcOf m, 32), (p + BitVec.ofNat 64 (32 * i), 32)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    have a1 := aRo
    have a2 := aRs
    have a3 := hpre.os
    have a4 := aRp
    have a5 := aop
    have a6 := asp
    unfold Apart at a1 a2 a3 a4 a5 a6
    show (Env.ofMachine st.data [(R 64 m, 72), (outOf m, 24), (srcOf m, 32), (p + BitVec.ofNat 64 (32 * i), 32)]
      (fun _ => 0) 0).WF
    exact Env.wf_of ⟨⟨hRm1, hRn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hsrc1, hpre.sNw⟩, ⟨hsm, hsn⟩, trivial⟩
      (by pairwise_apart)
  have hm : Match E SL st.data := by
    have h0 : Match E (init [72, 24, 32, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm,
        hH.rbx.trans (ptr0 rfl).symm, hH.r15.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .rax = E.base 3 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := p + BitVec.ofNat 64 (32 * i)) (n := 32) rfl, hH.rax,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wL_ok with hsp0 hbx0 h150 hax0 hcx0 h140 hk0 hc0w hww0 hr0 hsp1 hpop1 hl0 hl8 hl16 hc1w hww1 hr1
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
  -- Slots `0..i+1` after a turn whose other writes miss them.
  have after : ∀ (S : SState) (st' : MachineState) (X : BitVec 64 → Prop), Match E S st'.data →
      [0, 8, 16, 24].all (fun o => loadSym S.mem 3 o 8 == .load 2 o 8) = true → S.regions = [72, 24, 32, 32] →
      SameOutside st.data.dmem st'.data.dmem (fun q => X q ∨ InRange (p + BitVec.ofNat 64 (32 * i)) 32 q) →
      (∀ t < nOf m, ∀ j < 32, ¬X (p + BitVec.ofNat 64 (32 * t + j))) →
      ∀ t < i + 1, Slot m st'.data.dmem p t := by
    intro S st' X hm' hw hr hf hX t ht j hj
    rcases Nat.lt_or_ge t i with h | h
    · rw [hf.word fun b hb hx => ?_]
      · exact hH.done t h j hj
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        refine hx.elim (hX t (by omega) (8 * j + b) (by omega) ∘ by rw [Nat.add_assoc]; exact id) fun hx => ?_
        revert hx
        range_omega
    · obtain rfl : t = i := by omega
      have hj' : loadSym S.mem 3 (8 * j) 8 = .load 2 (8 * j) 8 := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          exact beq_iff_eq.mp (List.all_eq_true.mp hw _ (by simp))
      rw [show p + BitVec.ofNat 64 (32 * t + 8 * j) = p + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 (8 * j) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add], hm'.word hwf (r := 3) (sz := 32) (by rw [hr]; rfl) rfl
        (o := 8 * j) (by omega), hj']
      show E.load 2 (8 * j) 8 = _
      rw [load_eq (r := 2) rfl hsrc1 (by omega)]
      exact src_word hpre hF hH.frame (by omega)
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- Back to the head.
    have hne := (hc0 _ hc.1).mp rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (p + BitVec.ofNat 64 (32 * i)) 32) := by
      have h := hm'.sameOutside_range hwf hww0 (r := 3) (sz := 32) (lo := 0) (hi := 32) rfl hsn (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk' := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj h =>
      not_inRange_of_apart aGe base_nw hsn hj h
    have hRw : ∀ o, o + 8 ≤ 72 → word st'.data.dmem (R 64 m + BitVec.ofNat 64 o) =
        word st.data.dmem (R 64 m + BitVec.ofNat 64 o) := fun o ho => hf.word fun j hj hx => by
      unfold Apart at aRp
      revert hx
      range_omega
    refine ⟨hpc', by omega, ?_, ?_, (hm'.regs .r14 _ h140).trans hH.r14, (hm'.regs .r15 _ h150).trans (ptr0 rfl),
      (hm'.regs .rbx _ hbx0).trans (ptr0 rfl),
      fun r hr => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr))).trans (hH.ks r hr),
      (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 8),
      hH.cf.walk hm' hwf hww0 (r := 0) (sz := 72) rfl rfl fun q hq hne b sz' hb => ?_,
      (hRw 16 (by decide)).trans hH.l16, (hRw 24 (by decide)).trans hH.l24, hH.p0,
      ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩,
      after _ st' (fun _ => False) hm' hc0w hr0 (hf.mono fun q h => .inr h) (fun _ _ _ _ h => h),
      (hH.frame.trans hf).mono fun q h => h.elim id fun h => .inl (h.widen (by omega) hF.1 (by decide))⟩
    · rw [show reg st'.data .rax = _ from hm'.regs .rax _ hax0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (reg st.data .rax) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rax]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [show reg st'.data .rcx = _ from hm'.regs .rcx _ hcx0]
      show BinOp.apply .add .W64 (reg st.data .rcx) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rcx, ← BitVec.ofNat_add]
    · simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1]
      have h : Apart (p + BitVec.ofNat 64 (32 * i)) 32 (R 64 m) 72 := by unfold Apart at aRp ⊢; omega
      exact h
  · -- The last slot: `out` and the return.
    have hlast : i + 1 = nOf m := by
      have := hc0 _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => (InRange (R 64 m + BitVec.ofNat 64 32) 8 q ∨
        InRange (outOf m) 24 q) ∨ InRange (p + BitVec.ofNat 64 (32 * i)) 32 q) :=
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
    have hL : ∀ o, o + 8 ≤ 72 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 64 m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hRm1 ho
    have hb8 : blk m st'.data = p := by unfold blk; rw [hWo 8 (by decide), hl8, hL 24 (by decide), hH.l24]
    refine ⟨exit_ret (r := 0) rfl hRm1 (o := 64) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 72) (by rw [← r_add 64 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, by rw [hWo 16 (by decide), hl16]; exact hH.r14, fun h => absurd h (by omega),
      fun _ => ⟨hH.p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
        fun t ht => after _ st' _ hm' hc1w hr1 hf (fun t' ht' j hj hx => ?_) t (by omega),
        ⟨by rw [hlv]; exact hH.adds.1, fun q hq => (hlv q).trans (hH.adds.2 q hq), hH.adds.3⟩⟩,
      (hH.frame.trans hf).mono fun q hq => ?_,
      exit_saved hm' rfl hRm1 hpop1 (fun p hp => ?_) (fun q hq hq' => ?_), hk.trans hk', hm'.df.trans hH.cf.df⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hl0, hL 16 (by decide), hH.l16]
    · rcases hx with hx | hx
      · unfold Apart at aRp
        revert hx
        range_omega
      · exact not_inRange_of_apart (i := 32 * t' + j) aop hF.1 hpre.oNw (by omega) hx
    · rcases hq with (hq | hq | hq) | ((hq | hq) | hq)
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))
      · rw [r_eqR, BitVec.add_assoc, ← BitVec.ofNat_add] at hq
        exact .inr (.inr (.inr (hq.widen (by omega) (hs.wNw.mono (by omega)) (by decide))))
      · exact .inl hq
      · exact .inr (.inl (hq.widen (by omega) hF.1 (by decide)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp) hq'
      · exact hH.ks _ (by simp [kept3])
      · exact hH.ks _ (by simp [kept3])
      · exact hH.ks _ (by simp [kept3])
      · exact absurd (by simp) hq'
      · exact absurd (by simp) hq'

omit [AllocModel] in
/-- `32 n`'s zero test. -/
theorem s32_zero {E : Env} {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 s32 s32) (.lit 0)).eval E = b) :
    b = true ↔ 32 * (E.regs .rdx).toNat % 2 ^ 64 = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, s32, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq, ← BitVec.toNat_inj]
  simp only [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Width.bits]
  omega

/-- **The contract**: placed anywhere, `vec![e; n]` returns a vector of `n` copies of the 32-byte `e`. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRo, aRs⟩ := hpre.geo
  have hs0 := hs.sp
  have hn32 := hpre.n32
  let EA := Env.ofMachine m [(R 64 m, 72), (outOf m, 24), (srcOf m, 32)] (fun _ => 0)
    (Host.addrOf (k + 24)).toBitVec
  have hwf : EA.WF := by
    have a1 := aRo
    have a2 := aRs
    have a3 := hpre.os
    unfold Apart at a1 a2 a3
    show (Env.ofMachine m [(R 64 m, 72), (outOf m, 24), (srcOf m, 32)] (fun _ => 0) _).WF
    exact Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.sMap, hpre.sNw⟩, trivial⟩ (by pairwise_apart)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 64).trans (r_add 64 m)).symm, (ptr0 rfl).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hcs0 hl0 hl8 hl16 hww0 hr0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  have hz : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 s32 s32) (.lit 0)).eval EA = b → (b = true ↔ nOf m = 0) :=
    fun b hb => by
      rw [s32_zero hb, show (EA.regs .rdx) = reg m .rdx from rfl]
      unfold nOf at hn32 ⊢
      omega
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- `n = 0`: the dangling vector.
    have hdx : reg m .rdx = 0 := (zero_test .rdx true hc.1).mp rfl
    have hn : nOf m = 0 := by unfold nOf; rw [hdx]; rfl
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (R 64 m) 64 q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff (hRn.mono (by omega))).mpr ⟨by omega, by omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 1 o 8).eval EA := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
    refine ⟨exit_ret (r := 0) rfl hRm (o := 64) (by decide) (by rw [r_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 72) (by rw [← r_add 64 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ?_, by rw [hWo 16 (by decide), hl16, hdx]; rfl,
      fun _ => ⟨by unfold blk; rw [hWo 8 (by decide), hl8]; rfl, live_eq hf fun i hi hx => ?_⟩,
      fun h => absurd hn h, hf.mono fun q hq => ?_, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hl0, hdx]
      rfl
    · rcases hx with hx | hx
      · exact not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi hx
      · exact not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw (hRn.mono (by omega)) hi hx
    · rcases hq with hq | hq
      · exact .inl hq
      · rw [r_eqR] at hq
        exact .inr (.inr (.inr (hq.widen (by omega) (hs.wNw.mono (by omega)) (by decide))))
  · -- The loop's head with `n ≠ 0` but `32 n = 0`: excluded.
    exfalso
    have h1 := (zero_test .rdx false hc.1)
    have h2 := (hz _ hc.2.1).mp rfl
    simp only [Bool.false_eq_true, false_iff] at h1
    exact h1 (BitVec.eq_of_toNat_eq h2)
  · -- `n ≠ 0`: the block and the loop.
    have hn : nOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    exact Eventually.bind (rCall hp hra hpre hm1 hpc1 hn) fun st2 ⟨p, hH⟩ =>
      Sym.loop (Q := Ret m) (fun n st => ∃ i, n = nOf m - i ∧ Head k m p i st)
        (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp hpre st hH) fun st' h =>
          h.elim .inl fun hH' => .inr ⟨nOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
        ⟨0, rfl, hH⟩
  · -- `32 n > isize::MAX`: excluded.
    exfalso
    have h : ovf.eval EA = false := hc.1
    rw [ovf_true (env := EA) (by unfold nOf at hn32; exact hn32)] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.FromElemB32
