module

public import X86.Spec.Alloc
public import X86.Sym.Facts
public import X86.Sym.Gf2
public import X86.Spec.Word
public import X86.Code.F.Rustc_rust_alloc_f38707ec
public meta import X86.Code.F.Rustc_rust_alloc_f38707ec
public meta import X86.Sym

/-!
# Pilot: `__rust_alloc`, the global allocator's `alloc`

`__rust_alloc(size, align)` (std's `System` allocator on Unix): `malloc(size)` when `align` is at most 16 and at most
`size` (a tail jump), else `posix_memalign` with `max(align, 8)`, null on its failure. The libc contracts are
hypotheses (`X86.Spec.Alloc`). The walks own only the function's 40 bytes of frame; the libc calls' stacks lie below,
in the window the precondition gives (`W`).
-/

namespace X86.Pilot.RustAlloc

open X86.Sym X86.Code.F.Rustc_rust_alloc_f38707ec X86.Alloc X86.AllocModel

@[expose] public section

/-- The frame from `posix_memalign`'s return address up (region 0): that slot, `memptr`, the push, the return
address. -/
def SA : SState := init [40] [(.rsp, .ptr 0 32)]
def SB : SState := init [40] [(.rsp, .ptr 0 8), (.rbx, .lit 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 21 SB

def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 0 16) && wA.S0.reg .rdx == some (.reg .rdi) &&
    wA.S0.reg .rsi == some (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.lit 9))) (.reg .rsi) (.lit 8)) &&
    wA.S0.reg .rsp == some (.ptr 0 0) && wA.S0.reg .rbx == some (.lit 0) &&
    kept5.all (fun q => wA.S0.reg q == some (.reg q)) && loadSym wA.S0.mem 0 16 8 == .lit 0 &&
    loadSym wA.S0.mem 0 24 8 == .reg .rbx && writesWithin wA.S0 [(0, 0, 32)] && wA.S0.regions == [40] &&
    wA.S1.reg .rdi == some (.reg .rdi) && wA.S1.reg .rsi == some (.reg .rsi) && wA.S1.reg .rsp == some (.ptr 0 32) &&
    wA.S1.reg .rbx == some (.reg .rbx) && kept5.all (fun q => wA.S1.reg q == some (.reg q)) &&
    wA.S1.mem == []) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rax == some (.lit 0) && wB.S1.reg .rax == some (.load 0 16 8) &&
    wB.S0.reg .rsp == some (.ptr 0 40) && wB.S0.reg .rbx == some (.load 0 24 8) &&
    kept5.all (fun q => wB.S0.reg q == some (.reg q)) && wB.S0.mem == [] &&
    wB.S1.reg .rsp == some (.ptr 0 40) && wB.S1.reg .rbx == some (.load 0 24 8) &&
    kept5.all (fun q => wB.S1.reg q == some (.reg q)) && wB.S1.mem == []) = true := by decide +kernel

theorem kept5_cs : ∀ r ∈ kept5, calleeSaved r = true := by
  intro r hr
  simp only [kept5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cs_cases : ∀ r, calleeSaved r = true → r = .rbx ∨ r ∈ kept5 := by
  intro r h; cases r <;> simp_all [calleeSaved, kept5]

/-- The two byte flags ANDed and tested, as the binary decides the `malloc` path. -/
theorem flags (x y : BitVec 64) (u v : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if v then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = !(u && v) := by
  cases u <;> cases v <;> simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow] <;> decide

/-- A power of two at most `2 ^ j` divides it. -/
theorem pow2_dvd {a j : Nat} (ha : a = 2 ^ a.log2) (hj : a ≤ 2 ^ j) : a ∣ 2 ^ j := by
  rw [ha] at hj ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp hj)

/-- `max(align, 8)` as the binary computes it: a power of two, a multiple of 8 and of `align`. -/
theorem al8 {a : Nat} (ha : a = 2 ^ a.log2) :
    let b := if a < 9 then 8 else a
    b = 2 ^ b.log2 ∧ 8 ∣ b ∧ a ∣ b := by
  intro b
  by_cases h : a < 9
  · simp only [b, h, ↓reduceIte]
    exact ⟨by decide, Nat.dvd_refl 8, pow2_dvd (j := 3) ha (by omega)⟩
  · simp only [b, h, ↓reduceIte]
    refine ⟨ha, ?_, Nat.dvd_refl a⟩
    have hl3 : 3 ≤ a.log2 := by
      rcases Nat.lt_or_ge a.log2 3 with hl | hl
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a.log2 ≤ 2 by omega)
        omega
      · exact hl
    rw [ha]
    exact Nat.pow_dvd_pow 2 hl3

def sizeOf (m : MachineData) : Nat := (reg m .rdi).toNat
def alignOf (m : MachineData) : Nat := (reg m .rsi).toNat

section
variable [XHostV] [AllocModel]

/-- The window the libc calls may use, from `stack + 32` below the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 32)
/-- The function's frame: `posix_memalign`'s return slot, `memptr`, the push. -/
def R (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32

/-- The precondition: `align` a power of two (a `Layout`'s); the window and the return address data memory, not
wrapping, apart from the registry; DF clear. -/
structure Pre (m : MachineData) : Prop where
  al2 : alignOf m = 2 ^ (alignOf m).log2
  sp : stack + 32 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (stack + 40)
  wNw : NoWrap (W m) (stack + 40)
  wG : Apart (W m) (stack + 40) base size
  df : m.df = false

/-- The postcondition: null with the registry unchanged, or a fresh block of `size` bytes aligned to `align`, in the
registry; every byte outside the block, the registry and the window as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (reg m' .rax = 0 → Same m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun q => InRange base size q ∨ InRange (W m) (stack + 32) q)) ∧
  (reg m' .rax ≠ 0 → Fresh m.dmem m'.dmem (reg m' .rax) (sizeOf m) ∧ (reg m' .rax).toNat % alignOf m = 0 ∧
    Adds m.dmem m'.dmem (reg m' .rax) (sizeOf m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (reg m' .rax) (sizeOf m) q ∨ InRange base size q ∨
      InRange (W m) (stack + 32) q)) ∧
  Saved m m'

omit [XHostV] in
theorem nat_W {m : MachineData} (hpre : Pre m) :
    (W m).toNat = (rspOf m).toNat - (stack + 32) ∧ (R m).toNat = (rspOf m).toNat - 32 := by
  have h := hpre.sp
  have hl := (rspOf m).isLt
  constructor
  · unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · unfold R; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

omit [XHostV] in
theorem r_eq (m : MachineData) : R m = W m + BitVec.ofNat 64 stack := by
  unfold R W
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

omit [XHostV] [AllocModel] in
theorem r32 (m : MachineData) : R m + BitVec.ofNat 64 32 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem win_eq (m : MachineData) : win m = W m + BitVec.ofNat 64 32 := by
  unfold win W
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

omit [XHostV] in
/-- The registry is unchanged by writes in the window. -/
theorem live_of {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun q => InRange (W m) (stack + 40) q)) : ∀ q, live d q = live m.dmem q := by
  intro q
  rw [live_congr fun i hi => hf _ fun h => by
    have g := hpre.wG; have w0 := hpre.wNw; have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at g
    unfold NoWrap at w0 b0
    revert h; range_omega]

omit [XHostV] in
/-- A block not data memory after writes in the window was not data memory before, the window being data memory. -/
theorem none_of {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun q => InRange (W m) (stack + 40) q)) (hk : Kept m.dmem d) {q : BitVec 64}
    (hq : d.get? q = none) :
    m.dmem.get? q = none := by
  by_cases h : InRange (W m) (stack + 40) q
  · exfalso
    have hw := hpre.wNw
    unfold NoWrap at hw
    rw [inRange_iff hw] at h
    have hm := hpre.wMap (q.toNat - (W m).toNat) (by omega)
    rw [show W m + BitVec.ofNat 64 (q.toNat - (W m).toNat) = q from by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at hm
    have := hk _ hm
    rw [hq] at this
    exact absurd this (by decide)
  · rw [← hf q h]; exact hq

omit [XHostV] in
theorem w_of_r (m : MachineData) : R m - BitVec.ofNat 64 stack = W m := by
  rw [r_eq, BitVec.add_sub_cancel]

omit [XHostV] in
/-- A byte of data memory is not in a fresh block. -/
theorem not_fresh {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (hq : (d.get? q).isSome) :
    ¬InRange p n q := by
  intro h
  have hnw := hF.1
  unfold NoWrap at hnw
  rw [inRange_iff hF.1] at h
  have := hF.2.1 (q.toNat - p.toNat) (by omega)
  rw [show p + BitVec.ofNat 64 (q.toNat - p.toNat) = q from by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
  rw [this] at hq
  exact absurd hq (by decide)

omit [XHostV] in
/-- The malloc call's stack in the window. -/
theorem wide {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (W m + BitVec.ofNat 64 32) stack q) :
    InRange (W m) (stack + 32) q := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)] at h
  rw [BitVec.toNat_sub]
  omega

/-- The walk's environment: the frame, region 0. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(R m, 40)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec

theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre MallocPost)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre PosixMemalignPost) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hW, hR⟩ := nat_W hpre
  have hsp := hpre.sp
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hRm : Mapped m.dmem (R m) 40 := by rw [r_eq]; exact hpre.wMap.shift (by omega)
  have hRn : NoWrap (R m) 40 := by rw [r_eq]; exact hpre.wNw.shift (by omega) (by omega)
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (EA k m) SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (r32 m)).symm, trivial⟩ trivial trivial trivial
  -- The frame's bytes sit in the window.
  have rW : ∀ q, InRange (R m) 40 q → InRange (W m) (stack + 40) q := fun q h => by
    rw [r_eq] at h; exact h.widen (by omega) hpre.wNw (by decide)
  have rW32 : ∀ q, InRange (R m) 32 q → InRange (W m) (stack + 32) q := fun q h => by
    rw [r_eq] at h; exact h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide)
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi0, hdx0⟩, hsi0⟩, hsp0⟩, hbx0⟩, hk50⟩, hw16⟩, hw24⟩, hww0⟩, hr0⟩, hdi1⟩, hsi1⟩, hsp1⟩,
    hbx1⟩, hk51⟩, hm1⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1', _, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hmo, hco, hpco⟩ => ?_,
    trivial⟩
  · -- `posix_memalign`.
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R m) 32) := by
      have h := hm1'.sameOutside_range hwf hww0 (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hRn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept m.dmem st1.data.dmem := hm1'.kept hwf
    have hsp1' : rspOf st1.data = R m := (hm1'.regs .rsp _ hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdi1' : reg st1.data .rdi = R m + BitVec.ofNat 64 16 := (hm1'.regs .rdi _ hdi0).trans (eval_ptr rfl 16)
    have hdx1' : reg st1.data .rdx = reg m .rdi := hm1'.regs .rdx _ hdx0
    have hsi1' : (reg st1.data .rsi).toNat = if alignOf m < 9 then 8 else alignOf m := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm1'.regs .rsi _ hsi0]
      show (if (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.lit 9))).eval (EA k m) then reg m .rsi
        else BitVec.ofNat 64 8).toNat = _
      have e : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.lit 9))).eval (EA k m) = !decide (alignOf m < 9) := by
        simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
        rfl
      rw [e]
      unfold alignOf
      by_cases h : (reg m .rsi).toNat < 9 <;> simp [h]
    have hwin1 : win st1.data = W m := by unfold win; rw [hsp1', w_of_r]
    have hpreP : PosixMemalignPre st1.data := by
      refine ⟨⟨?_, ?_, ?_, ?_, hm1'.df.trans hpre.df⟩, ?_, ?_, ?_, ?_⟩
      · rw [hsp1']; omega
      · rw [hwin1]; exact (hpre.wMap.mono (by omega)).of_kept hk1
      · rw [hwin1]; exact hpre.wNw.mono (by omega)
      · rw [hwin1]; exact hpre.wG.mono (by omega) (Nat.le_refl _)
      · rw [hdi1']; exact (hRm.shift (by omega)).of_kept hk1
      · rw [hdi1']; exact hRn.shift (by omega) (by decide)
      · rw [hdi1', hwin1]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hdi1', r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
        have g := hpre.wG
        unfold Apart at g ⊢
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    refine call_leaf hpc1 hpm hpreP fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hok0, hfail, hsv2⟩ := hQ
    have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
    have hsp2' : rspOf st2.data = R m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
    have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 0 := (hsv2.1 .rbx rfl).trans (hm1'.regs .rbx _ hbx0)
    let EB := Env.ofMachine st2.data [(R m, 40)] (fun _ => 0) 0
    have hRm2 : Mapped st2.data.dmem (R m) 40 := hRm.of_kept hk2
    have hwf2 : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm2 : Match EB SB st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2, trivial⟩ trivial trivial trivial
    -- The frame's words past `memptr` survive the call.
    have hst : ∀ o, 24 ≤ o → o + 8 ≤ 40 → (∀ r : BitVec 64 → Prop,
        SameOutside st1.data.dmem st2.data.dmem (fun q => r q ∨ InRange base size q ∨ InRange (win st1.data) stack q) →
        (∀ i < 8, ¬r (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o)) := by
      intro o h1 h2 r hfr hr
      refine hfr.word fun i hi => ?_
      have b0' := base_nw (self := ‹AllocModel›)
      rintro (h | h | h)
      · exact hr i hi h
      · rw [r_eq, BitVec.add_assoc (W m), ← BitVec.ofNat_add] at h
        exact (hpre.wG.symm.notIn b0' hpre.wNw (Nat.le_refl _) (by omega) hi) h
      · rw [hwin1, r_eq, BitVec.add_assoc (W m), ← BitVec.ofNat_add, inRange_iff (hpre.wNw.mono (by omega)),
          toNat_add_ofNat (W m + BitVec.ofNat 64 (stack + o)) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat (W m) (stack + o) (by omega)] at h
        omega
    have hw1 : ∀ o, o + 8 ≤ 40 →
        word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval (EA k m) :=
      fun o ho => hm1'.word hwf (r := 0) (sz := 40) (by rw [hr0]; rfl) rfl ho
    have hlK : ∀ o, o + 8 ≤ 40 → (Sym.load 0 o 8).eval EB = word st2.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hRm2 ho
    have hret1 : word st1.data.dmem (R m + BitVec.ofNat 64 32) = word m.dmem (rspOf m) := by
      have hnot : ∀ i < 8, ¬InRange (R m) 32 (R m + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) := by
        intro i hi h
        rw [inRange_iff (hRn.mono (by decide)),
          toNat_add_ofNat (R m + BitVec.ofNat 64 32) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat (R m) 32 (by omega)] at h
        omega
      rw [hf1.word hnot, r32]
    have hlive1 : ∀ q, live st1.data.dmem q = live m.dmem q :=
      live_of hpre (hf1.mono fun q h => rW q (h.mono (by decide)))
    have hcs : ∀ r ∈ kept5, reg st2.data r = reg m r := fun r hr =>
      (hsv2.1 r (kept5_cs r hr)).trans (hm1'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk50 r hr)))
    have hok := wB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hax3, hax4⟩, hspA⟩, hbxA⟩, hkA⟩, hmA⟩, hspB⟩, hbxB⟩, hkB⟩, hmB⟩ := hok
    have fin : ∀ (S : SState) (st3 : MachineState), Match EB S st3.data → S.reg .rsp = some (.ptr 0 40) →
        S.reg .rbx = some (.load 0 24 8) → kept5.all (fun q => S.reg q == some (.reg q)) = true → S.mem = [] →
        st3.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval EB) →
        (∀ r : BitVec 64 → Prop,
          SameOutside st1.data.dmem st2.data.dmem
            (fun q => r q ∨ InRange base size q ∨ InRange (win st1.data) stack q) →
          (∀ i < 8, ¬r (R m + BitVec.ofNat 64 24 + BitVec.ofNat 64 i)) →
          (∀ i < 8, ¬r (R m + BitVec.ofNat 64 32 + BitVec.ofNat 64 i)) →
          st3.pc = retOf m ∧ rspOf st3.data = rspOf m + 8#64 ∧ st3.data.dmem = st2.data.dmem ∧ Saved m st3.data) := by
      intro S st3 hm3 hsp3 hbx3 hk3 hmem3 hpc3 r hfr h24 h32
      have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 hmem3
      refine ⟨?_, ?_, hd3, ⟨fun q hq => ?_, hd3 ▸ hk2, hm3.df.trans (hsv2.2.2.trans hm1'.df)⟩⟩
      · rw [hpc3, hlK 32 (by decide), hst 32 (by decide) (by decide) r hfr h32, hret1]; rfl
      · rw [show rspOf st3.data = _ from hm3.regs .rsp _ hsp3]
        refine (eval_ptr (env := EB) (r := 0) (sz := 40) rfl 40).trans ?_
        rw [← r32 m, BitVec.add_assoc, ← BitVec.ofNat_add]
      · rcases cs_cases q hq with rfl | hmem
        · rw [hm3.regs .rbx _ hbx3, hlK 24 (by decide), hst 24 (by decide) (by decide) r hfr h24, hw1 24 (by decide),
            hw24]
          rfl
        · exact (hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 q hmem))).trans (hcs q hmem)
    have hcond : ∀ b : Bool,
        (SBool.not (SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))).eval EB = b →
        (b = true ↔ (reg st2.data .rax).toNat % 2 ^ 32 ≠ 0) := by
      intro b hb
      rw [← hb]
      show (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax))
        (BitVec.ofNat 64 0))) = true ↔ _
      simp only [CmpOp.apply, BinOp.apply, BitVec.and_self, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
        ← BitVec.toNat_inj, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    refine walk_then hp wB hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_, trivial⟩
    · -- `posix_memalign` failed: null.
      have hr := (hcond _ hc3.1).mp rfl
      obtain ⟨hsame, hfr⟩ := hfail hr
      obtain ⟨hpcR, hspR, hd3, hsv⟩ := fin _ st3 hm3 hspA hbxA hkA hmA hpc3 (fun _ => False) hfr
        (fun _ _ h => h) (fun _ _ h => h)
      have hax : reg st3.data .rax = 0 := (hm3.regs .rax _ hax3).trans rfl
      refine ⟨hpcR, hspR, ⟨fun _ => ⟨fun q => ?_, ?_⟩, fun h => absurd hax h, hsv⟩⟩
      · rw [hd3, hsame q, hlive1 q]
      · rw [hd3]
        refine (hf1.trans hfr).mono fun q h => ?_
        rcases h with h | (h | h | h)
        · exact .inr (rW32 q h)
        · exact h.elim
        · exact .inl h
        · rw [hwin1] at h; exact .inr (h.mono (by omega))
    · -- `posix_memalign` succeeded: its block.
      have hr : (reg st2.data .rax).toNat % 2 ^ 32 = 0 := by
        have := hcond _ hc3.1
        simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
        exact this
      obtain ⟨hp0, hF, hal, hadd, hfr⟩ := hok0 hr
      rw [hdi1'] at hp0 hal
      rw [hdi1', hdx1'] at hF hadd hfr
      have mb : ∀ o, o < 40 → (st1.data.dmem.get? (R m + BitVec.ofNat 64 o)).isSome := fun o ho =>
        (hRm.of_kept hk1) o ho
      obtain ⟨hpcR, hspR, hd3, hsv⟩ := fin _ st3 hm3 hspB hbxB hkB hmB hpc3
        (fun q => InRange (R m + BitVec.ofNat 64 16) 8 q ∨ InRange (word st2.data.dmem (R m + BitVec.ofNat 64 16))
          (reg m .rdi).toNat q) hfr
        (fun i hi h => by
          rcases h with h | h
          · rw [inRange_iff (hRn.shift (by omega) (by decide)), toNat_add_ofNat (R m) 16 (by omega),
              toNat_add_ofNat (R m + BitVec.ofNat 64 24) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
              toNat_add_ofNat (R m) 24 (by omega)] at h
            omega
          · exact not_fresh hF (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact mb (24 + i) (by omega)) h)
        (fun i hi h => by
          rcases h with h | h
          · rw [inRange_iff (hRn.shift (by omega) (by decide)), toNat_add_ofNat (R m) 16 (by omega),
              toNat_add_ofNat (R m + BitVec.ofNat 64 32) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
              toNat_add_ofNat (R m) 32 (by omega)] at h
            omega
          · exact not_fresh hF (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact mb (32 + i) (by omega)) h)
      have hax : reg st3.data .rax = word st2.data.dmem (R m + BitVec.ofNat 64 16) :=
        (hm3.regs .rax _ hax4).trans (hlK 16 (by decide))
      obtain ⟨hpw, h8, hdv⟩ := al8 hpre.al2
      refine ⟨hpcR, hspR, ⟨fun h => absurd (hax.symm.trans h) hp0, fun _ => ⟨?_, ?_, ?_, ?_⟩, hsv⟩⟩
      · rw [hax, hd3]
        refine ⟨hF.1, fun i hi => none_of hpre (hf1.mono fun q h => rW q (h.mono (by decide))) hk1 (hF.2.1 i hi),
          hF.2.2.1, hF.2.2.2⟩
      · rw [hax]
        have := hal (hsi1' ▸ hpw) (hsi1' ▸ h8)
        rw [hsi1'] at this
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero this))
      · rw [hax, hd3]
        exact ⟨hadd.1, fun q hq => (hadd.2 q hq).trans (hlive1 q), (hlive1 _).symm.trans hadd.3⟩
      · rw [hax, hd3]
        refine (hf1.trans hfr).mono fun q h => ?_
        rcases h with h | ((h | h) | h | h)
        · exact .inr (.inr (rW32 q h))
        · exact .inr (.inr (rW32 q ((h.widen (by omega) (hRn.mono (by decide)) (by decide)))))
        · exact .inl h
        · exact .inr (.inl h)
        · rw [hwin1] at h; exact .inr (.inr (h.mono (by omega)))
  · -- `malloc`: a tail jump.
    have hal17 : alignOf m < 17 := by
      have h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (reg m .rax)
          (if (SBool.cmp .ult .W64 (.reg .rsi) (.lit 17)).eval (EA k m) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
          (BinOp.apply .merge .W8 (reg m .rcx) (if ((SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdi)).or
            (SBool.cmp .eq .W64 (.reg .rsi) (.reg .rdi))).eval (EA k m) then BitVec.ofNat 64 1
            else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = false := hco.1
      rw [flags] at h
      simp only [Bool.not_eq_false', Bool.and_eq_true] at h
      have h1 := h.1
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h1
      exact h1
    simp only [Stop.Ok] at hpco
    subst hpco
    have hd1 : d1.dmem = m.dmem := Match.dmem_eq hmo hwf hm1
    have hsp1' : rspOf d1 = rspOf m :=
      (hmo.regs .rsp _ hsp1).trans ((eval_ptr rfl 32).trans (r32 m))
    have hdi1' : reg d1 .rdi = reg m .rdi := hmo.regs .rdi _ hdi1
    have hwin : win d1 = W m + BitVec.ofNat 64 32 := by
      rw [show win d1 = win m by unfold win; rw [hsp1'], win_eq]
    have hpreM : MallocPre d1 := by
      refine ⟨?_, ?_, ?_, ?_, hmo.df.trans hpre.df⟩
      · rw [hsp1']; omega
      · rw [hwin, hd1]; exact hpre.wMap.shift (by omega)
      · rw [hwin]; exact hpre.wNw.shift (by omega) (by omega)
      · rw [hwin]
        have g := hpre.wG
        unfold Apart at g ⊢
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    refine Eventually.bind (hmal d1 hpreM) fun st2 ⟨hpc2, hsp2, hnull, hok2, hsv2⟩ => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hpc2]; unfold retOf; rw [hsp1', hd1]
    · rw [hsp2, hsp1']
    · intro h0
      obtain ⟨hsame, hfr⟩ := hnull h0
      refine ⟨fun q => by rw [hsame q, hd1], ?_⟩
      rw [← hd1]
      refine hfr.mono fun q h => ?_
      rcases h with h | h | h
      · exact h.elim
      · exact .inl h
      · rw [hwin] at h; exact .inr (wide hpre h)
    · intro h0
      obtain ⟨hF, h16, hadd, hfr⟩ := hok2 h0
      rw [hdi1', hd1] at hF hadd
      rw [hdi1'] at hfr
      refine ⟨hF, ?_, hadd, ?_⟩
      · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (pow2_dvd (j := 4) hpre.al2 (by omega))
          (Nat.dvd_of_mod_eq_zero h16))
      · rw [← hd1]
        refine hfr.mono fun q h => ?_
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · rw [hwin] at h; exact .inr (.inr (wide hpre h))
    · refine ⟨fun r hr => ?_, by rw [← hd1]; exact hsv2.2.1, hsv2.2.2.trans hmo.df⟩
      rw [hsv2.1 r hr]
      rcases cs_cases r hr with rfl | hmem
      · exact hmo.regs .rbx _ hbx1
      · exact hmo.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk51 r hmem))

end

end

end X86.Pilot.RustAlloc
