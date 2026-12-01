module

public import X86.Pilot.RustAllocKit
public import X86.Pilot.Memcpy
public import X86.Code.F.Clone_07e8bec9
public meta import X86.Code.F.Clone_07e8bec9
public meta import X86.Sym

/-!
# Pilot: `<Vec<F128> as Clone>::clone`

`clone` of a vector of `F128` (LTO passes its pointer and length): a trap when `16 len` exceeds `isize::MAX - 7`; for
`len = 0` the dangling `Vec { cap: 0, ptr: 8, len: 0 }`; else `__rust_alloc(16 len, 8)`, a trap on null, `memcpy` of
the elements, `Vec { cap: len, ptr, len }`. Three walks joined by `__rust_alloc`'s contract with a nonnull result
(`MallocKit.NonNull`) and `memcpy`'s; the state between them `AtB`.
-/

namespace X86.Pilot.VecClone

open X86.Sym X86.Code.F.Clone_07e8bec9 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- The frame from the callees' return address up (region 0), `out` (region 1). -/
def SA : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]
/-- Back from a callee: the frame, `out`. -/
def SB : SState := init [56, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

sym_walk wA := run code jumps [40] 0 SA
sym_walk wB := run code jumps [] 27 SB
sym_walk wC := run code jumps [] 44 SB

def kept2 : List Reg64 := [.rbp, .r13]

/-- `16 len` as the binary computes it, and its overflow test (`len >> 60 != 0` or `16 len > isize::MAX - 7`). -/
def s16 : Sym := .bin .shl .W64 (.reg .rdx) (.lit 4)
def ovf : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and
    (.not (.cmp .ult .W64 s16 (.lit 9223372036854775800))) (.not (.cmp .eq .W64 s16 (.lit 9223372036854775800))))
    (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 (.reg .rdx) (.lit 60))
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.reg .rdx) (.lit 60)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 56) && csOk wA.S0 && loadSym wA.S0.mem 1 0 8 == .lit 0 &&
    loadSym wA.S0.mem 1 8 8 == .lit 8 && loadSym wA.S0.mem 1 16 8 == .lit 0 &&
    writesWithin wA.S0 [(0, 8, 48), (1, 0, 24)] && wA.S0.regions == [56, 24] &&
    wA.S2.reg .rdi == some s16 && wA.S2.reg .rsi == some (.lit 8) && wA.S2.reg .rsp == some (.ptr 0 0) &&
    wA.S2.reg .rbx == some (.reg .rdx) && wA.S2.reg .r12 == some s16 && wA.S2.reg .r14 == some (.ptr 1 0) &&
    wA.S2.reg .r15 == some (.reg .rsi) && kept2.all (fun q => wA.S2.reg q == some (.reg q)) &&
    loadSym wA.S2.mem 0 16 8 == .reg .rbx && loadSym wA.S2.mem 0 24 8 == .reg .r12 &&
    loadSym wA.S2.mem 0 32 8 == .reg .r14 && loadSym wA.S2.mem 0 40 8 == .reg .r15 &&
    loadSym wA.S2.mem 0 48 8 == .load 0 48 8 && writesWithin wA.S2 [(0, 0, 48)] &&
    wA.S2.regions == [56, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S2.reg .rdi == some (.reg .rax) && wB.S2.reg .rsi == some (.reg .r15) &&
    wB.S2.reg .rdx == some (.reg .r12) && wB.S2.reg .rsp == some (.ptr 0 0) && wB.S2.reg .rbx == some (.reg .rbx) &&
    wB.S2.reg .r12 == some (.reg .r12) && wB.S2.reg .r14 == some (.ptr 1 0) && wB.S2.reg .r15 == some (.reg .r15) &&
    kept2.all (fun q => wB.S2.reg q == some (.reg q)) && loadSym wB.S2.mem 1 0 8 == .reg .rbx &&
    loadSym wB.S2.mem 1 8 8 == .reg .rax && writesWithin wB.S2 [(0, 0, 8), (1, 0, 24)] &&
    wB.S2.regions == [56, 24]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 56) &&
    popsOk wC.S0 0 [(.rbx, 16), (.r12, 24), (.r14, 32), (.r15, 40)] && loadSym wC.S0.mem 1 0 8 == .load 1 0 8 &&
    loadSym wC.S0.mem 1 8 8 == .load 1 8 8 && loadSym wC.S0.mem 1 16 8 == .reg .rbx &&
    writesWithin wC.S0 [(1, 16, 24)] && wC.S0.regions == [56, 24]) = true := by decide +kernel

/-- The overflow test passes for `16 len ≤ isize::MAX - 7`. -/
theorem ovf_true [Labels] {env : Env} (h : 16 * (env.regs .rdx).toNat ≤ 9223372036854775800) :
    ovf.eval env = true := by
  have hc : (BitVec.ofNat 64 9223372036854775800).toNat = 9223372036854775800 := rfl
  have hx : (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 4)).toNat = 16 * (env.regs .rdx).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hu : (!CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 9223372036854775800) && !CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (env.regs .rdx)
      (BitVec.ofNat 64 4)) (BitVec.ofNat 64 9223372036854775800)) = false := by
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · have e : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 4))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, hx, hc, decide_eq_true_eq]
        exact hlt
      rw [e]
      rfl
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (env.regs .rdx) (BitVec.ofNat 64 4))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hx, hc]; exact heq)
      rw [e, Bool.not_true, Bool.and_false]
  have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (env.regs .rdx) (BitVec.ofNat 64 60))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
    rw [show (env.regs .rdx).ushiftRight 60 = env.regs .rdx >>> 60 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [ovf, s16, SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- The clone's pointer, as `out` holds it after the call. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)
/-- `memcpy`'s red zone. -/
def Zc (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 88

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r14), (40, reg m .r15), (48, word m.dmem (rspOf m))]

/-- The precondition: `16 len ≤ isize::MAX - 7` (the Rust panics otherwise); the stack `__rust_alloc` and the pushes
use (`RStk 48`), aligned as at a call, and `memcpy`'s red zone; `out`'s 24 bytes and the elements data memory, not
wrapping, apart from each other, the stack, the red zone and the registry (the elements only when `len ≠ 0`). -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 48 m
  al : (rspOf m).toNat % 16 = 8
  zLo : 88 ≤ (rspOf m).toNat
  zMap : Mapped m.dmem (Zc m) 48
  zNw : NoWrap (Zc m) 48
  zG : Apart (Zc m) 48 base size
  n16 : 16 * nOf m ≤ 9223372036854775800
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (WR 48 m) (stack + 88)
  oZ : Apart (outOf m) 24 (Zc m) 48
  oG : Apart (outOf m) 24 base size
  sMap : Mapped m.dmem (srcOf m) (16 * nOf m)
  sNw : NoWrap (srcOf m) (16 * nOf m)
  sW : nOf m ≠ 0 → Apart (srcOf m) (16 * nOf m) (WR 48 m) (stack + 88)
  sZ : nOf m ≠ 0 → Apart (srcOf m) (16 * nOf m) (Zc m) 48
  sG : nOf m ≠ 0 → Apart (srcOf m) (16 * nOf m) base size
  os : nOf m ≠ 0 → Apart (outOf m) 24 (srcOf m) (16 * nOf m)

/-- The postcondition: `out` is `Vec { cap: len, ptr, len }`, `ptr` dangling (8) for `len = 0`, else a fresh 8-byte
aligned block of `16 len` bytes in the registry holding the elements; every byte outside `out`, the block, the
registry, the stack below the return address and the red zone as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = reg m .rdx ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rdx ∧
    (nOf m = 0 → blk m m' = BitVec.ofNat 64 8 ∧ Same m.dmem m'.dmem) ∧
    (nOf m ≠ 0 → blk m m' ≠ 0 ∧ (blk m m').toNat % 8 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (16 * nOf m) ∧
      bytesOf m'.dmem (blk m m') (16 * nOf m) = bytesOf m.dmem (srcOf m) (16 * nOf m) ∧
      Adds m.dmem m'.dmem (blk m m') (16 * nOf m)) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') (16 * nOf m) q ∨
      InRange base size q ∨ InRange (WR 48 m) (stack + 80) q ∨ InRange (Zc m) 40 q) ∧ Saved m m'

omit [AllocModel] in
theorem zc_eq (m : MachineData) : R 48 m - BitVec.ofNat 64 40 = Zc m := by
  unfold R Zc
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

variable [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- Back from `__rust_alloc`, `len ≠ 0`. -/
structure AtB (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  n0 : nOf m ≠ 0
  rsp : rspOf st.data = R 48 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rdx
  r12 : reg st.data .r12 = BitVec.ofNat 64 (16 * nOf m)
  r14 : reg st.data .r14 = outOf m
  r15 : reg st.data .r15 = srcOf m
  rbp : reg st.data .rbp = reg m .rbp
  r13 : reg st.data .r13 = reg m .r13
  p0 : reg st.data .rax ≠ 0
  al8 : (reg st.data .rax).toNat % 8 = 0
  fresh : Fresh m.dmem st.data.dmem (reg st.data .rax) (16 * nOf m)
  adds : Adds m.dmem st.data.dmem (reg st.data .rax) (16 * nOf m)
  frame : SameOutside m.dmem st.data.dmem (fun q => InRange (reg st.data .rax) (16 * nOf m) q ∨
    InRange base size q ∨ InRange (WR 48 m) (stack + 80) q)
  cf : CallFrame m (R 48 m) (ws m) st.data

/-- **From `__rust_alloc`'s return**: the header, `memcpy`, the length, the return. -/
theorem fromB {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hB : AtB k m st) :
    Eventually (stepX) (Ret m) st := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hs0 := hs.sp
  have hz0 := hpre.zLo
  have w0 := hs.wNw
  have z0 := hpre.zNw
  have oW := hpre.oW
  have oZ := hpre.oZ
  have o0 := hpre.oNw
  have hF := hB.fresh
  have hn : 0 < 16 * nOf m := by have := hB.n0; omega
  have hZn : (Zc m).toNat = (rspOf m).toNat - 88 := toNat_below hz0
  have r0 := hRn
  unfold NoWrap at r0
  unfold NoWrap at w0 z0 o0
  unfold Apart at oW oZ
  have aRo : Apart (R 48 m) 56 (outOf m) 24 := by unfold Apart; omega
  have aop : Apart (reg st.data .rax) (16 * nOf m) (outOf m) 24 :=
    AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw
  have asp : Apart (reg st.data .rax) (16 * nOf m) (srcOf m) (16 * nOf m) :=
    AllocZeroed.fresh_apart hF hn hpre.sMap hn hpre.sNw
  have azp : Apart (reg st.data .rax) (16 * nOf m) (Zc m) 48 :=
    AllocZeroed.fresh_apart hF hn hpre.zMap (by decide) hpre.zNw
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  have hRm1 : Mapped st.data.dmem (R 48 m) 56 := hRm.of_kept hk
  let EB := Env.ofMachine st.data [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 44)).toBitVec
  have hwfB : EB.WF :=
    Env.wf_of ⟨⟨hRm1, hRn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hmB : Match EB SB st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hB.rsp.trans (eval_ptr rfl 8).symm, hB.r14.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hdi3 hsi3 hdx3 hsp3 hbx3 h123 h143 h153 hkk3 hw0 hw8 hww3 hr3
  refine walk_then hp wB hwfB (by walk_ret) hB.pc hmB ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hB.p0 h
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rbx) (reg st.data .rbx))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, hB.rbx] at h
    exact hB.n0 (by unfold nOf; rw [h]; rfl)
  -- `memcpy`.
  have hfB : SameOutside st.data.dmem st3.data.dmem (fun q => InRange (R 48 m) 8 q ∨ InRange (outOf m) 24 q) :=
    (hm3.sameOutside_within hwfB hww3).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff (hRn.mono (by omega))).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
  have hcf3 : CallFrame m (R 48 m) (ws m) st3.data :=
    hB.cf.walk hm3 hwfB hww3 (r := 0) (sz := 56) rfl rfl fun q hq hne b sz' hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        rw [← hb.1]
        exact aRo.symm
  have hk3 : Kept m.dmem st3.data.dmem := hcf3.kept
  have hsp3' : rspOf st3.data = R 48 m := (hm3.regs .rsp _ hsp3).trans (ptr0 rfl)
  have hdst : Memcpy.dst st3.data = reg st.data .rax := hm3.regs .rdi _ hdi3
  have hsrc : Memcpy.src st3.data = srcOf m := (hm3.regs .rsi _ hsi3).trans hB.r15
  have hlen : Memcpy.len st3.data = 16 * nOf m := by
    unfold Memcpy.len
    rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ hdx3]
    show (reg st.data .r12).toNat = _
    rw [hB.r12, BitVec.toNat_ofNat]
    have := hpre.n16
    omega
  have hzone : Memcpy.zone st3.data = Zc m := by unfold Memcpy.zone; rw [hsp3', zc_eq]
  have hsk : ∀ i < 16 * nOf m, st3.data.dmem.get? (srcOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (srcOf m + BitVec.ofNat 64 i) := fun i hi => by
    rw [hfB _ fun hx => ?_, hB.frame _ fun hx => ?_]
    · rcases hx with hx | hx | hx
      · exact not_inRange_of_apart asp.symm hpre.sNw hF.1 hi hx
      · exact not_inRange_of_apart (hpre.sG hB.n0) hpre.sNw base_nw hi hx
      · exact not_inRange_of_apart ((hpre.sW hB.n0).mono (Nat.le_refl _) (by omega)) hpre.sNw
          (hs.wNw.mono (by omega)) hi hx
    · rcases hx with hx | hx
      · revert hx
        have sW := hpre.sW hB.n0
        have s0 := hpre.sNw
        unfold Apart at sW
        unfold NoWrap at s0 hRn
        range_omega
      · exact not_inRange_of_apart (hpre.os hB.n0).symm hpre.sNw hpre.oNw hi hx
  have hpreM : Memcpy.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm3.df.trans (hB.cf.df.trans hs.df)⟩
    · rw [hdst, hlen]; exact hF.2.2.1.of_kept (hm3.kept hwfB)
    · rw [hdst, hlen]; exact hF.1
    · rw [hsrc, hlen]; exact hpre.sMap.of_kept hk3
    · rw [hsrc, hlen]; exact hpre.sNw
    · rw [hdst, hsrc, hlen]; exact asp
    · rw [hzone]; exact hpre.zMap.of_kept hk3
    · rw [hzone]; exact hpre.zNw
    · rw [hdst, hlen, hzone]; exact azp
    · rw [hsrc, hlen, hzone]; exact hpre.sZ hB.n0
    · rw [hsp3', hR]; have := hpre.al; omega
  refine call_leaf hpc3 hmc hpreM fun st4 hpc4 hsp4 hq4 => ?_
  obtain ⟨hby, -, hf4, hsv4⟩ := hq4
  rw [hdst, hsrc, hlen] at hby
  rw [hdst, hlen, hzone] at hf4
  have hcf4 : CallFrame m (R 48 m) (ws m) st4.data := hcf3.call hsv4 hf4 fun p hp j hj hx => by
    have ho : 16 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · rw [inRange_iff (hpre.zNw.mono (by omega)), toNat_add_ofNat _ _ (by omega)] at hx
      omega
  have hk4 : Kept m.dmem st4.data.dmem := hcf4.kept
  have hsp4' : rspOf st4.data = R 48 m + BitVec.ofNat 64 8 := by rw [hsp4, hsp3']
  have h144 : reg st4.data .r14 = outOf m := (hsv4.1 .r14 rfl).trans ((hm3.regs .r14 _ h143).trans (ptr0 rfl))
  have hRm4 : Mapped st4.data.dmem (R 48 m) 56 := hRm.of_kept hk4
  let EC := Env.ofMachine st4.data [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) 0
  have hwfC : EC.WF :=
    Env.wf_of ⟨⟨hRm4, hRn⟩, ⟨hpre.oMap.of_kept hk4, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hmC : Match EC SB st4.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp4'.trans (eval_ptr rfl 8).symm, h144.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with hsp5 hpop5 hl0 hl8 hl16 hww5 hr5
  refine walk_then hp wC hwfC (by walk_ret) hpc4 hmC ⟨fun st5 ⟨hm5, _, hpc5⟩ => .done _ ?_, trivial⟩
  have hfC : SameOutside st4.data.dmem st5.data.dmem (InRange (outOf m) 24) := by
    have h := hm5.sameOutside_range hwfC hww5 (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hW5 : ∀ o, o + 8 ≤ 24 → word st5.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 1 o 8).eval EC := fun o ho => hm5.word hwfC (r := 1) (sz := 24) (by rw [hr5]; rfl) rfl ho
  have hW3 : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wB.S2.mem 1 o 8).eval EB := fun o ho => hm3.word hwfB (r := 1) (sz := 24) (by rw [hr3]; rfl) rfl ho
  have h43 : ∀ o, o + 8 ≤ 24 → word st4.data.dmem (outOf m + BitVec.ofNat 64 o) =
      word st3.data.dmem (outOf m + BitVec.ofNat 64 o) := fun o ho => hf4.word fun j hj hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · exact not_inRange_of_apart aop.symm hpre.oNw hF.1 (by omega) hx
    · exact not_inRange_of_apart (hpre.oZ.mono (Nat.le_refl _) (by omega)) hpre.oNw (hpre.zNw.mono (by omega))
        (by omega) hx
  have hL : ∀ o, o + 8 ≤ 24 → (Sym.load 1 o 8).eval EC = word st4.data.dmem (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl (hpre.oMap.of_kept hk4) ho
  have hbx4 : reg st4.data .rbx = reg m .rdx := (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hbx3).trans hB.rbx)
  have hb8 : blk m st5.data = reg st.data .rax := by
    unfold blk
    rw [hW5 8 (by decide), hl8, hL 8 (by decide), h43 8 (by decide), hW3 8 (by decide), hw8]
    rfl
  have hl : ∀ q, live st5.data.dmem q = live st.data.dmem q := by
    intro q
    have g := hpre.zG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0 hRn
    unfold Apart at g hRG
    rw [live_eq hfC (fun i hi h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h),
      live_eq hf4 (fun i hi h => h.elim (not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi) fun h => by
        revert h; range_omega),
      live_eq hfB (fun i hi h => h.elim (fun h => by revert h; range_omega)
        (not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi))]
  refine ⟨exit_ret (r := 0) rfl hRm4 (o := 48) (by decide) (hcf4.word_at (by simp [ws])) hpc5,
    exit_rsp hm5 rfl hsp5 (k := 56) (by rw [← r_add 48 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post
  rw [hb8]
  have hk5 : Kept st.data.dmem st5.data.dmem := ((hm3.kept hwfB).trans hsv4.2.1).trans (hm5.kept hwfC)
  refine ⟨?_, by rw [hW5 16 (by decide), hl16]; exact hbx4, fun h => absurd h hB.n0,
    fun _ => ⟨hB.p0, hB.al8, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk5, hF.2.2.2⟩, ?_,
      ⟨by rw [hl]; exact hB.adds.1, fun q hq => (hl q).trans (hB.adds.2 q hq), hB.adds.3⟩⟩,
    (((hB.frame.trans hfB).trans hf4).trans hfC).mono fun q hq => ?_,
    exit_saved hm5 rfl hRm4 hpop5 (fun p hp => ?_) (fun q hq hn => ?_), hk4.trans (hm5.kept hwfC),
    hm5.df.trans hcf4.df⟩
  · have h := hW5 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, hl0, hL 0 (by decide), h43 0 (by decide), hW3 0 (by decide), hw0]
    exact hB.rbx
  · rw [SameOutside.bytesOf hfC fun i hi => not_inRange_of_apart aop hF.1 hpre.oNw hi, hby]
    unfold X86.bytesOf
    exact List.map_congr_left fun i hi => by rw [hsk i (List.mem_range.mp hi)]
  · rcases hq with (((hq | hq | hq) | (hq | hq)) | (hq | hq)) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · rw [r_eqR] at hq
      exact .inr (.inr (.inr (.inl (hq.widen (by omega) (hs.wNw.mono (by omega)) (by decide)))))
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inl hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by decide, hcf4.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf4.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf4.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf4.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact (hsv4.1 .rbp rfl).trans ((hm3.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hkk3 .rbp
        (by simp [kept2])))).trans hB.rbp)
    · exact absurd (by simp) hn
    · exact (hsv4.1 .r13 rfl).trans ((hm3.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hkk3 .r13
        (by simp [kept2])))).trans hB.r13)
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn


omit [AllocModel] [XHostV] in
theorem s16_eval (m : MachineData) :
    BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * nOf m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  unfold nOf
  omega

/-- **The contract**: placed anywhere, `clone` returns a vector holding a copy of the elements. -/
theorem spec {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hs0 := hs.sp
  have w0 := hs.wNw
  have oW := hpre.oW
  have o0 := hpre.oNw
  have r0 := hRn
  unfold NoWrap at w0 o0 r0
  unfold Apart at oW
  have aRo : Apart (R 48 m) 56 (outOf m) 24 := by unfold Apart; omega
  let EA := Env.ofMachine m [(R 48 m, 56), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 48).trans (r_add 48 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hcs0 hl0 hl8 hl16 hww0 hr0 hdi1 hsi1 hsp1 hbx1 h121 h141 h151 hkk hw16 hw24 hw32 hw40
    hw48 hww1 hr1
  have hz0 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval EA = b →
      (b = true ↔ nOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro h; unfold nOf; rw [show reg m .rdx = 0#64 from h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq h
  have hz1 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 s16 s16) (.lit 0)).eval EA = b →
      (b = true ↔ nOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, show (s16.eval EA) = BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4) from rfl,
      s16_eval m, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := hpre.n16
    omega
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- `len = 0`: the dangling vector.
    have hn := (hz0 _ hc.1).mp rfl
    have hdx0 : reg m .rdx = 0 := BitVec.eq_of_toNat_eq hn
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (WR 48 m) (stack + 80) q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          refine .inr ((inRange_iff (hs.wNw.mono (by omega))).mpr ⟨?_, ?_⟩) <;> omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 1 o 8).eval EA := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
    have hb8 : blk m st'.data = BitVec.ofNat 64 8 := by unfold blk; rw [hWo 8 (by decide), hl8]; rfl
    refine ⟨exit_ret (r := 0) rfl hRm (o := 48) (by decide) (by rw [r_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 56) (by rw [← r_add 48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ?_, by rw [hWo 16 (by decide), hl16, hdx0]; rfl, fun _ => ⟨hb8, live_eq hf fun i hi hx => ?_⟩,
      fun h => absurd hn h, hf.mono fun q hq => ?_, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hl0, hdx0]
      rfl
    · have g := hpre.oG
      have wG := hs.wG
      unfold Apart at g wG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      revert hx
      range_omega
    · rcases hq with hq | hq
      · exact .inl hq
      · exact .inr (.inr (.inr (.inl hq)))
  · -- At the copy with `len ≠ 0` but `16 len = 0`: excluded.
    exfalso
    exact absurd ((hz1 _ hc.2.1).mp rfl) fun h => absurd ((hz0 _ hc.1).mpr h) (by decide)
  · -- `len ≠ 0`: `__rust_alloc`, then the rest.
    have hn : nOf m ≠ 0 := fun h => absurd ((hz1 _ hc.1).mpr h) (by decide)
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 48 m) 48) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hRn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hsp1' : rspOf st1.data = R 48 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
    have hW1 : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (R 48 m + BitVec.ofNat 64 o) =
        (loadSym wA.S2.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 56) (by rw [hr1]; rfl) rfl ho
    have hcf1 : CallFrame m (R 48 m) (ws m) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df, hk1⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hW1 16 (by decide)).trans (by rw [hw16]; rfl)
      · exact (hW1 24 (by decide)).trans (by rw [hw24]; rfl)
      · exact (hW1 32 (by decide)).trans (by rw [hw32]; rfl)
      · exact (hW1 40 (by decide)).trans (by rw [hw40]; rfl)
      · refine (hW1 48 (by decide)).trans ?_
        rw [hw48]
        show EA.load 0 48 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hRm (by decide), r_add]
    have h16 : reg st1.data .rdi = BitVec.ofNat 64 (16 * nOf m) := (hm1.regs .rdi _ hdi1).trans (s16_eval m)
    have hdi : (reg st1.data .rdi).toNat = 16 * nOf m := by
      rw [h16, BitVec.toNat_ofNat]
      have := hpre.n16
      omega
    have hsi : (reg st1.data .rsi).toNat = 8 := by rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi1]; rfl
    have hpre1 := rustAllocPre hs hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
    refine call_leaf hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => fromB hp hmc hpre st2 ?_
    obtain ⟨hp0, hF, hal, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs hsp1' hk1 hf1 hq
    rw [hdi] at hF hadd hfr hfr1
    rw [hsi] at hal
    have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
    refine ⟨hpc2, hn, by rw [hsp2, hsp1'], (hreg .rbx rfl).trans (hm1.regs .rbx _ hbx1),
      (hreg .r12 rfl).trans ((hm1.regs .r12 _ h121).trans (s16_eval m)),
      (hreg .r14 rfl).trans ((hm1.regs .r14 _ h141).trans (ptr0 rfl)), (hreg .r15 rfl).trans (hm1.regs .r15 _ h151),
      (hreg .rbp rfl).trans (hm1.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hkk .rbp (by simp [kept2])))),
      (hreg .r13 rfl).trans (hm1.regs .r13 _ (beq_iff_eq.mp (List.all_eq_true.mp hkk .r13 (by simp [kept2])))),
      hp0, hal, hF, hadd, hfr.mono fun q hq => ?_, hcf1.call hsv hfr1 fun p hp j hj hx => ?_⟩
    · rcases hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (hq.mono (by omega)))
    · have ho : 16 ≤ p.1 ∧ p.1 ≤ 48 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
      · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
      · revert hx
        rw [r_eqR, BitVec.add_assoc, ← BitVec.ofNat_add]
        range_omega
  · -- `16 len > isize::MAX - 7`: excluded.
    exfalso
    have h : ovf.eval EA = false := hc.1
    rw [ovf_true (env := EA) hpre.n16] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.VecClone
