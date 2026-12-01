module

public import X86.Pilot.ZeroedKit
public import X86.Code.F.Vec_from_elem_global_cd222801
public meta import X86.Code.F.Vec_from_elem_global_cd222801
public meta import X86.Sym

/-!
# Pilot: `vec::from_elem_global::<u8>`, `vec![0u8; n]`

`from_elem_global(0, n)` (LTO folded the element, zero): a trap when `n` exceeds `isize::MAX`; for `n = 0` the
dangling `Vec { cap: 0, ptr: 1, len: 0 }`; else `__rust_alloc_zeroed(n, 1)`, a trap on null, `Vec { cap: n, ptr,
len: n }`. Two walks joined by the callee's contract with a nonnull result (`MallocKit.NonNull`), its frame and
red zone from `ZeroedKit`.
-/

namespace X86.Pilot.FromElemU64

open X86.Sym X86.Code.F.Vec_from_elem_global_cd222801 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ZeroedKit

@[expose] public section

def azL : Label := "_RNvCseLJZi906U4A_7___rustc19___rust_alloc_zeroed"

/-- The frame from the callee's return address up (region 0), `out` (region 1). -/
def SA : SState := init [40, 24] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]
/-- Back from the callee: the frame, `out`. -/
def SB : SState := init [40, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 22 SB

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- `8 n` as the binary computes it, and its overflow test (`n >> 61 != 0` or `8 n > isize::MAX - 7`). -/
def m8 : Sym := .bin .mul .W64 (.reg .rsi) (.lit 8)
def ovf : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and
    (.not (.cmp .ult .W64 m8 (.lit 9223372036854775800))) (.not (.cmp .eq .W64 m8 (.lit 9223372036854775800))))
    (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 (.reg .rsi) (.lit 61))
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 (.reg .rsi) (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 40) && csOk wA.S0 && loadSym wA.S0.mem 1 0 8 == .lit 0 &&
    loadSym wA.S0.mem 1 8 8 == .lit 8 && loadSym wA.S0.mem 1 16 8 == .reg .rsi &&
    writesWithin wA.S0 [(0, 8, 32), (1, 0, 24)] && wA.S0.regions == [40, 24] &&
    wA.S1.reg .rdi == some m8 && wA.S1.reg .rsi == some (.lit 8) && wA.S1.reg .rsp == some (.ptr 0 0) &&
    wA.S1.reg .rbx == some (.reg .rsi) && wA.S1.reg .r14 == some (.ptr 1 0) &&
    kept4.all (fun q => wA.S1.reg q == some (.reg q)) && loadSym wA.S1.mem 0 16 8 == .reg .rbx &&
    loadSym wA.S1.mem 0 24 8 == .reg .r14 && loadSym wA.S1.mem 0 32 8 == .load 0 32 8 &&
    writesWithin wA.S1 [(0, 0, 32)] && wA.S1.regions == [40, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rsp == some (.ptr 0 40) && popsOk wB.S1 0 [(.rbx, 16), (.r14, 24)] &&
    loadSym wB.S1.mem 1 0 8 == .reg .rbx && loadSym wB.S1.mem 1 8 8 == .reg .rax &&
    loadSym wB.S1.mem 1 16 8 == .reg .rbx && writesWithin wB.S1 [(1, 0, 24)] &&
    wB.S1.regions == [40, 24]) = true := by decide +kernel

/-- The overflow test passes for `8 n ≤ isize::MAX - 7`. -/
theorem ovf_true [Labels] {env : Env} (h : 8 * (env.regs .rsi).toNat ≤ 9223372036854775800) : ovf.eval env = true := by
  have hc : (BitVec.ofNat 64 9223372036854775800).toNat = 9223372036854775800 := rfl
  have hx : (BinOp.apply .mul .W64 (env.regs .rsi) (BitVec.ofNat 64 8)).toNat = 8 * (env.regs .rsi).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hu : (!CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (env.regs .rsi) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 9223372036854775800) && !CmpOp.apply .eq .W64 (BinOp.apply .mul .W64 (env.regs .rsi)
      (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775800)) = false := by
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · have e : CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (env.regs .rsi) (BitVec.ofNat 64 8))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, hx, hc, decide_eq_true_eq]
        exact hlt
      rw [e]
      rfl
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .mul .W64 (env.regs .rsi) (BitVec.ofNat 64 8))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hx, hc]; exact heq)
      rw [e, Bool.not_true, Bool.and_false]
  have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (env.regs .rsi) (BitVec.ofNat 64 61))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl]
    rw [show (env.regs .rsi).ushiftRight 61 = env.regs .rsi >>> 61 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [ovf, m8, SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def nOf (m : MachineData) : Nat := (reg m .rsi).toNat
/-- The vector's pointer, as `out` holds it after the call. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r14), (32, word m.dmem (rspOf m))]

/-- The precondition: `n ≤ isize::MAX` (the Rust panics otherwise); the stack the callee and the pushes use
(`ZStk 32`); `out`'s 24 bytes data memory, not wrapping, apart from the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : ZStk 32 m
  n8 : 8 * nOf m ≤ 9223372036854775800
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (WZ 32 m) (stack + 72)
  oZ : Apart (outOf m) 24 (ZZ 32 m) 48
  oG : Apart (outOf m) 24 base size

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }`, `ptr` dangling (1) for `n = 0`, else a fresh block of
`n` zero bytes in the registry; every byte outside `out`, the block, the registry, the stack below the return address
and the red zone as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = reg m .rsi ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rsi ∧
    (nOf m = 0 → blk m m' = BitVec.ofNat 64 8 ∧ Same m.dmem m'.dmem) ∧
    (nOf m ≠ 0 → blk m m' ≠ 0 ∧ (blk m m').toNat % 8 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (8 * nOf m) ∧
      (∀ i < 8 * nOf m, m'.dmem.get? (blk m m' + BitVec.ofNat 64 i) = some 0) ∧
      Adds m.dmem m'.dmem (blk m m') (8 * nOf m)) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') (8 * nOf m) q ∨
      InRange base size q ∨ InRange (WZ 32 m) (stack + 64) q ∨ InRange (ZZ 32 m) 40 q) ∧ Saved m m'

variable [XHostV]

theorem spec {k : Nat} (hp : Placed code k)
    (hz : Spec (Labels.label azL) AllocZeroed.Pre (NonNull AllocZeroed.Post)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hW, hR, hZ⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG⟩ := hs.frame
  have hs0 := hs.sp
  have hz0 := hs.zLo
  have w0 := hs.wNw
  have oW := hpre.oW
  have o0 := hpre.oNw
  unfold NoWrap at w0 o0
  unfold Apart at oW
  have aRo : Apart (R 32 m) 40 (outOf m) 24 := by unfold Apart; omega
  let EA := Env.ofMachine m [(R 32 m, 40), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 22)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 32).trans (r_add 32 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hcs0 hl0 hl8 hl16 hww0 hr0 hdi1 hsi1 hsp1 hbx1 h141 hkk hw16 hw24 hw32 hww1 hr1
  have hzc : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 m8 m8) (.lit 0)).eval EA = b →
      (b = true ↔ nOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, m8, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, ← BitVec.toNat_inj]
    show (reg m .rsi * BitVec.ofNat 64 8).toNat = (BitVec.ofNat 64 0).toNat ↔ nOf m = 0
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := hpre.n8
    unfold nOf at this ⊢
    omega
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- `n = 0`: the dangling vector.
    have hn := (hzc _ hc.1).mp rfl
    have hsi0 : reg m .rsi = 0 := BitVec.eq_of_toNat_eq hn
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (WZ 32 m) (stack + 64) q) :=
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
    have hb1 : blk m st'.data = BitVec.ofNat 64 8 := by unfold blk; rw [hWo 8 (by decide), hl8]; rfl
    refine ⟨exit_ret (r := 0) rfl hRm (o := 32) (by decide) (by rw [r_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 40) (by rw [← r_add 32 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ?_, by rw [hWo 16 (by decide), hl16]; rfl, fun _ => ⟨hb1, live_eq hf fun i hi hx => ?_⟩,
      fun h => absurd hn h, hf.mono fun q hq => ?_, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · have h := hWo 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hl0, hsi0]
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
  · -- `n ≠ 0`: the callee, then the vector.
    have hn : nOf m ≠ 0 := fun h => absurd ((hzc _ hc.1).mpr h) (by decide)
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 32 m) 32) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hRn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hsp1' : rspOf st1.data = R 32 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
    have hW1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (R 32 m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 40) (by rw [hr1]; rfl) rfl ho
    have hcf1 : CallFrame m (R 32 m) (ws m) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df, hk1⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact (hW1 16 (by decide)).trans (by rw [hw16]; rfl)
      · exact (hW1 24 (by decide)).trans (by rw [hw24]; rfl)
      · refine (hW1 32 (by decide)).trans ?_
        rw [hw32]
        show EA.load 0 32 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hRm (by decide), r_add]
    have hdi : (reg st1.data .rdi).toNat = 8 * nOf m := by
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]
      show (BinOp.apply .mul .W64 (reg m .rsi) (BitVec.ofNat 64 8)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have := hpre.n8
      unfold nOf at this ⊢
      omega
    have hsi : (reg st1.data .rsi).toNat = 8 := by rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi1]; rfl
    have hpre1 := zeroedPre hs (by decide) hsp1' hk1 hm1.df (by unfold AllocZeroed.alignOf; rw [hsi]; rfl)
      (by unfold AllocZeroed.sizeOf; rw [hdi]; omega)
    refine call_leaf hpc1 hz hpre1 fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hp0, hF, hal8, hz0', hadd, hfr, hfr1, hsv⟩ := afterZeroed hs hsp1' hk1 hf1 hq
    rw [hdi] at hF hz0' hadd hfr hfr1
    rw [hsi] at hal8
    have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
    have hcf2 : CallFrame m (R 32 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
      have ho : 16 ≤ p.1 ∧ p.1 ≤ 32 := by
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
    have hsp2' : rspOf st2.data = R 32 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
    have hbx2 : reg st2.data .rbx = reg m .rsi := (hsv.1 .rbx rfl).trans (hm1.regs .rbx _ hbx1)
    have h142 : reg st2.data .r14 = outOf m := (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ h141).trans (ptr0 rfl))
    have hRm2 : Mapped st2.data.dmem (R 32 m) 40 := hRm.of_kept hk2
    have hom2 := hpre.oMap.of_kept hk2
    let EB := Env.ofMachine st2.data [(R 32 m, 40), (outOf m, 24)] (fun _ => 0) 0
    have hwfB : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hom2, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aRo)
    have hmB : Match EB SB st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hsp2'.trans (eval_ptr rfl 8).symm, h142.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
    ok_split wB_ok with hspB hpopB hwo0 hwo8 hwo16 hwwB hrB
    refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨_, hc, _⟩ => ?_,
      fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    · -- The callee returned null: excluded.
      exfalso
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax) (reg st2.data .rax))
        (BitVec.ofNat 64 0) = true := hc.1
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
      exact hp0 h
    have hfB : SameOutside st2.data.dmem st3.data.dmem (InRange (outOf m) 24) := by
      have h := hm3.sameOutside_range hwfB hwwB (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hWB : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wB.S1.mem 1 o 8).eval EB := fun o ho => hm3.word hwfB (r := 1) (sz := 24) (by rw [hrB]; rfl) rfl ho
    have hb8 : blk m st3.data = reg st2.data .rax := by unfold blk; rw [hWB 8 (by decide), hwo8]; rfl
    have aop : Apart (reg st2.data .rax) (8 * nOf m) (outOf m) 24 :=
      AllocZeroed.fresh_apart hF (by omega) hpre.oMap (by decide) hpre.oNw
    have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfB fun i hi h =>
      not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h
    refine ⟨exit_ret (r := 0) rfl hRm2 (o := 32) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
      exit_rsp hm3 rfl hspB (k := 40) (by rw [← r_add 32 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
    unfold Post
    rw [hb8]
    refine ⟨?_, by rw [hWB 16 (by decide), hwo16]; exact hbx2, fun h => absurd h hn,
      fun _ => ⟨hp0, hal8, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm3.kept hwfB), hF.2.2.2⟩, fun i hi => ?_,
        ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq), hadd.3⟩⟩,
      (hfr.trans hfB).mono fun q hq => ?_,
      exit_saved hm3 rfl hRm2 hpopB (fun p hp => ?_) (fun q hq hn => ?_), hk2.trans (hm3.kept hwfB),
      hm3.df.trans hcf2.df⟩
    · have h := hWB 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, hwo0]
      exact hbx2
    · rw [hfB _ (not_inRange_of_apart aop hF.1 hpre.oNw hi)]
      exact hz0' i hi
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
        rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans
          (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hkk r hr)))
      have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp) hn
      · exact hk _ (by simp [kept4])
      · exact hk _ (by simp [kept4])
      · exact hk _ (by simp [kept4])
      · exact absurd (by simp) hn
      · exact hk _ (by simp [kept4])
  · -- `8 n > isize::MAX - 7`: excluded.
    exfalso
    have h : ovf.eval EA = false := hc.1
    rw [ovf_true (env := EA) hpre.n8] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.FromElemU64
