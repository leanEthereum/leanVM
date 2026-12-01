module

public import X86.Pilot.MallocKit
public import X86.Sym.Copy
public import X86.Code.F.Statement_claim_cells_4b72d3d4
public meta import X86.Code.F.Statement_claim_cells_4b72d3d4
public meta import X86.Sym

/-!
# Pilot: `statement::claim_cells`, a claim's four cells

`claim_cells([pk, message])` (`crates/aggregation/src/statement.rs`): the four 16-byte little-endian cells of a claim's
two 32-byte halves, which are its 64 bytes in order: `malloc(64)`, a trap on null, the bytes copied into the block,
`out` set to `Vec { cap: 4, ptr, len: 4 }`. Two walks joined by `malloc`'s contract with a nonnull result
(`MallocKit.NonNull`); `ToVec`'s proof with the sizes changed.
-/

namespace X86.Pilot.ClaimCells

open X86.Sym X86.Code.F.Statement_claim_cells_4b72d3d4 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-- The frame from `malloc`'s return address up (region 0): that slot, the pushes, the return address. -/
def SA : SState := init [40] [(.rsp, .ptr 0 32)]
/-- Back from `malloc`: the frame, `out` (region 1), the claim (region 2), the block (region 3). -/
def SB : SState := init [40, 24, 64, 64] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.rax, .ptr 3 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 8 SB

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

theorem wA_ok : (wA.S0.reg .rdi == some (.lit 64) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r14 == some (.reg .rsi) &&
    kept4.all (fun q => wA.S0.reg q == some (.reg q)) && loadSym wA.S0.mem 0 16 8 == .reg .rbx &&
    loadSym wA.S0.mem 0 24 8 == .reg .r14 && loadSym wA.S0.mem 0 32 8 == .load 0 32 8 &&
    writesWithin wA.S0 [(0, 0, 32)] && wA.S0.regions == [40]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rsp == some (.ptr 0 40) && popsOk wB.S1 0 [(.rbx, 16), (.r14, 24)] &&
    loadSym wB.S1.mem 1 0 8 == .lit 4 && loadSym wB.S1.mem 1 8 8 == .ptr 3 0 && loadSym wB.S1.mem 1 16 8 == .lit 4 &&
    copyOk wB.S1.mem 3 0 2 0 64 && writesWithin wB.S1 [(1, 0, 24), (3, 0, 64)] &&
    wB.S1.regions == [40, 24, 64, 64]) = true := by decide +kernel

section
variable [AllocModel]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The claim, `[pk, message]`. -/
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The new vector's buffer, as `out` holds it after the call. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r14), (32, word m.dmem (rspOf m))]

/-- The precondition: the stack `malloc` and the pushes use (`Stk 32`); `out`'s 24 bytes and the claim's 64 data
memory, not wrapping, apart from each other, the stack and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 32 m
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 32 m) (stack + 40)
  oG : Apart (outOf m) 24 base size
  sMap : Mapped m.dmem (srcOf m) 64
  sNw : NoWrap (srcOf m) 64
  sW : Apart (srcOf m) 64 (W 32 m) (stack + 40)
  sG : Apart (srcOf m) 64 base size
  os : Apart (outOf m) 24 (srcOf m) 64

/-- The postcondition: `out` is `Vec { cap: 4, ptr, len: 4 }`, `ptr` a fresh 16-byte aligned block of 64 bytes in the
registry holding the claim's bytes; every byte outside `out`, the block, the registry and the stack below the return
address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 4 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 4 ∧
    blk m m' ≠ 0 ∧ (blk m m').toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') 64 ∧ Adds m.dmem m'.dmem (blk m m') 64 ∧
    (∀ i < 64, m'.dmem.get? (blk m m' + BitVec.ofNat 64 i) = m.dmem.get? (srcOf m + BitVec.ofNat 64 i)) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (blk m m') 64 q ∨ InRange base size q ∨
      InRange (W 32 m) (stack + 32) q) ∧ Saved m m'

variable [XHostV]

theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hRG := hs.frameG
  have hs0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  let EA := Env.ofMachine m [(R 32 m, 40)] (fun _ => 0) (Host.addrOf (k + 8)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (r_add 32 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hdi0 hsp0 hbx0 h140 hk0 hw16 hw24 hw32 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 32 m) 32) := by
    have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 32 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (R 32 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 40) (by rw [hr0]; rfl) rfl ho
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
  refine call_leaf hpc1 hmal (mallocPre hs hsp1 hk1 hm1.df) fun st2 hpc2 hsp2 hq => ?_
  have hdi1 : (reg st1.data .rdi).toNat = 64 := by rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi0]; rfl
  obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs hsp1 hk1 hf1 hq
  rw [hdi1] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 32 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 16 ≤ p.1 ∧ p.1 ≤ 32 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
  have hsp2' : rspOf st2.data = R 32 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hbx2 : reg st2.data .rbx = outOf m := (hsv.1 .rbx rfl).trans (hm1.regs .rbx _ hbx0)
  have h142 : reg st2.data .r14 = srcOf m := (hsv.1 .r14 rfl).trans (hm1.regs .r14 _ h140)
  have oW := hpre.oW
  have sW := hpre.sW
  have os := hpre.os
  have o0 := hpre.oNw
  have s0 := hpre.sNw
  unfold Apart at oW sW
  unfold NoWrap at o0 s0
  have aRo : Apart (R 32 m) 40 (outOf m) 24 := by unfold Apart; omega
  have aRs : Apart (R 32 m) 40 (srcOf m) 64 := by unfold Apart; omega
  have aRp : Apart (R 32 m) 40 (reg st2.data .rax) 64 :=
    (AllocZeroed.fresh_apart hF (by decide) hRm (by decide) hRn).symm
  have aop : Apart (outOf m) 24 (reg st2.data .rax) 64 :=
    (AllocZeroed.fresh_apart hF (by decide) hpre.oMap (by decide) hpre.oNw).symm
  have asp : Apart (srcOf m) 64 (reg st2.data .rax) 64 :=
    (AllocZeroed.fresh_apart hF (by decide) hpre.sMap (by decide) hpre.sNw).symm
  have hRm2 : Mapped st2.data.dmem (R 32 m) 40 := hRm.of_kept hk2
  have hom2 := hpre.oMap.of_kept hk2
  have hsm2 := hpre.sMap.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 32 m, 40), (outOf m, 24), (srcOf m, 64), (reg st2.data .rax, 64)]
    (fun _ => 0) 0
  have hwfB : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hom2, hpre.oNw⟩, ⟨hsm2, hpre.sNw⟩, ⟨hF.2.2.1, hF.1⟩, trivial⟩
    (by
      show List.Pairwise _ [(R 32 m, 40), (outOf m, 24), (srcOf m, 64), (reg st2.data .rax, 64)]
      pairwise_apart)
  have hmB : Match EB SB st2.data := match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2.trans (ptr0 rfl).symm, h142.trans (ptr0 rfl).symm, (ptr0 rfl).symm,
      trivial⟩ trivial trivial trivial
  have hp3 : (Sym.ptr 3 0).eval EB = reg st2.data .rax := ptr0 rfl
  ok_split wB_ok with hspB hpopB hwo0 hwo8 hwo16 hcpy hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  · -- `malloc` returned null: excluded.
    exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.ptr 3 0).eval EB) ((Sym.ptr 3 0).eval EB))
      (BitVec.ofNat 64 0) = true := hc.1
    rw [hp3] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hp0 h
  have hfB : SameOutside st2.data.dmem st3.data.dmem
      (fun q => InRange (outOf m) 24 q ∨ InRange (reg st2.data .rax) 64 q) :=
    (hm3.sameOutside_within hwfB hwwB).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff hF.1).mpr ⟨by omega, by omega⟩)
  have hWB : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wB.S1.mem 1 o 8).eval EB := fun o ho => hm3.word hwfB (r := 1) (sz := 24) (by rw [hrB]; rfl) rfl ho
  have hb8 : blk m st3.data = reg st2.data .rax := by unfold blk; rw [hWB 8 (by decide), hwo8]; exact hp3
  have hb0 : word st3.data.dmem (outOf m) = BitVec.ofNat 64 4 := by
    have h := hWB 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, hwo0]
    rfl
  have hb16 : word st3.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 4 := by
    rw [hWB 16 (by decide), hwo16]
    rfl
  have hcp : ∀ i < 64, st3.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
      m.dmem.get? (srcOf m + BitVec.ofNat 64 i) := by
    intro i hi
    have h := hm3.copy hcpy rfl (by decide) rfl hi
    simp only [Nat.zero_add] at h
    have e2 : st2.data.dmem.get? (srcOf m + BitVec.ofNat 64 i) = m.dmem.get? (srcOf m + BitVec.ofNat 64 i) :=
      hfr _ fun hx => by
        rcases hx with hx | hx | hx
        · exact RustAlloc.not_fresh hF (hpre.sMap i hi) hx
        · exact not_inRange_of_apart hpre.sG hpre.sNw base_nw hi hx
        · exact not_inRange_of_apart (hpre.sW.mono (Nat.le_refl _) (by omega)) hpre.sNw (hs.wNw.mono (by omega)) hi
            hx
    rw [h]
    show some ((st2.data.dmem.get? (srcOf m + BitVec.ofNat 64 i)).getD 0) = _
    rw [e2]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hpre.sMap i hi)
    rw [hx]
    rfl
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfB fun i hi hx =>
    hx.elim (fun h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h)
      fun h => not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi h
  refine ⟨exit_ret (r := 0) rfl hRm2 (o := 32) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspB (k := 40) (by rw [← r_add 32 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post
  rw [hb8]
  refine ⟨hb0, hb16, hp0, h16, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm3.kept hwfB), hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq),
        hadd.3⟩, hcp, (hfr.trans hfB).mono fun q hq => ?_,
    exit_saved hm3 rfl hRm2 hpopB (fun p hp => ?_) (fun q hq hn => ?_), hk2.trans (hm3.kept hwfB),
    hm3.df.trans hcf2.df⟩
  · rcases hq with (hq | hq | hq) | (hq | hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · exact .inl hq
    · exact .inr (.inl hq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
  · have hk : ∀ r ∈ kept4, reg st2.data r = reg m r := fun r hr => (hsv.1 r (by
      simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr)))
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact hk _ (by simp [kept4])
    · exact hk _ (by simp [kept4])
    · exact hk _ (by simp [kept4])
    · exact absurd (by simp) hn
    · exact hk _ (by simp [kept4])

end

end

end X86.Pilot.ClaimCells
