module

public import X86.Pilot.NC13Task
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the task range

From `block`'s return (38) to the first task's head (58), or, for an empty range, to the block's tail (`bstep`,
`wB`). The binary skips the loop when `bLo >= bHi` (`jae`), so a wrapped range is empty, as `blkMsg`'s.
-/

namespace X86.Pilot.NC13Steps3

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task

@[expose] public section

theorem shl6N (c : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * c) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

/-- Block `b`'s output as the binary forms it: `out + ((b + 2 b) << 6)`. -/
theorem outA_eval (o : BitVec 64) (b : Nat) :
    BinOp.apply .add .W64 o (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 b)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) =
      o + BitVec.ofNat 64 (192 * b) := by
  rw [mulN, addN, shl6N, show 64 * (b + b * 2) = 192 * b by omega]
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ofNat_succ (b : Nat) : BitVec.ofNat 64 b + 1 = BitVec.ofNat 64 (b + 1) := by
  rw [BitVec.ofNat_add]
  rfl

/-- A frame word read by a walk. -/
theorem ldG [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hR : R[0]? = some (G m, 2368)) (hmap : Mapped d.dmem (G m) 2368) {o : Nat} (ho : o + 8 ≤ 2368) :
    (Sym.load 0 o 8).eval (Env.ofMachine d R vars ret) = fwd m d.dmem o :=
  load_eq hR hmap ho

/-- Every range of `lim` lies in region 0, outside `[lo, hi)`. -/
def avOk (lim : List (Nat × Nat × Nat)) (lo hi : Nat) : Bool :=
  lim.all fun q => q.1 == 0 && (decide (q.2.2 ≤ lo) || decide (hi ≤ q.2.1))

/-- A frame word a walk does not write. -/
theorem walk_avoid [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hR : R[0]? = some (G m, 2368)) {lo hi : Nat} (hl : avOk lim lo hi = true) {o : Nat} (h1 : lo ≤ o)
    (h2 : o + 8 ≤ hi) (h3 : hi ≤ 2368) : fwd m st'.data.dmem o = fwd m d.dmem o := by
  have hnw : (G m).toNat + 2368 ≤ 2 ^ 64 := hwf.noWrap 0 _ _ hR
  have e : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  unfold fwd
  refine keepW (hm.sameOutside_within hwf hw) (by omega) fun q ⟨p, hp, b, sz, hb, g1, g2⟩ => ?_
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨hr, hq⟩ := hq
  rw [Env.ofMachine_regions, hr, hR, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [e]
  omega

section
variable [XHostV]

/-- **The task range**: the first task's head, or for an empty range the block's tail with the messages zero. -/
theorem bstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreX m) {b : Nat} (st : MachineState)
    (hA : At38 k m b st) :
    Eventually (stepX) (fun st' => AtT k m b st' ∨ At58 k m b (bLo m b) st') st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hB := hA.base
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨hmF, hnF, haF⟩ := envQ hP (q := (fP m, 16)) (by simp [env0])
  obtain ⟨hmQ, hnQ, haQ⟩ := envQ hP (q := (gP m, 40)) (by simp [env0])
  have aFQ : Apart (fP m) 16 (gP m) 40 := envAp hP (i := 4) (j := 5) (by decide) (by simp [env0])
  dsimp only at haF haQ
  unfold Apart at haF haQ
  have aF : Apart (G m) 2368 (fP m) 16 := by unfold Apart; omega
  have aQ : Apart (G m) 2368 (gP m) 40 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 2368), (fP m, 16), (gP m, 40)] (fun _ => 0) (Host.addrOf (k + 383)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF.of_kept hk, hnF⟩, ⟨hmQ.of_kept hk, hnQ⟩, trivial⟩
    (by simp [E, aF, aQ, aFQ])
  have hgw : word st.data.dmem (fP m + BitVec.ofNat 64 8) = gP m :=
    envKeep hP hA.blk.frame (q := (fP m, 16)) (by simp [env0]) (o := 8) (by simp)
  have hm : Match E SB st.data := by
    have h0 : Match E (init [2368, 16, 40] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl hB.cst.c96
    · exact alias_ld (r0 := 1) (r := 2) rfl (hmF.of_kept hk) (by decide) rfl hgw
  ok_split wB_ok with s0kp s0bx s0dx s0si s0di s0sp s014 s015 s0ret s0152 s0ww s0rg s1kp s1ax s1bx s1cx s1sp
    s1184 s1200 s1192 s1208 s1216 s1168 s1144 s1152 s1ww s1rg
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (bLo m b) := hA.rax.trans (toN _)
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (bHi m b) := by
    rw [hA.rdx, ofNat_succ]
    exact toN _
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E = c →
      (c = true ↔ bHi m b ≤ bLo m b) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .ult .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rdx)) = true ↔ _
    rw [hA.rax, hA.rdx, ofNat_succ, ultN]
    show (!decide (bLo m b < bHi m b)) = true ↔ _
    simp
  have hmsg : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      writesWithin S lim = true → avOk lim 224 2368 = true → ∀ t < 3, ∀ c < 4, ∀ w < 2,
      fwd m st1.data.dmem (512 + 64 * t + 16 * c + 8 * w) = 0 := by
    intro S st1 lim hm1 hww hav t ht c hc w hw
    rw [walk_avoid hm1 hwf hww rfl hav (by omega) (by omega) (by decide),
      show 512 + 64 * t + 16 * c + 8 * w = 512 + 8 * (8 * t + 2 * c + w) by omega]
    exact hA.msg _ (by omega)
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- No tasks: the block's tail.
    have hle : bHi m b ≤ bLo m b := (hcond _ hc.1).mp rfl
    obtain ⟨hcf1, hC1, hf1, hP1⟩ := walkG hpre rfl hm1 hwf s0ww (by decide) hB hA.blk
    refine .done _ (.inl ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24),
      (hm1.regs .rdi _ s0di).trans (eval_ptr rfl 1312), (hm1.regs .rsi _ s0si).trans (eval_ptr rfl 512),
      (hm1.regs .rdx _ s0dx).trans rfl, ?_, (keep_reg hm1 s0kp .rbp (by simp)).trans hB.rbp, ?_,
      (hm1.regs .r15 _ s015).trans (eval_ptr rfl 1312), hcf1, hC1, fun t ht c hc' w hw => ?_,
      ⟨hA.blk.ge, hA.blk.lt, hf1.mono fun q hq => .inl hq, hP1, fun task' t j h1 hg => absurd hg.2.2.1 (by omega)⟩⟩)
    · rw [hm1.regs .rbx _ s0bx]
      show BinOp.apply .add .W64 ((Sym.load 0 104 8).eval E) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
        ((Sym.load 0 136 8).eval E) (BinOp.apply .mul .W64 ((Sym.load 0 136 8).eval E) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 6)) = outA m b
      rw [ldG rfl hmG (by decide), ldG rfl hmG (by decide), hB.cst.c104, hA.w136, outA_eval]
      rfl
    · rw [hm1.regs .r14 _ s014]
      show BinOp.apply .add .W64 ((Sym.load 0 136 8).eval E) (BitVec.ofNat 64 1) = _
      rw [ldG rfl hmG (by decide), hA.w136, addN]
    · rw [hmsg _ st1 _ hm1 s0ww (by decide) t ht c hc' w hw]
      simp only [blkMsg, Nat.sub_eq_zero_of_le hle, List.range'_zero, List.foldl_nil]
  · -- The first task's head.
    have hlt : bLo m b < bHi m b := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hcf1, hC1, hf1, hP1⟩ := walkG hpre rfl hm1 hwf s1ww (by decide) hB hA.blk
    have hw : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [s1rg]; rfl) rfl ho
    have hq : ∀ o, o + 8 ≤ 40 → (Sym.load 2 o 8).eval E = gw m o := fun o ho =>
      (load_eq (r := 2) rfl (hmQ.of_kept hk) ho).trans
        (envKeep hP hA.blk.frame (q := (gP m, 40)) (by simp [env0]) (o := o) ho)
    refine .done _ (.inr ⟨hpc1, (hm1.regs .rbx _ s1bx).trans hrax, Nat.le_refl _, hlt,
      ⟨(hm1.regs .rsp _ s1sp).trans (eval_ptr rfl 32), (keep_reg hm1 s1kp .rbp (by simp)).trans hB.rbp, hcf1, hC1⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun t ht c hc' w hw => ?_,
      ⟨hA.blk.ge, hA.blk.lt, hf1.mono fun q hq => .inl hq, hP1, fun task' t j h1 hg => absurd hg.2.2.1 (by omega)⟩⟩)
    · rw [walk_avoid hm1 hwf s1ww rfl (lo := 136) (hi := 144) (by decide) (Nat.le_refl _) (by decide) (by decide)]
      exact hA.w136
    · refine (hw 144 (by decide)).trans ?_
      rw [s1144]
      exact (load_eq (r := 1) rfl (hmF.of_kept hk) (by simp)).trans
        (envKeep hP hA.blk.frame (q := (fP m, 16)) (by simp [env0]) (o := 0) (by simp))
    · refine (hw 152 (by decide)).trans ?_
      rw [s1152]
      exact hrdx
    · refine (hw 168 (by decide)).trans ?_
      rw [s1168]
      exact hq 0 (by decide)
    · refine (hw 184 (by decide)).trans ?_
      rw [s1184]
      show BinOp.apply .add .W64 ((Sym.load 2 24 8).eval E) (BitVec.ofNat 64 32) = _
      rw [hq 24 (by decide)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · refine (hw 192 (by decide)).trans ?_
      rw [s1192]
      exact hq 32 (by decide)
    · refine (hw 200 (by decide)).trans ?_
      rw [s1200]
      exact hq 24 (by decide)
    · refine (hw 208 (by decide)).trans ?_
      rw [s1208]
      exact hq 16 (by decide)
    · refine (hw 216 (by decide)).trans ?_
      rw [s1216]
      exact hq 8 (by decide)
    · rw [hmsg _ st1 _ hm1 s1ww (by decide) t ht c hc' w hw, msgTo_lo]

end

end

end X86.Pilot.NC13Steps3
