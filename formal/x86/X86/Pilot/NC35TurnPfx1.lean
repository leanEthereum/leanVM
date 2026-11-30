module

public import X86.Pilot.NC35TurnKit
import all X86.Pilot.NC35TurnWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): `feed`'s equality with `last`

From the block built (234): without a block fed (`last` is `None`) to `end_run` (251, `N251`); else the equality loop
(238, `L238`) over `last`'s and `words`' words, to `end_run` at the first difference or, all equal, to `feed`'s
prefix done (262) with the flag at 44 set (`eqLoop`).
-/

namespace X86.Pilot.NC35TurnPfx1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks

@[expose] public section

/-! ## The model -/

section
variable [XHost]

/-- After a block, `last` is `Some`. -/
theorem psAt_some {m : MachineData} {t : Nat} (n : Nat) : ((psAt m t (n + 1)).last).isSome = true := by
  show ((psAt m t n).feed m t (bS m t + n) (blk m t (bS m t + n))).last.isSome = true
  cases hs : (psAt m t n).same (blk m t (bS m t + n))
  · simp only [PSt.feed, hs, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
  · simp only [PSt.feed, hs, ↓reduceIte]
    unfold PSt.same at hs
    cases hl : (psAt m t n).last
    · rw [hl] at hs; cases hs
    · rfl

theorem st0_some {m : MachineData} {t h : Nat} (hb : bS m t < h) : ∃ l, (st0 m t h).last = some l := by
  unfold st0
  rw [show h - bS m t = (h - bS m t - 1) + 1 by omega]
  exact Option.isSome_iff_exists.mp (psAt_some _)

theorem sm_false0 {m : MachineData} {t h : Nat} (hlo : bS m t ≤ h) (hb : ¬bS m t < h) : sm m t h = false := by
  unfold sm st0
  rw [show h - bS m t = 0 by omega]
  rfl

theorem sm_eq {m : MachineData} {t h : Nat} {l : Nat → BitVec 64} (hl : (st0 m t h).last = some l) :
    sm m t h = (List.range 64).all fun x => l x == blk m t h x := by
  unfold sm PSt.same
  rw [hl]

/-- With the block equal to `last`, the prefix leaves the state. -/
theorem pq0_sm {m : MachineData} {t h : Nat} (hs : sm m t h = true) : pq m t h 0 = st0 m t h := by
  unfold pq qP st1
  simp only [hs, ↓reduceIte, List.range_zero, List.foldl_nil]

end

/-- `movl %ecx, 44(%rsp)` after `movb $1, %cl`: the low byte one. -/
theorem f44_byte [Labels] (E : Env) (s : Sym) :
    byteOf ((Sym.un .trunc .W32 (.bin .merge .W8 s (.lit 1))).eval E) 0 = 1 := by
  have h := Gf2.low8_replaceLow (s.eval E) (low .W8 (BitVec.ofNat 64 1))
  have h' := congrArg BitVec.toNat h
  simp only [low, Width.bits, BitVec.toNat_setWidth] at h'
  simp only [Sym.eval, UnOp.apply, BinOp.apply, byteOf, low, ext, Width.bits, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have h1 : (1#64).toNat % 2 ^ 8 = 1 := rfl
  rw [h1] at h'
  show _ = 1
  omega

/-! ## The cuts -/

section
variable [XHost] [AllocModel]

/-- **The equality loop's head** (238) at word `c`: a block was fed, the words below `c` equal. -/
structure L238 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 238)
  tk : Tk m t h d0 A st
  fed : bS m t < h
  lt : c < 64
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 c
  w168 : fwd m st.data.dmem 168 = 1
  wd : ∀ x < 64, fwd m st.data.dmem (1184 + 8 * x) = blk m t h x
  ps : PsMem m t st.data.dmem A (st0 m t h)
  last : ∀ l, (st0 m t h).last = some l → ∀ x < 64, fwd m st.data.dmem (600 + 8 * x) = l x
  eq : ∀ x < c, fwd m st.data.dmem (600 + 8 * x) = fwd m st.data.dmem (1184 + 8 * x)

/-- **`end_run` ahead** (251): the block differs from `last`. -/
structure N251 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 251)
  tk : Tk m t h d0 A st
  nsm : sm m t h = false
  wd : ∀ x < 64, fwd m st.data.dmem (1184 + 8 * x) = blk m t h x
  ps : PsMem m t st.data.dmem A (st0 m t h)

/-- **From the block built.** -/
theorem step234 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem}
    {A : Alc} (st : MachineState) (hA : B234 k m t h d0 A st) :
    Eventually (stepX) (fun st' => L238 k m t h d0 A 0 st' ∨ N251 k m t h d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hT := hA.tk
  have hB := hT.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hcnd : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.load 0 288 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      !decide (bS m t < h) := by
    rw [load_eqN (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 288 = G m + BitVec.ofNat 64 256 from
      f_g m 256, hA.w256]
    by_cases hb : bS m t < h <;> simp only [hb, ↓reduceIte, decide_true, decide_false] <;> decide
  ok_split w234_ok with asp akp aww bcx bsp bkp bww
  walk_open hp w234 hwf hA.pc hm [hcnd] [] as st1 hm1 hc1 hpc1
  all_goals have hk1 := hm1.kept hwf
  · have hb : ¬bS m t < h := by leaf_only hc1 [hcnd] []
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
    refine .done _ (.inr ⟨hpc1, tk_stk hpre hT hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim)
      (by decide +kernel) hk1 hm1.df ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 akp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 akp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 akp (q := .r12) (.tail _ (.head _))).trans hT.r12) (fun q h => (hX q h).elim),
      sm_false0 hT.lo hb, fun x hx => ?_, ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hA.ps⟩)
    rw [fwd_keep hpre hf1 (lo := 1184) (hi := 1696) (by decide) (fun q h => (hX q h).elim) (by omega_only [])
      (by omega_only [hx])]
    exact hA.wd x hx
  · have hb : bS m t < h := by leaf_only hc1 [hcnd] []
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
    have kp : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide) (fun q h => (hX q h).elim) (Nat.zero_le _) ho
    refine .done _ (.inl ⟨hpc1, tk_stk hpre hT hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim)
      (by decide +kernel) hk1 hm1.df ((reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 bkp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 bkp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 bkp (q := .r12) (.tail _ (.head _))).trans hT.r12) (fun q h => (hX q h).elim),
      hb, by decide, by rw [reg_of hm1 bcx]; rfl, ?_, fun x hx => ?_,
      ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hA.ps, fun l hl x hx => ?_,
      fun x hx => absurd hx (Nat.not_lt_zero _)⟩)
    · rw [kp 168 (by decide), hA.w168]; simp only [hb, ↓reduceIte]; rfl
    · rw [kp _ (by omega_only [hx])]; exact hA.wd x hx
    · rw [kp _ (by omega_only [hx])]; exact hA.last l hl x hx

end

end

end X86.Pilot.NC35TurnPfx1
