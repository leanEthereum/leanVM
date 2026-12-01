module

public import X86.Pilot.TableBlocksStepS
public meta import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Sym

/-!
# `cpu::layout::table_blocks`: the entry

`w0`: the frame set up; no flushes: the return (no buffer) or the tail call to `free` (`postC_ret`, `postC_free`), the
drop of the remaining flushes unreachable (the flushes' end is their pointer); else the outer head of flush 0, `out`
as at the entry (`heap0`).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Pilot.TableBlocksWalks X86.Code.F.Layout_table_blocks_c7ee1e7c

@[expose] public section

theorem g224 (m : MachineData) : G m + BitVec.ofNat 64 224 = rspOf m + 8#64 := by
  unfold G
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]
  omega

section
variable [XHostV]

/-- The test of `flushes`' length against zero. -/
theorem fn_cmp {E : Env} {n : Nat} (h : E.load 1 16 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = true ↔ n = 0 := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 16 8) (E.load 1 16 8)) (BitVec.ofNat 64 0) = true ↔ _
  rw [h, eqN, decide_eq_true_iff]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- The test of a header word against zero. -/
theorem w0_cmp {E : Env} {o n : Nat} (h : E.load 1 o 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.load 1 o 8) (.lit 0)).eval E = true ↔ n = 0 := by
  show CmpOp.apply .eq .W64 (E.load 1 o 8) (BitVec.ofNat 64 0) = true ↔ _
  rw [h, eqN, decide_eq_true_iff]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- The flushes' end, `ptr + 24 len`. -/
theorem end_eval {E : Env} {p : BitVec 64} {n : Nat} (h8 : E.load 1 8 8 = p)
    (h16 : E.load 1 16 8 = BitVec.ofNat 64 n) : endS.eval E = p + BitVec.ofNat 64 (24 * n) := by
  show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 1 16 8)
    (BinOp.apply .mul .W64 (E.load 1 16 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [h8, h16, mulN, addN, mulN, show (n + n * 2) * 8 = 24 * n by omega]
  simp only [BinOp.apply, low_W64, ext_W64]

end

variable [AllocModel] [XHostV]

/-- **The heap at the entry**: no flush pushed. -/
theorem heap0 {D : Nat} {m : MachineData} (hpre : Pre D m) (ps : Nat → BitVec 64) :
    HeapP D m m.dmem ps 0 (fun _ => False) where
  vec := hpre.vec
  len := rfl
  el := by
    rw [List.range_zero, List.map_nil, List.append_nil]
    rfl
  pads := ⟨fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  padB := fun k hk => absurd hk (Nat.not_lt_zero _)
  newB := fun b hb hn => by
    have hc : capAt m.dmem (outOf m) ≠ 0 := by intro h0; rw [h0] at hb; omega
    have hb' : blkM m = capAt m.dmem (outOf m) * 80 := by unfold blkM blkAt; simp [hc]
    rw [hb'] at hn
    exact absurd (inRange_add (hpre.vec.own hc).2.2.2.1 hb) hn
  live := fun _ _ _ => rfl
  fr := fun _ _ => rfl
  ko := fun _ _ h => h

/-- **The entry**: no flushes, the return or the tail call to `free`; else the outer head of flush 0. -/
theorem step0 {D k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre D m) (ps : Nat → BitVec 64) :
    Eventually (stepX) (fun st' => HeadC D k m ps 0 st' ∨ RetC D m st') ⟨m, Host.addrOf k⟩ := by
  obtain ⟨gx, gg, glo, gtop, -, -, gal⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  obtain ⟨hGm, hGn⟩ := frame_ok hpre
  have hGn' := hGn
  unfold NoWrap at hGn'
  have hN := hpre.hNw
  have hW := hpre.hW
  unfold NoWrap at hN
  unfold Apart at hW
  have hfo := hpre.fcapOk
  have hfl := hpre.fle
  let E := Env.ofMachine m [(G m, 232), (flp m, 24)] (fun _ => 0) (Host.addrOf (k + 122)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hGm, hGn⟩, ⟨hpre.hMap, hpre.hNw⟩] [hGn', gx, gg, glo, gtop, h216, hN, hW]
  have h224 : E.load 0 224 8 = flp m := (load_eq (r := 0) rfl hGm (by decide)).trans (by rw [g224]; rfl)
  have hl0 : E.load 1 0 8 = BitVec.ofNat 64 (fcap m) := by
    rw [load_eq (r := 1) rfl hpre.hMap (by decide), add_ofNat_zero]
    unfold fcap
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl8 : E.load 1 8 8 = fptr m := load_eq (r := 1) rfl hpre.hMap (by decide)
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 (fn m) := by
    rw [load_eq (r := 1) rfl hpre.hMap (by decide)]
    unfold fn
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hfcap := w0_cmp hl0 (by omega)
  have hfn := fn_cmp hl16 (by omega)
  have hm : Match E S0 m := by
    match_with using [S0] [(g216 m).symm] [gg, gal, glo]
  have hpc0 : (⟨m, Host.addrOf k⟩ : MachineState).pc = Host.addrOf (k + 0) := rfl
  have hR0 : WordsAt m.dmem (G m) [(216, word m.dmem (rspOf m)), (224, flp m)] :=
    wordsAt_cons (by rw [g216]) (wordsAt_cons (by rw [g224]; rfl) (wordsAt_nil _ _))
  have hX : ∀ (lim : List (Nat × Nat × Nat)), lim.all (fun q => decide (0 ≤ q.2.1) && decide (q.2.2 ≤ 216)) = true →
      ∀ q, (∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) → InRange (X D m) (xlo D) q :=
    fun lim hl q hq => by
      have h := inLim hl hq
      exact inXG hpre (by omega) (by omega)
  have hret : ∀ d : DataMem, WordsAt d (G m) [(216, word m.dmem (rspOf m)), (224, flp m)] →
      word d (rspOf m) = word m.dmem (rspOf m) := fun d h => by
    have := h (216, word m.dmem (rspOf m)) (by simp)
    rwa [g216 m] at this
  ok_split w0_ok with he0 hsp0 hcs0 hww0 hrg0 he1 hsp1 hcs1 hdi1 hww1 hrg1 he3 hk3 hax3 hbp3 hsp3 h963 h803 h883
    hww3 hrg3
  have hend : BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 1 16 8)
      (BinOp.apply .mul .W64 (E.load 1 16 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = fend m := end_eval hl8 hl16
  walk_open hp w0 hwf hpc0 hm [hend] [] as st1 hm1 hc1 hpc1
  · -- no flushes, no buffer: the return
    have hf0 : fcap m = 0 := hfcap.mp hc1.1
    have hz : fn m = 0 := hfn.mp hc1.2.2.1
    have hk := hm1.kept hwf
    have hh := (heap0 hpre ps).keepW hpre ((frR hm1 hwf hww0 (r := 0) rfl (by decide)).mono (hX _ (by decide))) hk
    rw [← hz] at hh
    refine .done _ (.inr ⟨exit_ret (r := 0) rfl hGm (o := 216) (by decide) (by rw [g216]) hpc1,
      exit_rsp hm1 (r := 0) rfl hsp0 (g224 m), postC_ret hpre hh (fun q _ hq => hk q hq)
        (fun r hr => reg_cs hm1 hcs0 hr) hm1.df hf0⟩)
  · -- no flushes: `free` of the buffer
    have hc : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval E = false := hc1.1
    have hf0 : fcap m ≠ 0 := fun h => by
      rw [hfcap.mpr h] at hc
      exact absurd hc (by decide)
    have hz : fn m = 0 := hfn.mp hc1.2.2.1
    have hk := hm1.kept hwf
    have hh := (heap0 hpre ps).keepW hpre ((frR hm1 hwf hww1 (r := 0) rfl (by decide)).mono (hX _ (by decide))) hk
    rw [← hz] at hh
    have hrt := hret _ (WordsAt.walk1 hR0 hm1 hwf hww1 (r := 0) rfl (by simp [wordsAvoid]) (by decide))
    have hrsp : rspOf st1.data = rspOf m := (reg_of hm1 hsp1).trans ((eval_ptr rfl 216).trans (g216 m))
    have hdi : reg st1.data .rdi = fptr m := (reg_of hm1 hdi1).trans hl8
    have hpc' : st1.pc = Labels.label "free" := hpc1
    rcases st1 with ⟨d1, pc1⟩
    dsimp only at hpc'
    subst hpc'
    exact Eventually.mono (postC_free hfree hpre hh (fun q _ hq => hk q hq) (fun r hr => reg_cs hm1 hcs1 hr)
      hm1.df hrt hf0 hrsp hdi) fun _ h => .inr h
  · -- the drop of the remaining flushes: unreachable
    have hz : fn m = 0 := hfn.mp hc1.2.1
    have hc : (SBool.cmp .eq .W64 endS (.load 1 8 8)).eval E = false := hc1.1
    have he : (SBool.cmp .eq .W64 endS (.load 1 8 8)).eval E = true := by
      show CmpOp.apply .eq .W64 (endS.eval E) (E.load 1 8 8) = true
      rw [end_eval hl8 hl16, hz, hl8, eqN, Nat.mul_zero, add_ofNat_zero]
      simp
    rw [he] at hc
    exact absurd hc (by decide)
  · -- the outer head of flush 0
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = false := hc1.1
    have hz : fn m ≠ 0 := fun h => by
      rw [hfn.mpr h] at hc
      exact absurd hc (by decide)
    have hk := hm1.kept hwf
    have hh := (heap0 hpre ps).keepW hpre ((frR hm1 hwf hww3 (r := 0) rfl (by decide)).mono (hX _ (by decide))) hk
    have hR := WordsAt.walk1 hR0 hm1 hwf hww3 (r := 0) rfl (by simp [wordsAvoid]) (by decide)
    have hW3 : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w0.S3.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 232) (by rw [hrg3]; rfl) rfl ho
    simp only [entW, Bool.and_eq_true, beq_iff_eq] at he3
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e16, e24⟩, e72⟩, e32⟩, e104⟩, e112⟩, e168⟩, e176⟩, e184⟩, e192⟩, e200⟩, e208⟩ := he3
    have hws : WordsAt st1.data.dmem (G m) (ws m) := by
      intro p hp
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl
      · exact (hW3 16 (by decide)).trans (by rw [e16]; exact hl8)
      · exact (hW3 24 (by decide)).trans (by rw [e24]; exact end_eval hl8 hl16)
      · exact (hW3 32 (by decide)).trans (by rw [e32]; rfl)
      · exact (hW3 72 (by decide)).trans (by
          rw [e72]
          show E.load 1 0 8 = _
          rw [load_eq (r := 1) rfl hpre.hMap (by decide), add_ofNat_zero])
      · exact (hW3 80 (by decide)).trans (by rw [h803]; rfl)
      · exact (hW3 88 (by decide)).trans (by rw [h883]; rfl)
      · exact (hW3 96 (by decide)).trans (by rw [h963]; rfl)
      · exact (hW3 104 (by decide)).trans (by rw [e104]; rfl)
      · exact (hW3 112 (by decide)).trans (by rw [e112]; rfl)
      · exact (hW3 168 (by decide)).trans (by rw [e168]; rfl)
      · exact (hW3 176 (by decide)).trans (by rw [e176]; rfl)
      · exact (hW3 184 (by decide)).trans (by rw [e184]; rfl)
      · exact (hW3 192 (by decide)).trans (by rw [e192]; rfl)
      · exact (hW3 200 (by decide)).trans (by rw [e200]; rfl)
      · exact (hW3 208 (by decide)).trans (by rw [e208]; rfl)
      · exact hR (216, word m.dmem (rspOf m)) (by simp)
      · exact hR (224, flp m) (by simp)
    refine .done _ (.inl ⟨hpc1, by omega, (reg_of hm1 hax3).trans (hl8.trans ?_), reg_of hm1 hbp3,
      (reg_of hm1 hsp3).trans (eval_ptr rfl 16), ⟨hws, hm1.df, fun q _ hq => hk q hq⟩, hh⟩)
    unfold hd
    rw [Nat.mul_zero, add_ofNat_zero]

end

end X86.Pilot.TableBlocks
