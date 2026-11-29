module

public import X86.Pilot.TransformCacheLoop
public import X86.Cfg.Rec

/-!
# Pilot: `AdditiveNttF64::transform_in_cache`, a recursive function

`transform_in_cache(block, num_ntts, layer, index)` (`crates/stable_prover/pcs/src/ntt.rs`) calls itself on the top
half; the compiler turned the call on the bottom half into the loop at directive 16. The contract (`spec`) follows by
`Spec.rec_placed` on the depth `rOf`: the recursive call's contract is the one being proved, at a smaller depth
(`callRec`). The model is `tic`, the Rust's recursion on a block of `num_ntts * 2^r` words.
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache

@[expose] public section

section
variable [Host]

/-- **The entry**: the return if the block is `num_ntts` words (`r = 0`), else turn 0's head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨
      Head k m 0 (idxOf m) (fun i => word m.dmem (blkAt m i)) st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hkm, hkn⟩ := frame_ok hpre (Kept.refl _)
  have hlen := hpre.lenLt
  have nn1 := hpre.nn1
  have k0 := hpre.kNw
  have b0 := hpre.bNw
  have bk := hpre.bk
  unfold NoWrap at k0 b0
  unfold Apart at bk
  have hBm : (Bm m).toNat = (F m).toNat + 80 * rOf m := by unfold Bm; exact toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine m [(Bm m, 96)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hkn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 88).trans (fk m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp0 hcs0 hm0 hbx1 hbp1 hsp1 h131 h141 h151 hw24 hw40 hw48 hw56 hw64 hw72 hw80 hw88 hww1 hr1
  have hc : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rcx) (.reg .rdx))).eval E = b →
      (b = true ↔ lenOf m ≤ nnOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hr0 : rOf m = 0 ↔ lenOf m ≤ nnOf m := by
    have hs := hpre.shape
    constructor
    · intro h; rw [hs, h]; simp
    · intro h
      refine (Nat.eq_zero_or_pos _).resolve_right fun hpos => ?_
      have := lt_mul_pow nn1 hpos
      omega
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hcs, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hcs, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- `r = 0`: nothing to do.
    have h0 := hr0.mpr ((hc _ hcs.1).mp rfl)
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨exit_ret (r := 0) rfl hkm (o := 88) (by decide) (by rw [fk]) hpc',
      exit_rsp hm' rfl hsp0 (k := 96) (by rw [← fk m, BitVec.add_assoc]; rfl), fun i hi => ?_,
      SameOutside.of_eq hd _, hm'.calleeSaved hcs0, hd ▸ Kept.refl _, hm'.df⟩
    rw [hd]
    unfold T
    rw [h0]
    rfl
  · -- `r ≥ 1`: turn 0.
    have hlt : 0 < rOf m := by
      refine Nat.pos_of_ne_zero fun h => ?_
      have := (hc _ hcs.1)
      simp only [Bool.false_eq_true, false_iff] at this
      exact this (hr0.mp h)
    have ⟨hn1, hn2, hn3⟩ := turn_nat hpre hlt
    have ho0 := oJ_zero hpre
    have hW : ∀ o, o + 8 ≤ 96 → word st'.data.dmem (Bm m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 96) (by rw [hr1]; rfl) rfl ho
    have hf : SameOutside m.dmem st'.data.dmem (InRange (Bm m + BitVec.ofNat 64 24) 64) :=
      hm'.sameOutside_range hwf hww1 (r := 0) (sz := 96) (lo := 24) (hi := 88) rfl (hkn.mono (by omega))
        (by decide)
    have hcf : CallFrame m (Bm m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hW 24 (by decide)).trans (by rw [hw24]; rfl)
      · exact (hW 40 (by decide)).trans (by rw [hw40]; rfl)
      · exact (hW 48 (by decide)).trans (by rw [hw48]; rfl)
      · exact (hW 56 (by decide)).trans (by rw [hw56]; rfl)
      · exact (hW 64 (by decide)).trans (by rw [hw64]; rfl)
      · exact (hW 72 (by decide)).trans (by rw [hw72]; rfl)
      · exact (hW 80 (by decide)).trans (by rw [hw80]; rfl)
      · refine (hW 88 (by decide)).trans ?_
        rw [hw88]
        show E.load 0 88 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hkm (by decide), fk]
    have hwb : ∀ i < lenOf m, word st'.data.dmem (blkAt m i) = word m.dmem (blkAt m i) :=
      fun i hi => hf.word (blk_notIn hpre hi (by omega))
    refine ⟨hpc', hlt, hm'.regs .rbx _ hbx1, ?_, ?_, ?_, hm'.regs .r15 _ h151,
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 16), hcf, fun i hi => by rw [ho0] at hi; omega,
      fun i hi => ?_, fun i hi => ?_, hf.mono fun p h => frame_Xm hpre (by omega) (by omega) h⟩
    · rw [hm'.regs .r13 _ h131, ← hn1, Nat.sub_zero, ← hpre.shape]
      show m.regs.get64 .rdx = _
      unfold lenOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [hm'.regs .rbp _ hbp1, ho0]
      show m.regs.get64 .rsi = blkOf m + BitVec.ofNat 64 (8 * 0)
      rw [Nat.mul_zero, BitVec.add_zero]; rfl
    · rw [hm'.regs .r14 _ h141, Nat.add_zero]
      show m.regs.get64 .r8 = _
      unfold layOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [ho0, Nat.zero_add, hwb i (by omega)]
    · rw [ho0, Nat.zero_add, Nat.sub_zero, Nat.add_zero]
      rfl

/-- **The contract**: placed anywhere, given `twiddle`'s and `butterfly`'s, `transform_in_cache` leaves the block as
`tic` computes it. -/
theorem spec {k : Nat} (hp : Placed code k) (htw : Spec (Labels.label twL) Twiddle.Pre Twiddle.Post)
    (hbf : Spec (Labels.label bfL) NttButterfly.Pre NttButterfly.Post) : Spec (Host.addrOf k) Pre Post := by
  refine Spec.rec_placed hp entry_at rOf fun n hself m ⟨hpre, hn⟩ => ?_
  subst hn
  show Eventually (step1 Host.exe) (Ret m) ⟨m, Host.addrOf k⟩
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun r => .done _ r) fun hH => ?_
  exact Sym.loop (Q := Ret m) (fun n st => ∃ j x c, n = rOf m - j ∧ Head k m j x c st)
    (fun _ st ⟨j, x, c, hn, hH⟩ => Eventually.mono (Eventually.bind (callTw hp htw hpre st hH) fun st1 h1 =>
      Eventually.bind (callBf hp hbf hpre st1 h1) fun st2 h2 =>
        Eventually.bind (callRec hp hpre hself st2 h2) fun st3 h3 => loopStep hp hpre st3 h3) fun st' h =>
          h.elim .inl fun hH' => .inr ⟨rOf m - (j + 1), by have := hH.lt; omega, j + 1, _, _, rfl, hH'⟩)
    ⟨0, _, _, rfl, hH⟩

end

end

end X86.Pilot.TransformCache
