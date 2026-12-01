module

public import X86.Pilot.RVKcLvDefs
public import X86.Pilot.RVKcEntry
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym

/-!
# `keccak::replay_keccak` with the registry kept: the entry

`entryLv`: `RVKc.entry` carrying `Lv`. The entry's walks write the frame below the return address (`B80_W`), and
`grind_check` the transcript and the stack (`lvGrind`).
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.RVKcWalks X86.Code.F.Keccak_replay_keccak_72c08093
open X86.Pilot.ReplaySc (nin0)
open X86.Pilot.RVKcLv

@[expose] public section

variable [AllocModel] [XHostV]

/-- The entry's first walk writes the frame below the return address. -/
theorem B32_W {m : MachineData} (hpre : Pre m) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 32) (80 - 32) q) : InRange (W m) (stack + 1208) q := by
  refine B80_W hpre ?_
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW])] at h
  have := q.isLt
  omega_only [h, hB, h0, this]

/-- **The entry**, the registry carried: the shape's error returned, or back from `grind_check` at 43. -/
theorem entryLv {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    {m : MachineData} (hpre : Pre m) :
    Eventually stepX (fun st => RetLv m st ∨ ((ShOk m ∧ Back k m 43 (grindCheck (zOf m) (gb0 m) (x0 m))
      (hd1 (pOf m) (sbOf m) (depOf m)) (RA m) (decide (gb0 m = 0)) st) ∧ Lv m st.data.dmem)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  have hwf : (E0 k m).WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (E0 k m) SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (B_ret m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with sax ssp scs sww srg dax ddx d15 ddv
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨_, hc', _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- the shape's error
    have hbad : ¬ShOk m := by
      have h := hc'.1
      dsimp only at h
      rw [shape_eval, show (E0 k m).regs = m.regs.get64 from rfl] at h
      exact of_decide_eq_true ((shape_iff m).symm.trans h)
    have hf := hm'.sameOutside_range hwf sww (r := 0) (sz := 88) (lo := 32) (hi := 80) rfl (hBn.mono (by decide))
      (by decide)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (Lv.start m).same (lv_XS hpre hf fun q h =>
      xs_W (by omega) (B32_W hpre h))⟩
    · exact exit_ret (R := [(B m, 88)]) rfl hBm (o := 80) (by decide) (by rw [B_ret]) hpc'
    · exact exit_rsp hm' rfl ssp (k := 88) (B_ret8 m)
    · rw [run_bad hbad, show reg st'.data .rax = _ from reg_of hm' sax]; rfl
    · intro x hx
      rw [run_bad hbad] at hx
      cases hx
    · exact hf.mono fun q h => .inr (.inr (.inl (B32_W hpre h)))
    · exact hm'.calleeSaved scs
    · exact hm'.kept hwf
    · exact hm'.df
  · -- a zero depth
    exfalso
    have h := hc'.1
    dsimp only at h
    rw [dep_eval] at h
    exact hpre.dep (of_decide_eq_true h)
  · -- the `DIV`
    have hsh : ShOk m := by
      have h := hc1.2.1
      dsimp only at h
      rw [shape_eval, show (E0 k m).regs = m.regs.get64 from rfl, shape_iff] at h
      exact Classical.byContradiction fun hn => by simp [hn] at h
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .r15 :: code.drop 22).IsInfixAt Host.prog (k + 21) :=
      List.IsInfixAt.trans (show (divD .W64 .r15 :: code.drop 22).IsInfixAt code 21 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp ddv
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR ddx]; rfl
    · rw [get_low, show d1.regs.get64 .r15 = _ from reg_of hm1 d15, low_W64]
      exact hpre.dep
    have hst : (divState .W64 .r15 (leafState (run code jumps [21] 0 SE) 2 SE)).getD SE = S' := by
      rw [lE2, hS']
      rfl
    ok_split wD_ok with tdi tsi tsp tbx tbp t12 t13 t14 t15 tret tpu tww trg
    refine walk_then hp wD hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    have hf3 : SameOutside m.dmem st3.data.dmem (InRange (B m) 80) := by
      have h := hm3.sameOutside_range hwf tww (r := 0) (sz := 88) (lo := 0) (hi := 80) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk3 : Kept m.dmem st3.data.dmem := hm3.kept hwf
    have hM3 := Mem.walk hpre (mem0 hpre) hf3 (fun q h => B80_W hpre h) hk3
    have hg3 : X86.word st3.data.dmem (selfOf m) = 0 := by
      rw [hf3.word fun i hi h => nin0 (n := 360) hpre.sN (wNw hpre.stk) hpre.sW (by omega) (by omega)
        (B80_W hpre h)]
      exact hpre.ground
    have hwd : ∀ o, o + 8 ≤ 88 →
        X86.word st3.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wD.S0.mem 0 o 8).eval (E0 k m) :=
      fun o ho => hm3.word hwf (r := 0) (by rw [trg]; rfl) rfl ho
    have hpw : ∀ p ∈ pushes, X86.word st3.data.dmem (B m + BitVec.ofNat 64 p.2) = reg m p.1 := fun p hp => by
      have h := List.all_eq_true.mp tpu p hp
      simp only [beq_iff_eq] at h
      have hle : p.2 + 8 ≤ 88 := by
        simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hwd _ hle, h]
      rfl
    have hBn' := hBn
    unfold NoWrap at hBn'
    have hw3 : WordsAt st3.data.dmem (B m) (ws m) := by
      intro p hp
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpw (.rbx, 32) (by simp [pushes])
      · exact hpw (.r12, 40) (by simp [pushes])
      · exact hpw (.r13, 48) (by simp [pushes])
      · exact hpw (.r14, 56) (by simp [pushes])
      · exact hpw (.r15, 64) (by simp [pushes])
      · exact hpw (.rbp, 72) (by simp [pushes])
      · show X86.word st3.data.dmem (B m + BitVec.ofNat 64 80) = X86.word m.dmem (rspOf m)
        rw [hf3.word fun j hj h => ?_, B_ret]
        rw [inRange_iff (by omega_only [hBn']), BitVec.add_assoc, ← BitVec.ofNat_add,
          toNat_add_ofNat _ _ (by omega_only [hBn', hj])] at h
        omega_only [h]
    have hdi3 : reg st3.data .rdi = selfOf m := reg_of hm3 tdi
    have hsp3 : rspOf st3.data = B m := (reg_of hm3 tsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf3 : st3.data.df = false := hm3.df.trans hpre.stk.df
    have hseg := segV_eq (reg m .rdx)
    have htab := bits_tab (24 / depOf m) (seg_le _)
    have hbits : GrindCheck.bitsOf st3.data = gb0 m := by
      unfold GrindCheck.bitsOf
      rw [show st3.data.regs.get64 .rsi = _ from reg_of hm3 tsi, bitsS_eval]
      show (bitsF (segV (reg m .rdx))).toNat % 2 ^ 32 = _
      rw [hseg]
      exact htab.1
    have hb256 : gb0 m < 256 := by unfold gb0 sbOf; rw [← htab.1]; exact htab.2
    have hlv3 : Lv m st3.data.dmem := (Lv.start m).same (lv_XS hpre hf3 fun q h => xs_W (by omega) (B80_W hpre h))
    refine call_leaf hpc3 hgr (grindPre hpre hM3 hg3 hdi3 hsp3 hdf3 (by rw [hbits]; exact hb256))
      fun st4 hpc4 hsp4 hq => .done _ (.inr ⟨⟨hsh, ?_⟩, hlv3.same (lvGrind hpre hdi3 hsp3 hq)⟩)
    obtain ⟨hax, hok, hxc, hsv⟩ := grindStep hpre hM3 hg3 hdi3 hsp3 hdf3 hbits hb256 hq
    refine ⟨hpc4, ⟨(hsv.1 .rbx rfl).trans (reg_of hm3 tbx), by rw [hsp4, hsp3], words_call hpre hw3 hxc fun q h => h,
      hsv.2.2.trans hm3.df, (hf3.trans hxc).mono fun q h => h.elim (fun h => .inr (.inr (.inl (B80_W hpre h))))
        xc_fr, hk3.trans hsv.2.1⟩, run_ok hsh, hax, fun e he => grind_ne he, ?_, fun x hx => ⟨(hok x hx).1, fun hg =>
          (hok x hx).2 (of_decide_eq_true hg)⟩⟩
    exact ⟨(hsv.1 .r12 rfl).trans (reg_of hm3 t12), (hsv.1 .r13 rfl).trans ((reg_of hm3 t13).trans (r13S_eval _)),
      (hsv.1 .r14 rfl).trans ((reg_of hm3 t14).trans (segS_eval _)), (hsv.1 .r15 rfl).trans (reg_of hm3 t15),
      (hsv.1 .rbp rfl).trans ((reg_of hm3 tbp).trans (rbpS_eval _))⟩

end

end X86.Pilot.RVKc
