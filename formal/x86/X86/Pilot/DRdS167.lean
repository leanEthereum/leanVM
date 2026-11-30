module

public import X86.Pilot.DRdS167Q
public import X86.Pilot.DRdS167Walks
import all X86.Pilot.DRdS167Walks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`: 167 to 173

The walk `w167g`: `challenges` not full, the jump to 173 with nothing written (`A173` with the block as it was);
full, `grow_one` (`Ctx.pre`, `Ctx.post`). Both paths reach `A173`, so `S167`'s second case is not used.
`grow_one`'s precondition asks the header apart from the registry, which `Pre` does not give when the registry is
empty: `s167` takes it as a hypothesis (`HdrG`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Code.F.Deferred_round X86.Pilot.DRd.F3

@[expose] public section

section
variable [XHost] [AllocModel] {K : Nat}

/-- `challenges`' header apart from the registry (with a nonempty registry, `Pre`'s `Sep` gives it). -/
def HdrG (K : Nat) : Prop := ∀ m, Pre K m → Apart (csOf m) 24 base size

/-- **167 to 173.** -/
theorem s167 {k : Nat} (hp : Placed code k) (hcl : Calls) (hG : HdrG K) : S167 k K := by
  intro m st hpre hA
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  have hfxW := hL.fx (W K m, stack + K + 8) (by simp [Fx])
  have hfxc := hL.fx (csOf m, 24) (by simp [Fx])
  dsimp only at hfxW hfxc
  have hWN := hfxW.2
  have hcN := hfxc.2
  unfold NoWrap at hWN hcN
  have a25 : SepR (csOf m, 24) (W K m, stack + K + 8) := Lay.ap hL (i := 2) (j := 5) (by decide) (by simp)
  have a25' := a25 (by simp) (by simp)
  dsimp only at a25'
  unfold Apart at a25'
  obtain ⟨hBm', hBn⟩ := part_ok hfxW.1 hfxW.2 (Kept.refl _) (b := B m) (n := 160) (by omega) (by omega)
  have hcM := hfxc.1
  unfold NoWrap at hBn
  let E := Env.ofMachine st.data [(B m, 160), (csOf m, 24)] (fun _ => 0) (Host.addrOf (k + 173)).toBitVec
  have hwf : E.WF := by env_auto
  have hl48 : E.load 0 48 8 = csOf m :=
    (load_eq rfl hBm' (by decide)).trans (hA.h2.cf.words (48, reg m .rdx) (by simp [ws]))
  have hut : ∀ i < 24, st.data.dmem.get? (csOf m + BitVec.ofNat 64 i) = m.dmem.get? (csOf m + BitVec.ofNat 64 i) :=
    fun i hi => hA.ut (csOf m, 24) List.mem_cons_self i hi
  have wc : ∀ o, o + 8 ≤ 24 → word st.data.dmem (csOf m + BitVec.ofNat 64 o) =
      word m.dmem (csOf m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hut _ (by omega)
  have hl16 : E.load 1 16 8 = word m.dmem (csOf m + BitVec.ofNat 64 16) :=
    (load_eq rfl hcM (by decide)).trans (wc 16 (by decide))
  have hl0 : E.load 1 0 8 = word m.dmem (csOf m) := by
    have e := wc 0 (by decide)
    rw [BitVec.add_zero] at e
    exact (load_eq rfl hcM (by decide)).trans (by rw [BitVec.add_zero]; exact e)
  have hm : Match E S167g st.data := by
    have h0 : Match E (init [160, 24] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.h2.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlign ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show E.load 0 48 8 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := csOf m) (n := 24) rfl, hl48]; simp
  ok_split w167g_ok with k0 b0 r0 sp0 mem0 rg0 k1 b1 r1 di1 sp1 ra1 ww1 rg1
  walk_leaves hp w167g hwf hA.pc hm []
  · -- Not full: the jump to 173, nothing written.
    have hww : writesWithin w167g.S0 [] = true := by rw [writesWithin, mem0]; rfl
    have hf : SameOutside st.data.dmem st'.data.dmem (fun _ => False) := fun q _ =>
      hm'.sameOutside_within hwf hww q fun ⟨p, hp, _⟩ => by simp at hp
    have hw : ∀ a, word st'.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
    have hk := hm'.kept hwf
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun _ _ h => h
    have hne : word m.dmem (csOf m + BitVec.ofNat 64 16) ≠ word m.dmem (csOf m) := by
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hl16, hl0] at hc
      simpa [CmpOp.apply, low_W64] using hc
    have hV := hpre.rd.vec (csOf m) (by simp [hdrs])
    have hlt : lenAt m.dmem (csOf m) < capAt m.dmem (csOf m) := by
      have := hV.le
      have h2 : lenAt m.dmem (csOf m) ≠ capAt m.dmem (csOf m) := fun e => hne (BitVec.eq_of_toNat_eq e)
      omega
    have wc' : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (csOf m + BitVec.ofNat 64 o) =
        word m.dmem (csOf m + BitVec.ofNat 64 o) := fun o ho => (hw _).trans (wc o ho)
    have hp' : ptrAt st'.data.dmem (csOf m) = ptrAt m.dmem (csOf m) := wc' 8 (by decide)
    have hl' : lenAt st'.data.dmem (csOf m) = lenAt m.dmem (csOf m) := by unfold lenAt; rw [wc' 16 (by decide)]
    have hc0 : word st'.data.dmem (csOf m) = word m.dmem (csOf m) := by
      have := wc' 0 (by decide); rw [BitVec.add_zero] at this; exact this
    have hcap' : capAt st'.data.dmem (csOf m) = capAt m.dmem (csOf m) := by unfold capAt; rw [hc0]
    have ecs : blkR st'.data.dmem (csOf m) 16 = xB m := by unfold xB blkR blkAt; rw [hp', hcap']
    have ems : blkR st'.data.dmem (msOf m) 16 = blkR st.data.dmem (msOf m) 16 := by
      unfold blkR blkAt capAt ptrAt; rw [hw, hw]
    have hL' := hL.keep hk hlv
    have hlay : Lay K m st'.data.dmem [blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16,
        blkR st'.data.dmem (msOf m) 16, blkR st'.data.dmem (csOf m) 16] := by
      rw [ems, ecs]; exact hL'.perm (List.perm_append_comm (l₁ := [xB m]) (l₂ := [_, _, _]))
    have hc00 : capAt m.dmem (csOf m) ≠ 0 := by omega
    have ex : xB m = (ptrAt m.dmem (csOf m), capAt m.dmem (csOf m) * 16) := by
      unfold xB blkR blkAt; rw [ite_eq_right hc00]
    have hxm := hL.map (xB m) List.mem_cons_self
    have hxl := hL.lv (xB m) List.mem_cons_self
    rw [ex] at hxm hxl
    have hVc : VecAt st'.data.dmem (csOf m) 16 := vecAt_of hV hc0 hp' hl' fun _ =>
      ⟨by rw [hlv]; exact hxl (Nat.mul_ne_zero hc00 (by decide)), hxm.1.of_kept hk⟩
    have hels : elV st'.data.dmem (ptrAt st'.data.dmem (csOf m)) (lenAt st'.data.dmem (csOf m)) =
        vecV m.dmem (csOf m) := by
      rw [hp', hl']
      unfold vecV
      refine elV_shift fun i hi => (hf _ fun h => h).trans (hA.ut (xB m) (by simp [xB]) i ?_)
      rw [ex]; dsimp only; omega
    obtain ⟨hmsV, hmsE⟩ := hA.ms
    have hmsE' : vecV st'.data.dmem (msOf m) = vecV st.data.dmem (msOf m) := by
      unfold vecV
      rw [show ptrAt st'.data.dmem (msOf m) = ptrAt st.data.dmem (msOf m) from hw _,
        show lenAt st'.data.dmem (msOf m) = lenAt st.data.dmem (msOf m) by unfold lenAt; rw [hw]]
      exact elV_shift fun i _ => hf _ fun h => h
    refine .done _ (.inl ⟨hpc', ⟨(reg_of hm' sp0).trans (eval_ptr rfl 16),
      ⟨fun p hp => (hw _).trans (hA.h2.cf.words p hp), hm'.df.trans hA.h2.cf.df,
        fun q hq hs => hk q (hA.h2.cf.kept q hq hs)⟩, (hA.h2.dty.trans hf).mono fun q h => h.elim id False.elim,
      hlay, (fsOf_congr fun i _ => hf _ fun h => h).trans hA.h2.fs, (reg_all hm' k0 (by simp)).trans hA.h2.r13,
      (hw _).trans hA.h2.cw, g0_congr (fun i _ => hf _ fun h => h) hA.h2.g0⟩, (reg_of hm' r0).trans hl48,
      (reg_of hm' b0).trans hl16,
      ⟨VecAt.keep hmsV (hw _) (hw _) (by unfold lenAt; rw [hw]) hlv hk, by rw [hmsE']; exact hmsE⟩,
      ⟨hVc, hl', by rw [hl', hcap']; omega, hels⟩, fun r hr i hi => (hf _ fun h => h).trans (hA.ut r ?_ i hi)⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h <;> simp [h]
  · -- Full: `grow_one`.
    have hf1 := frR hm' hwf ww1 (r := 0) rfl (by decide)
    have hfull : word m.dmem (csOf m + BitVec.ofNat 64 16) = word m.dmem (csOf m) := by
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hl16, hl0] at hc
      simpa [CmpOp.apply, low_W64] using hc
    have hf1' : SameOutside st.data.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) := hf1.mono fun q h => by
      have := inLim (lo := 8) (hi := 16) (by decide) h
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have hctx : Ctx k K m st st' := ⟨hA, (reg_of hm' sp1).trans (eval_ptr rfl 8), (reg_of hm' di1).trans hl48,
      hf1', hm'.kept hwf, hm'.df, reg_all hm' k1 (by simp), (reg_of hm' b1).trans hl16,
      (reg_of hm' r1).trans hl48, hfull⟩
    refine call_leaf (env := E) hpc' hcl.go (hctx.pre hpre (hG m hpre)) fun st2 hpc2 hsp2 hq => .done _ (.inl ?_)
    exact hctx.post hpre (hG m hpre) hpc2 hsp2 hq

end

end

end X86.Pilot.DRd
