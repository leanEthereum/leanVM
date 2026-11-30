module

public import X86.Pilot.DRdS196b
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`: 196 to 209, `u`'s new header stored and `m` folded

The walk from 196 copies `fold(u)`'s result (the frame's 80) to `u`'s header, then calls
`fold(B + 80, m.ptr, m.len, 1, c)` (`fold_step`); `leaf6` builds `A209` from the call (`pre6`, `post6`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round
open X86.Pilot.DRd.F2

@[expose] public section

section
variable [XHost] [AllocModel] {K : Nat} {m : MachineData}

/-- **The call `fold(m)`** at 196's leaf: `A209` on its return. -/
theorem F2.leaf6 (hpre : Pre K m) (hcl : Calls) {k : Nat} {st : MachineState} (hA : A196 k K m st) {env : Env}
    {st' : MachineState} (hpc' : Stop.Ok env k st' (.call X86.Code.F.Multilinear_fold.sym 209))
    (hsp' : rspOf st'.data = B m + BitVec.ofNat 64 8) (hdi' : reg st'.data .rdi = B m + BitVec.ofNat 64 80)
    (hsi' : reg st'.data .rsi = ptrAt m.dmem (mOf m)) (hdx' : (reg st'.data .rdx).toNat = lenAt m.dmem (mOf m))
    (hcx' : reg st'.data .rcx = 1) (h8' : reg st'.data .r8 = ADModel.lo (smp m).2)
    (h9' : reg st'.data .r9 = ADModel.hi (smp m).2) (hr13' : reg st'.data .r13 = ADModel.lo (smp m).2)
    (hr14' : reg st'.data .r14 = mOf m) (hrbx' : reg st'.data .rbx = ptrAt m.dmem (mOf m))
    (hk' : Kept st.data.dmem st'.data.dmem) (hdf' : st'.data.df = st.data.df)
    (hwr : SameOutside st.data.dmem st'.data.dmem (WS6 m))
    (hu0 : word st'.data.dmem (uOf m) = word st.data.dmem (B m + BitVec.ofNat 64 80))
    (hu8 : word st'.data.dmem (uOf m + BitVec.ofNat 64 8) = word st.data.dmem (B m + BitVec.ofNat 64 88))
    (hu16 : word st'.data.dmem (uOf m + BitVec.ofNat 64 16) = word st.data.dmem (B m + BitVec.ofNat 64 96)) :
    Eventually stepX (A209 k K m) st' := by
  obtain ⟨hcf', hdty', hLay', hut'⟩ := F2.pre6 hpre hA hk' hdf' hwr
  have hm2 : 2 ≤ lenAt m.dmem (mOf m) := by have := hpre.rd.len; have := hpre.u2; omega
  refine fold_step (env := env) (v := mOf m) hpre hpre.tG hcl hpc' (by simp [hdrs]) (by simp) hm2 hsp' hdi'
    hsi' hdx' hcx' h8' h9' hcf' hdty' hLay' hut'
    fun st2 hpc2 hsp2 hcf2 hdty2 hlay2 hout hkb _ hk2 hcs2 => .done _ ?_
  obtain ⟨hms, hcs, hut, hfs, hg0, hcw, hbm, hbc, hbu, hfu⟩ :=
    F2.post6 hpre hA hk' hwr hu0 hu8 hu16 hlay2 (by simp) (by simp) (by simp) hkb hk2
  refine ⟨hpc2, ⟨hsp2, hcf2, hdty2, ?_, hfs, (hcs2 .r13 rfl).trans hr13', hcw, hg0⟩, (hcs2 .r14 rfl).trans hr14',
    (hcs2 .rbx rfl).trans hrbx', hms, hcs, hfu, hout, hut⟩
  rw [hbm, hbc, hbu]
  exact hlay2

/-- **196 to 209**: `u`'s header stored, `fold(m)`. -/
theorem s196 {k : Nat} (hp : Placed code k) (hcl : Calls) : S196 k K := by
  intro m st hpre hA
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  have hWm := hL.fx (W K m, stack + K + 8) (by simp [Fx])
  have huH := hL.fx (uOf m, 24) (by simp [Fx])
  have hmH := hL.fx (mOf m, 24) (by simp [Fx])
  dsimp only at hWm huH hmH
  have h24 : (24 : Nat) ≠ 0 := by decide
  have hW0 : stack + K + 8 ≠ 0 := by omega
  have a35 := lap hL 3 5 (by decide) (by simp) rfl rfl h24 hW0
  have a45 := lap hL 4 5 (by decide) (by simp) rfl rfl h24 hW0
  have a34 := lap hL 3 4 (by decide) (by simp) rfl rfl h24 h24
  unfold Apart at a35 a45 a34
  dsimp only at a35 a45 a34
  have hBm := part_ok hWm.1 hWm.2 (Kept.refl _) (b := B m) (n := 160) (by omega) (by omega)
  let E := Env.ofMachine st.data [(B m, 160), (uOf m, 24), (mOf m, 24)] (fun _ => 0) (Host.addrOf (k + 209)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ⟨hBm, huH, hmH, trivial⟩ ?_
    refine .cons (fun e he => ?_) (.cons (fun e he => ?_) (.cons (fun _ h => absurd h List.not_mem_nil) .nil))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl <;> (unfold Apart; dsimp only) <;> omega
    · subst he; unfold Apart; dsimp only; omega
  have hm : Match E DRdWalks.S196 st.data := by
    have h0 : Match E (init [160, 24, 24] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.h2.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlign ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show reg st.data .r15 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := uOf m) (n := 24) rfl, hA.r15]
      simp
    · show reg st.data .r14 = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := mOf m) (n := 24) rfl, hA.r14]
      simp
  ok_split w196_ok with k1 ax1 bx1 cx1 dx1 si1 di1 sp1 r81 r91 ra1 l8 l0 l16 ww1 rg1
  walk_leaves hp w196 hwf hA.pc hm []
  have hwalk := hm'.sameOutside_within hwf ww1
  have hwr : SameOutside st.data.dmem st'.data.dmem (WS6 m) := hwalk.mono fun q hx => by
    obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold WS6
    rcases hp with rfl | rfl
    all_goals simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at hb
    all_goals obtain ⟨rfl, rfl⟩ := hb
    all_goals dsimp only at h1 h2
    · omega
    · omega
  have hmw : ∀ o, o + 8 ≤ 24 → word st.data.dmem (mOf m + BitVec.ofNat 64 o) =
      word m.dmem (mOf m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA.ut (mOf m, 24) (by simp) (o + i) (by omega)
  have lM8 : E.load 2 8 8 = ptrAt m.dmem (mOf m) := (load_eq rfl hmH.1 (by decide)).trans (hmw 8 (by decide))
  have lM16 : E.load 2 16 8 = word m.dmem (mOf m + BitVec.ofNat 64 16) :=
    (load_eq rfl hmH.1 (by decide)).trans (hmw 16 (by decide))
  have hfr : ∀ o, o + 8 ≤ 160 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hBm.1 ho
  have hu : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (uOf m + BitVec.ofNat 64 o) =
      (loadSym w196.S0.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (o := o) (by rw [rg1]; rfl) rfl ho
  have hu0 := hu 0 (by decide)
  rw [BitVec.add_zero, l0] at hu0
  have hu8 := hu 8 (by decide)
  rw [l8] at hu8
  have hu16 := hu 16 (by decide)
  rw [l16] at hu16
  exact F2.leaf6 (env := E) hpre hcl hA hpc' ((reg_of hm' sp1).trans (eval_ptr rfl 8))
    ((reg_of hm' di1).trans (eval_ptr rfl 80)) ((reg_of hm' si1).trans lM8)
    (by rw [show reg st'.data .rdx = _ from (reg_of hm' dx1).trans lM16]; rfl) (reg_of hm' cx1)
    ((reg_of hm' r81).trans hA.h2.r13) ((reg_of hm' r91).trans hA.r12) ((reg_all hm' k1 (by simp)).trans hA.h2.r13)
    ((reg_all hm' k1 (by simp)).trans hA.r14) ((reg_of hm' bx1).trans lM8) (hm'.kept hwf) hm'.df hwr
    (hu0.trans (hfr 80 (by decide))) (hu8.trans (hfr 88 (by decide))) (hu16.trans (hfr 96 (by decide)))

end

end

end X86.Pilot.DRd
