module

public import X86.Pilot.DRdS173d
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`: 173 to 191, the challenge stored and `u` folded

The walk from 173 stores the challenge in `challenges`' slot `len` and the length `len + 1`, then calls
`fold(B + 80, u.ptr, u.len, 1, c)` (`fold_step`); `leaf` builds `A191` from the call (`pre`, `post`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round
open X86.Pilot.DRd.F2

@[expose] public section

theorem F2.shl4 (i : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

section
variable [XHost] [AllocModel] {K : Nat} {m : MachineData}

/-- **The call `fold(u)`** at 173's leaf: `A191` on its return. -/
theorem F2.leaf (hpre : Pre K m) (hcl : Calls) {k : Nat} {st : MachineState} (hA : A173 k K m st) {env : Env}
    {st' : MachineState} (hpc' : Stop.Ok env k st' (.call X86.Code.F.Multilinear_fold.sym 191))
    (hsp' : rspOf st'.data = B m + BitVec.ofNat 64 8) (hdi' : reg st'.data .rdi = B m + BitVec.ofNat 64 80)
    (hsi' : reg st'.data .rsi = ptrAt m.dmem (uOf m)) (hdx' : (reg st'.data .rdx).toNat = lenAt m.dmem (uOf m))
    (hcx' : reg st'.data .rcx = 1) (h8' : reg st'.data .r8 = ADModel.lo (smp m).2)
    (h9' : reg st'.data .r9 = ADModel.hi (smp m).2) (hr13' : reg st'.data .r13 = ADModel.lo (smp m).2)
    (hr15' : reg st'.data .r15 = uOf m) (hrbx' : reg st'.data .rbx = ptrAt m.dmem (uOf m))
    (hr12' : reg st'.data .r12 = ADModel.hi (smp m).2) (hk' : Kept st.data.dmem st'.data.dmem)
    (hdf' : st'.data.df = st.data.df) (hwr : SameOutside st.data.dmem st'.data.dmem (WS m st.data.dmem))
    (hlen' : word st'.data.dmem (csOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenAt st.data.dmem (csOf m) + 1))
    (hs0 : word st'.data.dmem (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m))) =
      ADModel.lo (smp m).2)
    (hs8 : word st'.data.dmem (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m) +
      8)) = ADModel.hi (smp m).2) : Eventually stepX (A191 k K m) st' := by
  obtain ⟨-, hcf', hdty', hLay', hut'⟩ := F2.pre hpre hA hk' hdf' hwr
  refine fold_step (env := env) (v := uOf m) hpre hpre.tG hcl hpc' (by simp [hdrs]) (by simp) hpre.u2 hsp' hdi'
    hsi' hdx' hcx' h8' h9' hcf' hdty' hLay' hut'
    fun st2 hpc2 hsp2 hcf2 hdty2 hlay2 hout hkb _ hk2 hcs2 => .done _ ?_
  obtain ⟨hms, hcs, hut, hfs, hg0, hcw, hbm, hbc⟩ :=
    F2.post hpre hA hk' hwr hlen' hs0 hs8 hlay2 (by simp) (by simp) hkb hk2
  refine ⟨hpc2, ⟨hsp2, hcf2, hdty2, ?_, hfs, (hcs2 .r13 rfl).trans hr13', hcw, hg0⟩, (hcs2 .r15 rfl).trans hr15',
    (hcs2 .rbx rfl).trans hrbx', (hcs2 .r12 rfl).trans hr12', hms, hcs, hout, hut⟩
  rw [hbm, hbc]
  exact hlay2

/-- **173 to 191**: the challenge stored, `fold(u)`. -/
theorem s173 {k : Nat} (hp : Placed code k) (hcl : Calls) : S173 k K := by
  intro m st hpre hA
  obtain ⟨hr, hcn, hcb, hcm, a25, a5c, a2c, -⟩ := F2.nums hA
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  have hWm := hL.fx (W K m, stack + K + 8) (by simp [Fx])
  have hcH := hL.fx (csOf m, 24) (by simp [Fx])
  have huH := hL.fx (uOf m, 24) (by simp [Fx])
  dsimp only at hWm hcH huH
  have hWn := hWm.2
  have hcN := hcH.2
  have huN := huH.2
  unfold NoWrap at hWn hcN huN
  have a35 := lap hL 3 5 (by decide) (by simp) rfl rfl (by show (24 : Nat) ≠ 0; decide)
    (by show stack + K + 8 ≠ 0; omega)
  have a23 := lap hL 2 3 (by decide) (by simp) rfl rfl (by show (24 : Nat) ≠ 0; decide) (by show (24 : Nat) ≠ 0; decide)
  have a310 := lap hL 3 10 (by decide) (by simp) rfl rfl (by show (24 : Nat) ≠ 0; decide)
    (by rw [hcb]; show capAt st.data.dmem (csOf m) * 16 ≠ 0; omega)
  rw [hcb] at a310
  unfold Apart at a25 a5c a2c a35 a23 a310
  dsimp only at a35 a23 a310
  have hsN : (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m))).toNat =
      (ptrAt st.data.dmem (csOf m)).toNat + 16 * lenAt st.data.dmem (csOf m) := toNat_add_ofNat _ _ (by omega)
  have hBm := part_ok hWm.1 hWm.2 (Kept.refl _) (b := B m) (n := 160) (by omega) (by omega)
  have hsm := part_ok hcm hcn (Kept.refl _)
    (b := ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m))) (n := 16)
    (by rw [hsN]; omega) (by rw [hsN]; omega)
  let E := Env.ofMachine st.data [(B m, 160), (csOf m, 24),
    (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m)), 16), (uOf m, 16)]
    (fun _ => 0) (Host.addrOf (k + 191)).toBitVec
  have hwf : E.WF := by
    have h16 : (16 : Nat) ≤ 24 := by decide
    refine Env.wf_of ⟨hBm, hcH, hsm, ⟨huH.1.mono h16, huH.2.mono h16⟩, trivial⟩ ?_
    refine .cons (fun e he => ?_) (.cons (fun e he => ?_) (.cons (fun e he => ?_)
      (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl | rfl <;> (unfold Apart; dsimp only) <;> (try rw [hsN]) <;> omega
    · rcases he with rfl | rfl <;> (unfold Apart; dsimp only) <;> (try rw [hsN]) <;> omega
    · subst he; unfold Apart; dsimp only; rw [hsN]; omega
  have hrbx : reg st.data .rbx = BitVec.ofNat 64 (lenAt st.data.dmem (csOf m)) := by
    have hlt : lenAt m.dmem (csOf m) < 2 ^ 64 := BitVec.isLt _
    rw [hA.rbx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hA.cs.len, Nat.mod_eq_of_lt hlt]
    rfl
  have l64 : E.load 0 64 8 = uOf m :=
    (load_eq rfl hBm.1 (by decide)).trans (hA.h2.cf.words (64, reg m .rcx) (by simp [ws]))
  have hm : Match E DRdWalks.S173 st.data := by
    have h0 : Match E (init [160, 24, 16, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.h2.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine (((h0.withAlign ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show reg st.data .r14 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := csOf m) (n := 24) rfl, hA.r14]
      simp
    · show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64 (reg st.data .rbx) (BitVec.ofNat 64 4)) =
        E.base 2 + BitVec.ofInt 64 0
      rw [load_eq rfl hcH.1 (by decide), hrbx, F2.shl4, Env.base_eq (b := ptrAt st.data.dmem (csOf m) +
        BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m))) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      simp
      rfl
    · show E.load 0 64 8 = E.base 3 + BitVec.ofInt 64 0
      rw [l64, Env.base_eq (b := uOf m) (n := 16) rfl]
      simp
  ok_split w173_ok with k1 ax1 bx1 cx1 dx1 si1 di1 sp1 r81 r91 r121 r151 ra1 l1 l2 l3 ww1 rg1
  walk_leaves hp w173 hwf hA.pc hm []
  have hwalk := hm'.sameOutside_within hwf ww1
  have hwr : SameOutside st.data.dmem st'.data.dmem (WS m st.data.dmem) := hwalk.mono fun q hx => by
    obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold WS slotN
    rcases hp with rfl | rfl | rfl
    all_goals simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at hb
    all_goals obtain ⟨rfl, rfl⟩ := hb
    all_goals dsimp only at h1 h2
    · omega
    · omega
    · rw [hsN] at h1 h2; omega
  have lU8 : E.load 3 8 8 = ptrAt m.dmem (uOf m) := (load_eq rfl (huH.1.mono (by decide)) (by decide)).trans
    (word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA.ut (uOf m, 24) (by simp) (8 + i) (by omega))
  have l56 : E.load 0 56 8 = nuW m :=
    (load_eq rfl hBm.1 (by decide)).trans (hA.h2.cf.words (56, nuW m) (by simp [ws]))
  have l24 : E.load 0 24 8 = ADModel.hi (smp m).2 := (load_eq rfl hBm.1 (by decide)).trans hA.h2.cw
  have hlen' : word st'.data.dmem (csOf m + BitVec.ofNat 64 16) =
      BitVec.ofNat 64 (lenAt st.data.dmem (csOf m) + 1) := by
    rw [hm'.word hwf (r := 1) (o := 16) (by rw [rg1]; rfl) rfl (by decide), l1]
    show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
    rw [hrbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
  have hs0 : word st'.data.dmem (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m))) =
      ADModel.lo (smp m).2 := by
    have := hm'.word hwf (r := 2) (o := 0) (by rw [rg1]; rfl) rfl (by decide)
    rw [BitVec.add_zero, l3] at this
    exact this.trans hA.h2.r13
  have hs8 : word st'.data.dmem (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m) +
      8)) = ADModel.hi (smp m).2 := by
    have := hm'.word hwf (r := 2) (o := 8) (by rw [rg1]; rfl) rfl (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, l2] at this
    exact this.trans l24
  exact F2.leaf (env := E) hpre hcl hA hpc' ((reg_of hm' sp1).trans (eval_ptr rfl 8))
    ((reg_of hm' di1).trans (eval_ptr rfl 80)) ((reg_of hm' si1).trans lU8)
    (by rw [show reg st'.data .rdx = _ from (reg_of hm' dx1).trans l56]; rfl) (reg_of hm' cx1)
    ((reg_of hm' r81).trans hA.h2.r13) ((reg_of hm' r91).trans l24) ((reg_all hm' k1 (by simp)).trans hA.h2.r13)
    ((reg_of hm' r151).trans l64) ((reg_of hm' bx1).trans lU8) ((reg_of hm' r121).trans l24) (hm'.kept hwf) hm'.df
    hwr hlen' hs0 hs8

end

end

end X86.Pilot.DRd
