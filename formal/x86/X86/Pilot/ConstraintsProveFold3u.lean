module

public import X86.Pilot.ConstraintsProveFold3a
public import X86.Pilot.ConstraintsProveFold3uKit
public import X86.Pilot.ConstraintsProveFold3c
import all X86.Pilot.ConstraintsProveWalksX
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the fold at eight rows, `unpack` (711 to 718)

Walk `w711`: `unpack(&state, 2 groups + 1, 8)` into frame 320, the air's group count read through table `t`'s word
24. `unpack`'s fresh block joins the owned ones; its elements are the folded rows (`unpack_vals`). With `to711`
this is `To718Ok`.
-/

namespace X86.Pilot.ConstraintsProveFold3u

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFoldKit
open X86.Pilot.ConstraintsProveFold3Kit X86.Pilot.ConstraintsProveFold3Defs X86.Pilot.ConstraintsProveFold3a
open X86.Pilot.ConstraintsProveFold3uKit
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksX (w711 w711_ok S711)
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.ConstraintsProveSetupPre (win)
open X86.Pilot.ConstraintsProveFold3c (width_le)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`unpack`** (711 to 718). -/
theorem from711 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat}
    {s : RS} {r : V} {t : Nat} {d0 : DataMem} {st0 : State} {st : MachineState}
    (h : B711 k K m tp j s r t d0 st0 st) : Eventually stepX (A718 k K m tp j s r t d0 st0) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hR := h.g.rd0
  have hn32 := hpre.n32
  have htl := h.g.tl
  have hdL := hpre.dLo
  have hst := hpre.stk.wNw
  unfold NoWrap at hst
  -- The owned blocks at `d0`, the old state's first.
  have hH0 : Heap K m d0 (blkR d0 (tabA tp t) 128 :: restB m d0 tp t) := by
    refine heap_perm hR.hp ?_
    rw [blks_split (m := m) htl h.g.ne0]
    have := (List.perm_middle (a := blkR d0 (tabA tp t) 128)
      (l₁ := [(tp, 72 * nA m), blkR d0 (fa m 472) 16, blkR d0 (fa m 584) 16] ++ stBlksIn d0 tp 0 t)
      (l₂ := stBlksIn d0 tp (t + 1) (nA m)))
    simp only [List.append_assoc] at this
    unfold restB
    exact this
  have mBo : blkR d0 (tabA tp t) 128 ∈ blkR d0 (tabA tp t) 128 :: restB m d0 tp t := List.mem_cons_self
  have hT0 : (tp, 72 * nA m) ∈ blkR d0 (tabA tp t) 128 :: restB m d0 tp t := by simp [restB]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (hH0.map _ hT0).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr hH0 hT0 (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have hTG := hH0.rg _ hT0 (by show 72 * nA m ≠ 0; omega)
  have bnw := AllocModel.base_nw
  unfold NoWrap at bnw
  -- Table `t` at `d0`.
  have hgt : ((l656 m j s r t).set t (tabH r (tbOf m j s t))).getD t tab0 = tabH r (tbOf m j s t) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [l656_len m j s r htl h.g.sl]; exact htl),
      Option.getD_some]
  have hTt := hR.tabs.tab t htl
  rw [hgt] at hTt
  have hrow : rows656 m j t t = 16 := by
    have h3 := h.g.h3
    unfold rows656 mOf
    simp only [Nat.lt_irrefl, ↓reduceIte]
    unfold mOf at h3
    rw [show nOf m - j = 4 by omega]
  rw [hrow] at hTt
  have e1 : (tabH r (tbOf m j s t)).state = some (halfSt r st0) := by simp [tabH, h.g.hs0]
  obtain ⟨-, hlc, hal, hSt⟩ : word d0 (tabA tp t) ≠ BitVec.allOnes 64 ∧
      lenAt d0 (tabA tp t) ≤ capAt d0 (tabA tp t) ∧
      (ptrAt d0 (tabA tp t)).toNat % 32 = 0 ∧ StateAt d0 (ptrAt d0 (tabA tp t))
        (lenAt d0 (tabA tp t)) (wOf m j s t) 16 (halfSt r st0) := by
    have := hTt.state
    rw [e1] at this
    exact this
  have hL : lenAt d0 (tabA tp t) = 2 * wOf m j s t := by
    have h4 := hSt.2.2
    simp only [show 8 < 16 by decide, ↓reduceIte] at h4
    rw [h4.1]
  have hair : (tbOf m j s t).air = airAt m.dmem (airA m t) := hTt.air
  have hW : wOf m j s t ≤ 2 ^ 50 := by unfold wOf; rw [hair]; exact width_le hpre htl
  have hW1 : 1 ≤ wOf m j s t := by unfold wOf Form.width; omega
  have hwg := wOf_air hair
  have hc0 : capAt d0 (tabA tp t) ≠ 0 := by omega
  have hBo2 : (blkR d0 (tabA tp t) 128).2 = capAt d0 (tabA tp t) * 128 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  have hBo1 : (blkR d0 (tabA tp t) 128).1 = ptrAt d0 (tabA tp t) := rfl
  have hBn := (hH0.map _ mBo).2
  unfold NoWrap at hBn
  rw [hBo2, hBo1] at hBn
  have hBS : Apart (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2 (W K m) (stack + K + 8) :=
    blk_wr hH0 mBo (w := Stack K m) (by simp [wrL]) h.g.bo0 (by show stack + K + 8 ≠ 0; omega)
  rw [hBo2, hBo1] at hBS
  have hBG := hH0.rg _ mBo h.g.bo0
  rw [hBo2, hBo1] at hBG
  have hTBo : Apart (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2 tp (72 * nA m) := by
    have hs := hH0.sep
    unfold ADCallees.Sep at hs
    exact (List.pairwise_cons.mp hs).1 (tp, 72 * nA m) (List.mem_append_left _ (by simp [restB])) h.g.bo0
      (by show 72 * nA m ≠ 0; omega)
  rw [hBo2, hBo1] at hTBo
  -- Table `t`'s bytes and the old state's block: kept from `d0` to the cut, off the length word.
  have inT : ∀ o i, o + i < 72 → InRange tp (72 * nA m) (at' (tabA tp t) o + BitVec.ofNat 64 i) := fun o i hoi => by
    rw [inRange_iff htn, at', BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), e2]
    omega
  have offL : ∀ o i, o + i < 72 → (o + 8 ≤ 16 ∨ 24 ≤ o) → i < 8 →
      ¬((tabA tp t).toNat + 16 ≤ (at' (tabA tp t) o + BitVec.ofNat 64 i).toNat ∧
        (at' (tabA tp t) o + BitVec.ofNat 64 i).toNat < (tabA tp t).toNat + 24) := fun o i hoi ho hi => by
    rw [at', BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have twd : ∀ o, o + 8 ≤ 72 → (o + 8 ≤ 16 ∨ 24 ≤ o) →
      word st.data.dmem (at' (tabA tp t) o) = word d0 (at' (tabA tp t) o) := fun o ho hoo =>
    word_congr fun i hi => h.fr _ (offL o i (by omega) hoo hi)
  have inB : ∀ x, x < capAt d0 (tabA tp t) * 128 →
      InRange (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2
        (ptrAt d0 (tabA tp t) + BitVec.ofNat 64 x) := fun x hx => by
    rw [hBo2, hBo1, inRange_iff hBn, toNat_add_ofNat _ _ (by omega)]
    omega
  have hBk : ∀ x, x < capAt d0 (tabA tp t) * 128 →
      st.data.dmem.get? (ptrAt d0 (tabA tp t) + BitVec.ofNat 64 x) =
        d0.get? (ptrAt d0 (tabA tp t) + BitVec.ofNat 64 x) := fun x hx => h.fr _ fun ⟨a, b⟩ => by
    have := inB x hx
    have h' := hTBo
    unfold Apart at h'
    rw [hBo2, hBo1, inRange_iff hBn] at this
    omega
  -- Regions: the frame, the table, the air.
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (hH0.map _ hT0).1 htn
    h.kp (by omega) (by omega)
  have hA : (airP m, 88 * nA m) ∈ roL m := by simp [roL]
  have hro : (airP m).toNat + 88 * nA m ≤ 2 ^ 64 := (hpre.roMap _ hA).2
  have e3 : (airA m t).toNat = (airP m).toNat + 88 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m2, n2⟩ := ro_map hpre hB.ko hA (o := 88 * t) (n := 48) (by decide) (by omega)
  have hS : Apart (airP m) (88 * nA m) (W K m) (stack + K + 8) :=
    hpre.roSep _ hA (Stack K m) (by simp [wrL]) (by omega) (by show stack + K + 8 ≠ 0; omega)
  have hS12 : Apart tp (72 * nA m) (airP m) (88 * nA m) :=
    apart_old (hH0.new _ hT0) htn (hpre.roMap _ hA).1
      (fun q hq hp => (hpre.psBlk q hp).2 _ hA hq) (by show 72 * nA m ≠ 0; omega) (by omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  have a02 : Apart (R0 m) 832 (airA m t) 48 := by unfold Apart at hS ⊢; rw [e3]; omega
  have a12 : Apart (tabA tp t) 72 (airA m t) 48 := by unfold Apart at hS12 ⊢; rw [e2, e3]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72), (airA m t, 48)] (fun _ => 0)
    (Host.addrOf (k + 718)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact a01
        · exact a02)
      (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a12)
        (List.pairwise_singleton _ _)))
  have hld : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = word st.data.dmem (at' (tabA tp t) o) := fun o ho =>
    load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := (Host.addrOf (k + 718)).toBitVec)
      (R := [(R0 m, 832), (tabA tp t, 72), (airA m t, 48)]) rfl m1 ho
  have hl2 : (Sym.load 2 40 8).eval E = word m.dmem (at' (airA m t) 40) := by
    have h1 := load_eq (m := st.data) (r := 2) (off := 40) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 718)).toBitVec) (R := [(R0 m, 832), (tabA tp t, 72), (airA m t, 48)]) rfl m2
      (by decide)
    refine h1.trans ?_
    have h2 := ro_word hpre hB.fr hA (o := 88 * t + 40) (by omega)
    have e : airA m t + BitVec.ofNat 64 40 = (airP m, 88 * nA m).1 + BitVec.ofNat 64 (88 * t + 40) := by
      simp only [airA, at', BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, show at' (airA m t) 40 = (airP m, 88 * nA m).1 + BitVec.ofNat 64 (88 * t + 40) from e]
    exact h2
  have hm : Match E S711 st.data := by
    have h0 : Match E (init [832, 72, 48] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := airA m t) (n := 48) rfl, hld 24 (by decide), twd 24 (by decide) (.inr (by decide)),
        hTt.form]
      exact (BitVec.add_zero _).symm
  ok_split w711_ok with kp1 ax1 cx1 dx1 si1 di1 sp1 _ra1 ww1 rg1
  refine walk_then hp w711 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], reg d1 q = reg st.data q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
  have hcs1 : ∀ q, calleeSaved q = true → reg d1 q = reg st.data q := fun q hq => by
    cases q <;> simp [calleeSaved] at hq <;> exact kp _ (by simp)
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hL1 : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => lo_reg hpre (hL1 _ hx) i hi rfl
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  have hsp1N : (rspOf d1).toNat = (G m).toNat - 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hdf1 : d1.df = false := hm1.df.trans (hB.df.trans hpre.df)
  -- `unpack`'s arguments.
  have hoU : Unpack.outOf d1 = fa m 320 := (hm1.regs .rdi _ di1).trans ((eval_ptr rfl 352).trans (r0_add m 320))
  have hhU : Unpack.hdr d1 = tabA tp t := (hm1.regs .rsi _ si1).trans h.r13
  have hdx : reg d1 .rdx = BitVec.ofNat 64 (wOf m j s t) := by
    refine (hm1.regs .rdx _ dx1).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.load 2 40 8).eval E) (BitVec.ofNat 64 2))
      (BitVec.ofNat 64 1) = _
    rw [hl2, toN (word m.dmem _), X86.Cfg.mulN, X86.Cfg.addN, hwg]
    congr 1
    omega
  have hwU : Unpack.wOf d1 = wOf m j s t := by
    unfold Unpack.wOf; rw [hdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrU : Unpack.rowsOf d1 = 8 := by unfold Unpack.rowsOf; rw [show reg d1 .rcx = _ from hm1.regs .rcx _ cx1]; rfl
  have hnU : Unpack.nOf d1 = 8 * wOf m j s t := by unfold Unpack.nOf; rw [hrU, hwU]
  -- Table `t`'s bytes are not the walk's.
  have htab1 : ∀ q, InRange tp (72 * nA m) q → d1.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf1 q fun hx => blk_lo hpre hH0 hT0 hq (hL1 q hx)
  have twd1 : ∀ o, o + 8 ≤ 72 → word d1.dmem (at' (tabA tp t) o) = word st.data.dmem (at' (tabA tp t) o) :=
    fun o ho => word_congr fun i hi => htab1 _ (inT o i (by omega))
  have hsU : Unpack.sptr d1 = ptrAt d0 (tabA tp t) := by
    unfold Unpack.sptr
    rw [hhU]
    exact (twd1 8 (by decide)).trans (twd 8 (by decide) (.inl (by decide)))
  have hslU : Unpack.slen d1 = wOf m j s t := by
    unfold Unpack.slen
    rw [hhU, show tabA tp t + BitVec.ofNat 64 16 = at' (tabA tp t) 16 from rfl, twd1 16 (by decide), h.len,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  -- The old state's block, kept to `d1`.
  have hBk1 : ∀ x, x < capAt d0 (tabA tp t) * 128 →
      d1.dmem.get? (ptrAt d0 (tabA tp t) + BitVec.ofNat 64 x) =
        d0.get? (ptrAt d0 (tabA tp t) + BitVec.ofNat 64 x) := fun x hx =>
    (hf1 _ fun hq => blk_lo hpre hH0 mBo (inB x hx) (hL1 _ hq)).trans (hBk x hx)
  -- `unpack`'s precondition.
  have hTn : (Unpack.T d1).toNat = (G m).toNat - 8 - (stack + 304) := by
    unfold Unpack.T; rw [toNat_below (by omega_only [hsp1N, gg, g1, g2, hdL]), hsp1N]
  have hf320 := fa_nat hpre (o := 320) (by decide)
  obtain ⟨kM, kN, kG, -⟩ := win hpre hko1 (b := Unpack.T d1) (n := stack + 312)
    (by omega_only [hTn, gw, gg, g1, g2, hdL]) (by omega_only [hTn, gg, g1, g2, hdL])
  obtain ⟨oM, oN, oG, -⟩ := win hpre hko1 (b := fa m 320) (n := 24) (by omega_only [hf320, gw, gg, g1, g2])
    (by omega_only [hf320])
  obtain ⟨hM, hN⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 24) (hH0.map _ hT0).1 htn
    (h.kp.trans hk1) (by omega) (by omega)
  obtain ⟨eM, eN⟩ := part_ok (B := ptrAt d0 (tabA tp t)) (N := capAt d0 (tabA tp t) * 128)
    (b := ptrAt d0 (tabA tp t)) (n := 128 * wOf m j s t) (by have := (hH0.map _ mBo).1; rwa [hBo2] at this) hBn
    (h.kp.trans hk1) (Nat.le_refl _) (by omega)
  have hP : Unpack.Pre d1 := by
    refine ⟨by rw [hwU]; omega, by rw [hrU]; exact Nat.le_refl _, by rw [hwU, hslU]; exact Nat.le_refl _,
      by rw [hnU]; omega, by rw [hsU]; exact hal,
      by omega_only [hsp1N, gg, g1, g2, hdL], kM, kN, kG, by rw [hoU]; exact oM, by rw [hoU]; exact oN,
      by rw [hhU]; exact hM, by rw [hhU]; exact hN, by rw [hsU, hwU]; exact eM, by rw [hsU, hwU]; exact eN,
      ?_, ?_, ?_, by rw [hoU]; exact oG, ?_, ?_, ?_, ?_, hdf1⟩
    · rw [hoU]; unfold Apart; omega_only [hf320, hTn, gg, g1, g2, hdL]
    · have h' := hS2; unfold Apart at h'
      rw [hoU, hhU]; unfold Apart; omega_only [hf320, e2, h', gw, gg, g1, g2, gs, hst, htl]
    · have h' := hBS; unfold Apart at h'
      rw [hoU, hsU, hwU]; unfold Apart; omega_only [hf320, h', gw, gg, g1, g2, gs, hst, hlc, hL]
    · have h' := hS2; unfold Apart at h'
      rw [hhU]; unfold Apart; omega_only [hTn, e2, h', gw, gg, g1, g2, gs, hst, hdL, htl]
    · have h' := hTG; unfold Apart at h'
      rw [hhU]; unfold Apart; omega_only [e2, h', bnw, htl]
    · have h' := hBS; unfold Apart at h'
      rw [hsU, hwU]; unfold Apart; omega_only [hTn, h', gw, gg, g1, g2, gs, hst, hdL, hlc, hL]
    · have h' := hBG; unfold Apart at h'
      rw [hsU, hwU]; unfold Apart; omega_only [h', bnw, hlc, hL]
  refine call_leaf hpc1 hc.up hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hcap, hlen, -, hnz, hf2, hsv⟩ := hq
  obtain ⟨-, hbal, hF, hAd, hvals⟩ := hnz (by rw [hnU]; omega)
  have hblk : Unpack.blk d1 st2.data = ptrAt st2.data.dmem (fa m 320) := by
    unfold Unpack.blk; rw [hoU]; rfl
  have hnone : ∀ q, d1.dmem.get? q = none → st.data.dmem.get? q = none := fun q hq => by
    rcases hs : st.data.dmem.get? q with _ | x
    · rfl
    · have := hk1 q (by rw [hs]; rfl); rw [hq] at this; exact absurd this (by simp)
  have hnone0 : ∀ q, d1.dmem.get? q = none → d0.get? q = none := fun q hq => by
    rcases hs : d0.get? q with _ | x
    · rfl
    · have := (h.kp.trans hk1) q (by rw [hs]; rfl); rw [hq] at this; exact absurd this (by simp)
  -- `unpack`'s writes, as numbers.
  have hWrT : ∀ q, InRange (Unpack.T d1) (stack + 304) q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat :=
    fun q hq => by
      have kN' := kN
      unfold NoWrap at kN'
      rw [inRange_iff (by omega_only [kN']), hTn] at hq
      obtain ⟨a, b⟩ := hq
      exact ⟨by omega_only [a, hTn, gw, gg, g1, g2, hdL], by omega_only [b, hTn, gg, g1, g2, hdL]⟩
  have hWrO : ∀ q, InRange (Unpack.outOf d1) 24 q → (G m).toNat + 320 ≤ q.toNat ∧ q.toNat < (G m).toNat + 344 :=
    fun q hq => by
      have oN' := oN
      unfold NoWrap at oN'
      rw [hoU, inRange_iff oN', hf320] at hq
      exact hq
  have loG : ∀ q, (W K m).toNat ≤ q.toNat → q.toNat < (G m).toNat + 344 → Lo K m q := fun q a b =>
    ⟨a, by omega_only [b, gg, gs, g1, g2]⟩
  have hWG : (W K m).toNat ≤ (G m).toNat := by omega_only [gw, gg, g1, g2]
  let X : BitVec 64 → Prop := fun q => Xof m [(0, 24, 32)] q ∨ Unpack.Wr d1 (Unpack.blk d1 st2.data) q
  have hf : SameOutside st.data.dmem st2.data.dmem X := hf1.trans hf2
  have hX : ∀ q, X q → CallX K m st.data.dmem q := by
    intro q hq
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl (hL1 q hq)
    · obtain ⟨a, b⟩ := hWrO q hq
      exact .inl (loG q (by omega_only [a, hWG]) b)
    · exact .inr (.inr (hnone q (fresh_none hF hq)))
    · exact .inr (.inl hq)
    · obtain ⟨a, b⟩ := hWrT q hq
      exact .inl (loG q a (by omega_only [b]))
  have hk : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hlv0 : ∀ q, (d1.dmem.get? q).isSome → live st2.data.dmem q = live d1.dmem q := fun q hq =>
    hAd.keep q fun he => by
      have := hF.2.1 0 (by rw [hnU]; omega)
      rw [add_ofNat_zero, ← he] at this
      rw [this] at hq
      exact absurd hq (by simp)
  have hlv : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    (hlv0 q (hk1 q hq)).trans (hlv1 q)
  have hdf : st2.data.df = st.data.df := hsv.2.2.trans hm1.df
  have hsp : rspOf st2.data = G m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    exact r0_32 m
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q hq =>
    (hsv.1 q hq).trans (hcs1 q hq)
  have hbp : reg st2.data .rbp = SA m + 40#64 := (hcs .rbp rfl).trans hB.rbp
  have hps := ps_call hB hf hX
  -- Table `t`'s bytes off the length word, kept from `d0`.
  have hTm := (hH0.map _ hT0).1
  have htab2 : ∀ q, InRange tp (72 * nA m) q →
      ¬((tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24) →
      st2.data.dmem.get? q = d0.get? q := fun q hq hn => by
    refine (hf q fun hx => ?_).trans (h.fr q hn)
    rcases hx with hx | hx | hx | hx | hx
    · exact blk_lo hpre hH0 hT0 hq (hL1 q hx)
    · obtain ⟨a, b⟩ := hWrO q hx
      exact blk_lo hpre hH0 hT0 hq (loG q (by omega_only [a, hWG]) b)
    · have h1 := (h.kp.trans hk1) q (mapped_in hTm hq)
      rw [fresh_none hF hx] at h1
      exact absurd h1 (by simp)
    · exact blk_reg hH0 hT0 hq hx
    · obtain ⟨a, b⟩ := hWrT q hx
      exact blk_lo hpre hH0 hT0 hq (loG q a (by omega_only [b]))
  have twd2 : ∀ o, o + 8 ≤ 16 → word st2.data.dmem (at' (tabA tp t) o) = word d0 (at' (tabA tp t) o) :=
    fun o ho => word_congr fun i hi => htab2 _ (inT o i (by omega)) (offL o i (by omega) (.inl ho) hi)
  -- The words of the frame.
  have hWs1 : WordsAt d1.dmem (G m) (wsB m tp j s r) :=
    wordsAt_miss hpre h.ws hf1 (os := [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32]) rfl
      (by decide)
  have hos : (wsB m tp j s r).map Prod.fst = [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32] := rfl
  have hob : ∀ o ∈ [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32],
      o + 8 ≤ 800 ∧ (o + 8 ≤ 320 ∨ 320 + 24 ≤ o) := by decide
  have hX2 : ∀ q, Unpack.Wr d1 (Unpack.blk d1 st2.data) q → CallG K m d1.dmem q ∨ InRange (fa m 320) 24 q := by
    intro q hq
    rcases hq with hq | hq | hq | hq
    · rw [hoU] at hq; exact .inr hq
    · exact .inl (.inr (.inr (fresh_none hF hq)))
    · exact .inl (.inr (.inl hq))
    · exact .inl (.inl (hWrT q hq))
  have hws2 : WordsAt st2.data.dmem (G m) (wsB m tp j s r) :=
    ws_callF hpre hB hk1 hWs1 hf2 (a := 320) (n := 24) (by decide) hX2 fun p hp =>
      hob p.1 (hos ▸ List.mem_map_of_mem hp)
  -- Not a protected frame byte.
  have nP : ∀ q, (G m).toNat + 320 ≤ q.toNat ∧ q.toNat < (G m).toNat + 344 ∨ q.toNat < (G m).toNat → ¬InP m q :=
    fun q hq ⟨rr, hrr, c, e⟩ => by
      simp only [protR, List.mem_cons, List.not_mem_nil, or_false] at hrr
      rcases hrr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at c e <;> omega
  -- The owned blocks.
  have hXT : ∀ q, ((tabA tp t).toNat + 16 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24) →
      InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
    obtain ⟨a, b⟩ := hq
    rw [e2] at a b
    rw [inRange_iff htn]
    have : 72 * t + 72 ≤ 72 * nA m := by omega
    exact ⟨by omega, by omega⟩
  have hHs : Heap K m st.data.dmem (blkR d0 (tabA tp t) 128 :: restB m d0 tp t) :=
    heap_blk hH0 hT0 h.fr hXT h.kp
  have hHc := heap_call hB hHs hf hX hk hlv
  have hH2 := heap_add hpre hB hHs ⟨hF.1, fun i hi => hnone _ (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩ hHc hAd.new hps
  rw [hblk, hnU] at hH2
  refine .done _ ⟨hpc2, body_call hpre hB hf hX hk hlv hdf hsp hbp, h.g, (hcs .r13 rfl).trans h.r13,
    (hcs .rbx rfl).trans h.rbx, (hcs .r12 rfl).trans h.r12, (hcs .r15 rfl).trans h.r15, hws2, ?_, h.kp.trans hk,
    fun q hq => (hlv q (h.kp q hq)).trans (h.lv q), ?_, twd2 8 (by decide), ?_, ?_, ?_, ?_, hH2, ?_⟩
  · refine ((h.fr.trans hf1).trans hf2).mono fun q hq => ?_
    rcases hq with (hq | hq) | hq | hq | hq | hq
    · exact .inl ⟨by omega, hq.2⟩
    · obtain ⟨p, hp, a, b⟩ := hq
      rw [List.mem_singleton] at hp
      subst hp
      simp only at a b
      exact .inr (.inl ⟨hL1 q ⟨_, List.mem_singleton_self _, a, b⟩, nP q (.inr (by omega))⟩)
    · obtain ⟨a, b⟩ := hWrO q hq
      exact .inr (.inl ⟨loG q (by omega_only [a, hWG]) b, nP q (.inl ⟨a, b⟩)⟩)
    · exact .inr (.inr (.inr (.inl (hnone0 q (fresh_none hF hq)))))
    · exact .inr (.inr (.inl hq))
    · obtain ⟨a, b⟩ := hWrT q hq
      exact .inr (.inl ⟨loG q a (by omega_only [b]), nP q (.inr b)⟩)
  · have := twd2 0 (by decide)
    rwa [show at' (tabA tp t) 0 = tabA tp t from add_ofNat_zero _] at this
  · rw [hoU, hnU] at hcap; exact hcap
  · rw [hoU, hnU, fa_add] at hlen; exact hlen
  · rw [← hblk]; exact hbal
  · have hv := unpack_vals (d1 := d1) (B := Unpack.blk d1 st2.data) hwU hnU (by rw [hsU]; exact hSt)
      (fun c hc g hg => by
        rw [hsU]
        exact word_congr fun i hi => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hBk1 _ (by omega)) hvals
    rw [hblk] at hv
    exact hv
  · show Cont _ _ _ (psAt m st2.data.dmem)
    rw [show psAt m st2.data.dmem = psAt m st.data.dmem from StackOpenPs.psOf_congr hps]
    exact h.cont

/-- **To `unpack`'s return** (702 to 718, `m = 3`). -/
theorem to718Ok {k : Nat} : To718Ok k K Kc D := by
  intro hp hc m hpre tp j s r t st h hm
  exact Eventually.bind (to711 hp hpre h hm) fun st1 ⟨st0, h1⟩ =>
    Eventually.mono (from711 hp hc hpre h1) fun _ h2 => ⟨st0, h2⟩

end

end

end X86.Pilot.ConstraintsProveFold3u
