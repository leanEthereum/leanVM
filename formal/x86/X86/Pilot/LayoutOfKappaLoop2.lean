module

public import X86.Pilot.LayoutOfKappaLoop1
public import X86.Spec.Bytes
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: a column of the kappas' map

From the map's head at column `j`: a `None` entry writes the tag 0, a `Some (source, adj)` the tag 1 and
`values[source] + adj` (`stepK333`), to the next column's head or past the map.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- A word that is 0 or 1 has its low four bytes so. -/
theorem wordN4' {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 4 = BitVec.ofNat 64 v := by
  have hb : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 256 ^ i)) :=
    fun i hi => by
      have e := byteOf_word hm h (i := i) (by omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
      rw [hy] at e ⊢
      rw [← e]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 4 _ hb, Option.getD_some]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

/-- The tag's test. -/
theorem tagC [Labels] {E : Env} {v : Nat} (h : E.load 1 0 4 = BitVec.ofNat 64 v) (hv : v < 2) :
    ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = decide (v ≠ 1) := by
  show (!(CmpOp.apply .eq .W32 (E.load 1 0 4) (BitVec.ofNat 64 1))) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

/-- The source's bound. -/
theorem srcC [Labels] {E : Env} {s : Nat} (h : E.load 1 8 8 = BitVec.ofNat 64 s) (hs : s < 8) :
    ((SBool.cmp .ult .W64 (.load 1 8 8) (.lit 8)).not).eval E = false := by
  show (!(CmpOp.apply .ult .W64 (E.load 1 8 8) (BitVec.ofNat 64 8))) = _
  rw [h, ultN, lt64 (by omega), lt64 (by omega)]
  simp [hs]

/-- The count's test. -/
theorem rdxC [Labels] {E : Env} {n : Nat} (h : E.regs .rdx = BitVec.ofNat 64 n) (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    ((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rdx) (.lit 1)) (.lit 0)).not).eval E = decide (n - 1 ≠ 0) := by
  show (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs .rdx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = _
  rw [h, subN h1, eqN, lt64 (by omega), lt64 (by omega)]
  by_cases hn : n - 1 = 0 <;> simp [hn]

theorem hw0_none (m : MachineData) {j : Nat} (he : ColKappa.colKappaSources[j]? = some none) {d : DataMem}
    {q : BitVec 64} (hw : word d (q + BitVec.ofNat 64 (16 * j)) = 0) : ∀ h : j < (ksOf m).length,
    word d (q + BitVec.ofNat 64 (16 * j)) = (if ((ksOf m)[j]'h).isSome then 1 else 0) := fun h => by
  rw [ks_get m h he]; exact hw

theorem hw8_none (m : MachineData) {j : Nat} (he : ColKappa.colKappaSources[j]? = some none) {d : DataMem}
    {q : BitVec 64} : ∀ (h : j < (ksOf m).length) v, (ksOf m)[j]'h = some v →
    word d (q + BitVec.ofNat 64 (16 * j + 8)) = v := fun h v hv => by
  rw [ks_get m h he] at hv; exact absurd hv nofun

theorem hw0_some (m : MachineData) {j s : Nat} {a : ColKappa.Adj}
    (he : ColKappa.colKappaSources[j]? = some (some (s, a))) {d : DataMem} {q : BitVec 64}
    (hw : word d (q + BitVec.ofNat 64 (16 * j)) = 1) : ∀ h : j < (ksOf m).length,
    word d (q + BitVec.ofNat 64 (16 * j)) = (if ((ksOf m)[j]'h).isSome then 1 else 0) := fun h => by
  rw [ks_get m h he]; exact hw

theorem hw8_some (m : MachineData) {j s : Nat} {a : ColKappa.Adj}
    (he : ColKappa.colKappaSources[j]? = some (some (s, a))) {d : DataMem} {q : BitVec 64}
    (hw : word d (q + BitVec.ofNat 64 (16 * j + 8)) = srcVal (lmOf m) (tauOf m) s + ColKappa.adjV (lbOf m) a) :
    ∀ (h : j < (ksOf m).length) v, (ksOf m)[j]'h = some v → word d (q + BitVec.ofNat 64 (16 * j + 8)) = v :=
  fun h v hv => by
    rw [ks_get m h he] at hv
    rw [← Option.some.inj hv]; exact hw

variable [XHost] [AllocModel]

/-- **What a column keeps**: writes to its kappa entry alone. -/
theorem turn_keep {m : MachineData} (hpre : Pre m) {d0 : DataMem} {blk q : BitVec 64} {j : Nat}
    {st st1 : MachineState} (hb : KLB m d0 blk q j st)
    (hf : SameOutside st.data.dmem st1.data.dmem (InRange (q + BitVec.ofNat 64 (16 * j)) 16))
    (hk : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df)
    (hlv : ∀ x, live st1.data.dmem x = live st.data.dmem x)
    (hw0 : ∀ h : j < (ksOf m).length, word st1.data.dmem (q + BitVec.ofNat 64 (16 * j)) =
      (if ((ksOf m)[j]'h).isSome then 1 else 0))
    (hw8 : ∀ (h : j < (ksOf m).length) v, (ksOf m)[j]'h = some v →
      word st1.data.dmem (q + BitVec.ofNat 64 (16 * j + 8)) = v) :
    KFix m d0 st1 ∧ WordsAt st1.data.dmem (F m) (valW m) ∧ Src m d0 blk st1.data.dmem ∧ Kb m d0 q st1.data.dmem ∧
      KsUpTo st1.data.dmem q (ksOf m) (j + 1) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hj := hb.jlt
  have hnc : nCols = 158 := rfl
  have hqn := hb.kb.nw
  unfold NoWrap at hqn
  have hX : ∀ a, InRange (q + BitVec.ofNat 64 (16 * j)) 16 a → d0.get? a = none := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := in_off' ha
    rw [off2]; exact hb.kb.f0 _ (by omega)
  have hwm : ∀ o, o + 8 ≤ 944 → ∀ i < 8, ¬InRange (q + BitVec.ofNat 64 (16 * j)) 16
      (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi hx => by
    have := frame_some hpre hb.fx.k0 (o := o) (j := i) (by omega)
    rw [hX _ hx] at this; exact absurd this (by decide)
  have ap := hb.ap
  have hbn := hb.src.nw
  unfold Apart at ap
  unfold NoWrap at hbn
  have hqj : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  refine ⟨KFix.fresh hpre hb.fx hf hX hk hdf hlv, hb.vw.keep hf fun p hp => hwm p.1 (by
      have := valW_off m p hp; omega), hb.src.keep hf (fun o h1 h2 => hwm o (by omega)) (fun i hi hx => by
      rw [inRange_iff (by rw [hqj]; omega), hqj, toNat_add_ofNat _ _ (by omega)] at hx
      omega) (hlv _), ⟨hb.kb.ne, hb.kb.nw, hb.kb.f0, hb.kb.map.of_kept hk, hb.kb.rg, (hlv _).trans hb.kb.lv⟩,
    fun i hi hij => ?_⟩
  have hwq : ∀ o, o + 8 ≤ 16 * j →
      word st1.data.dmem (q + BitVec.ofNat 64 o) = word st.data.dmem (q + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun x hx hin => by
      rw [inRange_iff (by rw [hqj]; omega), hqj, off2, toNat_add_ofNat _ _ (by omega)] at hin
      omega
  rcases Nat.lt_or_ge i j with hlt | hge
  · obtain ⟨e0, e8⟩ := hb.done i hi hlt
    exact ⟨(hwq _ (by omega)).trans e0, fun v hv => (hwq _ (by omega)).trans (e8 v hv)⟩
  · obtain rfl : i = j := by omega
    exact ⟨hw0 hi, hw8 hi⟩

omit [XHost] in
/-- Column `j`'s source entry, as words (in term mode: see `ents_keep`). -/
theorem src_cases {m : MachineData} {d0 : DataMem} {blk : BitVec 64} {d : DataMem} (h : Src m d0 blk d) {j : Nat}
    (hj : j < nCols) :
    (∃ s a, ColKappa.colKappaSources[j]? = some (some (s, a)) ∧ word d (blk + BitVec.ofNat 64 (24 * j)) = 1 ∧
      word d (blk + BitVec.ofNat 64 (24 * j + 8)) = BitVec.ofNat 64 s ∧
      word d (blk + BitVec.ofNat 64 (24 * j + 16)) = ColKappa.adjV (lbOf m) a) ∨
    ((∀ s a, ColKappa.colKappaSources[j]? ≠ some (some (s, a))) ∧ word d (blk + BitVec.ofNat 64 (24 * j)) = 0) :=
  ent_cases (h.ent j hj)

/-- **A column's leaf** back at the head or past the map, its kappa entry's words given. -/
theorem turn_fin {k : Nat} {m : MachineData} (hpre : Pre m) {d0 : DataMem} {blk q : BitVec 64} {j : Nat}
    {st : MachineState} (hb : KLB m d0 blk q j st)
    (hwf : (Env.ofMachine st.data [(Fb m, 960), (blk + BitVec.ofNat 64 (24 * j), 24),
      (q + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) 0).WF)
    (S : SState) (st1 : MachineState)
    (hm1 : Match (Env.ofMachine st.data [(Fb m, 960), (blk + BitVec.ofNat 64 (24 * j), 24),
      (q + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) 0) S st1.data)
    (hww : writesWithin S [(2, 0, 16)] = true) (hkp : kps S [.rbx, .rbp, .r12, .r13, .r14, .r15] = true)
    (hax : S.reg .rax = some (.bin .add .W64 (.lit 16) (.reg .rax)))
    (hcx : S.reg .rcx = some (.bin .add .W64 (.lit 24) (.reg .rcx)))
    (hdx : S.reg .rdx = some (.bin .sub .W64 (.reg .rdx) (.lit 1))) (hsp : S.reg .rsp = some (.ptr 0 16))
    (hw0 : ∀ h : j < (ksOf m).length, word st1.data.dmem (q + BitVec.ofNat 64 (16 * j)) =
      (if ((ksOf m)[j]'h).isSome then 1 else 0))
    (hw8 : ∀ (h : j < (ksOf m).length) v, (ksOf m)[j]'h = some v →
      word st1.data.dmem (q + BitVec.ofNat 64 (16 * j + 8)) = v) :
    (j + 1 < nCols → st1.pc = Host.addrOf (k + 333) → KL k m d0 blk q (j + 1) st1) ∧
      (j + 1 = nCols → st1.pc = Host.addrOf (k + 352) → K352 k m d0 blk q st1) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hj := hb.jlt
  have hnc : nCols = 158 := rfl
  have hqn := hb.kb.nw
  unfold NoWrap at hqn
  have heq : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hbG := hb.kb.rg
  have hbw := AllocModel.base_nw
  unfold Apart at hbG
  unfold NoWrap at hbw
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nCols - j) := hb.rdx
  have f2 := frR hm1 hwf hww (r := 2) rfl (by decide)
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (q + BitVec.ofNat 64 (16 * j)) 16) := f2.mono
    fun a ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      rw [inRange_iff (by omega)]; omega
  have hlv : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq hf fun i hi hx => by
    rw [inRange_iff (by omega), heq, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  obtain ⟨k1, k2, k3, k4, k5⟩ := turn_keep hpre hb hf (hm1.kept hwf) hm1.df hlv hw0 hw8
  have hrs : rspOf st1.data = F m := ((reg_of hm1 hsp).trans (eval_ptr rfl 16)).trans (fb16 m)
  have hra : reg st1.data .rax = q + BitVec.ofNat 64 (16 * (j + 1) + 8) := by
    refine (reg_of hm1 hax).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
    rw [show st.data.regs.get64 .rax = q + BitVec.ofNat 64 (16 * j + 8) from hb.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 16 * (j + 1) + 8 = (16 * j + 8) + 16 by omega, ← off2, BitVec.add_comm]
    rw [off2, off2]
  have hrc : reg st1.data .rcx = blk + BitVec.ofNat 64 (24 * (j + 1) + 16) := by
    refine (reg_of hm1 hcx).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rcx) = _
    rw [show st.data.regs.get64 .rcx = blk + BitVec.ofNat 64 (24 * j + 16) from hb.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 24 * (j + 1) + 16 = (24 * j + 16) + 24 by omega, ← off2, BitVec.add_comm]
    rw [off2, off2]
  have hrd : reg st1.data .rdx = BitVec.ofNat 64 (nCols - (j + 1)) := by
    refine (reg_of hm1 hdx).trans ?_
    show BinOp.apply .sub .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
    rw [hrdx, subN (by omega)]
    congr 1
  have hkr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := fun r hr =>
    reg_all hm1 hkp hr
  refine ⟨fun hlt hpc1 => ⟨hpc1, hlt, hrs, k1, k2, hra, hrc, hrd, (hkr .rbx (by simp)).trans hb.rbx,
    (hkr .rbp (by simp)).trans hb.rbp, (hkr .r14 (by simp)).trans hb.r14, (hkr .r15 (by simp)).trans hb.r15,
    k3, k4, hb.ap, k5⟩, fun heq1 hpc1 => ⟨hpc1, hrs, k1, (hkr .rbx (by simp)).trans hb.rbx,
    (hkr .rbp (by simp)).trans hb.rbp, (hkr .r14 (by simp)).trans hb.r14, (hkr .r15 (by simp)).trans hb.r15,
    k3, k4, hb.ap, heq1 ▸ k5⟩⟩

/-- **A column of the map.** -/
theorem stepK333 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {blk q : BitVec 64}
    {j : Nat} (st : MachineState) (h : KL k m d0 blk q j st) :
    Eventually (stepX) (fun st' => (j + 1 < nCols ∧ KL k m d0 blk q (j + 1) st') ∨
      (j + 1 = nCols ∧ K352 k m d0 blk q st')) st := by
  obtain ⟨hpc, hb⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := hb.fx.cf.kept
  have hk0 := hb.fx.k0
  have hnc : nCols = 158 := rfl
  have hj := hb.jlt
  have hbn := hb.src.nw
  have hqn := hb.kb.nw
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have a1 := fresh_ap hb.src.f0 hbn (by decide) (frameM hpre hk0).1 (by decide)
  have a2 := fresh_ap hb.kb.f0 hqn (by decide) (frameM hpre hk0).1 (by decide)
  have a3 := hb.ap
  unfold Apart at a1 a2 a3
  unfold NoWrap at hbn hqn hFn
  have heb : (blk + BitVec.ofNat 64 (24 * j)).toNat = blk.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  have heq : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hmb : Mapped st.data.dmem (blk + BitVec.ofNat 64 (24 * j)) 24 := hb.src.map.shift (by omega)
  have hmq : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * j)) 16 := hb.kb.map.shift (by omega)
  have hnb : NoWrap (blk + BitVec.ofNat 64 (24 * j)) 24 := by unfold NoWrap; omega
  have hnq : NoWrap (q + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; omega
  let E := Env.ofMachine st.data [(Fb m, 960), (blk + BitVec.ofNat 64 (24 * j), 24),
    (q + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hmb, hnb⟩, ⟨hmq, hnq⟩] [heb, heq, a1, a2, a3, hj, hnc, hbn, hqn, hFn]
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hb.rsp, fb16]
  have hrcx : st.data.regs.get64 .rcx = blk + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16 := by
    rw [off2]; exact hb.rcx
  have hrax : st.data.regs.get64 .rax = q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 := by
    rw [off2]; exact hb.rax
  have hal := fb_al hpre
  have hm : Match E SL st.data := by match_with using [SL] [hrsp, hrcx, hrax] [hal]
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nCols - j) := hb.rdx
  have hbG := hb.kb.rg
  have hbw := AllocModel.base_nw
  unfold Apart at hbG
  unfold NoWrap at hbw
  -- The words a leaf leaves in the kappa entry.
  have wq : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → S.regions = [960, 24, 16] → ∀ o, o + 8 ≤ 16 →
      word st1.data.dmem (q + BitVec.ofNat 64 (16 * j + o)) = (loadSym S.mem 2 o 8).eval E :=
    fun S st1 hm1 hrg o ho => by
    rw [← off2]; exact hm1.word hwf (r := 2) (sz := 16) (by rw [hrg]; rfl) rfl ho
  rcases src_cases hb.src hj with ⟨s, a, hsa, w0, w8, w16⟩ | ⟨hno, w0⟩
  · have l10 : E.load 1 0 4 = BitVec.ofNat 64 1 := by
      rw [load_eqN (r := 1) rfl hmb (by omega), BitVec.add_zero]
      exact wordN4' (hmb.mono (by omega)) (by omega) w0
    have l18 : E.load 1 8 8 = BitVec.ofNat 64 s := by
      rw [load_eq (r := 1) rfl hmb (by omega), off2]; exact w8
    have l116 : E.load 1 16 8 = ColKappa.adjV (lbOf m) a := by
      rw [load_eq (r := 1) rfl hmb (by omega), off2]; exact w16
    have hs8 : s < 8 := src_lt (by omega) hsa
    have hmB : Match E SLb st.data := hm.withBound (by
      show (E.load 1 8 8).toNat < 8
      rw [l18, lt64 (by omega)]; exact hs8)
    have hkv : kv.eval E = srcVal (lmOf m) (tauOf m) s + ColKappa.adjV (lbOf m) a := by
      show BinOp.apply .add .W64 (E.load 1 16 8)
        (E.load 0 (520 + (BinOp.apply .mul .W64 (E.load 1 8 8) (BitVec.ofNat 64 8)).toNat) 8) = _
      rw [l116, l18, mulN, lt64 (by omega), show 520 + s * 8 = (504 + 8 * s) + 16 by omega,
        load_eq (r := 0) rfl hFm (by omega), Fb_add, hb.vw (504 + 8 * s, srcVal (lmOf m) (tauOf m) s)
          (List.mem_map.mpr ⟨s, List.mem_range.mpr hs8, rfl⟩)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
    ok_split k333b_ok with a1kp a1ax a1cx a1dx a1sp a1w0 a1w8 a1ww a1rg
    walk_open hp k333b hwf hpc hmB [l10, hrdx] [hj, hnc] as st1 hm1 hc1 hpc1
    · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = true := hc1.of_mem (by simp)
      rw [tagC l10 (by omega)] at hc
      exact absurd hc (by decide)
    · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = true := hc1.of_mem (by simp)
      rw [tagC l10 (by omega)] at hc
      exact absurd hc (by decide)
    · have hc : ((SBool.cmp .ult .W64 (.load 1 8 8) (.lit 8)).not).eval E = true := hc1.of_mem (by simp)
      rw [srcC l18 hs8] at hc
      exact absurd hc (by decide)
    · have hc : ((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rdx) (.lit 1)) (.lit 0)).not).eval E = true :=
        hc1.of_mem (by simp)
      rw [rdxC hrdx (by omega) (by omega)] at hc
      have hlt : j + 1 < nCols := by have := of_decide_eq_true hc; omega
      have hw0 : word st1.data.dmem (q + BitVec.ofNat 64 (16 * j)) = 1 := by
        have := wq _ st1 hm1 a1rg 0 (by omega); rw [Nat.add_zero, a1w0] at this; exact this
      have hw8 : word st1.data.dmem (q + BitVec.ofNat 64 (16 * j + 8)) =
          srcVal (lmOf m) (tauOf m) s + ColKappa.adjV (lbOf m) a := by
        have := wq _ st1 hm1 a1rg 8 (by omega); rw [a1w8, hkv] at this; exact this
      refine .done _ (.inl ⟨hlt, (turn_fin hpre hb hwf _ st1 hm1 a1ww a1kp a1ax a1cx a1dx a1sp
        (hw0_some m hsa hw0) (hw8_some m hsa hw8)).1 hlt hpc1⟩)
    · have hc : ((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rdx) (.lit 1)) (.lit 0)).not).eval E = false :=
        hc1.of_mem (by simp)
      rw [rdxC hrdx (by omega) (by omega)] at hc
      have heq1 : j + 1 = nCols := by have := of_decide_eq_false hc; omega
      have hw0 : word st1.data.dmem (q + BitVec.ofNat 64 (16 * j)) = 1 := by
        have := wq _ st1 hm1 a1rg 0 (by omega); rw [Nat.add_zero, a1w0] at this; exact this
      have hw8 : word st1.data.dmem (q + BitVec.ofNat 64 (16 * j + 8)) =
          srcVal (lmOf m) (tauOf m) s + ColKappa.adjV (lbOf m) a := by
        have := wq _ st1 hm1 a1rg 8 (by omega); rw [a1w8, hkv] at this; exact this
      refine .done _ (.inr ⟨heq1, (turn_fin hpre hb hwf _ st1 hm1 a1ww a1kp a1ax a1cx a1dx a1sp
        (hw0_some m hsa hw0) (hw8_some m hsa hw8)).2 heq1 hpc1⟩)
  · have l10 : E.load 1 0 4 = BitVec.ofNat 64 0 := by
      rw [load_eqN (r := 1) rfl hmb (by omega), BitVec.add_zero]
      exact wordN4' (hmb.mono (by omega)) (by omega) w0
    have he : ColKappa.colKappaSources[j]? = some none := by
      cases h : ColKappa.colKappaSources[j]? with
      | none =>
        rw [List.getElem?_eq_none_iff, cks_len] at h
        omega
      | some e =>
        rcases e with _ | ⟨s, a⟩
        · rfl
        · exact absurd h (hno s a)
    ok_split k333_ok with a1kp a1ax a1cx a1dx a1sp a1w0 a1ww a1rg b1kp b1si b1sp b1mem b1rg
    walk_open hp k333 hwf hpc hm [l10, hrdx] [hj, hnc] as st1 hm1 hc1 hpc1
    · have hc : ((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rdx) (.lit 1)) (.lit 0)).not).eval E = true :=
        hc1.of_mem (by simp)
      rw [rdxC hrdx (by omega) (by omega)] at hc
      have hlt : j + 1 < nCols := by have := of_decide_eq_true hc; omega
      have hw : word st1.data.dmem (q + BitVec.ofNat 64 (16 * j)) = 0 := by
        have := wq _ st1 hm1 a1rg 0 (by omega); rw [Nat.add_zero, a1w0] at this; exact this
      refine .done _ (.inl ⟨hlt, (turn_fin hpre hb hwf _ st1 hm1 a1ww a1kp a1ax a1cx a1dx a1sp
        (hw0_none m he hw) (hw8_none m he)).1 hlt hpc1⟩)
    · have hc : ((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rdx) (.lit 1)) (.lit 0)).not).eval E = false :=
        hc1.of_mem (by simp)
      rw [rdxC hrdx (by omega) (by omega)] at hc
      have heq1 : j + 1 = nCols := by have := of_decide_eq_false hc; omega
      have hw : word st1.data.dmem (q + BitVec.ofNat 64 (16 * j)) = 0 := by
        have := wq _ st1 hm1 a1rg 0 (by omega); rw [Nat.add_zero, a1w0] at this; exact this
      refine .done _ (.inr ⟨heq1, (turn_fin hpre hb hwf _ st1 hm1 a1ww a1kp a1ax a1cx a1dx a1sp
        (hw0_none m he hw) (hw8_none m he)).2 heq1 hpc1⟩)
    · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = false := hc1.of_mem (by simp)
      rw [tagC l10 (by omega)] at hc
      exact absurd hc (by decide)
    · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = false := hc1.of_mem (by simp)
      rw [tagC l10 (by omega)] at hc
      exact absurd hc (by decide)

end

end X86.Pilot.LayoutOf
