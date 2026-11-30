module

public import X86.Pilot.NC3BodyS298Defs
public import X86.Pilot.NC3BodyS298Walks

/-!
# `product::polynomial`'s pool task (`New_call_3`): after a `map_sums`

Back from `map_sums` number `v` (312): on to the next (298) or, after the last, `j < tasks.len` (the `ud2` leaf
refuted by `BPS298.tLen`), `splat(tasks[j])` at frame 224, to sums chunk 0's head (327) (`bstep`).
-/

namespace X86.Pilot.NC3BodyS298Next

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS298Defs X86.Pilot.NC3BodyS298Walks

@[expose] public section

theorem tkS_eq : tkS = .bin .add .W64 (.load 2 16 8) (.bin .shl .W64 (.load 0 96 8) (.lit 4)) := by decide +kernel

theorem shl4 {j : Nat} (_hj : 16 * j < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * j) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits, Nat.reducePow]
  omega

theorem v_eq {v : Nat} (hv : v < 24) :
    (BitVec.ofNat 64 (1024 * (v + 1)) == BitVec.ofNat 64 24576) = decide (v = 23) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
    omega
  · rintro rfl
    rfl

theorem bc_lane [Labels] (E : Env) {t : Nat} (ht : t < 4) : (Sym.vlane bcV t).eval E = E.load 3 (8 * (t % 2)) 8 := by
  obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  all_goals simp only [bcV, Sym.eval, VSym.eval, VUn.apply]
  all_goals lane_simp
  all_goals rfl

variable [AllocModel] [XHost]

/-- **After `map_sums` number `v`**: the next, or the weight and sums chunk 0. -/
theorem bstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPS298 m) {c : Cf} {i j : Nat}
    {d0 : DataMem} {sp bp : BitVec 64} {v : Nat} (st : MachineState) (hH : C312 k c m i j d0 sp bp v st) :
    Eventually stepX (fun st' => H298 k c m i j d0 sp bp (v + 1) st' ∨ (v = 23 ∧ H327 k c m i j d0 sp bp 0 st'))
      st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have hv := hH.lv
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  have hjt : j < (tkN m).toNat := Nat.lt_of_lt_of_le hB.lt (hb.tLen i hI.ge hI.lt)
  have cN := hb.clo.nw
  have tN := hb.tks.nw
  have cK := hb.clo.k
  have tK := hb.tks.k
  have tC := hb.tC
  unfold NoWrap at cN tN
  unfold Apart KN at cK tK
  unfold Apart at tC
  have htj : (tkP m + BitVec.ofNat 64 (16 * j)).toNat = (tkP m).toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hmC : Mapped st.data.dmem (fcP m) 32 := hb.clo.map.of_kept hk
  have hmT : Mapped st.data.dmem (tkP m + BitVec.ofNat 64 (16 * j)) 16 :=
    (mapped_sub hb.tks.map hb.tks.nw (by rw [htj]; omega) (by rw [htj]; omega)).of_kept hk
  have hnT : (tkP m + BitVec.ofNat 64 (16 * j)).toNat + 16 ≤ 2 ^ 64 := by rw [htj]; omega
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56), (fcP m, 32), (tkP m + BitVec.ofNat 64 (16 * j), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have h88 : E.load 0 88 8 = fcP m := by rw [load_eq rfl hmF (by decide)]; exact hI.fx.c88
  have h96 : E.load 0 96 8 = BitVec.ofNat 64 j := by rw [load_eq rfl hmF (by decide)]; exact hB.w96
  have hc16 : E.load 2 16 8 = tkP m := by
    rw [load_eq (r := 2) rfl hmC (by decide)]; exact rdIW hpre hI hb.clo (by decide)
  have hc24 : E.load 2 24 8 = tkN m := by
    rw [load_eq (r := 2) rfl hmC (by decide)]; exact rdIW hpre hI hb.clo (by decide)
  have hm0 : Match E (fr [32, 16]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  have hm1 : Match E ((fr [32, 16]).withAlias (.load 0 88 8) 2 0) st.data := hm0.withAlias (by
    rw [Env.base_eq (b := fcP m) (n := 32) rfl]
    show E.load 0 88 8 = _
    rw [h88, BitVec.ofInt_ofNat, BitVec.add_zero])
  have hm : Match E SB0 st.data := hm1.withAlias (by
    rw [tkS_eq, Env.base_eq (b := tkP m + BitVec.ofNat 64 (16 * j)) (n := 16) rfl]
    show BinOp.apply .add .W64 (E.load 2 16 8) (BinOp.apply .shl .W64 (E.load 0 96 8) (BitVec.ofNat 64 4)) = _
    rw [hc16, h96, shl4 (by omega), BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64])
  ok_split NC3BodyS298Walks.wB_ok with f0 cx0 dx0 kp0 ww0 rg0 f2 r12 r15 kp2 ws2 ww2 rg2
  unfold frOk at f0 f2
  ok_split f0 with sp0 bp0
  ok_split f2 with sp2 bp2
  unfold kp at kp0 kp2
  have hcv : ∀ b : Bool, cV.eval E = b → (b = true ↔ v ≠ 23) := fun b h => by
    have e : cV.eval E = !(BitVec.ofNat 64 (1024 * (v + 1)) == BitVec.ofNat 64 24576) := by
      show (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 24576))) = _
      rw [hH.r12]
      rfl
    rw [← h, e, v_eq hv]
    simp
  walk_leaves hp NC3BodyS298Walks.wB hwf hH.pc hm []
  · -- The next `map_sums`.
    have hf := frW hm' hwf ww0 (m := m) (sz := 35584) rfl (by decide)
    have hno : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => by simp at hq
    have hwd : ∀ a, word st'.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => hno _ h
    have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' kp0 hq
    have hbk := bk_keep hpre hB hf (fun p h => absurd h (hno p)) (fun p h => absurd h (hno p))
      ((reg_of hm' sp0).trans (eval_ptr rfl 32)) ((reg_of hm' bp0).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
      (hkp .rbx (by simp)) (hkp .r13 (by simp)) (hkp .r14 (by simp)) hm'.df (hm'.kept hwf)
    have h1 := (hcv _ hc.1).mp rfl
    refine .done _ (.inl ⟨hpc', kt_of hH.kt hbk fun o _ => hwd _, fun w hw => (hwd _).trans (hH.acc w hw),
      by omega, ?_, ?_, by rw [hkp .r12 (by simp), hH.r12, show 1024 * (v + 1) = 1024 * v + 1024 by omega],
      fun t w a b c => (hwd _).trans (hH.bits t w a b c), fun e he h hh => (hwd _).trans (hH.blk e he h hh)⟩)
    · rw [reg_of hm' cx0]
      show st.data.regs.get64 .r15 = _
      rw [hH.r15, show 38400 - 8 * (v + 1) = 38400 - 8 * v - 8 by omega]
    · rw [reg_of hm' dx0]
      show E.load 0 224 8 = _
      rw [load_eq rfl hmF (by decide), show 64 * (v + 1) = 64 * v + 64 by omega]
      exact hH.w224
  · -- `j ≥ tasks.len`: refuted.
    have h1 := hc.1
    change (!(CmpOp.apply .ult .W64 (E.load 0 96 8) (E.load 2 24 8))) = true at h1
    rw [h96, hc24] at h1
    have hlt : (BitVec.ofNat 64 j).ult (tkN m) = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hjt
    simp only [CmpOp.apply, low_W64, hlt] at h1
    exact absurd h1 (by decide)
  · -- Sums chunk 0.
    have hf := frW hm' hwf ww2 (m := m) (sz := 35584) rfl (by decide)
    have hX : ∀ p, limF m [(0, 224, 256)] p → Lo m p ∧ Cs m p := fun p hp =>
      ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
    have hA := av_lim (m := m) (lim := [(0, 224, 256)]) (by decide) (by decide) (by decide)
    have hkp : ∀ q ∈ [Reg64.rbx, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' kp2 hq
    have hbk := bk_keep hpre hB hf (fun p h => .inl (hX p h)) (fun p h _ => hA p h)
      ((reg_of hm' sp2).trans (eval_ptr rfl 32)) ((reg_of hm' bp2).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
      (hkp .rbx (by simp)) (hkp .r13 (by simp)) (hkp .r14 (by simp)) hm'.df (hm'.kept hwf)
    have kw : ∀ o, o + 8 ≤ 35584 → (o + 8 ≤ 224 ∨ 256 ≤ o) → fw m st'.data.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 => fw_keep hpre hf h1 fun p hp => by
        have := limF_in (m := m) (lim := [(0, 224, 256)]) (lo := 224) (hi := 256) (by decide) p hp
        omega_only [this, h2]
    have hns : ∀ p, limF m [(0, 224, 256)] p → ¬InRange sp 49152 p := fun p h hs => by
      obtain ⟨b, hb', rfl⟩ := in_off hs
      exact stk_some hpre hI.k0 (hX _ h).1 (hB.snb.fresh b hb')
    have hnb : ∀ p, limF m [(0, 224, 256)] p → ¬InRange bp 307200 p := fun p h hs => by
      obtain ⟨b, hb', rfl⟩ := in_off hs
      exact stk_some hpre hI.k0 (hX _ h).1 (hB.bnb.fresh b hb')
    have h23 : v = 23 := Classical.byContradiction fun hne => absurd ((hcv _ hc.2.1).mpr hne) (by decide)
    have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym NC3BodyS298Walks.wB.S2.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [rg2]; rfl) rfl ho
    subst h23
    refine .done _ (.inr ⟨rfl, hpc', kt_of hH.kt hbk fun o ho => kw o (by omega) (by omega), by decide,
      reg_of hm' r12, ?_, fun t ht => ?_, fun e he h hh => (kw _ (by omega) (by omega)).trans (hH.blk e he h hh),
      fun w hw => ?_⟩)
    · rw [reg_of hm' r15]
      show E.load 0 80 8 = _
      rw [load_eq rfl hmF (by decide)]
      exact hB.w80
    · rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp ws2 t (List.mem_range.mpr ht)), bc_lane E ht,
        load_eq (r := 3) rfl hmT (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        rdIW hpre hI hb.tks (by omega)]
      rfl
    · rw [(acc_keep hH.acc hB.snb.nw hf hns) w hw]
      simp

end

end X86.Pilot.NC3BodyS298Next
