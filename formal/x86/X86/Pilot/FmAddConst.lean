module

public import X86.Pilot.FmAddKit
public import X86.Pilot.XmulXAt

/-!
# `leaf::Formula::add`: the products, `try_map`, and `Const`

`clS_eval`: a walk's `vpclmulqdq` lanes as the carry-less product. `callT`: a call to `try_map` from a walk whose
frame (region 0) is `B`'s, its output at frame 64 and input at frame `o`: back with the reductions, the frame and the
red zone below it the only bytes written. `constOk`: `Const(v)` adds `w v` into the constant and returns.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg X86.Pilot.ReduceMap X86.Pilot.XmulXAt
open X86.Pilot.LeafBalanceModel (mulBase)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

theorem clS_eval0 [Labels] (E : Env) (a b b' : Sym) :
    (clS a b b' 0).eval E = (BitVec.clmul (a.eval E) (b.eval E)).extractLsb' 0 64 := by
  simp (disch := decide) only [clS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, lane_vext,
    BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem clS_eval1 [Labels] (E : Env) (a b b' : Sym) :
    (clS a b b' 1).eval E = (BitVec.clmul (a.eval E) (b.eval E)).extractLsb' 64 64 := by
  simp (disch := decide) only [clS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, lane_vext,
    BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb', lane_vlow, BitVec.getLsbD_ofNat8_toNat,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd]
  repeat (first | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64])

theorem red_clS [Labels] (E : Env) (a b b' : Sym) :
    red64 ((clS a b b' 0).eval E) ((clS a b b' 1).eval E) = mulF64 (a.eval E) (b.eval E) := by
  rw [clS_eval0, clS_eval1]; rfl

/-- The two-turn loop's flag on its first exit. -/
def flagS : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rsi) (.lit 1))) (.lit 1)) (.lit 0)).not

theorem flagS_eval [Labels] (E : Env) : flagS.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rsi)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

variable [XHostV] [AllocModel]

/-- `try_map`'s red zone: 8 bytes below the frame, the callee's return slot. -/
def zB (m : MachineData) : BitVec 64 := B m - BitVec.ofNat 64 8

/-- **A call to `try_map`** from a walk over the frame: back with frame 64 and 72 the reductions of the input's two
products at frame `o`. -/
theorem callT {k i0 o : Nat} (htm : Spec (Labels.label tmL) ReduceMap.Pre ReduceMap.Post) {m : MachineData}
    (hpre : Pre m) (ho : 80 ≤ o ∧ o + 32 ≤ 168) {d0 : MachineData} {R' : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d0 ((B m, 224) :: R') (fun _ => 0) ret) S st.data)
    (hpc : Stop.Ok (Env.ofMachine d0 ((B m, 224) :: R') (fun _ => 0) ret) k st (.call tmL i0))
    (hcf : CallFrame m (B m) (ws m) st.data) (htk : tmOk S o = true) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → rspOf st2.data = B m + BitVec.ofNat 64 16 →
      (∀ j < 2, word st2.data.dmem (B m + BitVec.ofNat 64 (64 + 8 * j)) =
        red64 (word st.data.dmem (B m + BitVec.ofNat 64 (o + 16 * j)))
          (word st.data.dmem (B m + BitVec.ofNat 64 (o + 16 * j + 8)))) →
      CallFrame m (B m) (ws m) st2.data →
      SameOutside st.data.dmem st2.data.dmem (fun q => InRange (B m + BitVec.ofNat 64 64) 16 q ∨
        InRange (zB m) 16 q) →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) → Eventually stepX R st2) :
    Eventually stepX R st := by
  simp only [tmOk, Bool.and_eq_true, beq_iff_eq] at htk
  obtain ⟨⟨hdi, hsi⟩, hsp⟩ := htk
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hsp1 : rspOf st.data = B m + BitVec.ofNat 64 8 := (hm.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have hdi1 : outOf st.data = B m + BitVec.ofNat 64 64 := (hm.regs .rdi _ hdi).trans (eval_ptr rfl 64)
  have hsi1 : inOf st.data = B m + BitVec.ofNat 64 o := (hm.regs .rsi _ hsi).trans (eval_ptr rfl _)
  have hz : zOf st.data = zB m := by
    unfold zOf zB
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_below (by omega)]
    omega
  have hzn : (zB m).toNat = (B m).toNat - 8 := toNat_below (by omega)
  have hbm := bMap hpre hcf.kept
  have hbn := bNw hpre
  unfold NoWrap at hbn
  have hb64 : (B m + BitVec.ofNat 64 64).toNat = (B m).toNat + 64 := toNat_add_ofNat _ _ (by omega)
  have hbo : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hP : ReduceMap.Pre st.data := by
    obtain ⟨zm, zn⟩ := part_ok hpre.stk.wMap hpre.stk.wNw hcf.kept (b := zB m) (n := 24) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega, by rw [hz]; exact zm,
      by rw [hz]; exact zn, ?_, ?_, ?_⟩
    · rw [hdi1]; exact hbm.shift (by omega)
    · rw [hdi1]; unfold NoWrap; rw [hb64]; omega
    · rw [hsi1]; exact hbm.shift (by omega)
    · rw [hsi1]; unfold NoWrap; rw [hbo]; omega
    · rw [hdi1, hsi1]; unfold Apart; rw [hb64, hbo]; omega
    · rw [hdi1, hz]; unfold Apart; rw [hb64, hzn]; omega
    · rw [hsi1, hz]; unfold Apart; rw [hbo, hzn]; omega
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬(InRange (B m + BitVec.ofNat 64 64) 16 (B m + BitVec.ofNat 64 p.1 +
      BitVec.ofNat 64 j) ∨ InRange (zB m) 16 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := by
    intro p hp j hj h
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only at h; rw [← add_ofNat_add] at h
       rcases h with h | h
       · rw [inRange_iff (by rw [hb64]; omega), hb64, toNat_add_ofNat _ _ (by omega)] at h; omega
       · rw [inRange_iff (by rw [hzn]; omega), hzn, toNat_add_ofNat _ _ (by omega)] at h; omega)
  refine CallFrame.step (env := Env.ofMachine d0 ((B m, 224) :: R') (fun _ => 0) ret) hcf hpc htm hP
    (X := fun q => InRange (B m + BitVec.ofNat 64 64) 16 q ∨ InRange (zB m) 16 q)
    (fun d' hq => ⟨by rw [← hdi1, ← hz]; exact hq.2.1, hq.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  refine cont st2 hpc2 (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun j hj => ?_) hcf2
    (by rw [← hdi1, ← hz]; exact hq.2.1) hcs2
  have := hq.1 j hj
  rw [hdi1, hsi1, ← add_ofNat_add, ← add_ofNat_add, ← add_ofNat_add] at this
  exact this

omit [XHostV] [AllocModel] in
theorem kAt_xor (d d' : DataMem) (k a b : BitVec 64) (h0 : word d' k = word d k ^^^ b)
    (h8 : word d' (k + 8#64) = word d (k + 8#64) ^^^ a) : kAt d' k = kAt d k ^^^ pair a b := by
  unfold kAt; rw [h0, h8, pair_xor]

/-- **`Const(v)`**: the constant gains `w v`. -/
theorem constOk {k : Nat} : ConstOk k := by
  intro hp hc m hpre v hv
  have hd := hpre.dec
  rw [hv] at hd
  cases hd with
  | const htag hmap hval =>
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hwf : (EE m (Host.addrOf (k + 41)).toBitVec).WF := ee_wf hpre
  have hm : Match (EE m (Host.addrOf (k + 41)).toBitVec) (SE 0) m := ee_match hpre (by decide) htag
  ok_split wE0_ok with htk hpr hbx h13 hpu hww hr
  walk_leaves hp wE0 hwf rfl hm [] as st1 hm1 hc1 hpc1
  · have hcf := cf_entry hpre hm1 hpu hr
    have hfr1 := fr_entry hpre hwf hm1 hww
    simp only [prodsAt, Bool.and_eq_true, beq_iff_eq] at hpr
    obtain ⟨⟨⟨p0, p1⟩, p2⟩, p3⟩ := hpr
    have hW : ∀ o, o + 8 ≤ 224 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym wE0.S0.mem 0 o 8).eval (EE m (Host.addrOf (k + 41)).toBitVec) :=
      fun o ho => hm1.word hwf (r := 0) (sz := 224) (by rw [hr]; rfl) rfl ho
    have hl8 : (EE m (Host.addrOf (k + 41)).toBitVec).load 1 8 8 = v := by
      rw [load_eq (r := 1) rfl hmap (by decide)]; exact hval
    refine callT hc.tm hpre (o := 96) (by decide) hm1 hpc1 hcf htk fun st2 hpc2 hsp2 hred hcf2 hfr2 hcs2 => ?_
    have hlo : word st2.data.dmem (B m + BitVec.ofNat 64 64) = XmulXAt.mulF64 (loOf m) v := by
      have := hred 0 (by decide)
      rw [hW 96 (by decide), hW 104 (by decide), p0, p1, red_clS] at this
      exact this.trans (by rw [show (Sym.load 1 8 8).eval _ = _ from hl8]; rfl)
    have hhi : word st2.data.dmem (B m + BitVec.ofNat 64 72) = XmulXAt.mulF64 (hiOf m) v := by
      have := hred 1 (by decide)
      rw [hW 112 (by decide), hW 120 (by decide), p2, p3, red_clS] at this
      exact this.trans (by rw [show (Sym.load 1 8 8).eval _ = _ from hl8]; rfl)
    have hk2 := hcf2.kept
    have hbm2 := bMap hpre hk2
    have hkm2 : Mapped st2.data.dmem (kP m) 16 := hpre.kM.of_kept hk2
    have hbn := bNw hpre
    have hkN := hpre.kN
    have hkW := hpre.kW
    unfold NoWrap at hbn hkN
    unfold Apart at hkW
    have hbk : (kP m).toNat + 16 ≤ (B m).toNat ∨ (B m).toNat + 224 ≤ (kP m).toNat := by omega
    let E := Env.ofMachine st2.data [(B m, 224), (kP m, 16)] (fun _ => 0) 0
    have hwf2 : E.WF := by
      clear hkW
      env_auto
    have hm2 : Match E SK st2.data := by
      have h0 : Match E (init [224, 16] [(.rsp, .ptr 0 16)]) st2.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
      refine (h0.withAlias ?_).withAlias ?_
      · rw [Env.base_eq (b := B m) (n := 224) rfl, ofInt_natLit]
        show st2.data.regs.get64 .rbx = _
        rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx]
        exact eval_ptr rfl 64
      · rw [Env.base_eq (b := kP m) (n := 16) rfl, ofInt_natLit, add_ofNat_zero]
        show st2.data.regs.get64 .r13 = _
        rw [hcs2 .r13 rfl, hm1.regs .r13 _ h13]
        rfl
    ok_split wK_ok with ksp kpo k0 k8 kww kr
    walk_leaves hp wK hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
    refine .done _ ?_
    obtain ⟨e1, e2, e3⟩ := exitR hcf2.words hbm2 hm3 ksp kpo hpc3
    have hK : ∀ o, o + 8 ≤ 16 →
        word st3.data.dmem (kP m + BitVec.ofNat 64 o) = (loadSym wK.S0.mem 1 o 8).eval E :=
      fun o ho => hm3.word hwf2 (r := 1) (sz := 16) (by rw [kr]; rfl) rfl ho
    have hL : ∀ o, o + 8 ≤ 224 → E.load 0 o 8 = word st2.data.dmem (B m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hbm2 ho
    have hL1 : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = word st2.data.dmem (kP m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl hkm2 ho
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (kP m) 16) := by
      refine (frR hm3 hwf2 kww (r := 1) rfl rfl).mono fun p ⟨q, hq, h1, h2⟩ => ?_
      simp only [List.mem_singleton] at hq
      subst hq
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
    have hbz : (zB m).toNat = (B m).toNat - 8 := toNat_below (by omega)
    have hb64 : (B m + BitVec.ofNat 64 64).toNat = (B m).toNat + 64 := toNat_add_ofNat _ _ (by omega)
    have hf : SameOutside m.dmem st3.data.dmem
        (fun q => InRange (W (nK m) m) (stack + nK m) q ∨ InRange (kP m) 16 q) :=
      ((hfr1.trans hfr2).trans hf3).mono fun q h => by
        rcases h with (h | h | h) | h
        · exact .inl (frame_in hpre h)
        · exact .inl (win_of hpre (by rw [hb64]; omega) (by rw [hb64]; omega) h)
        · exact .inl (win_of hpre (by rw [hbz]; omega) (by rw [hbz]; omega) h)
        · exact .inr h
    have hk3 : Kept m.dmem st3.data.dmem := hk2.trans (hm3.kept hwf2)
    have hkm : ∀ o, o + 8 ≤ 16 →
        word st2.data.dmem (kP m + BitVec.ofNat 64 o) = word m.dmem (kP m + BitVec.ofNat 64 o) := by
      intro o ho
      refine (hfr1.trans hfr2).word fun i hi h => ?_
      rw [← add_ofNat_add] at h
      have hw : InRange (W (nK m) m) (stack + nK m) (kP m + BitVec.ofNat 64 (o + i)) := by
        rcases h with h | h | h
        · exact frame_in hpre h
        · exact win_of hpre (by rw [hb64]; omega) (by rw [hb64]; omega) h
        · exact win_of hpre (by rw [hbz]; omega) (by rw [hbz]; omega) h
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hw
      omega
    have hres : res m = (ts0 m, kv0 m ^^^ mulBase (wOf m) v) := by rw [res, hv]; rfl
    have hk0 := hkm 0 (by decide)
    have hk8 := hkm 8 (by decide)
    simp only [add_ofNat_zero] at hk0
    have hkv : kAt st3.data.dmem (kP m) = kv0 m ^^^ mulBase (wOf m) v := by
      have w0 : word st3.data.dmem (kP m) = word m.dmem (kP m) ^^^ XmulXAt.mulF64 (loOf m) v := by
        have := hK 0 (by decide)
        rw [add_ofNat_zero, k0] at this
        rw [this, ← hk0, ← hlo]
        show BinOp.apply .xor .W64 (E.load 1 0 8) (E.load 0 64 8) = _
        rw [hL1 0 (by decide), hL 64 (by decide), add_ofNat_zero]
        simp only [BinOp.apply, low_W64, ext_W64]
      have w8 : word st3.data.dmem (kP m + 8#64) = word m.dmem (kP m + 8#64) ^^^ XmulXAt.mulF64 (hiOf m) v := by
        have := hK 8 (by decide)
        rw [k8] at this
        rw [this, ← hk8, ← hhi]
        show BinOp.apply .xor .W64 (E.load 1 8 8) (E.load 0 72 8) = _
        rw [hL1 8 (by decide), hL 72 (by decide)]
        simp only [BinOp.apply, low_W64, ext_W64]
      rw [kAt_xor m.dmem st3.data.dmem (kP m) _ _ w0 w8]
      unfold kv0 mulBase wOf
      rw [hi_pair', lo_pair']
    have hmid := mid_keep hpre hf hk3 (n := 0) (by have := hpre.fit; rw [hv] at this; simpa [cnt] using this)
    rw [hkv] at hmid
    rw [hres]
    exact ⟨e1, e2, hmid, e3, KeptOut.of_kept hk3 _, hm3.df.trans hcf2.df⟩
  · have h : flagS.eval _ = false := hc1.1
    rw [flagS_eval] at h
    exact absurd h (by decide)

end

end X86.Pilot.FmAdd
