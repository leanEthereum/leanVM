module

public import X86.Pilot.NC3BodyS168Call
public import X86.Pilot.NC3BodyIface

/-!
# `product::polynomial`'s pool task (`New_call_3`): the `embed_run`s

Back from `embed_run` number `e` (175): the next one's head (`bstep`, `e < 4`), or after the last run 0's head (186),
the run loop's constants in YMM8 to YMM12 (`fstep`); with `estep`, `s168`.
-/

namespace X86.Pilot.NC3BodyS168

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyS93Defs
open X86.Pilot.NC3BodyS168Defs X86.Pilot.NC3BodyS168Walks X86.Pilot.NC3BodyS168Call

@[expose] public section

/-- A frame pointer at an offset that is a number. -/
theorem ptr_n [Labels] {E : Env} {b : BitVec 64} {sz : Nat} (h : E.regions[0]? = some (b, sz)) {x : Int} {n : Nat}
    (hx : x = n) : (Sym.ptr 0 x).eval E = b + BitVec.ofNat 64 n := by
  subst hx; exact eval_ptr h n

theorem sub1 {n : Nat} (h1 : 1 ≤ n) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

variable [AllocModel] [XHost]

omit [XHost] in
/-- `Kz` in a later state with `Bk`, the sums and `Kz`'s frame words. -/
theorem kz_of {c : Cf} {m : MachineData} {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {r z : Nat}
    {st st' : MachineState} (hK : Kz c m i j d0 sp bp r z st) (hbk : Bk c m i j d0 sp bp st')
    (hacc : Acc c m i (j - loN m i) st'.data.dmem sp)
    (hw : ∀ o, 152 ≤ o → o + 8 ≤ 296 → fw m st'.data.dmem o = fw m st.data.dmem o) :
    Kz c m i j d0 sp bp r z st' :=
  ⟨kr_of hK.kr hbk (fun o ho => hw o (by omega) (by omega)) hacc, hK.lr, hK.lz,
    (hw 192 (by omega) (by omega)).trans hK.w192, (hw 200 (by omega) (by omega)).trans hK.w200,
    (hw 208 (by omega) (by omega)).trans hK.w208, fun c' hc' => (hw _ (by omega) (by omega)).trans (hK.pos c' hc')⟩

/-- **Back from `embed_run` number `e < 4`**: the next one's head. -/
theorem bstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp bp : BitVec 64} {r z e : Nat} (he4 : e < 4) (st : MachineState) (hC : C175 k c m i j d0 sp bp r z e st) :
    Eventually stepX (H168 k c m i j d0 sp bp r z (e + 1)) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hC.kz
  have hB := hK.kr.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  obtain ⟨lf, hfe, hE⟩ := wB_some he4
  unfold bLeaf at hE
  ok_split hE with hstop hreg hfr h15 h12 hkp hww
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  unfold kp at hkp
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have h12' : st.data.regs.get64 .r12 = (Sym.ptr 0 (736 + 2048 * (e : Int))).eval E := by
    rw [hC.r12]; exact (ptr_e (E := E) rfl 736 e).symm
  have hm : Match E (SBk e) st.data := by match_auto using [SBk, fr] [hI.rsp, hI.fx.rbp, hC.r15, h12']
  refine walk_then hp hfe hwf ⟨by simp only [hstop]; trivial, trivial⟩ hC.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  rw [hstop] at hpc'
  have hf1 := frW hm' hwf hww (m := m) (sz := 35584) rfl (by decide)
  have hk1 := hm'.kept hwf
  have hno : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => by simp at hq
  have kw : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
    fw_keep hpre hf1 ho fun p hp => absurd hp (hno p)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hbk := bk_keep hpre hB hf1 (fun p hp => absurd hp (hno p)) (fun p hp => absurd hp (hno p))
    ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
    (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
  have hacc := acc_keep hK.kr.acc hB.snb.nw hf1 fun p hp => absurd hp (hno p)
  refine .done _ ⟨hpc', kz_of hK hbk hacc fun o _ ho => kw o (by omega), by omega, reg_of hm' h15,
    by rw [reg_of hm' h12]; exact ptr_n rfl (by omega), (kw 104 (by decide)).trans hC.w104,
    fun c' hc' n hn l hl => (kw _ (by omega)).trans (hC.ext c' hc' n hn l hl),
    bitsT_keep hC.bits (.inl (by have := hK.lr; have := hK.lz; omega)) hB.bnb.nw hf1 fun p hp => absurd hp (hno p)⟩

/-- The constants' regions at 175. -/
abbrev RF (m : MachineData) : List (BitVec 64 × Nat) :=
  [(F m, 35584), (SA m, 56), (t3, 32), (t5, 16), (t6, 16), (t7, 8)]

/-- **Back from the last `embed_run`**: the constants, run 0's head. -/
theorem fstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb : B168 m) {i j : Nat}
    {d0 : DataMem} {sp bp : BitVec 64} {r z : Nat} (st : MachineState) (hC : C175 k c m i j d0 sp bp r z 4 st) :
    Eventually stepX (H186 k c m i j d0 sp bp r z 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hC.kz
  have hB := hK.kr.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hm3 := hb.c3.map.of_kept hk
  have hm5 := hb.c5.map.of_kept hk
  have hm6 := hb.c6.map.of_kept hk
  have hm7 := hb.c7.map.of_kept hk
  have n3 := hb.c3.nw
  have n5 := hb.c5.nw
  have n6 := hb.c6.nw
  have n7 := hb.c7.nw
  have k3 := hb.c3.k
  have k5 := hb.c5.k
  have k6 := hb.c6.k
  have k7 := hb.c7.k
  have a1 := hb.a35
  have a2 := hb.a36
  have a3 := hb.a37
  have a4 := hb.a56
  have a5 := hb.a57
  have a6 := hb.a67
  rw [NoWrap] at hnF hnS n3 n5 n6 n7
  unfold Apart KN at k3 k5 k6 k7
  unfold Apart at a1 a2 a3 a4 a5 a6
  have rd0 : ∀ {a : BitVec 64} {n : Nat}, Rd m a n → ∀ {o : Nat}, o + 8 ≤ n →
      word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun {_ _} hr {_} ho =>
    rdW hpre hI hr (SameOutside.refl _ fun _ => False) (fun _ h => h.elim) ho
  let E := Env.ofMachine st.data (RF m) (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SFin st.data := by
    have h0 : Match E (init [35584, 56, 32, 16, 16, 8] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r15, .lit 5),
        (.r12, .ptr 0 8928)] [(".LCPI114_3", 2), (".LCPI114_5", 3), (".LCPI114_6", 4), (".LCPI114_7", 5)])
        st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
        hI.fx.rbp.trans (eval_ptr rfl 40).symm, hC.r15, hC.r12.trans (eval_ptr rfl 8928).symm, trivial⟩
        ⟨rfl, rfl, rfl, rfl, trivial⟩ trivial trivial
    exact (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := F m) (n := 35584) rfl]; omega)).withAlign
      (r := 2) (k := 5) (by rw [Env.base_eq (b := t3) (n := 32) rfl]; have := hb.al3; omega)
  ok_split wF_ok with hfr hrdx hkp hv8 hv9 hv10 hv11 hv12 h104 hww hrg
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  unfold kp at hkp
  walk_leaves hp wF hwf hC.pc hm []
  have hf1 := frW hm' hwf hww (m := m) (sz := 35584) rfl (by decide)
  have hk1 := hm'.kept hwf
  have hX1 : ∀ p, limF m [(0, 104, 112)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 104, 112)]) (by decide) (by decide) (by decide)
  have kw : ∀ o, (o + 8 ≤ 104 ∨ 112 ≤ o) → o + 8 ≤ 35584 → fw m st'.data.dmem o = fw m st.data.dmem o :=
    fun o h1 h2 => fw_keep hpre hf1 h2 fun p hp => by have := limF_in (lo := 104) (hi := 112) (by decide) p hp; omega
  have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hfr : ∀ {a : BitVec 64} {n : Nat}, NB d0 st.data.dmem a n → ∀ p, limF m [(0, 104, 112)] p →
      ¬InRange a n p := fun hn p hp hs => by
    obtain ⟨b, hb', rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ hp).1 (hn.fresh b hb')
  have hbk := bk_keep hpre hB hf1 (fun p hp => .inl (hX1 p hp)) (fun p hp _ => hA1 p hp)
    ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
    (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
  have hacc := acc_keep hK.kr.acc hB.snb.nw hf1 (hfr hB.snb)
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wF.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have lF : ∀ o, o + 8 ≤ 35584 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o := fun o ho =>
    load_eq rfl hmF ho
  have l0 : (Sym.lit 0).eval E = 0 := rfl
  have lT : ∀ {a : BitVec 64} {n : Nat} (q : Nat), (RF m)[q]? = some (a, n) → Rd m a n → ∀ o, o + 8 ≤ n →
      (Sym.load q o 8).eval E = word m.dmem (a + BitVec.ofNat 64 o) := fun q hq hr o ho =>
    (load_eq hq (hr.map.of_kept hk) ho).trans (rd0 hr ho)
  have hon : ∀ t < 4, (Sym.load 0 (448 + 8 * t) 8).eval E = onesV := fun t ht =>
    (lF _ (by omega)).trans (hI.fx.c448 t ht)
  refine .done _ ⟨hpc', kz_of hK hbk hacc fun o _ ho => kw o (by omega) (by omega), by decide, reg_of hm' hrdx,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, fun c' hc' n hn l hl => (kw _ (by omega) (by omega)).trans (hC.ext c' hc' n hn l hl),
    bitsT_keep hC.bits (.inl (by have := hK.lr; have := hK.lz; omega)) hB.bnb.nw hf1 (hfr hB.bnb)⟩
  · rw [hm'.vregs _ _ hv8]
    show V4 ((Sym.load 0 (448 + 8 * 0) 8).eval E) ((Sym.load 0 (448 + 8 * 1) 8).eval E)
      ((Sym.load 0 (448 + 8 * 2) 8).eval E) ((Sym.load 0 (448 + 8 * 3) 8).eval E) = _
    rw [hon 0 (by decide), hon 1 (by decide), hon 2 (by decide), hon 3 (by decide)]
  · rw [hm'.vregs _ _ hv9]
    show VUn.apply .broadcast128 .W256 (V4 ((Sym.load 3 0 8).eval E) ((Sym.load 3 8 8).eval E)
      ((Sym.lit 0).eval E) ((Sym.lit 0).eval E)) = _
    rw [l0, bc4, lT 3 rfl hb.c5 0 (by decide), lT 3 rfl hb.c5 8 (by decide), BitVec.add_zero]
  · rw [hm'.vregs _ _ hv10]
    show VUn.apply .broadcast128 .W256 (V4 ((Sym.load 4 0 8).eval E) ((Sym.load 4 8 8).eval E)
      ((Sym.lit 0).eval E) ((Sym.lit 0).eval E)) = _
    rw [l0, bc4, lT 4 rfl hb.c6 0 (by decide), lT 4 rfl hb.c6 8 (by decide), BitVec.add_zero]
  · rw [hm'.vregs _ _ hv11]
    show V4 ((Sym.load 2 0 8).eval E) ((Sym.load 2 8 8).eval E) ((Sym.load 2 16 8).eval E)
      ((Sym.load 2 24 8).eval E) = _
    rw [lT 2 rfl hb.c3 0 (by decide), lT 2 rfl hb.c3 8 (by decide), lT 2 rfl hb.c3 16 (by decide),
      lT 2 rfl hb.c3 24 (by decide), BitVec.add_zero]
  · rw [hm'.vregs _ _ hv12]
    show V4 ((Sym.load 5 0 8).eval E) ((Sym.load 5 0 8).eval E) ((Sym.load 5 0 8).eval E)
      ((Sym.load 5 0 8).eval E) = _
    rw [lT 5 rfl hb.c7 0 (by decide), BitVec.add_zero]
  · rw [hW 104 (by decide), h104]
    show BinOp.apply .sub .W64 ((Sym.load 0 104 8).eval E) (BitVec.ofNat 64 1) = _
    have hz := hK.lz
    rw [lF 104 (by decide), hC.w104, sub1 (by omega)]
    congr 1
    omega

/-- **`embed_run` number `e`**, then the next one's head or the run loop's. -/
theorem s168 {k : Nat} (hp : Placed code k) (her : Spec (Labels.label erL) EmbedRun.Pre EmbedRun.Post)
    {BP : MachineData → Prop} (hbp : ∀ m, BP m → B168 m) : NC3BodyIface.S168 k BP := by
  intro m hpre h i j d0 sp bp r z e st hH
  refine Eventually.bind (estep hp her hpre (hbp m h) st hH) fun st1 h1 => ?_
  by_cases he : e < 4
  · exact Eventually.mono (bstep hp hpre he st1 h1) fun _ h2 => .inl h2
  · have he4 : e = 4 := by have := hH.le; omega
    subst he4
    exact Eventually.mono (fstep hp hpre (hbp m h) st1 h1) fun _ h2 => .inr ⟨rfl, h2⟩

end

end X86.Pilot.NC3BodyS168
