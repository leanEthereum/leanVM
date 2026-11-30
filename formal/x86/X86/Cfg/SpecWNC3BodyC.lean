module

public import X86.Cfg.SpecWNC3BodyKit2
public import X86.Cfg.SpecWEmbedRun
public import X86.Pilot.NC3BodyS168

/-!
# `product::polynomial`'s fold body, every step's writes confined: the `embed_run`s

The pilot's `s168` (`estep`, `bstep`, `fstep`) over `wstepX Alloc.Reg (Wt m)`: the walks write the frame (`covF`),
`embed_run` its output and stack, below the frame's top (`covLo`).
-/

namespace X86.Pilot.NC3BodyS168Call

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyS93Defs
open X86.Pilot.NC3BodyS168Defs X86.Pilot.NC3BodyS168Walks

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`embed_run` number `e`**: from its head to the call and back. -/
theorem estepW {k : Nat} (hp : Placed code k)
  (her : SpecWX Alloc.Reg (Labels.label erL) EmbedRun.Pre EmbedRun.Wt EmbedRun.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : B168 m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {r z e : Nat}
    (st : MachineState) (hH : H168 k c m i j d0 sp bp r z e st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (C175 k c m i j d0 sp bp r z e) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hB := hK.kr.kt.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have he := hH.le
  have ht := hb.tp i j hI.ge hI.lt hB.ge hB.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  obtain ⟨lf, hfe, hE⟩ := wE_some he
  unfold eLeaf at hE
  ok_split hE with hstop hreg hcall hdi hsi hdx h12 h15 hkp hww
  unfold NC3Walks.callOk at hcall
  ok_split hcall with hsp hbp
  unfold kp at hkp
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 175)).toBitVec
  have hwf : E.WF := by env_auto
  have h12' : st.data.regs.get64 .r12 = (Sym.ptr 0 (736 + 2048 * (e : Int))).eval E := by
    rw [hH.r12]; exact (ptr_e (E := E) rfl 736 e).symm
  have hm : Match E (SEr e) st.data := by match_auto using [SEr, fr] [hI.rsp, hI.fx.rbp, hH.r15, h12']
  refine walk_thenWX hp hfe hwf ⟨by simp only [hstop]; rfl, trivial⟩
      (allWithin_box hfe (wE_w e he) (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hH.pc hm
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  rw [hstop] at hpc3
  have hf3 := frW hm3 hwf hww (m := m) (sz := 35584) rfl (by decide)
  have hk3 := hm3.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := (reg_of hm3 hsp).trans (eval_ptr rfl 24)
  have hrbp3 : st3.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm3 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14], st3.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm3 hkp hq
  have hF3 := fx_keep hpre hI.fx hI.k0 hf3 (fun p hp => .inl (hX1 p hp)) hrbp3 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm3.df hk3
  have hdi3 : st3.data.regs.get64 .rdi = blkT m j := by
    rw [reg_of hm3 hdi, show (Sym.load 0 224 8).eval E = E.load 0 224 8 from rfl, load_eq rfl hmF (by decide)]
    exact hK.kr.w224
  have hsi3 : st3.data.regs.get64 .rsi = BitVec.ofNat 64 (jsN r z e) := by
    rw [reg_of hm3 hsi, show (Sym.load 0 (256 + 8 * e) 8).eval E = E.load 0 (256 + 8 * e) 8 from rfl,
      load_eq rfl hmF (by omega)]
    exact hK.pos e he
  have hdx3 : st3.data.regs.get64 .rdx = F m + BitVec.ofNat 64 (736 + 2048 * e) := by
    rw [reg_of hm3 hdx]; exact ptr_e (E := E) rfl 736 e
  have hdf3 : st3.data.df = false := hm3.df.trans (hI.fx.cf.df.trans hpre.df)
  have hP := er_pre hpre hb ht hI hf3 (fun p hp => (hX1 p hp).1) (hk.trans hk3) hK.lr hK.lz he hdi3 hsi3 hdx3 hsp3
    hdf3
  have hX : ∀ p, (limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) →
      (F m).toNat + 736 + 2048 * e ≤ p.toNat ∧ p.toNat < (F m).toNat + 736 + 2048 * e + 2048 ∨
        (F m).toNat - 1776 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32 := fun p hp => by
    rcases hp with ⟨q', hq', a, b⟩ | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      subst hq'
      simp only at a b
      omega
    · have := erw hpre he hdx3 hsp3 hp; omega
  have hlo : ∀ p, (limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) → Lo m p := fun p hp => by
    have := hX p hp; unfold Lo; omega
  have hZ : ∀ p, (limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) → Z m d0 p := fun p hp => by
    have := hX p hp; refine .inl ⟨hlo p hp, ?_⟩; unfold Cs; omega
  refine CallFrame.stepWX (env := E) hF3.cf hpc3 her hP
    (fun p h => covLo hpre p (hlo p (.inr h))) (fun d' hq' => ⟨hq'.2.1, hq'.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => hZ p (.inr hp)) fun st4 hpc4 hsp4 hq4 hcf4 hcs4 => .done _ ?_
  have hf4 : SameOutside st.data.dmem st4.data.dmem (fun p => limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) :=
    (hf3.trans hq4.2.1).mono fun _ h => h
  have hk4 : Kept st.data.dmem st4.data.dmem := hk3.trans hq4.2.2.2.1
  have kw : ∀ o, 32 ≤ o → (o + 8 ≤ 736 + 2048 * e ∨ 736 + 2048 * e + 2048 ≤ o) → o + 8 ≤ 35584 →
      fw m st4.data.dmem o = fw m st.data.dmem o := fun o h1 h2 h3 =>
    fw_keep hpre hf4 h3 fun p hp => by have := hX p hp; omega
  have hfr : ∀ {a : BitVec 64} {n : Nat}, NB d0 st.data.dmem a n → ∀ p,
      (limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) → ¬InRange a n p := fun hn p hp hs => by
    obtain ⟨b, hb', rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hlo _ hp) (hn.fresh b hb')
  have hbk := bk_keep hpre hB hf4 hZ (fun p hp _ => by have := hX p hp; unfold Av; omega)
    (by rw [rsp_back hsp3 hsp4]) (by rw [hcs4 .rbp rfl]; exact hrbp3)
    (by rw [hcs4 .rbx rfl]; exact hkp' .rbx (by simp))
    (by rw [hcs4 .r13 rfl]; exact hkp' .r13 (by simp)) (by rw [hcs4 .r14 rfl]; exact hkp' .r14 (by simp))
    (hcf4.df.trans hI.fx.cf.df.symm) hk4
  have hacc := acc_keep hK.kr.acc hB.snb.nw hf4 (hfr hB.snb)
  refine ⟨hpc4, ⟨kr_of hK.kr hbk (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kw _ (by omega) (by omega) (by omega)) hacc,
    hK.lr, hK.lz, (kw 192 (by omega) (by omega) (by omega)).trans hK.w192,
    (kw 200 (by omega) (by omega) (by omega)).trans hK.w200, (kw 208 (by omega) (by omega) (by omega)).trans hK.w208,
    fun c' hc' => (kw _ (by omega) (by omega) (by omega)).trans (hK.pos c' hc')⟩, he,
    by rw [hcs4 .r15 rfl, reg_of hm3 h15]; rfl,
    by rw [hcs4 .r12 rfl, reg_of hm3 h12]; exact ptr_e (E := E) rfl 736 e,
    (kw 104 (by omega) (by omega) (by omega)).trans hH.w104, fun c' hc' n hn l hl => ?_,
    bitsT_keep hH.bits (.inl (by have := hK.lr; have := hK.lz; omega)) hB.bnb.nw hf4 (hfr hB.bnb)⟩
  obtain hc | hc := Nat.lt_succ_iff_lt_or_eq.mp hc'
  · rw [kw _ (by omega) (by omega) (by omega)]
    exact hH.ext c' hc n hn l hl
  · subst hc
    have h1 := hq4.1 (n / 4) (by omega) (n % 4) (Nat.mod_lt _ (by decide)) l hl
    rw [show 4 * (n / 4) + n % 4 = n from Nat.div_add_mod n 4] at h1
    unfold EmbedRun.outA at h1
    rw [hdx3, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    unfold fw
    rw [show 736 + 2048 * c' + 64 * n + 8 * l = 736 + 2048 * c' + (64 * n + 8 * l) by omega, h1]
    have hjs : jsN r z c' ≤ 1592 := by have := hK.lr; have := hK.lz; unfold jsN; omega
    unfold EmbedRun.posW EmbedRun.slice EmbedRun.P EmbedRun.jOf embL
    rw [hdi3, hsi3, js_toNat hK.lr hK.lz he, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 64 * jsN r z c' + (64 * l + 8 * (n / 4)) = 64 * (jsN r z c' + l) + 8 * (n / 4) by omega,
      rdW hpre hI ht.b hf3 (fun p hp => (hX1 p hp).1) (by omega)]

end

end

end X86.Pilot.NC3BodyS168Call

namespace X86.Pilot.NC3BodyS168

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyS93Defs
open X86.Pilot.NC3BodyS168Defs X86.Pilot.NC3BodyS168Walks X86.Pilot.NC3BodyS168Call

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Back from `embed_run` number `e < 4`**: the next one's head. -/
theorem bstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp bp : BitVec 64} {r z e : Nat} (he4 : e < 4) (st : MachineState) (hC : C175 k c m i j d0 sp bp r z e st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (H168 k c m i j d0 sp bp r z (e + 1)) st := by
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
  refine walk_thenWX hp hfe hwf ⟨by simp only [hstop]; trivial, trivial⟩
      (allWithin_box hfe (wB_w e (by omega)) (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hC.pc hm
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

/-- **Back from the last `embed_run`**: the constants, run 0's head. -/
theorem fstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb : B168 m) {i j : Nat}
    {d0 : DataMem} {sp bp : BitVec 64} {r z : Nat} (st : MachineState) (hC : C175 k c m i j d0 sp bp r z 4 st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (H186 k c m i j d0 sp bp r z 0) st := by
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
  walk_leavesWX hp wF hwf
    (allWithin_box wF wF_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hC.pc hm []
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
theorem s168W {k : Nat} (hp : Placed code k)
  (her : SpecWX Alloc.Reg (Labels.label erL) EmbedRun.Pre EmbedRun.Wt EmbedRun.Post)
    {BP : MachineData → Prop} (hbp : ∀ m, BP m → B168 m) : NC3BodyIface.S168W k BP := by
  intro m hpre h i j d0 sp bp r z e st hH
  refine Eventually.bindWX (estepW hp her hpre (hbp m h) st hH) fun st1 h1 => ?_
  by_cases he : e < 4
  · exact Eventually.monoWX (bstepW hp hpre he st1 h1) fun _ h2 => .inl h2
  · have he4 : e = 4 := by have := hH.le; omega
    subst he4
    exact Eventually.monoWX (fstepW hp hpre (hbp m h) st1 h1) fun _ h2 => .inr ⟨rfl, h2⟩

end

end

end X86.Pilot.NC3BodyS168
