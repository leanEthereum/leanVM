module

public import X86.Pilot.NC3BodyS168Defs
public import X86.Pilot.NC3BodyS168Walks
public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.EmbedRun

/-!
# `product::polynomial`'s pool task (`New_call_3`): `embed_run` number `e`

`embed_run` number `e`'s head (168) to `embed_run(block, js[e], e[e])` and back (175, `C175`, `estep`): its
precondition from the body's (`er_pre`), its packs as `embL`.
-/

namespace X86.Pilot.NC3BodyS168Call

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyS93Defs
open X86.Pilot.NC3BodyS168Defs X86.Pilot.NC3BodyS168Walks

@[expose] public section

variable [AllocModel] [XHost]

/-- Back from `embed_run` number `e` (175): `e[e']` for `e' ≤ e`. -/
structure C175 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z e : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 175)
  kz : Kz c m i j d0 sp bp r z st
  le : e < 5
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (e + 1)
  r12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 (736 + 2048 * e)
  w104 : fw m st.data.dmem 104 = BitVec.ofNat 64 (8 - z)
  ext : ExtD m j r z st.data.dmem (e + 1)
  bits : BitsT m j st.data.dmem bp (40 * r + 5 * z) 0

/-- **`embed_run` number `e`**: from its head to the call and back. -/
theorem estep {k : Nat} (hp : Placed code k) (her : Spec (Labels.label erL) EmbedRun.Pre EmbedRun.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : B168 m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {r z e : Nat}
    (st : MachineState) (hH : H168 k c m i j d0 sp bp r z e st) :
    Eventually stepX (C175 k c m i j d0 sp bp r z e) st := by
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
  refine walk_then hp hfe hwf ⟨by simp only [hstop]; rfl, trivial⟩ hH.pc hm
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
  refine CallFrame.step (env := E) hF3.cf hpc3 her hP (fun d' hq' => ⟨hq'.2.1, hq'.2.2⟩)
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

end X86.Pilot.NC3BodyS168Call
