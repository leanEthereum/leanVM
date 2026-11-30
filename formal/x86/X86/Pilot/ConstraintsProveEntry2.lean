module

public import X86.Pilot.ConstraintsProveEntry
import all X86.Pilot.ConstraintsProveWalksA
import all X86.Pilot.ConstraintsProveWalksZ
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the entry (`EntryOk`), from directive 10

After the prologue: `w10` (two airs or more to 36, one to 44; its leaf without airs refuted), or without airs `w10z`
to 71 (its stuck leaf refuted by the test of RDX). Every leaf stores the arguments (`after10`).
-/

namespace X86.Pilot.ConstraintsProveEntry

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveMax X86.Pilot.ConstraintsProveInit X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksA X86.Pilot.ConstraintsProveWalksZ
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- `test %rdx, %rdx` then `je`. -/
theorem test_eq {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) =
      decide (n = 0) := by
  rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], eqN hn (by decide)]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A dangling empty block. -/
theorem heap_zero (hpre : Pre K Kc D m) (d : DataMem) (p : BitVec 64) : Heap K m d [(p, 0)] := by
  refine ⟨List.Pairwise.cons (fun _ _ h => absurd rfl h) hpre.wSep, fun r hr i hi => ?_, fun r hr => ?_,
    fun r hr h => ?_, fun r hr q _ hq => ?_, fun r hr q _ hq => ?_, fun r hr h => ?_⟩
  · rw [List.mem_singleton] at hr; subst hr; exact absurd hi (Nat.not_lt_zero _)
  · rw [List.mem_singleton] at hr; subst hr
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), by unfold NoWrap; have := p.isLt; omega⟩
  · rw [List.mem_singleton] at hr; subst hr; exact absurd rfl h
  · rw [List.mem_singleton] at hr; subst hr; unfold InRange at hq; omega
  · rw [List.mem_singleton] at hr; subst hr; unfold InRange at hq; omega
  · rw [List.mem_singleton] at hr; subst hr; exact absurd rfl h

/-- **A leaf of `w10` or `w10z`**: the arguments stored at 168, 280, 312, 616; nothing else written. -/
theorem after10 (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {R : List (BitVec 64 × Nat)}
    {S : SState} {d1 : MachineData} {pc : Int64} (hr : R[0]? = some (R0 m, 832))
    (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) 0) S d1) (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF)
    (hrg : S.regions[0]? = some 832)
    (hww : writesWithin S [(0, 200, 208), (0, 312, 320), (0, 344, 352), (0, 648, 656)] = true)
    (hsp : S.reg .rsp = some (.ptr 0 32)) (hbp : d1.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hregs : ∀ q ∈ [Reg64.rdi, .rcx, .r8, .r9], st.data.regs.get64 q = m.regs.get64 q)
    (l648 : loadSym S.mem 0 648 8 = .reg .rdi) (l312 : loadSym S.mem 0 312 8 = .reg .rcx)
    (l200 : loadSym S.mem 0 200 8 = .reg .r8) (l344 : loadSym S.mem 0 344 8 = .reg .r9) :
    Body K m ⟨d1, pc⟩ ∧ WordsAt d1.dmem (G m) (ws0 m) ∧ Heap K m d1.dmem [] ∧
      psAt m d1.dmem = psAt m st.data.dmem := by
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hf1 := frR hm1 hwf hww hr (by decide)
  have hX : ∀ q, (∃ p ∈ [(0, 200, 208), (0, 312, 320), (0, 344, 352), (0, 648, 656)],
      (R0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + p.2.2) → Lo K m q := fun q hq => by
    have := inLim (lo := 0) (hi := 832) (by decide) hq
    exact ⟨by omega, by omega⟩
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ hsp).trans ((eval_ptr hr 32).trans (r0_32 m))
  have hw : ∀ o, o + 8 ≤ 832 → word d1.dmem (R0 m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine st.data R (fun _ => 0) 0) := fun o ho => hm1.word hwf hrg hr ho
  refine ⟨body_lo hpre hB hf1 hX hk1 hm1.df hsp1 (hbp.trans hB.rbp), ?_, heap_nil hpre _, ps_lo hB hf1 hX⟩
  intro p hp
  simp only [ws0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · show word d1.dmem (G m + BitVec.ofNat 64 168) = BitVec.ofNat 64 (zN m)
    rw [show G m + BitVec.ofNat 64 168 = R0 m + BitVec.ofNat 64 200 from (r0_add m 168).symm, hw 200 (by decide),
      l200]
    show st.data.regs.get64 .r8 = _
    rw [hregs .r8 (by simp)]
    exact toN _
  · show word d1.dmem (G m + BitVec.ofNat 64 280) = zP m
    rw [show G m + BitVec.ofNat 64 280 = R0 m + BitVec.ofNat 64 312 from (r0_add m 280).symm, hw 312 (by decide),
      l312]
    exact hregs .rcx (by simp)
  · show word d1.dmem (G m + BitVec.ofNat 64 312) = psP m
    rw [show G m + BitVec.ofNat 64 312 = R0 m + BitVec.ofNat 64 344 from (r0_add m 312).symm, hw 344 (by decide),
      l344]
    exact hregs .r9 (by simp)
  · show word d1.dmem (G m + BitVec.ofNat 64 616) = outP m
    rw [show G m + BitVec.ofNat 64 616 = R0 m + BitVec.ofNat 64 648 from (r0_add m 616).symm, hw 648 (by decide),
      l648]
    exact hregs .rdi (by simp)

omit [XHost] [AllocModel] in
/-- The first air's `tau`. -/
theorem tauMax_one (m : MachineData) (h : 0 < nA m) :
    tauMax m 1 = (word m.dmem (airP m + BitVec.ofNat 64 80)).toNat := by
  unfold tauMax
  rw [show (1 : Nat) = 0 + 1 from rfl, maxTau_take_succ _ (by simp [airsOf]; omega), tau_word m h]
  simp [maxTau]

/-- **The entry** (0 to 36, 44 or 71). -/
theorem entryOk {k : Nat} : EntryOk k K Kc D := by
  intro hp _ m hpre
  refine Eventually.bind (prologue hp hpre) fun st ⟨hpc, hB, hr, hps0⟩ => ?_
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have hn32 := hpre.n32
  have hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nA m) := (hr .rdx (by simp)).trans (toN _)
  have hsi : st.data.regs.get64 .rsi = airP m := hr .rsi (by simp)
  have hrg4 : ∀ q ∈ [Reg64.rdi, .rcx, .r8, .r9], st.data.regs.get64 q = m.regs.get64 q := fun q hq => hr q (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl <;> simp)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  by_cases hz : nA m = 0
  · let E := Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0
    have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm : Match E S10z st.data := by
      have h0 : Match E (init [832] [(.rsp, .ptr 0 32)]) st.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
      refine h0.withAlign (r := 0) (k := 5) ?_
      rw [Env.base_eq (b := R0 m) (n := 832) rfl]
      omega
    ok_split w10z_ok with ax bx sp r13 r15 bp l648 l312 l200 l344 ww rg
    refine walk_then hp w10z hwf (by walk_ret) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
      fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
    · simp only [Stop.Ok] at hpc1
      obtain ⟨b1, w1, -, hps1⟩ := after10 hpre hB rfl hm1 hwf (by rw [rg]; rfl) ww sp (hm1.regs .rbp _ bp) hrg4
        l648 l312 l200 l344
      have hnil : airsOf m = [] := by simp [airsOf, hz]
      refine .done _ (.inr (.inr ⟨hz, hpc1, b1, ?_, ?_, hm1.regs .r13 _ r13, ?_, w1, ?_, ?_, ?_⟩))
      · show d1.regs.get64 .rax = _
        rw [hm1.regs .rax _ ax, hz]
        rfl
      · show d1.regs.get64 .rbx = _
        rw [hm1.regs .rbx _ bx, nOf, hnil]
        rfl
      · exact (hm1.regs .r15 _ r15).trans hdx
      · exact ⟨by simp [hnil, hz], fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega)⟩
      · rw [show 72 * nA m = 0 by omega]
        exact heap_zero hpre _ _
      · exact hps1.trans hps0
    · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rdx))
          (BitVec.ofNat 64 0) = false := hc1.1
      rw [hdx, test_eq (by omega)] at hc
      exact absurd hz (of_decide_eq_false hc)
  · have hA : (airP m, 88 * nA m) ∈ roL m := by simp [roL]
    have hro : (airP m).toNat + 88 * nA m ≤ 2 ^ 64 := (hpre.roMap _ hA).2
    obtain ⟨m1, n1⟩ := ro_map hpre hB.ko hA (o := 0) (n := 88) (by decide) (by omega)
    rw [add_ofNat_zero] at m1 n1
    have hS : Apart (airP m) (88 * nA m) (W K m) (stack + K + 8) :=
      hpre.roSep _ hA (Stack K m) (by simp [wrL]) (by omega) (by show stack + K + 8 ≠ 0; omega)
    have a01 : Apart (R0 m) 832 (airP m) 88 := by unfold Apart at hS ⊢; omega
    let E := Env.ofMachine st.data [(R0 m, 832), (airP m, 88)] (fun _ => 0) 0
    have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
      (List.Pairwise.cons (fun _ h => by rw [List.mem_singleton] at h; subst h; exact a01)
        (List.pairwise_singleton _ _))
    have hm : Match E S10 st.data := by
      have h0 : Match E (init [832, 88] [(.rsp, .ptr 0 32)]) st.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
      refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
      · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
      · rw [Env.base_eq (b := airP m) (n := 88) rfl]; exact hsi.trans (BitVec.add_zero _).symm
    have hld : (Sym.load 1 80 8).eval E = word m.dmem (airP m + BitVec.ofNat 64 80) :=
      (load_eq (m := st.data) (r := 1) (off := 80) (vars := fun _ => 0) (ret := 0)
        (R := [(R0 m, 832), (airP m, 88)]) rfl m1 (by decide)).trans (ro_word hpre hB.fr hA (o := 80) (by omega))
    have ht1 := tauMax_one m (by omega)
    ok_split w10_ok with _k0 _ax0 _bx0 _sp0 _r130 _r150 _a0 _b0 _c0 _d0 _ww0 _rg0 k1 ax1 cx1 si1 sp1 r121 r141 r151
      la1 lb1 lc1 ld1 ww1 rg1 k2 si2 sp2 r122 r142 r152 la2 lb2 lc2 ld2 ww2 rg2
    refine walk_then hp w10 hwf (by walk_ret) hpc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
      fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
    · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rdx))
          (BitVec.ofNat 64 0) = true := hc1.1
      rw [hdx, test_eq (by omega)] at hc
      exact absurd (of_decide_eq_true hc) hz
    · simp only [Stop.Ok] at hpc1
      have kp : ∀ q ∈ [Reg64.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13], d1.regs.get64 q =
          st.data.regs.get64 q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp k1 q hq))
      obtain ⟨bd, ws, hh, hps1⟩ := after10 hpre hB rfl hm1 hwf (by rw [rg1]; rfl) ww1 sp1 (kp .rbp (by simp)) hrg4
        la1 lb1 lc1 ld1
      have hc : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1))) = true := hc1.1
      rw [hdx, ConstraintsProveMax.eqN (by omega) (by decide)] at hc
      have h2 : 2 ≤ nA m := by simp at hc; omega
      refine .done _ (.inl ⟨hpc1, bd, by omega, ?_, ?_, ?_, ?_, (hm1.regs .r15 _ r151).trans hdx, ws, hh,
        hps1.trans hps0⟩)
      · show d1.regs.get64 .rax = _
        rw [hm1.regs .rax _ ax1]
        show BinOp.apply .mul .W64 (BitVec.ofNat 64 3353953467947191203) (BinOp.apply .shr .W64 (BinOp.apply .add .W64
          (BitVec.ofNat 64 18446744073709551528) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
          (BitVec.ofNat 64 88))) (BitVec.ofNat 64 3)) = _
        rw [hdx, cnt_eval h2 hn32]
        rfl
      · show d1.regs.get64 .rcx = _
        rw [hm1.regs .rcx _ cx1]
        show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 168) = _
        rw [hsi, addB]
      · show d1.regs.get64 .r12 = _
        rw [hm1.regs .r12 _ r121, hld, ht1]
        exact toN _
      · exact (hm1.regs .r14 _ r141).trans hsi
    · simp only [Stop.Ok] at hpc1
      have kp : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13], d1.regs.get64 q =
          st.data.regs.get64 q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp k2 q hq))
      obtain ⟨bd, ws, hh, hps1⟩ := after10 hpre hB rfl hm1 hwf (by rw [rg2]; rfl) ww2 sp2 (kp .rbp (by simp)) hrg4
        la2 lb2 lc2 ld2
      have hc : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1))) = false := hc1.1
      rw [hdx, ConstraintsProveMax.eqN (by omega) (by decide)] at hc
      have h1 : nA m = 1 := by simpa using hc
      refine .done _ (.inr (.inl ⟨hpc1, bd, by omega, ?_, (hm1.regs .r14 _ r142).trans hsi,
        (hm1.regs .r15 _ r152).trans hdx, ws, hh, hps1.trans hps0⟩))
      show d1.regs.get64 .r12 = _
      rw [hm1.regs .r12 _ r122, hld, show nOf m = tauMax m 1 by
        unfold nOf tauMax; rw [List.take_of_length_le (by simp [airsOf]; omega)], ht1]
      exact toN _

end

end

end X86.Pilot.ConstraintsProveEntry
