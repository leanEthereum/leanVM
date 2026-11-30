module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnRingT471
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
import all X86.Pilot.NC35TurnRingTW

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnRingT471`

`step471` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnRingT471

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTDefs
open X86.Pilot.NC35TurnRingTM X86.Pilot.NC35TurnRingTW
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The rings' loop head** (471 to 484 or 588). -/
theorem step471W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState) (hL : L471 k m t h d0 A b st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => R484 k m t h d0 A b st' ∨ R588 k m t h d0 A b st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hD := hL.fd
  have hB := hD.tk.bd
  have hk := hB.cf.kept
  have hb := hL.lt
  have hh := h_eh hP hb hD.tk.hi
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨⟨m1, n1⟩, ⟨m2, n2⟩, a01, a02, a12⟩ := ringRegions hpre hP hk hb hh
  let E := Env.ofMachine st.data [(F m, 5920), (rng m b, 88), (ehP m b + BitVec.ofNat 64 (16 * h), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact a01
      · exact a02) (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact a12) (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have l132 : E.load 1 32 8 = ehP m b := by
    rw [load_eq (r := 1) rfl m1 (by decide)]
    exact rng_w hpre hP hB hb (by decide)
  have l140 : E.load 1 40 8 = BitVec.ofNat 64 (ehN m b) := by
    rw [load_eq (r := 1) rfl m1 (by decide), rng_w hpre hP hB hb (by decide)]
    exact toN _
  have l2 : ∀ c < 2, E.load 2 (8 * c) 8 = ehW m b h c := fun c hc => by
    rw [load_eq (r := 2) rfl m2 (by omega_only [hc])]
    exact eh_w hpre hP hB hb hh hc
  have l20 : E.load 2 0 8 = ehW m b h 0 := l2 0 (by decide)
  have l28 : E.load 2 8 8 = ehW m b h 1 := l2 1 (by decide)
  have hr9 := hL.r9
  have hrbx := hL.rbx
  have hr12 := hD.tk.r12
  have hm : Match E S471 st.data := by
    match_with using [S471] [hrsp] [hal]
    · show BinOp.apply .add .W64 (E.regs .r9) (BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 88)) = _
      rw [show E.regs .r9 = _ from hr9, show E.regs .rbx = _ from hrbx, rng_eval, Env.base_eq rfl,
        BitVec.ofInt_ofNat, BitVec.add_zero]
    · show BinOp.apply .add .W64 (E.load 1 32 8) (BinOp.apply .shl .W64 (E.regs .r12) (BitVec.ofNat 64 4)) = _
      rw [l132, show E.regs .r12 = _ from hr12, shl16, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
  have he64 : ehN m b < 2 ^ 64 := (ew m (rng m b) 40).isLt
  ok_split w471_ok with aax acx a14 asp akp avk aww arg
  have hf1 := fun st1 (hm1 : Match E w471.S1 st1) => frR hm1 hwf aww (r := 0) rfl (by decide)
  have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
  have hkr : ∀ st1 : MachineData, Match E w471.S1 st1 → ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r9, .r11, .r12, .r15, .rdi,
      .rsi], st1.regs.get64 q = st.data.regs.get64 q := fun st1 hm1 q hq => reg_all hm1 akp hq
  have hfd : ∀ st1 : MachineState, Match E w471.S1 st1.data → Fd m t h d0 A st1 := fun st1 hm1 =>
    fd_stk hpre hD (hf1 st1.data hm1) (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim) (by decide +kernel)
      (by decide +kernel) (hm1.kept hwf) hm1.df ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((hkr _ hm1 .rbp (by simp)).trans hB.rbp) ((hkr _ hm1 .r15 (by simp)).trans hB.r15)
      ((hkr _ hm1 .r12 (by simp)).trans hr12)
  have hps : ∀ st1 : MachineState, Match E w471.S1 st1.data → PsMem m t st1.data.dmem A (pr m t h b) :=
    fun st1 hm1 => ps_stk hpre hB.k0 hB.heap (hf1 st1.data hm1) (fun q h => (hX q h).elim) hL.ps
  have hfw : ∀ st1 : MachineState, Match E w471.S1 st1.data → ∀ o, o + 8 ≤ 5888 →
      fwd m st1.data.dmem o = fwd m st.data.dmem o := fun st1 hm1 o ho =>
    fwd_keep hpre (hf1 st1.data hm1) (lo := 0) (hi := 5888) (by decide) (fun q h => (hX q h).elim)
      (Nat.zero_le _) ho
  have hrg : ∀ st1 : MachineState, Match E w471.S1 st1.data → Rg m t h d0 A b st1 := fun st1 hm1 =>
    ⟨Fd.fdR (hfd st1 hm1), hb, (hkr _ hm1 .rbx (by simp)).trans hrbx, (hfw st1 hm1 96 (by decide)).trans hL.w96,
      (hfw st1 hm1 128 (by decide)).trans hL.w128, (hfw st1 hm1 176 (by decide)).trans hL.w176⟩
  have hvk : ∀ st1 : MachineState, Match E w471.S1 st1.data → VK m st1 := fun st1 hm1 =>
    vk_keep hL.vk (fun r hr => hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr)))
      (hkr _ hm1 .r11 (by simp))
  walk_openWX hp w471 hwf (allWithin_box w471 w471_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hL.pc
      hm [hr12, l140] [hh, he64] as st1 hm1 hc1 hpc1
  · -- `e_hi[h]` zero: the run kept.
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    obtain ⟨z0, z1⟩ := orT hc.1
    have h0 : ehW m b h 0 = 0 := l20.symm.trans z0
    have h1 : ehW m b h 1 = 0 := l28.symm.trans z1
    refine .done _ (.inr ⟨hpc1, hrg st1 hm1, (hkr _ hm1 .r12 (by simp)).trans hr12, hvk st1 hm1,
      (hkr _ hm1 .r8 (by simp)).trans hL.r8, (hkr _ hm1 .r9 (by simp)).trans hr9,
      (hkr _ hm1 .rdi (by simp)).trans hL.rdi, (hkr _ hm1 .rsi (by simp)).trans hL.rsi,
      ps_congr (hps st1 hm1) rfl (pr_succ_zero hb h0 h1)⟩)
  · -- `e_hi[h]` nonzero.
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have hnz := orF hc.1
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, show (Sym.load 2 8 8).eval E = E.load 2 8 8 from rfl,
      l20, l28] at hnz
    refine .done _ (.inl ⟨hpc1, hrg st1 hm1, (hkr _ hm1 .r12 (by simp)).trans hr12, hvk st1 hm1,
      (hkr _ hm1 .r8 (by simp)).trans hL.r8, (hkr _ hm1 .r9 (by simp)).trans hr9,
      (hkr _ hm1 .rdi (by simp)).trans hL.rdi, (hkr _ hm1 .rsi (by simp)).trans hL.rsi,
      (reg_of hm1 aax).trans l20, (reg_of hm1 acx).trans l28, ?_, hnz,
      hps st1 hm1⟩)
    rw [reg_of hm1 a14]
    show BinOp.apply .add .W64 (E.regs .r9) (BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 88)) = _
    rw [show E.regs .r9 = _ from hr9, show E.regs .rbx = _ from hrbx, rng_eval]

end

end X86.Pilot.NC35TurnRingT471

end
