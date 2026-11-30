module

public import X86.Pilot.NC35TurnRingTDefs
public import X86.Pilot.NC35TurnRingTW4
import all X86.Pilot.NC35TurnRingTW
import all X86.Pilot.NC35TurnRingTW4

/-!
# `Terms::project`'s pool task (`New_call_35`): the mass and the tag test

From past the `e_hi` test (484, `R484`): run `b`'s mass gains `e_hi[h]`; a tagged run goes to the merge (588, the
ring's turn done), an untagged one to the transpose (490).
-/

namespace X86.Pilot.NC35TurnRingT484

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTDefs X86.Pilot.NC35TurnRingTM
open X86.Pilot.NC35TurnRingTW X86.Pilot.NC35TurnRingTW4

@[expose] public section

/-- Run `b`'s address as 484 and 485 compute it. -/
theorem run_eval (A : Alc) (b : Nat) :
    BinOp.apply .add .W64 A.rp (BinOp.apply .mul .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 3136)) = runA A b := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold runA
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- `Env.load` of one byte known to be `0` or `1`. -/
theorem ld_bit [Labels] {E : Env} {r o : Nat} {s : Bool}
    (h : E.mem0.get? (E.base r + BitVec.ofNat 64 o) = some (if s then 1 else 0)) :
    E.load r o 1 = if s then 1 else 0 := by
  unfold Env.load
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, h]
  cases s <;> rfl

/-- The tag test at 488: the run tagged exactly when taken. -/
theorem tagT [Labels] {E : Env} {s b : Bool} (hl : E.load 1 0 1 = if s then 1 else 0)
    (h : (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))).eval E = b) : s = b := by
  rw [show (SBool.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0))).eval E =
    !(CmpOp.apply .eq .W8 (E.load 1 0 1) (BitVec.ofNat 64 0)) from rfl, hl] at h
  subst h
  cases s <;> decide

variable [AllocModel] [XHost]

omit [XHost] in
/-- Run `b`: mapped, apart from the frame. -/
theorem runRegion {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState}
    (hB : Body m t d0 A st) {b : Nat} (hb : b < rgN m) :
    Mapped st.data.dmem (runA A b) 3136 ∧ NoWrap (runA A b) 3136 ∧ Apart (F m) 5920 (runA A b) 3136 ∧
      (runA A b).toNat = A.rp.toNat + 3136 * b := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hrb := hB.heap.rb (by omega_only [hb])
  have ha := apart_fresh (hpre.kMap.of_kept hB.k0) hpre.kNw (by omega_only []) hrb.fresh hrb.nw (by omega_only [hb])
  have hw := hrb.nw
  unfold Apart at ha
  unfold NoWrap at hw
  have e : (runA A b).toNat = A.rp.toNat + 3136 * b := by
    unfold runA; exact toNat_add_ofNat _ _ (by omega_only [hw, hb])
  refine ⟨mapped_sub hrb.map hrb.nw (by omega_only [e]) (by omega_only [e, hb]),
    by unfold NoWrap; omega_only [e, hw, hb],
    by unfold Apart; omega_only [e, ha, hb, f1, f2, g0, g1], e⟩

omit [XHost] in
/-- A byte of run `b` is fresh at the head and not the registry's. -/
theorem run_fresh {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {b : Nat}
    (hb : b < rgN m) {q : BitVec 64} (h1 : (runA A b).toNat ≤ q.toNat) (h2 : q.toNat < (runA A b).toNat + 3136) :
    d0.get? q = none ∧ ¬InRange base size q := by
  have hrb := hH.rb (by omega_only [hb])
  have hw := hrb.nw
  have hg := hrb.rg
  have hbw := AllocModel.base_nw
  unfold NoWrap at hw hbw
  unfold Apart at hg
  have e : (runA A b).toNat = A.rp.toNat + 3136 * b := by
    unfold runA; exact toNat_add_ofNat _ _ (by omega_only [hw, hb])
  have eq : q = A.rp + BitVec.ofNat 64 (q.toNat - A.rp.toNat) := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega_only [e, h1, h2, hw, hb])]; omega_only [e, h1])
  refine ⟨by rw [eq]; exact hrb.fresh _ (by omega_only [e, h1, h2, hb]), fun hin => ?_⟩
  rw [inRange_iff (by omega_only [hbw])] at hin
  omega_only [hin, hg, e, h1, h2, hb]

/-- **The mass and the tag test** (484 to 588 or 490). -/
theorem step484 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem}
    {A : Alc} {b : Nat} (st : MachineState) (hR : R484 k m t h d0 A b st) :
    Eventually (stepX) (fun st' => R588 k m t h d0 A b st' ∨ R490 k m t h d0 A b st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hR.rg
  have hF := hG.fx
  have hB := hF.bd
  have hk := hB.cf.kept
  have hb := hG.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨m1, n1, a01, e1⟩ := runRegion hpre hB hb
  have n1' := n1
  unfold NoWrap at n1'
  let E := Env.ofMachine st.data [(F m, 5920), (runA A b, 3136)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m1, n1⟩, trivial⟩ (List.pairwise_pair.mpr a01)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hrdi := hR.rdi
  have hrbx := hG.rbx
  have hm : Match E S484 st.data := by
    match_with using [S484] [hrsp] [hal]
    · show BinOp.apply .add .W64 (E.regs .rdi) (BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 3136)) = _
      rw [show E.regs .rdi = _ from hrdi, show E.regs .rbx = _ from hrbx, run_eval, Env.base_eq rfl,
        BitVec.ofInt_ofNat, BitVec.add_zero]
  have hps := hR.ps
  have hl10 : E.load 1 0 1 = if ((pr m t h b).run b).tag then 1 else 0 := ld_bit (by
    rw [Env.base_eq rfl, BitVec.add_zero]; exact hps.tag b hb)
  have hlm : ∀ i < 2, E.load 1 (3104 + 8 * i) 8 = ((pr m t h b).run b).mass i := fun i hi => by
    rw [load_eq (r := 1) rfl m1 (by omega_only [hi])]; exact hps.mass b hb i hi
  ok_split w484_ok with a13 asp akp avk am0 am1 aww arg
  -- What the walk leaves.
  have hf1 := fun st1 (hm1 : Match E w484.S0 st1) => frR hm1 hwf aww (r := 1) rfl (by decide)
  have hX1 : ∀ q : BitVec 64, (∃ p ∈ [(1, 3104, 3120)], (runA A b).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (runA A b).toNat + p.2.2) → (runA A b).toNat + 3104 ≤ q.toNat ∧ q.toNat < (runA A b).toNat + 3120 :=
    fun q ⟨p, hp, a, c⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact ⟨a, c⟩
  have hGX : GX m d0 [] fun q => ∃ p ∈ [(1, 3104, 3120)], (runA A b).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (runA A b).toNat + p.2.2 := fun q hq => by
    have := hX1 q hq
    exact .inr (run_fresh hB.heap hb (by omega_only [this]) (by omega_only [this]))
  have hw := gx_w hpre hB.k0 hGX
  have hkeep : ∀ st1 : MachineState, Match E w484.S0 st1.data → ∀ o, o + 8 ≤ 3104 →
      word st1.data.dmem (runA A b + BitVec.ofNat 64 o) = word st.data.dmem (runA A b + BitVec.ofNat 64 o) :=
    fun st1 hm1 o ho => (hf1 st1.data hm1).word fun i hi hx => by
      rw [add_off] at hx
      have := hX1 _ hx
      rw [toNat_add_ofNat _ _ (by omega_only [n1', ho, hi])] at this
      omega_only [this, ho, hi]
  have hkr : ∀ st1 : MachineData, Match E w484.S0 st1 → ∀ q ∈ [Reg64.rax, .rcx, .rbx, .rbp, .r8, .r9, .r11, .r12,
      .r14, .r15, .rdi, .rsi], st1.regs.get64 q = st.data.regs.get64 q := fun st1 hm1 q hq => reg_all hm1 akp hq
  have hrg : ∀ st1 : MachineState, Match E w484.S0 st1.data → Rg m t h d0 A b st1 := fun st1 hm1 => by
    have hfw : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_win hpre (hf1 st1.data hm1) hw (lo := 0) (hi := 5888) (fun w hw => absurd hw List.not_mem_nil)
        (by decide) (Nat.zero_le _) ho
    have hcf := hB.cf.keep (hf1 st1.data hm1) (sv_safe hpre hB.k0 fun q h => .inr (.inr (by
      have := hX1 q h
      exact (run_fresh hB.heap hb (by omega_only [this]) (by omega_only [this])).1))) hm1.df (hm1.kept hwf)
    exact ⟨fx_gen hpre hF (hf1 st1.data hm1) hGX (by decide) (by decide) (hm1.kept hwf) hcf
      ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))) ((hkr _ hm1 .rbp (by simp)).trans hB.rbp)
      ((hkr _ hm1 .r15 (by simp)).trans hB.r15), hb, (hkr _ hm1 .rbx (by simp)).trans hrbx,
      (hfw 96 (by decide)).trans hG.w96, (hfw 128 (by decide)).trans hG.w128, (hfw 176 (by decide)).trans hG.w176⟩
  have hvk : ∀ st1 : MachineState, Match E w484.S0 st1.data → VK m st1 := fun st1 hm1 =>
    vk_keep hR.vk (fun r hr => hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr)))
      (hkr _ hm1 .r11 (by simp))
  have hpm : ∀ st1 : MachineState, Match E w484.S0 st1.data → PsMem m t st1.data.dmem A (prm m t h b) :=
    fun st1 hm1 => by
    have hwd : ∀ o, o + 8 ≤ 3136 → word st1.data.dmem (runA A b + BitVec.ofNat 64 o) =
        (loadSym w484.S0.mem 1 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 1) (sz := 3136) (by rw [arg]; rfl) rfl ho
    refine ps_run hpre hB.k0 hB.heap hb (hf1 st1.data hm1) (fun q hq => .inr ?_) hps rfl
      (fun r hr => by simp only [prm_run, hr, ↓reduceIte]) ?_ (fun ht i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    · have := hX1 q hq
      rw [inRange_iff (by omega_only [n1'])]; omega_only [this]
    · rw [(hf1 st1.data hm1) _ fun hx => by have := hX1 _ hx; omega_only [this]]
      simp only [prm_run, ↓reduceIte, Run.addMass]
      exact hps.tag b hb
    · simp only [prm_run, ↓reduceIte, Run.addMass] at ht ⊢
      rw [hkeep st1 hm1 _ (by omega_only [hi])]
      exact hps.fold b hb ht i hi
    · simp only [prm_run, ↓reduceIte, Run.addMass]
      rw [hwd _ (by omega_only [hi])]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega_only [hi]
      · rw [show 3104 + 8 * 0 = 3104 from rfl, am0]
        show BinOp.apply .xor .W64 (E.load 1 3104 8) (E.regs .rax) = _
        rw [hlm 0 (by decide), show E.regs .rax = _ from hR.rax]
        simp only [BinOp.apply, low_W64, ext_W64]
      · rw [show 3104 + 8 * 1 = 3112 from rfl, am1]
        show BinOp.apply .xor .W64 (E.load 1 3112 8) (E.regs .rcx) = _
        rw [hlm 1 (by decide), show E.regs .rcx = _ from hR.rcx]
        simp only [BinOp.apply, low_W64, ext_W64]
    · simp only [prm_run, ↓reduceIte, Run.addMass]
      rw [hkeep st1 hm1 _ (by omega_only [hi])]
      exact hps.sig b hb i hi
  walk_open hp w484 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- Tagged: the turn done.
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have ht := tagT hl10 hc.1
    refine .done _ (.inl ⟨hpc1, hrg st1 hm1, (hkr _ hm1 .r12 (by simp)).trans hR.r12, hvk st1 hm1,
      (hkr _ hm1 .r8 (by simp)).trans hR.r8, (hkr _ hm1 .r9 (by simp)).trans hR.r9,
      (hkr _ hm1 .rdi (by simp)).trans hrdi, (hkr _ hm1 .rsi (by simp)).trans hR.rsi,
      ps_congr (hpm st1 hm1) rfl (pr_succ_tag hb hR.nz ht)⟩)
  · -- Untagged: to the transpose.
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have ht := tagT hl10 hc.1
    refine .done _ (.inr ⟨hpc1, hrg st1 hm1, (hkr _ hm1 .r12 (by simp)).trans hR.r12, hvk st1 hm1, ?_,
      (hkr _ hm1 .r14 (by simp)).trans hR.r14, hR.nz, ht, hpm st1 hm1⟩)
    rw [reg_of hm1 a13]
    show BinOp.apply .add .W64 (E.regs .rdi) (BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 3136)) = _
    rw [show E.regs .rdi = _ from hrdi, show E.regs .rbx = _ from hrbx, run_eval]

end

end X86.Pilot.NC35TurnRingT484
