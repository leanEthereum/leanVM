module

public import X86.Pilot.NewCall0XChHmSteps
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, a round with no chain running

`t292`: the empty inputs, `hash_many` of none (no input, no digest), back at 317.
-/

namespace X86.Pilot.NewCall0XChHmSteps2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6 X86.Pilot.NewCall0XChHm X86.Pilot.NewCall0XChHmLab
  X86.Pilot.NewCall0XKit2
open X86.Pilot.KeccakF (tbl)

@[expose] public section

variable [AllocModel] [XHost]

/-- The walk's frame writes. -/
abbrev L292 : List (Nat × Nat × Nat) := [(0, 8, 16), (0, 48, 56), (0, 72, 80), (0, 112, 136), (0, 2256, 2288)]

/-- **`hash_many` of none** (292 to 317). -/
theorem t292 {k : Nat} (hp : Placed code k)
    (hhm : Spec (Labels.label X86.Code.F.Lanes_hash_many_from_state_uninit.sym) HashMany.Pre HashMany.Post)
    (hL : Lab) : T292 k := by
  intro m hpre hx i d0 f st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.yb.xh.xb
  have hkw := kw_nat hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 317)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E F0 st.data := by
    have h0' : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w292_ok with kp0 bx0 di0 si0 dx0 cx0 r80 r90 r120 r130 r150 bp0 sp0 ra0 m48 m72 ww0 rg0
  walk_open0 hp w292 hwf hX.pc hm as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp0).trans (eval_ptr rfl 8)
  have hl' : ∀ x ∈ L292, x.2.2 ≤ 3392 := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hY1 : ∀ q, WW m L292 q → InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none :=
    fun q ⟨x, hx, h1, h2⟩ => .inl (r_in_Z hpre (by omega) (by have := hl' x hx; omega))
  have hP1 : ∀ q, WW m L292 q → ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat :=
    fun q ⟨x, hx, h1, h2⟩ o ho => by
      have := List.all_eq_true.mp (show xbLim L292 = true by decide) x hx
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
      rcases this.2 o ho with h | h <;> omega_only [h1, h2, h]
  have hlv1 := live_walk hpre hf1 (show inF L292 = true by decide)
  have h1n : (BitVec.ofNat 64 1).toNat = 1 := rfl
  have ap1 : ∀ {a : BitVec 64} {n : Nat}, 1 ≤ a.toNat → Apart (BitVec.ofNat 64 1) 0 a n := fun h => .inl (by
    rw [h1n]; omega)
  have hcx : st1.data.regs.get64 .rcx = tbl zL := by
    rw [reg_of hm1 cx0]
    exact ext_low_W32 (x := tbl zL) (by have := hL.z.2; omega)
  have hsi : (st1.data.regs.get64 .rsi).toNat = 0 := by rw [reg_of hm1 si0]; rfl
  have hr9 : (st1.data.regs.get64 .r9).toNat = 0 := by rw [reg_of hm1 r90]; rfl
  refine hm_call hhm hL hpre hx h0 hB hf1 hY1 hk1 hm1.df hsp1 (dat := BitVec.ofNat 64 1) (out := BitVec.ofNat 64 1)
    (dl := 0) (ol := 0) (reg_of hm1 di0) hsi (reg_of hm1 dx0) hcx (reg_of hm1 r80) hr9 rfl (by decide) rfl
    (fun _ h => absurd h (Nat.not_lt_zero _))
    (by unfold NoWrap; rw [h1n]; omega) (by rw [h1n]; omega) (fun _ h => absurd h (Nat.not_lt_zero _))
    (by unfold NoWrap; rw [h1n]; omega) (ap1 (by omega_only [hkw.1, hkw.2, g0, g3, hK]))
    (ap1 (by omega_only [hkw.1, hkw.2, g0, g3, hK])) (ap1 (by rw [h1n]; omega))
    (.inr (by rw [h1n]; have := hL.z.1; omega))
    ⟨.inr (by rw [h1n]; have := hL.rc.1; omega), .inr (by rw [h1n]; have := hL.m0.1; omega),
      .inr (by rw [h1n]; have := hL.m1.1; omega), .inr (by rw [h1n]; have := hL.e.1; omega)⟩
    hpc1 fun st2 hpc2 hsp2 _ _ hf2 hk2 hdf2 hcs => ?_
  have hYo : ∀ q, InRange (BitVec.ofNat 64 1) 0 q ∨ InRange (KW m) 3024 q →
      q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
    rcases hq with hq | hq
    · unfold InRange at hq; omega
    · rw [inRange_iff (by omega_only [hkw.1, g0, g3, hK]), hkw.1] at hq
      omega
  have c2 := chg_hm (L := []) hpre hB (out := BitVec.ofNat 64 1) (ol := 0)
    (fun q hq => absurd hq (by unfold InRange; omega)) (fun x hx => absurd hx (List.not_mem_nil))
    (by unfold NoWrap; rw [h1n]; omega) (.inl rfl) hf2 hk2
  have c := chg_trans (chg_walk hpre hB hf1 hk1 (show inF L292 = true by decide)) c2
  have hyk := yk_or (yk_walk (m := m) (lim := L292) (by decide)) (yk_out hYo)
  obtain ⟨hH2, -⟩ := hat_chg hpre hX.yb c hyk fun x hx => absurd hx (by simp)
  obtain ⟨hB2, -⟩ := xb_hm hpre hB hf1 hY1 hP1 hk1 hlv1 (fun _ h => absurd h (Nat.not_lt_zero _)) (.inl rfl)
    (by unfold NoWrap; rw [h1n]; omega) hf2 hk2 (hdf2.trans hm1.df) hsp2
  have hkf : ∀ {o n : Nat}, keepB L292 o n = true → KF m _ o n := fun h =>
    kf_or (kf_walk h) (kf_out hYo (keepB_of h).1)
  have hcs' : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hcs
  refine .done _ ⟨hpc2, yb_chg hpre hX.yb hB2 hH2 c.sf hyk hX.yb.lt,
    kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hX.ends,
    (kf_word hpre c.sf (hkf (by decide))).trans hX.f48, (hcs' .r12 rfl).trans (reg_of hm1 r120),
    (hcs' .rbp rfl).trans (reg_of hm1 bp0), (hcs' .r14 rfl).trans ((reg_all hm1 kp0 (by simp)).trans hX.r14), ?_,
    hX.none⟩
  rw [kf_word hpre hf2 (kf_out hYo (o := 56) (by decide)), sp_r,
    hm1.word hwf (r := 0) (o := 16 + 56) (sz := 3392) (by rw [rg0]; rfl) rfl (by omega), m72]
  rfl

end

end X86.Pilot.NewCall0XChHmSteps2
