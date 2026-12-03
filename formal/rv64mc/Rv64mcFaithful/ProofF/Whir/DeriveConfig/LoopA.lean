/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.LoopA

  `derive_config`'s loop from its head (label 127, `LS n`) to label 133 (`LM n`): the last level's rate and fold
  read, `log_inv_rates` grown where full (`grow_one`, capacity 4 to 8, at `n = 4`: `cap_eq`, `cap_ne`).

  ## Main definitions

  * `LM`

  ## Main results

  * `cur_eq`, `cap_eq`, `cap_ne`, `loopA`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Grow1

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)

/-- **Label 133** (program counter 266), in the loop with `n` levels built (`n < c + 2`): `log_inv_rates` with room
for one more (capacity `capOf (n + 1)`, at `s8`), its last rate `r + 3 (n - 1)` in `s1` and `folds`' last fold `4`
in `s3`; `folds` (capacity `capOf n`) at `pF`. -/
def LM (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (b a n : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧ R .x8 = BitVec.ofNat 64 n ∧ R .x9 = BitVec.ofNat 64 (b + 1 + 3 * (n - 1)) ∧
    R .x19 = 4#64 ∧ R .x10 = regs .x10 ∧ R .x20 = qw (2 * (15 * b + a) + 1) ∧ R .x21 = regs .x10 ∧
    R .x22 = BitVec.ofNat 64 ((a + 4) / 4) + 2#64 ∧ R .x23 = 2#64 ∧ R .x25 = BitVec.ofNat 64 (8 * (n - 2)) ∧
    R .x26 = 4#64 ∧ R .x27 = 0#64 - BitVec.ofNat 64 ((a + 4) / 4) ∧ 2 ≤ n ∧ n < (a + 4) / 4 + 2 ∧ Ix b a regs ∧
    Kp env live top ret regs m M ∧
    ∃ pF, Hd M top (qw (2 * (15 * b + a))) (BitVec.ofNat 64 (capOf n)) pF (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 (capOf (n + 1))) (R .x24) (BitVec.ofNat 64 n) ∧
    Vs env live τ (spent (capOf n) + spent (capOf (n + 1))) M (b + 1) pF (R .x24) (capOf n) (capOf (n + 1)) n n

/-- The loop's cursor `8 (n - 2)` and its `+ 8`: word `n - 1`. -/
theorem cur_eq {p : Word} {n : Nat} (h2 : 2 ≤ n) (hp : p.toNat + 8 * n < 2 ^ 64) :
    p + BitVec.ofNat 64 (8 * (n - 2)) + 8#64 = p + BitVec.ofNat 64 (8 * (n - 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by omega)]
  omega

/-- The capacity tested equal to the length: the length is `4`. -/
theorem cap_eq {n : Nat} (hn : n ≤ 5) (h : BitVec.ofNat 64 n = BitVec.ofNat 64 (capOf n)) : n = 4 := by
  have := congrArg BitVec.toNat h
  unfold capOf at this
  split at this <;> simp at this <;> omega

/-- The capacity kept where the length is not `4`. -/
theorem cap_ne {n : Nat} (hn : n ≤ 5) (h : ¬ BitVec.ofNat 64 n = BitVec.ofNat 64 (capOf n)) :
    capOf (n + 1) = capOf n := by
  rcases (by omega : n ≤ 3 ∨ n = 4 ∨ n = 5) with h3 | rfl | rfl
  · simp [capOf, show n ≤ 4 by omega, show n + 1 ≤ 4 by omega]
  · exact absurd rfl h
  · rfl

set_option maxHeartbeats 400000 in -- one executor run: two paths, a grow on one, the rates copied
set_option rv_sym.heap true in
/-- **Label 127 to label 133**: the last level's rate and fold read, `log_inv_rates` grown where full. -/
theorem loopA {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a n : Nat}
    (hk : ∀ R M, LM env live τ top ret regs m b a n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩) {R : Reg → Word} {M : MachineState}
    (hS : LS env live τ top ret regs m b a n R M) (hn : n < (a + 4) / 4 + 2) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, M⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstk := E.stk
  have hae := E.hae
  obtain ⟨h2, h8, h10, h20, h21, h22, h23, h25, h26, h27, hn2, hnc, ⟨hb, ha4, hrb, hra⟩, hK,
    ⟨s0, s8, s10, s18, s20, s28, s30⟩, hF, hRt, hF8, hR8, g, lv, hA, hlv, hbuf, hτ⟩ := hS
  have hK' : True → Kp env live top ret regs m M := fun _ => hK
  obtain ⟨hsv, hfr, hst, hcd⟩ := hK
  clear hsv
  have hlay := env.layout
  have hsl := hw.stackLimit_ge
  have htop := hw.top_le
  have hhe := hw.heapEnd_le
  have hbR : (⟨(R .x24).toNat, alignSize (8 * capOf n)⟩ : Hole) ∈ lv := hlv.mem_iff.2 (List.mem_cons_self ..)
  have hbF : (⟨(R .x9).toNat, alignSize (8 * capOf n)⟩ : Hole) ∈ lv :=
    hlv.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hRk := hA.1.2.2.1.block _ hbR
  rw [hA.1.1, hA.1.2.1] at hRk
  dsimp only [Hole.stop] at hRk
  have hFk := hA.1.2.2.1.block _ hbF
  rw [hA.1.1, hA.1.2.1] at hFk
  dsimp only [Hole.stop] at hFk
  have hcap : 8 * capOf n ≤ alignSize (8 * capOf n) := by unfold capOf; split <;> decide
  have hnc' : n ≤ capOf n := by unfold capOf; split <;> omega
  have hG := GrowSpecT.contractTH E.hgrow hae lv [⟨(R .x24).toNat, alignSize (8 * capOf n)⟩]
    (τ + (spent (capOf n) + spent (capOf n)))
  have hR := And.intro h2 (And.intro h8 (And.intro h10 (And.intro h20 (And.intro h21 (And.intro h22 (And.intro h23
    (And.intro h25 (And.intro h26 h27))))))))
  rv_introT hR
  have hn5 : n ≤ 5 := by omega
  have eR := cur_eq (p := R .x24) hn2 (by omega)
  have eF := cur_eq (p := R .x9) hn2 (by omega)
  have tR : (R .x24 + BitVec.ofNat 64 (8 * (n - 1))).toNat = (R .x24).toNat + 8 * (n - 1) :=
    toNat_add_ofNat (by omega)
  have tF : (R .x9 + BitVec.ofNat 64 (8 * (n - 1))).toNat = (R .x9).toNat + 8 * (n - 1) :=
    toNat_add_ofNat (by omega)
  have vR : M.getMem (R .x24 + BitVec.ofNat 64 (8 * (n - 1))) = BitVec.ofNat 64 (b + 1 + 3 * (n - 1)) :=
    hRt (n - 1) (by omega)
  have vF : M.getMem (R .x9 + BitVec.ofNat 64 (8 * (n - 1))) = 4#64 := by
    rw [hF (n - 1) (by omega)]; simp [show n - 1 ≠ 0 by omega]
  have t208 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have t192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have t184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have t176 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have t168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have t160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have hal := hcap
  rv_symTH hp stop [266] with [hL] using [hG]
  all_goals try rw [eR]
  all_goals try rw [eF]
  all_goals rw [s20] at hc
  all_goals try rw [vR]
  all_goals try rw [vF]
  all_goals try simp only [hdrCap, hdrPtr, Tactic.rf_set_x1, Tactic.rf_get_x10]
  all_goals try rw [memNat_word rfl, s20]
  all_goals try rw [memNat_word (a := top + 18446744073709551448#64) (by rw [t168, t176]; omega), s28]
  · exact ⟨1, rfl⟩
  · exact .inl ⟨by rw [t208, t176]; omega, by rw [t176]; omega⟩
  · have hn4 := cap_eq hn5 hc; subst hn4
    simp only [show (4#64 : Word).toNat = 4 from rfl, oldBlocks, show capOf 4 = 4 from rfl,
      show ((4 : Nat) = 0) = False by decide, ite_false]
    exact fun c hc => by rw [List.mem_singleton] at hc; rw [hc]; exact hbR
  · have hn4 := cap_eq hn5 hc; subst hn4
    simp only [show (4#64 : Word).toNat = 4 from rfl, oldBlocks, show capOf 4 = 4 from rfl,
      show ((4 : Nat) = 0) = False by decide, ite_false]
    exact fun c hc => hc
  · exact ⟨g, hA, fun c hc => by rw [List.mem_singleton.1 hc]; exact hbR, hτ⟩
  · have hn4 := cap_eq hn5 hc; subst hn4
    intro fr st r' m' hs hacc
    refine E.hstop fr st r' m' (HeapStop.mono hs ?_) hacc
    simp only [configP]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by decide) τ
  · have hn4 := cap_eq hn5 hc; subst hn4
    obtain ⟨q, hcp, hqp, hq8, hqb, hqt, hHS, hcopy⟩ := grow_step
      (bufs' := fun q => [⟨q, alignSize (8 * max (2 * capOf 4) 4)⟩, ⟨(R .x9).toNat, alignSize (8 * capOf 4)⟩])
      hA hτ hlv hbuf (List.mem_cons_self ..) (by decide)
      (by simp only [hdrCap, Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [memNat_word rfl, s20]; rfl)
      (by simp only [hdrPtr, Tactic.rf_set_x1, Tactic.rf_get_x10]
          rw [memNat_word (a := top + 18446744073709551448#64) (by rw [t168, t176]; omega), s28])
      hret1_16 (fun q => by rw [List.erase_cons_head])
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x10] at hcp hqp
    have e8 : max (2 * capOf 4) 4 = 8 := rfl
    have a64 : alignSize (8 * 8) = 64 := by decide
    have a32 : alignSize (8 * capOf 4) = 32 := by decide
    rw [e8] at hcp hHS hqt
    rw [a64] at hqt
    rw [a32] at hRk hFk
    have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
    have e448 : top + 18446744073709551440#64 + 8 = top + 18446744073709551448#64 := by
      rw [BitVec.add_assoc]; rfl
    have hkp : ∀ x : Word, top.toNat - 208 ≤ x.toNat → x.toNat ≠ top.toNat - 176 → x.toNat ≠ top.toNat - 168 →
        m1.getMem x = M.getMem x := fun x h1 h2 h3 =>
      grow_keep_stk hret1_14 (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; omega)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; exact h1)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; exact Tactic.ne_of_toNat (by rw [t176]; exact h2))
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [e448]
            exact Tactic.ne_of_toNat (by rw [t168]; exact h3))
    have hS20 : m1.getMem (top + 18446744073709551440#64) = BitVec.ofNat 64 8 := word_of_memNat hcp (by decide)
    have hS28 : m1.getMem (top + 18446744073709551448#64) = BitVec.ofNat 64 q :=
      word_of_memNat (by rw [t168, show top.toNat - 168 = (top + 18446744073709551440#64).toNat + 8 by
        rw [t176]; omega]; exact hqp) (by omega)
    have hnd := hlv.nodup_iff.1 (canon_nodup hA.1.2.2.1)
    have hRF : (⟨(R .x9).toNat, alignSize (8 * capOf 4)⟩ : Hole) ∉ [⟨(R .x24).toNat, alignSize (8 * capOf 4)⟩] := by
      intro h
      rw [List.mem_singleton] at h
      rw [h] at hnd
      simp at hnd
    have hlvs : ∀ c ∈ live, c ∈ lv ∧ c ∉ [⟨(R .x24).toNat, alignSize (8 * capOf 4)⟩] := fun c hc =>
      ⟨hlv.mem_iff.2 (List.mem_append_right _ hc), fun h => (hbuf _ (List.mem_cons_self ..)).1
        (by rw [List.mem_singleton] at h; exact h ▸ hc)⟩
    refine hk _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn2, hn, ⟨hb, ha4, hrb, hra⟩,
      (hK' trivial).step (FrameW.mono hret1_14 fun x hx => Wp.of_heapW hx hlvs
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [t208]; omega)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]
            rintro (h | h) <;> subst h
            · rw [t176]; omega
            · rw [e448, t168]; omega)) hret1_17 E.sp (by omega)
        (by obtain ⟨-, -, h, -⟩ := E.pre; rw [E.sp] at h; exact h),
      R .x9, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hF8, ?_, ?_⟩
    all_goals try simp only [Tactic.rf_get_x24, hS28]
    · rw [hkp _ (by rw [t208]) (by rw [t208]; omega) (by rw [t208]; omega)]; exact s0
    · rw [hkp _ (by rw [t200]; omega) (by rw [t200]; omega) (by rw [t200]; omega)]; exact s8
    · rw [hkp _ (by rw [t192]; omega) (by rw [t192]; omega) (by rw [t192]; omega)]; exact s10
    · rw [hkp _ (by rw [t184]; omega) (by rw [t184]; omega) (by rw [t184]; omega)]; exact s18
    · exact hS20
    · rw [hkp _ (by rw [t160]; omega) (by rw [t160]; omega) (by rw [t160]; omega)]; exact s30
    · intro k hk
      have hx : (R .x9 + BitVec.ofNat 64 (8 * k)).toNat = (R .x9).toNat + 8 * k := toNat_add_ofNat (by omega)
      rw [heapW_keep hA hret1_14 hbF hRF (by rw [hx, a32]; simp only [Hole.Mem, Hole.stop]; omega) ?_]
      · exact hF k hk
      · simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]
        rintro (h | h)
        · have := congrArg BitVec.toNat h; rw [t176, hx] at this; omega
        · rw [e448] at h; have := congrArg BitVec.toNat h; rw [t168, hx] at this; omega
    · intro k hk
      rw [copied_word (n := 8 * capOf 4) (by rw [hqn]; exact hcopy) hR8 (by rw [hqn]; exact hq8)
        (by show _ + 32 < _; omega) (by rw [hqn]; show _ + 32 < _; omega) (by show 8 * k + 8 ≤ 32; omega)]
      exact hRt k hk
    · rw [hqn]; exact hq8
    · rw [hqn]; exact hHS.mono (by decide)
  · have hcc := cap_ne hn5 hc
    refine hk _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn2, hn, ⟨hb, ha4, hrb, hra⟩,
      hK' trivial, R .x9, ⟨s0, s8, s10, s18, by rw [hcc]; exact s20, s28, s30⟩, ?_⟩
    rw [hcc]
    exact ⟨hF, hRt, hF8, hR8, g, lv, hA, hlv, hbuf, hτ⟩
