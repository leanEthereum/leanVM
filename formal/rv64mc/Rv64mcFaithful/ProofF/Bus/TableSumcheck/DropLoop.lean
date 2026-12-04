/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.DropLoop

  **`table_sumcheck`'s drop loop over the rows** (labels 1446 to 1479): the entry (`s0` at the first row's `f1`
  pointer, `s4` past the last row, `s3` the allocator), the step (`s0 += 48`, the exit at `s4`), and the loop by
  induction on the rows left, each row's buffers freed by `dh0` and `dh1`.

  ## Main definitions

  * `dA`, `dRow`, `dAll`

  ## Main results

  * `dentry`, `dstep`, `drop_loop`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Drop

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The `k`-th row's `f1` pointer address, `a0` the first's. -/
def dA (a0 : Word) (k : Nat) : Word := a0 + BitVec.ofNat 64 (48 * k)

/-- A row's buffers with a nonzero capacity, `f0`'s first. -/
def dRow (M : MachineState) (a : Word) : List Hole :=
  (if M.getMem (a + 18446744073709551584#64) = 0#64 then [] else [dB0 M a]) ++
    (if M.getMem (a + 18446744073709551608#64) = 0#64 then [] else [dB1 M a])

/-- The buffers of the first `k` rows. -/
def dAll (M : MachineState) (a0 : Word) : Nat → List Hole
  | 0 => []
  | k + 1 => dAll M a0 k ++ dRow M (dA a0 k)

theorem mem_foldl_erase {b : Hole} : ∀ {L lv : List Hole}, b ∈ lv → b ∉ L → b ∈ L.foldl List.erase lv
  | [], _, h, _ => h
  | c :: L, _, h, hn => mem_foldl_erase (L := L)
      ((List.mem_erase_of_ne fun e => hn (by rw [e]; exact List.mem_cons_self ..)).2 h)
      fun h' => hn (List.mem_cons_of_mem _ h')

theorem foldl_erase_sub {b : Hole} : ∀ {L lv : List Hole}, b ∈ L.foldl List.erase lv → b ∈ lv
  | [], _, h => h
  | _ :: _, _, h => List.mem_of_mem_erase (foldl_erase_sub h)

theorem stepW_mono {lv lv' : List Hole} {sp y : Word} (h : ∀ b ∈ lv', b ∈ lv) (hs : StepW env lv sp y) :
    StepW env lv' sp y := by
  rcases hs with h1 | h1 | h1 | ⟨h1, h2, h3⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hn, hm⟩ => h3 ⟨b, h b hb, hn, hm⟩⟩))

theorem dAll_prefix (M : MachineState) (a0 : Word) (k : Nat) : ∀ d, dAll M a0 k <+: dAll M a0 (k + d)
  | 0 => List.prefix_refl _
  | d + 1 => (dAll_prefix M a0 k d).trans (List.prefix_append _ _)

theorem dA_succ (a0 : Word) (k : Nat) : dA a0 k + 48#64 = dA a0 (k + 1) := by
  unfold dA
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem dA_toNat {a0 : Word} {k n : Nat} (hk : k ≤ n) (hov : a0.toNat + 48 * n < 2 ^ 64) :
    (dA a0 k).toNat = a0.toNat + 48 * k := by
  unfold dA
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 48 * k) (by omega), Nat.mod_eq_of_lt (by omega)]

set_option linter.unusedVariables false in -- `hL`, read by the executor's `with`
/-- **Labels 1446 to 1454**: `s0` the first row's `f1` pointer (`s1 + 32`), `s4` past the last row (`a3` rows of 48
bytes), `s3` the allocator, `s2` its `self`; to label 1457. -/
theorem dentry (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {r : Reg → Word} {M : MachineState}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x9 + 32#64 →
      r' .x20 = r .x9 + 32#64 + (r .x13 <<< 5 + r .x13 <<< 4) → r' .x19 = L.d_ALLOCATOR_11.hi + L.d_ALLOCATOR_11.lo →
      r' .x18 = L.d_ALLOCATOR_11.hi + L.d_ALLOCATOR_11.lo + 8#64 → r' .x9 = r .x9 → r' .x21 = r .x21 →
      At p i Q ret top rest 2914 r' M) :
    At p i Q ret top rest 2892 r M := by
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2914] with [hL] using []
  refine hk _ rfl ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | rw [Tactic.rf_get_x8]
    | rw [Tactic.rf_get_x20]
    | rw [Tactic.rf_get_x19]
    | rw [Tactic.rf_get_x18]
    | rw [Tactic.rf_get_x9]
    | rw [Tactic.rf_get_x21]

set_option linter.unusedVariables false in -- `hL`, read by the executor's `with`
/-- **Labels 1455 and 1456**: `s0 += 48`; to the frees (label 1480) when it reaches `s4`, else to label 1457. -/
theorem dstep (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {r : Reg → Word} {M : MachineState}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (hk : ∀ pc r', (r .x8 + 48#64 = r .x20 → pc = 2960) → (r .x8 + 48#64 ≠ r .x20 → pc = 2914) →
      r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 + 48#64 → r' .x9 = r .x9 →
      r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 → At p i Q ret top rest pc r' M) :
    At p i Q ret top rest 2910 r M := by
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2914, 2960] with [hL] using []
  · refine hk _ _ (fun _ => rfl) (fun h => absurd hc h) rfl ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
  · refine hk _ _ (fun h => absurd h hc) (fun _ => rfl) rfl ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]

/-- The four words of a row that the drop reads, `a` its `f1` pointer address. -/
def dWord (a y : Word) : Prop :=
  y = a + 18446744073709551584#64 ∨ y = a + 18446744073709551592#64 ∨ y = a + 18446744073709551608#64 ∨ y = a

theorem lv_sub {c : Word} {lv lv' : List Hole} {b : Hole} (h0 : c = 0#64 → lv' = lv)
    (h1 : c ≠ 0#64 → lv' = lv.erase b) : ∀ x ∈ lv', x ∈ lv := by
  intro x hx
  by_cases hc : c = 0#64
  · rw [h0 hc] at hx; exact hx
  · rw [h1 hc] at hx; exact List.mem_of_mem_erase hx

/-- **The drop loop** (labels 1455 to 1479), by induction on the rows left `j`: at label 1457 with `k` rows dropped
(`s0` at row `k`'s `f1` pointer, `s4` past row `n`), the blocks in use the entry's without the first `k` rows'
buffers, and every word outside the frees' write sets and `s3` the entry's; to the frees (label 1480) with every
row's buffers dropped. The rows' words sit in blocks in use that are not dropped (`hrw`), the buffers are distinct
and in use, not the caller's (`hD`, `hDl`). -/
theorem drop_loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv0 : List Hole} {τ' : Nat} {regs : Reg → Word} {m M0 : MachineState}
    (hx2 : regs .x2 = top) (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat))
    {a0 : Word} {n : Nat} (hov : a0.toNat + 48 * n < 2 ^ 64) (ha8 : a0.toNat % 8 = 0) (ha32 : 32 ≤ a0.toNat)
    (hw : ∀ k < n, inWindow (dA a0 k + 18446744073709551584#64) 8 = true ∧
      inWindow (dA a0 k + 18446744073709551592#64) 8 = true ∧
      inWindow (dA a0 k + 18446744073709551608#64) 8 = true ∧ inWindow (dA a0 k) 8 = true)
    (hD : (dAll M0 a0 n).Nodup) (hDl : ∀ b ∈ dAll M0 a0 n, b ∈ lv0 ∧ b ∉ live) (hl0 : ∀ b ∈ live, b ∈ lv0)
    (hrw : ∀ k < n, ∀ y, dWord (dA a0 k) y → ∃ rb ∈ lv0, rb ∉ dAll M0 a0 n ∧ rb.Mem y.toNat)
    {v9 v18 v19 v21 : Word} (h19 : v19.toNat = env.alloc.heap) (h18 : v18.toNat = env.alloc.heap + 8)
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x9 = v9 → r' .x21 = v21 →
      Mx env Out live ((dAll M0 a0 n).foldl List.erase lv0) τ' top ret regs m M' →
      (∀ y, y ≠ v19 → ¬ StepW env ((dAll M0 a0 n).foldl List.erase lv0) (top + 18446744073709551040#64) y →
        M'.getMem y = M0.getMem y) →
      At p i Q ret top rest 2960 r' M') :
    ∀ j k, k + j = n → 0 < j → ∀ (r : Reg → Word) (M : MachineState), r .x2 = top + 18446744073709551040#64 →
      r .x8 = dA a0 k → r .x9 = v9 → r .x18 = v18 → r .x19 = v19 → r .x20 = dA a0 n → r .x21 = v21 →
      Mx env Out live ((dAll M0 a0 k).foldl List.erase lv0) τ' top ret regs m M →
      (∀ y, y ≠ v19 → ¬ StepW env ((dAll M0 a0 k).foldl List.erase lv0) (top + 18446744073709551040#64) y →
        M.getMem y = M0.getMem y) →
      At p i Q ret top rest 2914 r M := by
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
  intro k hkj _ r M h2 h8 h9 h18' h19' h20 h21 hM hF
  have hkn : k < n := by omega
  obtain ⟨-, -, -, -, hWn, -⟩ := id hM
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  have hpn := dAll_prefix M0 a0 (k + 1) j
  rw [show k + 1 + j = n by omega] at hpn
  have hpk := dAll_prefix M0 a0 k (j + 1)
  rw [show k + (j + 1) = n by omega] at hpk
  have hinN : ∀ b ∈ dRow M0 (dA a0 k), b ∈ dAll M0 a0 n := fun b hb => hpn.subset (List.mem_append_right _ hb)
  have hinK : ∀ b ∈ dAll M0 a0 k, b ∈ dAll M0 a0 n := fun b hb => hpk.subset hb
  obtain ⟨-, hRn, hdis⟩ := List.nodup_append.1 (hpn.sublist.nodup hD : (dAll M0 a0 k ++ dRow M0 (dA a0 k)).Nodup)
  have hPk : ∀ rb ∈ lv0, rb ∉ dAll M0 a0 n → rb ∈ (dAll M0 a0 k).foldl List.erase lv0 :=
    fun rb h1 h2 => mem_foldl_erase h1 fun h => h2 (hinK _ h)
  have hrow : ∀ {lv' : List Hole} {M' : MachineState}, Mx env Out live lv' τ' top ret regs m M' →
      (∀ rb ∈ lv0, rb ∉ dAll M0 a0 n → rb ∈ lv') → ∀ y, dWord (dA a0 k) y →
        y ≠ v19 ∧ ¬ StepW env lv' (top + 18446744073709551040#64) y := by
    intro lv' M' hM' hP y hy
    obtain ⟨rb, h1, h2, hm⟩ := hrw k hkn y hy
    have hin := hP rb h1 h2
    obtain ⟨b1, b2, -⟩ := hM'.blk hin
    have hm' := hm
    simp only [Hole.Mem, Hole.stop] at hm
    refine ⟨fun e => by rw [e, h19] at hm; omega, ?_⟩
    rintro (⟨s1, s2⟩ | h | ⟨s1, s2⟩ | ⟨s1, s2, s3⟩)
    · omega
    · exact h
    · omega
    · exact s3 ⟨rb, hin, List.not_mem_nil, hm'⟩
  have hRM : ∀ y, dWord (dA a0 k) y → M.getMem y = M0.getMem y := fun y hy =>
    hF y (hrow hM hPk y hy).1 (hrow hM hPk y hy).2
  have e0 := hRM _ (.inl rfl)
  have e1 := hRM _ (.inr (.inl rfl))
  have e2 := hRM _ (.inr (.inr (.inl rfl)))
  have e3 := hRM _ (.inr (.inr (.inr rfl)))
  have hB0 : dB0 M (dA a0 k) = dB0 M0 (dA a0 k) := by unfold dB0; rw [e0, e1]
  have hak := dA_toNat hkn.le hov
  obtain ⟨wa, wb, wc, wd⟩ := hw k hkn
  have hlk : ∀ b ∈ live, b ∈ (dAll M0 a0 k).foldl List.erase lv0 := fun b hb =>
    mem_foldl_erase (hl0 b hb) fun h => (hDl b (hinK b h)).2 hb
  have hm0 : M.getMem (r .x8 + 18446744073709551584#64) ≠ 0#64 → dB0 M (r .x8) ∈ dRow M0 (dA a0 k) := by
    intro hc; rw [h8, e0] at hc; rw [h8, hB0]; simp [dRow, hc]
  have hb0 : M.getMem (r .x8 + 18446744073709551584#64) ≠ 0#64 →
      dB0 M (r .x8) ∈ (dAll M0 a0 k).foldl List.erase lv0 ∧ dB0 M (r .x8) ∉ live := fun hc =>
    ⟨mem_foldl_erase (hDl _ (hinN _ (hm0 hc))).1 fun h => hdis _ h _ (hm0 hc) rfl, (hDl _ (hinN _ (hm0 hc))).2⟩
  refine dh0 hp hL hae hDe hroom h16 hM hx2 hlk hOs h2 (by rw [h19']; exact h19) (by rw [h18']; exact h18)
    (by rw [h8, hak]; omega) (by rw [h8, hak]; omega) (by rw [h8]; exact wa) (by rw [h8]; exact wb) hb0 ?_
  intro r1 M1 lv1 h2a h8a h9a h18a h19a h20a h21a hz1 hnz1 hM1 hF1
  have hP1 : ∀ rb ∈ lv0, rb ∉ dAll M0 a0 n → rb ∈ lv1 := by
    intro rb h1 h2
    by_cases hc : M.getMem (r .x8 + 18446744073709551584#64) = 0#64
    · rw [hz1 hc]; exact hPk rb h1 h2
    · rw [hnz1 hc]
      exact (List.mem_erase_of_ne fun e => h2 (by rw [e]; exact hinN _ (hm0 hc))).2 (hPk rb h1 h2)
  have hl1 : ∀ b ∈ live, b ∈ lv1 := by
    intro b hb
    by_cases hc : M.getMem (r .x8 + 18446744073709551584#64) = 0#64
    · rw [hz1 hc]; exact hlk b hb
    · rw [hnz1 hc]; exact (List.mem_erase_of_ne fun e => (hb0 hc).2 (by rw [← e]; exact hb)).2 (hlk b hb)
  have hR1 : ∀ y, dWord (dA a0 k) y → M1.getMem y = M.getMem y := fun y hy =>
    hF1 y (by rw [h19']; exact (hrow hM1 hP1 y hy).1) (hrow hM1 hP1 y hy).2
  have f2 := hR1 _ (.inr (.inr (.inl rfl)))
  have f3 := hR1 _ (.inr (.inr (.inr rfl)))
  have hB1 : dB1 M1 (dA a0 k) = dB1 M0 (dA a0 k) := by unfold dB1; rw [f3, f2, e3, e2]
  have hm1 : M1.getMem (r1 .x8 + 18446744073709551608#64) ≠ 0#64 → dB1 M1 (r1 .x8) ∈ dRow M0 (dA a0 k) := by
    intro hc; rw [h8a, h8, f2, e2] at hc; rw [h8a, h8, hB1]; simp [dRow, hc]
  have hb1 : M1.getMem (r1 .x8 + 18446744073709551608#64) ≠ 0#64 → dB1 M1 (r1 .x8) ∈ lv1 ∧ dB1 M1 (r1 .x8) ∉ live := by
    intro hc
    have hk1 : dB1 M1 (r1 .x8) ∈ (dAll M0 a0 k).foldl List.erase lv0 :=
      mem_foldl_erase (hDl _ (hinN _ (hm1 hc))).1 fun h => hdis _ h _ (hm1 hc) rfl
    refine ⟨?_, (hDl _ (hinN _ (hm1 hc))).2⟩
    by_cases hc0 : M.getMem (r .x8 + 18446744073709551584#64) = 0#64
    · rw [hz1 hc0]; exact hk1
    · rw [hnz1 hc0]
      refine (List.mem_erase_of_ne fun e => ?_).2 hk1
      rw [h8a, h8, hB1, hB0] at e
      have hc' := hc
      rw [h8a, h8, f2, e2] at hc'
      have hc0' := hc0
      rw [h8, e0] at hc0'
      have hr : dRow M0 (dA a0 k) = [dB0 M0 (dA a0 k), dB1 M0 (dA a0 k)] := by simp [dRow, hc', hc0']
      rw [hr] at hRn
      exact (List.nodup_cons.1 hRn).1 (by rw [← e]; exact List.mem_singleton_self _)
  refine dh1 hp hL hae hDe hroom h16 hM1 hx2 hl1 hOs h2a (by rw [h19a, h19']; exact h19)
    (by rw [h18a, h18']; exact h18) (by rw [h8a, h8, hak]; omega) (by rw [h8a, h8, hak]; omega)
    (by rw [h8a, h8]; exact wc) (by rw [h8a, h8]; exact wd) hb1 ?_
  intro r2 M2 lv2 h2b h8b h9b h18b h19b h20b h21b hz2 hnz2 hM2 hF2
  have hlv2 : lv2 = (dAll M0 a0 (k + 1)).foldl List.erase lv0 := by
    show lv2 = (dAll M0 a0 k ++ dRow M0 (dA a0 k)).foldl List.erase lv0
    rw [List.foldl_append]
    simp only [h8, e0, hB0] at hz1 hnz1
    simp only [h8a, h8, f2, e2, hB1] at hz2 hnz2
    by_cases hc0 : M0.getMem (dA a0 k + 18446744073709551584#64) = 0#64 <;>
      by_cases hc1 : M0.getMem (dA a0 k + 18446744073709551608#64) = 0#64 <;>
      simp only [dRow, hc0, hc1, ↓reduceIte, List.nil_append, List.append_nil, List.singleton_append,
        List.foldl_cons, List.foldl_nil]
    · rw [hz2 hc1, hz1 hc0]
    · rw [hnz2 hc1, hz1 hc0]
    · rw [hz2 hc1, hnz1 hc0]
    · rw [hnz2 hc1, hnz1 hc0]
  have hF3 : ∀ y, y ≠ v19 → ¬ StepW env lv2 (top + 18446744073709551040#64) y → M2.getMem y = M0.getMem y := by
    intro y hy hs
    have hs1 : ¬ StepW env lv1 (top + 18446744073709551040#64) y := fun h => hs (stepW_mono (lv_sub hz2 hnz2) h)
    have hsk : ¬ StepW env ((dAll M0 a0 k).foldl List.erase lv0) (top + 18446744073709551040#64) y :=
      fun h => hs1 (stepW_mono (lv_sub hz1 hnz1) h)
    rw [hF2 y (by rw [h19a, h19']; exact hy) hs, hF1 y (by rw [h19']; exact hy) hs1, hF y hy hsk]
  rw [hlv2] at hM2 hF3
  refine dstep hp hL h2b ?_
  intro pc r3 hp0 hp1 h2c h8c h9c h18c h19c h20c h21c
  have e8 : r3 .x8 = dA a0 (k + 1) := by rw [h8c, h8b, h8a, h8, dA_succ]
  have e20 : r2 .x20 = dA a0 n := by rw [h20b, h20a, h20]
  by_cases hj : j = 0
  · subst hj
    have hn1 : k + 1 = n := by omega
    obtain rfl := hp0 (by rw [h8b, h8a, h8, dA_succ, e20, hn1])
    rw [hn1] at hM2 hF3
    exact hk r3 M2 h2c (by rw [h9c, h9b, h9a, h9]) (by rw [h21c, h21b, h21a, h21]) hM2 hF3
  · obtain rfl := hp1 fun e => by
      rw [h8b, h8a, h8, dA_succ, e20] at e
      have := congrArg BitVec.toNat e
      rw [dA_toNat (by omega) hov, dA_toNat le_rfl hov] at this
      omega
    exact ih (k + 1) (by omega) (by omega) r3 M2 h2c e8 (by rw [h9c, h9b, h9a, h9])
      (by rw [h18c, h18b, h18a, h18']) (by rw [h19c, h19b, h19a, h19']) (by rw [h20c, e20])
      (by rw [h21c, h21b, h21a, h21]) hM2 hF3

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.drop_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_loop

end Rv64mc.ProofF.Bus.TableSumcheck
