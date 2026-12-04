/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.NsPost

  **`table_sumcheck`'s `Err` after a row's `next_scalars`, at the return** (label 1520 to the caller,
  `campaign/faithful/maps/table_sumcheck.md`): the Model's run is `none` and no panic holds (`tsc_rows_none`,
  `tsc_rows_nf`), so `epi` returns with `TableSumcheckPost`'s `Err` arm when the blocks in use are the caller's
  (`ns_mem`: what `ns_tail` leaves in use is).

  ## Main results

  * `not_rowsFail_at`, `tsc_rows_none`, `tsc_rows_nf`, `mem_foldl_erase_iff`, `mem_ers_iff`, `ns_mem`, `ns_post`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrExit
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Epi
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelR
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.NsTail

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **No row panics** when the first `k` rows succeed and row `k`'s `next_scalars` fails without a panic. -/
theorem not_rowsFail_at : ∀ {Z : List (Model.TableRust × Nat)} {t₁ t : TState} {k : Nat} {pt : List E}
    {rs : List (List E × List E)} (hk : k < Z.length), rowsK pt Z t₁ k = some (rs, t) →
      (TM.nextScalars Z[k].1.width).run t = none → ¬ nextScalarsFail Z[k].1.width t →
      ¬ rowsFail (Z.map (·.1)) t₁
  | [], _, _, _, _, _, hk, _, _, _ => absurd hk (by simp)
  | x :: Z, t₁, t, 0, pt, rs, _, h, hn, hf => by
    simp only [rowsK_zero, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2] at hn hf
    rintro (h' | ⟨vs, t', h1, -⟩)
    · exact hf h'
    · simp only [List.getElem_cons_zero] at hn; rw [hn] at h1; exact absurd h1 (by simp)
  | x :: Z, t₁, t, k + 1, pt, rs, hk, h, hn, hf => by
    unfold rowsK at h
    simp only [List.take_succ_cons, List.mapM_cons, StateT.run_bind] at h
    simp only [rowStep, StateT.run_bind] at h
    rcases hx : (TM.nextScalars x.1.width).run t₁ with _ | ⟨vs, t'⟩
    · simp [hx] at h
    · simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      rcases hr : ((Z.take k).mapM (rowStep pt)).run t' with _ | ⟨rs', t''⟩
      · simp [hr] at h
      · have hrs : rowsK pt Z t' k = some (rs', t'') := hr
        simp [hr] at h
        rw [← h.2] at hn hf
        have ih := not_rowsFail_at (Z := Z) (by simp at hk; omega) hrs hn hf
        rintro (h' | ⟨vs', t3, h1, h2⟩)
        · rw [nextScalarsFail_none _ _ h'] at hx; exact absurd hx (by simp)
        · rw [hx] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          rw [← h1.2] at h2
          exact ih (by simpa using h2)

/-- **`tableSumcheckRust`'s run is `none`** when row `k`'s `next_scalars` is. -/
theorem tsc_rows_none {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target c : E} {t t₁ t' : TState} {ch : List E} {rows : List (List E × List E)}
    {k : Nat} (hs : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hk : k < (tables.zip heights).length) (hrk : rowsK ch.reverse (tables.zip heights) t₁ k = some (rows, t'))
    (hn : (TM.nextScalars (tables.zip heights)[k].1.width).run t' = none) :
    (tableSumcheckRust tables heights busForms cps fps eqp target).run t = none := by
  have h1 := rowsK_succ_none hk hrk hn
  have h2 := rowsK_none_mono h1 ((tables.zip heights).length - (k + 1))
  rw [show k + 1 + ((tables.zip heights).length - (k + 1)) = (tables.zip heights).length by omega,
    rowsK_full] at h2
  have h2' : ((tables.zip heights).mapM fun (x : Model.TableRust × Nat) => (do
      let evaluations ← TM.nextScalars x.1.width
      Pure.pure (ch.reverse.take x.2, evaluations) : Model.TM _)).run t₁ = none := h2
  unfold tableSumcheckRust
  simp only [maxHeight] at hs
  simp only [StateT.run_bind, hs, Option.bind_eq_bind, Option.bind_some]
  rw [h2']
  rfl

/-- **No panic** when row `k`'s `next_scalars` fails without one. -/
theorem tsc_rows_nf {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {fps : List E} {target c : E} {t t₁ t' : TState} {ch : List E} {rows : List (List E × List E)}
    {k : Nat} (hs : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hk : k < (tables.zip heights).length) (hrk : rowsK ch.reverse (tables.zip heights) t₁ k = some (rows, t'))
    (hn : (TM.nextScalars (tables.zip heights)[k].1.width).run t' = none)
    (hnf : ¬ nextScalarsFail (tables.zip heights)[k].1.width t') :
    ¬ TableSumcheckFail tables heights busForms fps target t := by
  have h1 := rowsK_succ_none hk hrk hn
  have h2 := rowsK_none_mono h1 ((tables.zip heights).length - (k + 1))
  rw [show k + 1 + ((tables.zip heights).length - (k + 1)) = (tables.zip heights).length by omega,
    rowsK_full] at h2
  rintro (h | ⟨ch', c', t₁', h, h'⟩)
  · have := sumcheckFail_none _ _ _ h
    simp only [TM.sumcheck] at hs
    rw [this] at hs; exact absurd hs (by simp)
  · rw [hs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rcases h' with h' | ⟨rows', t₂, h3, -⟩
    · exact not_rowsFail_at hk hrk hn hnf h'
    · rw [h2] at h3; exact absurd h3 (by simp)

/-! ## The blocks left in use -/

theorem nodup_foldl_erase : ∀ {L lv : List Hole}, lv.Nodup → (L.foldl List.erase lv).Nodup
  | [], _, h => h
  | a :: _, _, h => by rw [List.foldl_cons]; exact nodup_foldl_erase (h.erase a)

theorem mem_foldl_erase_iff {b : Hole} : ∀ {L lv : List Hole}, lv.Nodup →
    (b ∈ L.foldl List.erase lv ↔ b ∈ lv ∧ b ∉ L)
  | [], _, _ => by simp
  | a :: L, lv, h => by
    rw [List.foldl_cons, mem_foldl_erase_iff (h.erase a), h.mem_erase_iff, List.mem_cons]
    tauto

theorem nodup_ers {w : Word} {c : Hole} {lv : List Hole} (h : lv.Nodup) : (ers w c lv).Nodup := by
  unfold ers; split
  · exact h
  · exact h.erase _

theorem mem_ers_iff {w : Word} {b c : Hole} {lv : List Hole} (h : lv.Nodup) :
    b ∈ ers w c lv ↔ b ∈ lv ∧ (w ≠ 0#64 → b ≠ c) := by
  unfold ers; split
  · simp_all
  · rw [h.mem_erase_iff]; simp_all [and_comm]

/-- **What `ns_tail` leaves in use is the caller's**: from the blocks `lv'` at label 1378 (the prefix's `pb` over
the rows' blocks `D`, the rows' buffer, the weights' block and `lv3`, the point's block and the caller's), the
in-flight prefix, the rows' blocks and the three frees removed. -/
theorem ns_mem {M : MachineState} {top rp wp pp x18 : Word} {T n : Nat} (hT0 : 0 < T) (hT58 : T < 2 ^ 58)
    (hn60 : n ≤ 0x0555555555555555) {live lv' lv pb lv3 D : List Hole} {pB : Hole} (hnd' : lv'.Nodup)
    (hperm' : lv'.Perm (pb ++ lv)) (hpbn : ∀ b ∈ pb, b ∉ lv) (hpb1 : ∀ b ∈ pb, x18 ≠ 0#64 ∧ b = pB)
    (hpB : x18 ≠ 0#64 → pB ∈ pb)
    (hperm : lv.Perm (D ++ (⟨rp.toNat, alignSize (48 * T)⟩ :: ⟨wp.toNat, alignSize (16 * T)⟩ :: lv3)))
    (hDl : ∀ b ∈ D, b ∉ live) (hl3 : ∀ b ∈ live, b ∈ lv3)
    (hlv3 : ∀ b ∈ lv3, b ∈ live ∨ 0 < n ∧ b = ⟨pp.toNat, alignSize (16 * n)⟩)
    (hpp : 0 < n → (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∉ live)
    (hrbn : (⟨rp.toNat, alignSize (48 * T)⟩ : Hole) ∉ live) (hwbn : (⟨wp.toNat, alignSize (16 * T)⟩ : Hole) ∉ live)
    (f128 : M.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 T)
    (f512 : M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 T)
    (f520 : M.getMem (top + 18446744073709551096#64) = wp)
    (f552 : M.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 n)
    (f544 : M.getMem (top + 18446744073709551072#64) = pp) (b : Hole) :
    b ∈ tailLv top M rp (BitVec.ofNat 64 (16 * T)) (D.foldl List.erase ((blkL x18 pB).foldl List.erase lv')) ↔
      b ∈ live := by
  have erw : rwBlk top M rp = ⟨rp.toNat, alignSize (48 * T)⟩ := by
    unfold rwBlk; rw [f128]; congr 2
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq]
    omega
  have ewt : wtBlk top M (BitVec.ofNat 64 (16 * T)) = ⟨wp.toNat, alignSize (16 * T)⟩ := by
    unfold wtBlk; rw [f520, BitVec.toNat_ofNat]; congr 2; omega
  have ept : ptBlk top M = ⟨pp.toNat, alignSize (16 * n)⟩ := by
    unfold ptBlk; rw [f544, f552]; congr 2
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hT : BitVec.ofNat 64 T ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  have hn : BitVec.ofNat 64 n ≠ 0#64 ↔ 0 < n := by
    constructor
    · intro h; rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact absurd (by rw [h0]) h
      · exact h0
    · intro h e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  have nd1 := nodup_foldl_erase (L := blkL x18 pB) hnd'
  have nd2 := nodup_foldl_erase (L := D) nd1
  have nd3 := nodup_ers (w := M.getMem (top + 18446744073709551488#64)) (c := rwBlk top M rp) nd2
  have nd4 := nodup_ers (w := M.getMem (top + 18446744073709551104#64))
    (c := wtBlk top M (BitVec.ofNat 64 (16 * T))) nd3
  have hbl : ∀ c, c ∉ blkL x18 pB ↔ (x18 ≠ 0#64 → c ≠ pB) := fun c => by
    unfold blkL; split
    · simp_all
    · simp_all
  unfold tailLv
  rw [mem_ers_iff nd4, mem_ers_iff nd3, mem_ers_iff nd2, mem_foldl_erase_iff nd1, mem_foldl_erase_iff hnd', hbl,
    f128, f512, f552, erw, ewt, ept, hn, hperm'.mem_iff, List.mem_append, hperm.mem_iff, List.mem_append,
    List.mem_cons, List.mem_cons]
  constructor
  · rintro ⟨⟨⟨⟨⟨hb | hb, hbk⟩, hbD⟩, hr⟩, hw⟩, hp⟩
    · obtain ⟨h1, h2⟩ := hpb1 b hb
      exact absurd h2 (hbk h1)
    · rcases hb with hb | hb | hb | hb
      · exact absurd hb hbD
      · exact absurd hb (hr hT)
      · exact absurd hb (hw hT)
      · rcases hlv3 b hb with h | ⟨h0, h⟩
        · exact h
        · exact absurd h (hp h0)
  · intro hb
    have hb3 := hl3 b hb
    refine ⟨⟨⟨⟨⟨.inr (.inr (.inr (.inr hb3))), fun h0 e => ?_⟩, fun h => hDl b h hb⟩, fun _ e => hrbn (e ▸ hb)⟩,
      fun _ e => hwbn (e ▸ hb)⟩, fun h0 e => hpp h0 (e ▸ hb)⟩
    exact hpbn pB (hpB h0) (hperm.mem_iff.2 (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e ▸ hb3)))))

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The `Err` return after row `k`'s `next_scalars`** (label 1520): with the blocks in use `F` exactly the
caller's, the slot holding the niche and `StreamExhausted`, `epi` returns with `TableSumcheckPost`. -/
theorem ns_post (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {τ D : Nat} {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E} {t : Model.TState} {bs : List Hole}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {ch : List E} {c : E} {t₁ t' : TState} {rows : List (List E × List E)} {k : Nat}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hkZ : k < (tables.zip heights).length) (hrk : rowsK ch.reverse (tables.zip heights) t₁ k = some (rows, t'))
    (hns : (TM.nextScalars (tables.zip heights)[k].1.width).run t' = none)
    (hnf : ¬ nextScalarsFail (tables.zip heights)[k].1.width t')
    {F : List Hole} {τ'' : Nat} {r : Reg → Word} {M : MachineState} (h2 : r .x2 = top + 18446744073709551040#64)
    (hM : Mx env (TableSumcheckOut regs m) live F τ'' top ret regs m M) (hlnd : live.Nodup)
    (hmem : ∀ b, b ∈ F ↔ b ∈ live)
    (s0 : M.getMem (regs .x10) = 18446744073709551615#64)
    (s8 : M.getMem (regs .x10 + 8#64) = BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag) :
    At p i Q ret top rest 3042 r M := by
  have hpl : F.Perm live := (List.perm_ext_iff_of_nodup hM.nodup hlnd).2 hmem
  refine epi hp hL hroom h16 hx2 (Out := TableSumcheckOut)
    (spec := fun r' m' lv => TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m
      r' m' lv) (fun r' m' h => hk r' m' h) h2 hM
    ⟨fun b hb _ => hpl.mem_iff.2 hb, fun b hb hbl => absurd (hpl.mem_iff.1 hb) hbl⟩ fun r' => ?_
  unfold TableSumcheckPost
  rw [tsc_rows_none hrun hkZ hrk hns]
  refine ⟨tsc_rows_nf hrun hkZ hrk hns hnf, hpl, ?_, ?_⟩
  · rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.tagOffset = regs .x10 from
      BitVec.add_zero _]
    exact s0
  · unfold ErrWordOk
    rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.Err.f0 = regs .x10 + 8#64 from rfl, s8]
    decide

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ns_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ns_post

end Rv64mc.ProofF.Bus.TableSumcheck
