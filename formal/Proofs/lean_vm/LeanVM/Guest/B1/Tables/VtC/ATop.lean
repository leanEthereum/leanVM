/-
  LeanVM.Guest.B1.Tables.VtC.ATop

  **`verify_tables` is complete, placed, within its words**: from the state run `fs0` points at, on
  the caller's buffers holding the honest words, it returns a pointer to its own run of the final
  state, the cursor past its words, `g^n`, the bytecode's value, the public input's challenge and
  where the column evaluations start.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
public import LeanVM.Guest.B1.Tables.VtC.AMain
public import LeanVM.Guest.Budget.Bounded

/-!
# `verify_tables`, placed and bounded

`vt_tailDem`: the three tail rounds (`plain_round_completeAtDem`), the rounds loop when entered
(`verify_tables_loop0_completeAtFBT`) and `eq_prefix_chain_rev` complete with an empty demand within their
bounds; `vt_kidsDem`: all `128` callees, the prefix's from `VtObl.hpure`. `vt_kidsBound`: they take at most
`vtBsW`'s sum and the loop's skipped frame (`ifFrames`). `verify_tables_completeAtP`: `completeAt_flatDem` on the
obligations `vt_obl`, its tree predicate from `VtObl.htree`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopOut)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem vtBsW_length (W : VtWords fs) (n : ℕ) : (vtBsW W n).length = 128 := by
  rw [vtBsW, vtBs, List.length_map, vt_ncalls]

/-- The prefix's calls are entered and `123`. -/
theorem vt_pureKids (σ : Val) (L : Main.Layout) :
    ((flatCalls vtPreA σ).map (pureKidD σ L)).length = 123 ∧ ∀ k ∈ (flatCalls vtPreA σ).map (pureKidD σ L), k.taken = true := by
  refine ⟨by rw [List.length_map, flatCalls_length, vtPreA_calls.1], fun k hk ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hst⟩ := List.mem_filterMap.mp ht
  have hnc := List.all_eq_true.mp vtPreA_calls.2 s hs
  cases s with
  | call f a r =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst; rfl
  | callIf c f a => simp [notCallIfB] at hnc
  | dispatch x fs' a r =>
    simp only [Stmt.callSF, Option.some.injEq] at hst
    subst hst; rfl
  | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst

set_option maxRecDepth 100000 in
/-- **The five callees after the prefix complete with an empty demand within their bounds.** -/
theorem vt_tailDem {κ : ℕ} (hfit : Lift.RunsFit fs cert) {H : VtHonest} {B : VtBases} {S₀ : KeccakState}
    {W : VtWords fs} {ω : Opcode → FnId → ℕ} {Ww : VtWeights ω} (O : VtObl fs cert κ H B S₀ W Ww) (fp : ℕ) :
    KidsDem fs cert κ exT [O.D.otrK cert fp 0, O.D.otrK cert fp 1, O.D.otrK cert fp 2, O.D.loopK fs cert fp,
      O.D.epcK fp] ((vtBsW W H.n).drop 123) := by
  have hb : ∀ (l : List ℕ) (m : ℕ), (l.drop m).headD 0 = l.getD m 0 := by
    intro l m
    induction l generalizing m with
    | nil => simp
    | cons a t ih => cases m <;> simp_all
  have otr : ∀ k, ∀ ps, CompleteAtDem fs cert κ fn_idx% «plain_round»
      (fun p ↦ (O.D.otrK cert fp k).Lin (ps ++ [p])) ((O.D.otrK cert fp k).args ps)
      (fun p ↦ (O.D.otrK cert fp k).Out (ps ++ [p])) exT (fs fn_idx% «plain_round») := fun k ps ↦
    plain_round_completeAtDem hfit κ (O.D.tailSC k).1 (O.D.c0 k) (O.D.c2 k) (O.D.tailSC k).2
      (VtKidsIn.tailFs cert fp k ps) (O.D.cur1 + 2 * k) (fun p ↦ by simp [VtKidsIn.otrK])
      (fun p rets L h ↦ ⟨by simpa [VtKidsIn.otrK, VtKidsIn.tailSq] using h, rfl⟩)
  obtain ⟨b2, b3, b4⟩ := O.hotrB
  refine ⟨fun _ ps ↦ CompleteAtDem.mono_bound (otr 0 ps) ?_, fun _ ps ↦ CompleteAtDem.mono_bound (otr 1 ps) ?_,
    fun _ ps ↦ CompleteAtDem.mono_bound (otr 2 ps) ?_, fun ht ps ↦ ?_, fun _ ps ↦ ?_, trivial⟩
  · simp only [hb]; exact b2
  · simp only [List.tail_drop, hb, Nat.reduceAdd]; exact b3
  · simp only [List.tail_drop, hb, Nat.reduceAdd]; exact b4
  · have hn0 : 0 < O.D.n := by simpa [VtKidsIn.loopK] using ht
    have hl := CompleteAtDem.ofFBT (verify_tables_loop0_completeAtFBT hfit κ O.D.S0 O.D.cl0 O.D.xs O.hxl hn0 O.hnl
      (O.D.rb fp) O.D.bcur (O.D.bk fp) (O.D.bp fp) (vtRunAt cert (val% «verify_tables» "nxt[0]@3") fp))
    refine CompleteAtDem.mono_bound (fun q ↦ ?_) (by simp only [List.tail_drop, hb, Nat.reduceAdd]; exact O.hloopB hn0)
    obtain ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := hl q
    exact ⟨n, Lown, rets, Lout, Ldem, hn, by simpa [VtKidsIn.loopK] using ho, hw, hd,
      by simpa [VtKidsIn.loopK] using hr⟩
  · simp only [List.tail_drop, hb, Nat.reduceAdd]; exact O.hepc fp

set_option maxRecDepth 100000 in
/-- **`verify_tables`' callees complete with empty demands within `vtBsW`.** -/
theorem vt_kidsDem {κ : ℕ} (hfit : Lift.RunsFit fs cert) {H : VtHonest} {B : VtBases} {S₀ : KeccakState}
    {W : VtWords fs} {ω : Opcode → FnId → ℕ} {Ww : VtWeights ω} (O : VtObl fs cert κ H B S₀ W Ww) (fp : ℕ) :
    KidsDem fs cert κ exT (O.D.kids fs cert fp) (vtBsW W H.n) :=
  kidsDem_append _ _ _ (O.hpure fp) (by rw [(vt_pureKids _ _).1]; exact vt_tailDem hfit O fp)

set_option maxRecDepth 100000 in
/-- The skipped frames of `verify_tables`' body: the rounds loop's. -/
theorem vt_ifFrames : ifFrames fs vtPre = fs (tailKey fn_idx% «verify_tables_loop0») := by
  have hk : vtPre.filterMap (fun s ↦ match s with | .callIf _ f _ => some f | _ => none) =
      [fn_idx% «verify_tables_loop0»] := by decide +kernel
  have : ifFrames fs vtPre = ((vtPre.filterMap fun s ↦ match s with | .callIf _ f _ => some f | _ => none).map
      fun f ↦ fs (tailKey f)).sum := by
    unfold ifFrames
    rw [List.map_filterMap]
    congr 1
  rw [this, hk]
  simp

set_option maxRecDepth 100000 in
/-- **`verify_tables`' callees take at most `vtBsW`'s sum and the loop's skipped frame.** -/
theorem vt_kidsBound {κ : ℕ} {H : VtHonest} {B : VtBases} {S₀ : KeccakState}
    {W : VtWords fs} {ω : Opcode → FnId → ℕ} {Ww : VtWeights ω} (O : VtObl fs cert κ H B S₀ W Ww) (fp : ℕ) :
    kidsDBound fs (O.D.kids fs cert fp) (vtBsW W H.n) ≤ (vtBsW W H.n).sum + ifFrames fs vtPre := by
  obtain ⟨hl, ht⟩ := vt_pureKids (O.D.σS fp) (O.D.LinP fp)
  have h1 := kidsDBound_taken (fs := fs) _ (vtBsW W H.n) ht
  rw [hl] at h1
  obtain ⟨b2, b3, b4, b5, b6, hd⟩ : ∃ b2 b3 b4 b5 b6, (vtBsW W H.n).drop 123 = [b2, b3, b4, b5, b6] := by
    have : ((vtBsW W H.n).drop 123).length = 5 := by rw [List.length_drop, vtBsW_length]
    match h : (vtBsW W H.n).drop 123, this with
    | [b2, b3, b4, b5, b6], _ => exact ⟨b2, b3, b4, b5, b6, rfl⟩
  have hsum : (vtBsW W H.n).sum = ((vtBsW W H.n).take 123).sum + (b2 + b3 + b4 + b5 + b6) := by
    conv_lhs => rw [← List.take_append_drop 123 (vtBsW W H.n)]
    rw [List.sum_append, hd]
    simp only [List.sum_cons, List.sum_nil]
    omega
  rw [VtKidsIn.kids, kidsDBound_append, hl, vt_ifFrames, hd, hsum]
  simp only [kidsDBound, VtKidsIn.otrK, VtKidsIn.loopK, VtKidsIn.epcK, ↓reduceIte, List.headD_cons, List.tail_cons]
  by_cases hn : 0 < O.D.n <;> simp [hn] <;> omega

theorem VtHonest.sizes_sum_le (H : VtHonest) (hμ : H.μ < 32) : H.sizes.sum ≤ 4190 + H.μ := by
  simp only [VtHonest.sizes, VtHonest.shSizes, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul]
  omega

/-- `CompleteAtDTBR.monoV` given also the memory's low words and the caller's words. -/
theorem CompleteAtDTBR.monoVM {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E} {Out : List E → Main.Layout → Prop}
    {T T' : Reader → Tree → Prop} {B B' : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hB : B ≤ B')
    (hT : ∀ rd t rets, LowDef k rd → MemL rd Lin → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B' := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT'⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets hl (Main.memL_append.mp hm).2 ht.2.1 hT'⟩⟩

set_option maxRecDepth 100000 in
/-- **`verify_tables` complete, placed, within its words** (`vtMax`): its caller's buffers
`linLAt B S₀` (the state run `fs0` points at among them, any state with `H.S`'s capacity), its
arguments `args`, its returns and returned run `vtOut`, by a tree within `vtWeightB Ww` at every
opcode's weights, popping its honest entries (`VtPops`) and exact at every node, when the certificate places its
three frame runs apart. -/
theorem verify_tables_completeAtP {κ : ℕ} (hκ : 14 ≤ κ) (hfit : Lift.RunsFit fs cert) (hap : VtRunsApart cert)
    {H : VtHonest} (h : H.Ok) (hs : VtShape H) (hμ : H.μ < 32) (hn : H.n < 31) (B : VtBases) (W : VtWords fs)
    {S₀ : KeccakState} (hS₀ : capOf S₀ = capOf H.S) {ω : Opcode → FnId → ℕ} (Ww : VtWeights ω) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (H.linLAt B S₀) (H.args B) (H.vtOut B)
      (fun rd t ↦ ((∀ op, Budget.WeighsLe coreProgram (ω op) (vtWeightB Ww op) t) ∧ VtPops H rd t) ∧
        t.Every (ExactAt coreProgram rd)) (vtMax fs W) := by
  obtain ⟨O⟩ := vt_obl hκ hfit h hs hμ hn B W hS₀ Ww
  have hO := completeAt_flatDem (fs := fs) (cert := cert) vt_find vt_not_loop κ (fun _ ↦ H.linLAt B S₀) (H.args B)
    vt_body vt_flat vt_noLoadIte H.sizes (fun fp _ ↦ vtLret cert H.S' fp)
    (fun fp _ ↦ vtLfr cert O.D.S1 (zcRec O.D.S0 O.D.cl0 O.D.xs 0).1 fp)
    (fun fp _ ↦ vtL_within hfit _ _ _ fp) (fun fp _ ↦ vtL_disj hap _ _ _ fp) (O.D.kids fs cert) (vtBsW W H.n)
    ((vtBsW W H.n).sum + ifFrames fs vtPre) exT (vt_kidsDem hfit O) (vt_kidsBound O) O.own O.hown O.rets
    (fun _ _ _ _ ↦ []) (fun _ rets Lout Ldem ↦ H.vtOut B rets Lout ∧ Ldem = []) O.Q
    (fun fp fps outs dems hl hd hge ho ↦ by
      obtain ⟨hres, hrd⟩ := O.hσ fp fps outs dems hl hd hge ho
      refine ⟨hres, fun rd hlow hr hb hL hD hto ↦ ?_⟩
      obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, haddr, hcm, hld, hQ⟩ := hrd rd hlow hr hb hL hD hto
      rw [← vt_paramsL] at hp
      rw [← vt_body] at hh
      exact ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, haddr,
        vtL_runs σ _ _ _ fp, hcm, hld, hQ⟩)
  have hB : fs fn_idx% «verify_tables» + H.sizes.sum + ((vtBsW W H.n).sum + ifFrames fs vtPre) ≤ vtMax fs W := by
    refine le_trans ?_ (vtBnd_le_vtMax W hμ hn)
    have := H.sizes_sum_le hμ
    unfold vtBnd
    rw [vtBsW] at *
    omega
  refine CompleteAtDTBR.monoVM (T := fun rd t ↦ ∃ fp fps σ ks, t = .node fn_idx% «verify_tables» σ H.sizes ks ∧
      O.Q fp fps rd σ ∧ KidsT (flatCalls vtPre σ) ((O.D.kids fs cert fp).map fun _ => exT rd) ks)
    (CompleteAtDem.toFBT (Out := fun _ ↦ H.vtOut B) hO) hB fun rd t rets hl hL hv ht ↦ O.htree rd t rets hl hL hv ht

end
end LeanVM.Guest.B1.Tables
