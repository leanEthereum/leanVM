/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PWeight

  **One round of `verify_keccak`'s weights loop** (labels 294 to 335, part D): `lanes[j / 64]` read, its two limbs
  multiplied by `x^(j % 64)` (two `clmul` calls and the inlined reductions), the weight stored at the cursor; back to
  the head with `j + 1` weights, or past the 1,600th to label 336. The bound check `j / 64 < lanes.len()` cannot
  fail (`lanes` has 32 elements).

  ## Main definitions

  * `WW`: a round's write set

  ## Main results

  * `wt_mv`: `Wt` carried by a round's writes, one weight more
  * `limbs_vkWeight`: a weight's limbs, the products the code computes
  * `weight_proof`: `WeightGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSeg
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PDrops
import Rv64mcFaithful.ProofF.Keccak.NextWeights.State
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.BytecodeNew.Members.Defs

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)
open Rv64mc.Spec.Field
open Rv64mc.Spec.Transcript (SpongeAt)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-- **A round's write set**: the stack below `sp`, the weights' buffer at `w` from byte `lo`. -/
def WW (X : Ctx) (w : Word) (lo : Nat) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨ (w.toNat + lo ≤ a.toNat ∧ a.toNat < w.toNat + 25600)

theorem align25600 : alignSize 25600 = 25600 := by decide

/-- **`xs ++ [e]` from `p`**, from `xs` and `e` after it. -/
theorem es_snoc {M : MachineState} {p : Word} {xs : List E} {e : E} (h : ES M p xs)
    (he : EAtH M (p + BitVec.ofNat 64 (16 * xs.length)) (Model.limbs e))
    (hb : p.toNat + 16 * (xs.length + 1) < 2 ^ 64) : ES M p (xs ++ [e]) := by
  refine ⟨by simp only [List.map_append, List.length_append, List.length_map, GenF.Layouts.E.byteSize,
    List.map_cons, List.map_nil, List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.map_append, List.length_append, List.length_map, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil] at hk
  simp only [List.map_append, List.map_cons, List.map_nil]
  by_cases hkx : k < xs.length
  · have := h.2 k (by simpa using hkx)
    rwa [List.getElem_append_left (by simpa using hkx)]
  · obtain rfl : k = xs.length := by omega
    rw [List.getElem_append_right (by simp)]
    simpa [GenF.Layouts.E.byteSize] using he

theorem vkWeights_length (lanes : List E) : (vkWeights lanes).length = 1600 := by simp [vkWeights]

theorem take_succ_weights (lanes : List E) {j : Nat} (hj : j < 1600) :
    (vkWeights lanes).take (j + 1) = (vkWeights lanes).take j ++ [(vkWeights lanes).getD j 0] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j < (vkWeights lanes).length by rw [vkWeights_length]; exact hj)]
  rfl

/-- **A weight's limbs**: both limbs of `lanes[j / 64]` by `1 << (j % 64)`, each a carry-less product reduced. -/
theorem limbs_vkWeight (lanes : List E) {j : Nat} (hj : j < 1600) :
    Model.limbs ((vkWeights lanes).getD j 0) =
      (reduce64 (lo128 (Model.clmul (Model.limbs (lanes.getD (j / 64) 0)).1 (1#64 <<< (j % 64))))
          (hi128 (Model.clmul (Model.limbs (lanes.getD (j / 64) 0)).1 (1#64 <<< (j % 64)))),
        reduce64 (lo128 (Model.clmul (Model.limbs (lanes.getD (j / 64) 0)).2 (1#64 <<< (j % 64))))
          (hi128 (Model.clmul (Model.limbs (lanes.getD (j / 64) 0)).2 (1#64 <<< (j % 64))))) := by
  simp only [vkWeights, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  rw [Model.mulKE, Model.limbs_ofLimbsW]
  rfl

/-- **`Wt` carried** by a round's writes (the stack below `sp`, the weights' buffer past weight `j`), weight `j`
stored. -/
theorem wt_mv {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState} {j : Nat}
    {r r' : Reg → Word} {M M' : MachineState} (hS : Wt X V t3 j r M) (hj : j < 1600)
    (hk : FrameW (WW X (M.getMem (X.at_ 0x70)) (16 * j)) M M') (hc : M'.code = M.code)
    (hel : EAtH M' (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j)) (Model.limbs ((vkWeights V.lanes).getD j 0)))
    (h2 : r' .x2 = X.sp) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h27 : r' .x27 = r .x27) (h9 : r' .x9 = r .x9) :
    Wt X V t3 (j + 1) r' M' := by
  obtain ⟨bS, bP, bL, bW, hFr, hH, hR3, hT, hK, hSh, s80, hSr, hSi, hSB, hES68, hIn, hOut, hEVP, hEVL, hBW, hESW,
    e22, e23, e24, e27, e9⟩ := hS
  generalize hw : M.getMem (X.at_ 0x70) = w at hk hel hBW hESW
  rcases hBW with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  rw [align25600] at hbs
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, -⟩ := hH
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hbm : b ∈ [b] ++ bL ++ bP ++ bS ++ X.live := by simp
  have hbl : b ∉ X.live := (hown b (by simp)).1
  have hbh := block_heap hat hbm
  have hdisj : ∀ c ∈ [b] ++ bL ++ bP ++ bS ++ X.live, c ≠ b → Disj b c := fun c hc hne =>
    BytecodeNew.Members.live_disj (List.pairwise_append.1 hat.1.2.2.1.disj).2.1 hbm hc hne
  have hdl : ∀ c ∈ X.live, Disj b c := fun c hc => hdisj c (by simp [hc]) fun e => hbl (e ▸ hc)
  have hnb : ∀ c ∈ bL ++ bP ++ bS, c ≠ b := by
    intro c hc e
    subst e
    have := hnd
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.nodup_cons] at this
    exact this.1 (by simpa only [List.append_assoc] using hc)
  have hsub : ∀ c ∈ bL ++ bP ++ bS, c ∈ [b] ++ bL ++ bP ++ bS ++ X.live := fun c hc => by
    simp only [List.mem_append] at hc ⊢; rcases hc with (hc | hc) | hc <;> simp [hc]
  have hdP : ∀ c ∈ bL ++ bP ++ bS, Disj b c := fun c hc => hdisj c (hsub c hc) (hnb c hc)
  have hW : ∀ a, WW X w (16 * j) a → X.Wr a ∧ (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
    rintro a (h | h)
    · exact stepW_fr G (StepW.stack h.1 h.2)
    · refine stepW_fr G (StepW.free (by omega) (by omega) fun c hc hm => ?_)
      have := hdl c hc
      simp only [Hole.Mem, Hole.stop] at hm
      unfold Disj Hole.stop at this
      omega
  have hFr' : Fr X r' M' := Fr.keep_gen G hFr hk hW hc h2
  have hat' : AllocAt X.env.alloc M' g ([b] ++ bL ++ bP ++ bS ++ X.live) := by
    refine allocAt_frame hat hk fun a h => ?_
    rcases h with h | h
    · exact keepA_out hat.1 ⟨by omega, by omega⟩
    · exact keepA_live hat.1 (by omega) hbm ⟨by omega, by simp only [Hole.stop]; omega⟩
  have hsp' : SpongeAt M' X.tr t3.sponge := by
    have := hT.1.sponge
    simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at this
    exact this.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => hk x fun h => by
      have := hx.1
      rcases h with h | h
      · omega
      · omega
  have hTr' : Tr X { t3 with sponge := t3.sponge } M' := by
    refine tr_gen G hae hT hk (fun a h => ?_) hsp'
    rcases h with h | h
    · exact .inl (StepW.stack h.1 (by omega))
    · refine .inl (StepW.free (by omega) (by omega) fun c hc hm => ?_)
      have := hdl c hc
      simp only [Hole.Mem, Hole.stop] at hm
      unfold Disj Hole.stop at this
      omega
  have nF : ∀ a : Word, X.sp.toNat ≤ a.toNat → a.toNat < X.top.toNat → ¬ WW X w (16 * j) a := by
    rintro a h1 h2 (h | h) <;> omega
  have hsl : ∀ o, o < 0xa50 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk _ (nF _ (by rw [G.at ho]; omega) (by rw [G.at ho]; omega))
  have nB : ∀ c ∈ bL ++ bP ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      ¬ WW X w (16 * j) x := by
    intro c hc x h1 h2 hx
    have := hdP c hc
    have := block_heap hat (hsub c hc)
    unfold Disj Hole.stop at *
    rcases hx with h | h <;> omega
  have hvec : ∀ o, o + 24 ≤ 0xa50 → ∀ (es : List (Word × Word)) (bv : List Hole), (∀ c ∈ bv, c ∈ bL ++ bP ++ bS) →
      EVecAtH M (X.at_ o) es bv → EVecAtH M' (X.at_ o) es bv := fun o ho es bv hbv h => by
    refine h.keep hk ⟨nF _ ?_ ?_, nF _ ?_ ?_, nF _ ?_ ?_⟩ fun c hc => nB c (hbv c hc)
    all_goals
      rw [Rv64mc.toNat_add_ofNat (by rw [G.at (by omega)]; have := G.hi; simp only [GenF.Layouts.Vec.cap,
        GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega), G.at (by omega)]
      simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]
      omega
  have hseg : V.seg.length = 1 := by
    obtain ⟨t2, h2', -⟩ := hR3
    exact seg_length (Ctx.depth12 hFr.1) h2'
  have hES68' : ES M' (M'.getMem (X.at_ 0x68)) V.seg := by
    rw [hsl _ (by norm_num)]
    refine elist_frame hES68 hk fun x h1 h2 => ?_
    obtain ⟨hB68, -, -⟩ := hSB
    rcases hB68 with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · omega
    rw [alignSize_16] at hcs
    simp only [List.length_map, hseg] at h2
    exact nB c (by simp) x (by omega) (by omega)
  have hESW' : ES M' (M'.getMem (X.at_ 0x70)) ((vkWeights V.lanes).take (j + 1)) := by
    rw [hsl _ (by norm_num), hw, take_succ_weights _ hj]
    have hlj : ((vkWeights V.lanes).take j).length = j := by
      rw [List.length_take, vkWeights_length]; omega
    refine es_snoc (elist_frame hESW hk fun x h1 h2 => ?_) (by rw [hlj]; exact hel) (by rw [hlj]; omega)
    simp only [List.length_map, hlj] at h2
    rintro (h | h) <;> omega
  refine ⟨bS, bP, bL, [b], hFr', ⟨⟨g, hat', hhi⟩, hnd, hown, live_keep G hFr'.2.2.2.1⟩, hR3, hTr', hK,
    ⟨(hsl _ (by norm_num)).trans hSh.1, (hsl _ (by norm_num)).trans hSh.2⟩, (hsl _ (by norm_num)).trans s80,
    ⟨(hsl _ (by norm_num)).trans hSr.1, (hsl _ (by norm_num)).trans hSr.2⟩,
    ⟨(hsl _ (by norm_num)).trans hSi.1, (hsl _ (by norm_num)).trans hSi.2⟩,
    ⟨by rw [hsl _ (by norm_num)]; exact hSB.1, (hsl _ (by norm_num)).trans hSB.2.1,
      (hsl _ (by norm_num)).trans hSB.2.2⟩, hES68', instH_of G hFr'.2.2.2.1, outH_of G hFr'.2.2.2.1,
    hvec _ (by norm_num) _ _ (fun c hc => by simp [hc]) hEVP, hvec _ (by norm_num) _ _ (fun c hc => by simp [hc]) hEVL,
    ?_, hESW', h22.trans e22, h23.trans e23, h24.trans e24, by rw [h27, e27, hsl _ (by norm_num)],
    by rw [h9, e9, hsl _ (by norm_num)]⟩
  rw [hsl _ (by norm_num), hw]
  exact .inr ⟨by decide, b, rfl, hba, by rw [hbs, align25600]⟩


/-- **A round's end**: past the two `clmul` calls (their frames below `sp`) and weight `j`'s two stores, `Wt` with
one weight more. -/
theorem round_end {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState}
    {j : Nat} {r r' : Reg → Word} {M m1 m2 : MachineState} {v0 v1 : Word} (hS : Wt X V t3 j r M) (hj : j < 1600)
    (k1 : ∀ a, ¬StackW X.env X.sp (fun _ => False) a → m1.getMem a = M.getMem a)
    (k2 : ∀ a, ¬StackW X.env X.sp (fun _ => False) a → m2.getMem a = m1.getMem a)
    (c1 : m1.code = M.code) (c2 : m2.code = m1.code)
    (hv0 : v0 = (Model.limbs ((vkWeights V.lanes).getD j 0)).1)
    (hv1 : v1 = (Model.limbs ((vkWeights V.lanes).getD j 0)).2)
    (h2 : r' .x2 = X.sp) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h27 : r' .x27 = r .x27) (h9 : r' .x9 = r .x9) :
    Wt X V t3 (j + 1) r' ((m2.setMem (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j)) v0).setMem
        (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j + 8)) v1) ∧
      ((m2.setMem (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j)) v0).setMem
        (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j + 8)) v1).getMem (X.at_ 0x70) = M.getMem (X.at_ 0x70) := by
  obtain ⟨bS, bP, bL, bW, hFr, ⟨⟨g, hat, hhi⟩, hnd, hown, hlv⟩, hR3, hT, hK, hSh, s80, hSr, hSi, hSB, hES68, hIn,
    hOut, hEVP, hEVL, hBW, hESW, e22, e23, e24, e27, e9⟩ := id hS
  rcases hBW with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  rw [align25600] at hbs
  have hbh := block_heap hat (b := b) (by simp)
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  generalize hw : M.getMem (X.at_ 0x70) = w at hba
  have e0 : (w + BitVec.ofNat 64 (16 * j)).toNat = w.toNat + 16 * j := Rv64mc.toNat_add_ofNat (by omega)
  have e8 : (w + BitVec.ofNat 64 (16 * j + 8)).toNat = w.toNat + 16 * j + 8 := Rv64mc.toNat_add_ofNat (by omega)
  have nS : ∀ a : Word, ¬ WW X w (16 * j) a → ¬StackW X.env X.sp (fun _ => False) a := by
    rintro a ha (⟨h1, h2⟩ | h)
    · exact ha (.inl ⟨h1, h2⟩)
    · exact h
  have hk : FrameW (WW X w (16 * j)) M ((m2.setMem (w + BitVec.ofNat 64 (16 * j)) v0).setMem
      (w + BitVec.ofNat 64 (16 * j + 8)) v1) := by
    refine FrameW.setMem (FrameW.setMem (fun a ha => ?_) (.inr ⟨by omega, by omega⟩)) (.inr ⟨by omega, by omega⟩)
    rw [k2 a (nS a ha), k1 a (nS a ha)]
  have n01 : w + BitVec.ofNat 64 (16 * j) ≠ w + BitVec.ofNat 64 (16 * j + 8) := ne_toNat (by rw [e0, e8]; omega)
  have hat70 := G.at (o := 0x70) (by norm_num)
  refine ⟨wt_mv G hae hS hj (by rw [hw]; exact hk) (by simp only [MachineState.code_setMem, c2, c1]) ?_ h2 h22
    h23 h24 h27 h9, (hk _ fun h => by rcases h with h | h <;> omega).trans hw⟩
  rw [hw]
  refine ⟨?_, ?_⟩
  · simp only [GenF.Layouts.E.c0, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne n01, MachineState.getMem_setMem_eq, hv0]
  · simp only [GenF.Layouts.E.c1]
    rw [← NextWeights.add_ofNat_add, MachineState.getMem_setMem_eq, hv1]

/-- **Back to the head** with `j + 1` weights. -/
theorem next294 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState}
    {j : Nat} {r r' : Reg → Word} {M m1 m2 : MachineState} {v0 v1 : Word} (hS : Wt X V t3 j r M) (hj : j < 1600)
    (k1 : ∀ a, ¬StackW X.env X.sp (fun _ => False) a → m1.getMem a = M.getMem a)
    (k2 : ∀ a, ¬StackW X.env X.sp (fun _ => False) a → m2.getMem a = m1.getMem a)
    (c1 : m1.code = M.code) (c2 : m2.code = m1.code)
    (hv0 : v0 = (Model.limbs ((vkWeights V.lanes).getD j 0)).1)
    (hv1 : v1 = (Model.limbs ((vkWeights V.lanes).getD j 0)).2)
    (h2 : r' .x2 = X.sp) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h27 : r' .x27 = r .x27) (h9 : r' .x9 = r .x9) (hj1 : j + 1 < 1600) (h11 : r' .x11 = BitVec.ofNat 64 j + 1#64)
    (h20 : r' .x20 = M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j + 8) + 16#64) (h21 : r' .x21 = 1#64)
    (h25 : r' .x25 = 1600#64) :
    C294 X V t3 (j + 1) r' ((m2.setMem (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j)) v0).setMem
      (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j + 8)) v1) := by
  obtain ⟨hW', h70⟩ := round_end G hae hS hj k1 k2 c1 c2 hv0 hv1 h2 h22 h23 h24 h27 h9
  refine ⟨hW', hj1, h11.trans (BitVec.ofNat_add ..).symm, ?_, h21, h25⟩
  rw [h20, h70, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-- **Past the 1,600th weight.** -/
theorem next336 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t3 : Model.TState}
    {j : Nat} {r r' : Reg → Word} {M m1 m2 : MachineState} {v0 v1 : Word} (hS : Wt X V t3 j r M) (hj : j + 1 = 1600)
    (k1 : ∀ a, ¬StackW X.env X.sp (fun _ => False) a → m1.getMem a = M.getMem a)
    (k2 : ∀ a, ¬StackW X.env X.sp (fun _ => False) a → m2.getMem a = m1.getMem a)
    (c1 : m1.code = M.code) (c2 : m2.code = m1.code)
    (hv0 : v0 = (Model.limbs ((vkWeights V.lanes).getD j 0)).1)
    (hv1 : v1 = (Model.limbs ((vkWeights V.lanes).getD j 0)).2)
    (h2 : r' .x2 = X.sp) (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24)
    (h27 : r' .x27 = r .x27) (h9 : r' .x9 = r .x9) :
    C336 X V t3 r' ((m2.setMem (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j)) v0).setMem
      (M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j + 8)) v1) := by
  unfold C336
  rw [← hj]
  exact (round_end G hae hS (by omega) k1 k2 c1 c2 hv0 hv1 h2 h22 h23 h24 h27 h9).1

/-- `x^(j % 64)` as the code shifts it. -/
theorem shl_and63 {j : Nat} (hj : j < 2 ^ 64) :
    1#64 <<< (BitVec.ofNat 64 j &&& 63#64).toNat = 1#64 <<< (j % 64) := by
  rw [NextWeights.and63 hj]

-- one rewrite list for the side goals the run leaves, each goal using part of it
set_option linter.unusedSimpArgs false in
set_option rv_sym.heap true in
theorem weight_proof : WeightGoal env p i L n need := by
  intro X Q ret rest V t3 j r M he F hE hst hC k294 k336
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨hWt, hj, h11, h20, h21, h25⟩ := hC
  have hWt0 := hWt
  obtain ⟨bS, bP, bL, bW, hFr, ⟨⟨g, hat, -⟩, -, -, -⟩, hR3, -, -, -, -, -, -, -, -, -, -, -, hEVL, hBW, -, e22, e23,
    e24, e27, e9⟩ := hWt0
  have hlen : V.lanes.length = 32 := lanes_length (lp_length hR3)
  -- the lanes' buffer
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hln, hle, -, hpc, hbuf, hebl, hel, hbs⟩ := hEVL
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add, List.length_map, hlen] at hptr hln hle hebl
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bl, rfl, hla, hls⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hlb := block_heap hat (b := bl) (by simp [hbs])
  have hal := le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hal hls
  have hk64 : j / 64 < 32 := by omega
  obtain ⟨hl0, hl1⟩ := (hel (j / 64) (by simp [hlen, hk64]) (by omega)).1
  simp only [List.getElem_map, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, BitVec.add_zero]
    at hl0 hl1
  have hgd : V.lanes[j / 64]'(by omega) = V.lanes.getD (j / 64) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [hgd, ← hptr] at hl0 hl1
  -- the weights' buffer
  rcases hBW with ⟨h0, -⟩ | ⟨-, bw, rfl, hwa, hws⟩
  · omega
  rw [align25600] at hws
  have hwb := block_heap hat (b := bw) (by simp)
  have hnC : X.env.stackLimit.toNat + n.clmul + 0xa50 ≤ X.top.toNat := by
    have := F.room n.clmul (by simp [Needs.all]); omega
  have hC' := keepAbove F.hCl
  have hp := F.hp
  have hL := F.hL
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have h2 : r .x2 = X.sp := hFr.2.1
  have hsp := G.sp
  have hglo := G.lo
  have hR := And.intro h2 (And.intro h11 (And.intro h20 (And.intro h21 (And.intro h25 (And.intro e27 e9)))))
  replace G : True → Geo X := fun _ => G
  replace hWt : True → Wt X V t3 j r M := fun _ => hWt
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE hFr hel
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [588, 672, 2434] with [hL, hnC] using [hC']
  all_goals try simp only [NextWeights.lane_eq (show j < 2 ^ 64 by omega), NextWeights.q_sub8] at ⊢
  all_goals try (simp only [hptr, inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  any_goals
    exact (hWM.after (by simp only [MachineState.code_setMem, hret2_19, hret1_19, hcode])).noCodeAt
      (by simp only [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)
  · -- `lanes[j / 64]` in bounds
    exfalso
    rw [hln, BitVec.le_def] at hc
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hc
    omega
  · -- back to the head
    have hj1 : j + 1 < 1600 := by
      by_contra h
      exact hc (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    refine k294 _ _ (next294 (G trivial) hae (hWt trivial) hj hret1_14 hret2_14 hret1_19 hret2_19 ?_ ?_
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      ((Tactic.rf_get_x27 ..).trans e27.symm) ((Tactic.rf_get_x9 ..).trans e9.symm) hj1 (Tactic.rf_get_x11 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x25 ..))
    · rw [limbs_vkWeight _ hj, hl0, shl_and63 (by omega)]
      field_norm
      ac_rfl
    · rw [limbs_vkWeight _ hj, hl1, shl_and63 (by omega)]
      field_norm
      ac_rfl
  · -- past the 1,600th
    have hj1 : j + 1 = 1600 := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    refine k336 _ _ (next336 (G trivial) hae (hWt trivial) hj1 hret1_14 hret2_14 hret1_19 hret2_19 ?_ ?_
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      ((Tactic.rf_get_x27 ..).trans e27.symm) ((Tactic.rf_get_x9 ..).trans e9.symm))
    · rw [limbs_vkWeight _ hj, hl0, shl_and63 (by omega)]
      field_norm
      ac_rfl
    · rw [limbs_vkWeight _ hj, hl1, shl_and63 (by omega)]
      field_norm
      ac_rfl

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.weight_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.weight_proof
