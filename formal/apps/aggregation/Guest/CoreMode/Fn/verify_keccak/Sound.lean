/-
  Guest.CoreMode.Fn.verify_keccak.Sound

  `verify_keccak`'s own routing facts and families, sound (`CoreMode/FnReg.lean`) given `VkQ` at its instances
  (`VkQAll`, from its caller `verify_sub`): its exponent fact, its loop's cursor, its family.
-/

module

public import Guest.CoreMode.Fn.verify_keccak.ResSt
public import Guest.EndExecCoreFn
public import Guest.Data.NameStrings
import Guest.CoreMode.Fn.keccak_layer.ResStL
import Guest.CoreMode.Fn.verify_sub.Calls
import Guest.CoreMode.Fam.MonoChain
import Guest.CoreMode.Fam.RefAll
import Guest.CoreMode.HeapCRun
import Guest.CoreMode.CoreLink
import Guest.EndExecW
import Guest.ValRef
import Guest.Data.ValNames.verify_keccak
import Guest.Data.ValNames.verify_keccak_loop0
import Isa.Parameters.Generator
import Mathlib.Tactic.IntervalCases
import Guest.Data.ValNames.«verify_keccak»

/-!
# `verify_keccak`'s family

`layRet_all`: `keccak_layer`'s returned cursors (`layer_ret`). `vk_inst`: at an honest instance of `verify_keccak`,
`τ ∈ [9, 28]`, each value `vkE τ` knows the word `g^(vkE τ v)`, step `s`'s layer returns its cursor
`p + 1 + (s + 1)·(84 + 2(τ - 3))` words into its stream and its opening's last cursor lies `8 + 2(τ - 4)` words past the
last one, with room for its reads (`VkQ`, `vk_layers`, `vk_open`). `vkEv_val`: a cell over known values is `g` to its
`vkEv` (modulo the order of `g`). `vkAt_sound`: a residual `vkAt τ` decides holds there; `vkQC_inst`, the family.
`vkL_cur`: its loop's cursor (`VkLQ`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Guest.Functions.Whir
open LeanVM.Prover.Exec (maxCells refMem)
open LeanVM.Guest.CoreMode (CRes CCell CRun CIdx LtF capE idxC vw prodW vkE vkEv vkU vkK vkAt vkQC vkCurs gOrd
  rep_of)
open Common.Parameters (gen)

public section

theorem gen_pow_mod_ord (n : ℕ) : gen ^ (n % gOrd) = gen ^ n := by
  rw [gen_pow_eq_ofK, gen_pow_eq_ofK]
  simp only [addressOfIndex, gOrd]
  rw [← orderOf_g, pow_mod_orderOf]

/-- `INV_GEN^4`'s word is `g` to the order less four. -/
theorem ginv4_pow {x : E} (h : x * gen ^ 4 = 1) : x = gen ^ (gOrd - 4) := by
  have h1 : gen ^ (gOrd - 4) * gen ^ 4 = 1 := by
    rw [← pow_add, show gOrd - 4 + 4 = gOrd by decide, ← gen_pow_mod_ord, Nat.mod_self, pow_zero]
  exact mul_right_cancel₀ (gen_pow_ne_zero 4) (h.trans h1.symm)

/-- **`keccak_layer`'s returned cursors** (`layer_ret`). -/
theorem layRet_all (rd : Reader) : LayRet rd := by
  intro f hf args rets y hy h h5 h6
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  have hk : Functions.VerifySub.krStep = 8 := rfl
  rcases hf with rfl | rfl
  · exact layer_ret (first := 0) (by decide) hy h (by rw [hk]; exact h5) (by rw [hk]; exact h6)
  · exact layer_ret (first := 1) (by decide) hy h (by rw [hk]; exact h5) (by rw [hk]; exact h6)

theorem vkCurs_layer : ∀ s < 12, vkCurs.getD s 0 = (vkLayer.getD s (0, 0, 0, 0)).2.2.2 := by decide

theorem vkOpen_eq : CoreMode.vkOpen = val% «verify_keccak» "sp@2~4" := rfl

/-- **`verify_keccak` at an honest instance**: `τ ∈ [9, 28]`, each value `vkE τ` knows the word `g^(vkE τ v)`, step
`s`'s layer returns its cursor `p + 1 + (s + 1)·(84 + 2(τ - 3))` words into its stream, its opening's last cursor
`p + 1 + 12·(84 + 2(τ - 3)) + 8 + 2(τ - 4)`, with room (`VkQ`). -/
theorem vk_inst (hQ : VkQAll) {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hn : fn.id = fn_idx% «verify_keccak») :
    ∃ τ p, 9 ≤ τ ∧ τ ≤ 28 ∧ p + vkWords τ ≤ 8192 ∧ (∀ v e, vkE τ v = some e → vw σ v = gen ^ e) ∧
      (∀ s < 12, vw σ (vkCurs.getD s 0) = vw σ (val% «verify_keccak» "stream") *
        gen ^ (p + 1 + (s + 1) * (84 + 2 * (τ - 3)))) ∧
      vw σ CoreMode.vkOpen = vw σ (val% «verify_keccak» "stream") *
        gen ^ (p + 1 + 12 * (84 + 2 * (τ - 3)) + 8 + 2 * (τ - 4)) := by
  have hf' : f = fn_idx% «verify_keccak» := by rw [← Program.id_of_find? hf, hn]
  subst hf'
  obtain rfl : fn = Fn.«verify_keccak».core := Option.some.inj (hf.symm.trans vk_find)
  obtain ⟨p, τ, e1, e2, hτ9, hτ28, hroom⟩ := hQ r hr I hI σ bufs kids ht
  have hτ28' : τ ≤ 28 := hτ28
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  have hfs : ∀ f', 1 ≤ BytecodeLevel.fs f' := Res.fs_pos
  obtain ⟨-, hb⟩ := Res.holds_of_valid hfs hv vk_find
  have hA := vk_allOk hb
  obtain ⟨f11, h12, h14, h28, h42, f23, f27, f32, f36, f41⟩ := vk_exps hA hτ9 hτ28' e2
  have hlay := vk_layers (fun _ _ _ h ↦ Res.KidRel.rel h) (layRet_all _) hA hτ9 hτ28' e2
  obtain ⟨-, hopen⟩ := vk_open (fun _ _ _ h ↦ Res.KidRel.rel h) hA hτ9 hτ28' e2
  have h635 : σ (.n (val% «verify_keccak» "cursor@13")) = σ (.n (val% «verify_keccak» "cursor@1")) * gen ^ (1 + 12 * (84 + 2 * (τ - 3))) := hlay 11 (by decide)
  refine ⟨τ, p, hτ9, hτ28', hroom, fun v e he ↦ ?_, fun s hs ↦ ?_, ?_⟩
  · have hm := CoreMode.lookup_memL he
    simp only [CoreMode.vkTab, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    simp only [CoreMode.vw]
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e2
    · exact ginv4_pow f11
    · exact h12
    · exact h14
    · exact h28
    · exact h42
    · exact f23
    · exact f27
    · exact f32
    · exact f36
    · exact f41
  · simp only [CoreMode.vw]
    rw [vkCurs_layer s hs, hlay s hs, e1, mul_assoc, ← pow_add]
    congr 2
    omega
  · simp only [CoreMode.vw, vkOpen_eq]
    rw [hopen, h635, e1, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2
    omega

/-- **Its layers' cursors at an honest instance** (for `keccak_layer`'s `LayQ`): step `s`'s layer is called on the
cursor `p + 1 + s·(84 + 2y)` words into its stream (`vkLayer`'s third value), `y = τ - 3`, with `step_g = g^(y / 8)` and
`rem_g = g^(y % 8)` (`vkLayer_calls`: its arguments `3`, `5`, `6`), and room for its words. -/
theorem vk_layer_cur (hQ : VkQAll) {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (ht : I.t = .node fn_idx% «verify_keccak» σ bufs kids) :
    ∃ p τ, 9 ≤ τ ∧ τ ≤ 28 ∧ p + vkWords τ ≤ 8192 ∧ σ (.n (val% «verify_keccak» "step_g@2")) = gen ^ ((τ - 3) / 8) ∧
      σ (.n (val% «verify_keccak» "rem_g@3")) = gen ^ ((τ - 3) % 8) ∧ ∀ s < 12, σ (.n (vkLayer.getD s (0, 0, 0, 0)).2.2.1) =
        σ (.n (val% «verify_keccak» "stream")) * gen ^ (p + 1 + s * (84 + 2 * (τ - 3))) := by
  obtain ⟨p, τ, e1, e2, hτ9, hτ28, hroom⟩ := hQ r hr I hI σ bufs kids ht
  have hτ28' : τ ≤ 28 := hτ28
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  have hfs : ∀ f', 1 ≤ BytecodeLevel.fs f' := Res.fs_pos
  obtain ⟨-, hb⟩ := Res.holds_of_valid hfs hv vk_find
  have hA := vk_allOk hb
  obtain ⟨-, -, -, h28, h42, -⟩ := vk_exps hA hτ9 hτ28' e2
  have hlay := vk_layers (fun _ _ _ h ↦ Res.KidRel.rel h) (layRet_all _) hA hτ9 hτ28' e2
  have e240 : σ (.n (val% «verify_keccak» "fs0@1~3")) = word 2 0 :=
    stmtOk_at hA (pos% «verify_keccak» "fs0@1~3") (.atom (.const (.n (val% «verify_keccak» "fs0@1~3")) (word 2 0)))
      (by decide +kernel)
  have e241 : σ (.n (val% «verify_keccak» "fs0@1~4")) =
      σ (.n (val% «verify_keccak» "cursor@1")) * σ (.n (val% «verify_keccak» "fs0@1~3")) :=
    stmtOk_at hA (pos% «verify_keccak» "fs0@1~4") (.atom (.mul (.n (val% «verify_keccak» "fs0@1~4"))
      (.n (val% «verify_keccak» "cursor@1")) (.n (val% «verify_keccak» "fs0@1~3")))) (by decide +kernel)
  obtain ⟨h0, hch⟩ := vkLayer_chain
  refine ⟨p, τ, hτ9, hτ28', hroom, h28, h42, fun s hs ↦ ?_⟩
  rcases s with _ | s
  · rw [h0, e241, e240, word_gen, e1, mul_assoc, ← pow_succ]
    congr 2
    ring
  · have hc := List.all_eq_true.mp hch s (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at hc
    rw [hc, hlay s (by omega), e1, mul_assoc, ← pow_add]
    congr 2
    ring

variable {τ : ℕ} {σ : Val}

/-- The known bases' product and offset, folded (`vkEv` before the order). -/
theorem vkFold_val (hE : ∀ v e, vkE τ v = some e → vw σ v = gen ^ e) (off : ℕ) :
    ∀ (bs : List (ℕ × ℕ)) {a : ℕ}, bs.foldr (fun b acc ↦ acc.bind fun a ↦ (vkE τ b.1).map fun e ↦ a + b.2 * e)
      (some off) = some a → prodW (vw σ) bs * gen ^ off = gen ^ a
  | [], a, h => by simp only [List.foldr_nil, Option.some.injEq] at h; subst h; simp [prodW]
  | b :: bs, a, h => by
    simp only [List.foldr_cons, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', ha', e, he, rfl⟩ := h
    have ih := vkFold_val hE off bs ha'
    simp only [prodW]
    rw [hE _ _ he, mul_assoc, ih, ← pow_mul, ← pow_add]
    congr 1; ring

/-- **A cell over known values** is `g` to its `vkEv`. -/
theorem vkEv_val (hE : ∀ v e, vkE τ v = some e → vw σ v = gen ^ e) {c : CCell} {n : ℕ} (h : vkEv τ c = some n) :
    c.valW (vw σ) = gen ^ n := by
  unfold vkEv at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [CoreMode.CCell.valW, ← gen_pow_eq_ofK, vkFold_val hE c.off c.bases ha, gen_pow_mod_ord]

theorem vkEv_lt {c : CCell} {n : ℕ} (h : vkEv τ c = some n) : n < gOrd := by
  unfold vkEv at h
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Nat.mod_lt _ (by decide)

/-- A product split by a predicate on its bases. -/
theorem prodW_filter (w : ℕ → E) (p : ℕ × ℕ → Bool) : ∀ bs : List (ℕ × ℕ),
    prodW w bs = prodW w (bs.filter p) * prodW w (bs.filter fun b ↦ !p b)
  | [] => by simp [prodW]
  | b :: bs => by
    have ih := prodW_filter w p bs
    cases hb : p b <;> simp only [List.filter_cons, hb, Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true, prodW, ih] <;> ring

/-- A cell is its unknown bases' product times its known part. -/
theorem vk_split_val (c : CCell) :
    c.valW (vw σ) = prodW (vw σ) (vkU τ c) * (vkK τ c).valW (vw σ) := by
  simp only [CoreMode.CCell.valW, vkU, vkK]
  rw [prodW_filter (vw σ) (fun b ↦ (vkE τ b.1).isSome) c.bases]
  have : (c.bases.filter fun b ↦ !(vkE τ b.1).isSome) = c.bases.filter fun b ↦ (vkE τ b.1).isNone := by
    congr 1; funext b; cases vkE τ b.1 <;> rfl
  rw [this]; ring

theorem rep_gen {n : ℕ} (hn : n < capE) : CoreMode.rep (gen ^ n) = some n := by
  rw [gen_pow_eq_ofK]; exact rep_of hn

theorem rep_gen_eq {n y : ℕ} (hn : n < gOrd) (h : CoreMode.rep (gen ^ n) = some y) : y = n := by
  obtain ⟨hlt, heq⟩ := CoreMode.rep_spec h
  rw [← gen_pow_eq_ofK] at heq
  exact gen_pow_inj (by rw [CoreMode.capE_eq] at hlt; omega) (by simpa [gOrd] using hn) heq.symm

/-- **A residual `vkAt τ` decides holds** where the known values are `g` to their `vkE`. -/
theorem vkAt_sound (hE : ∀ v e, vkE τ v = some e → vw σ v = gen ^ e) : ∀ r : CRes, vkAt τ r = true → r.Holds σ
  | .lt a b, h => by
    simp only [vkAt] at h
    cases hu : vkEv τ (idxC a) with
    | none => simp [hu] at h
    | some u =>
      cases hv : vkEv τ (idxC b) with
      | none => simp [hu, hv] at h
      | some v =>
        simp only [hu, hv, Option.bind_some, Option.map_some, Option.getD_some, Bool.and_eq_true,
          decide_eq_true_eq] at h
        exact ⟨u, v, by rw [vkEv_val hE hu]; exact rep_gen (by omega), by rw [vkEv_val hE hv]; exact rep_gen h.2, h.1⟩
  | .subR q r, h => by
    simp only [vkAt] at h
    cases hkq : vkEv τ (vkK τ q.base) with
    | none => simp [hkq] at h
    | some kq =>
    cases hkr : vkEv τ (vkK τ r.base) with
    | none => simp [hkq, hkr] at h
    | some kr =>
    cases hlq : vkEv τ (idxC q.lo) with
    | none => simp [hkq, hkr, hlq] at h
    | some lq =>
    cases hhq : vkEv τ (idxC q.hi) with
    | none => simp [hkq, hkr, hlq, hhq] at h
    | some hq =>
    cases hlr : vkEv τ (idxC r.lo) with
    | none => simp [hkq, hkr, hlq, hhq, hlr] at h
    | some lr =>
    cases hhr : vkEv τ (idxC r.hi) with
    | none => simp [hkq, hkr, hlq, hhq, hlr, hhr] at h
    | some hr =>
    simp only [hkq, hkr, hlq, hhq, hlr, hhr, Option.bind_some, Option.map_some, Option.getD_some, CoreMode.vkRun,
      Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, List.all_eq_true, List.mem_range, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨hU, hS⟩, hcq⟩, hcq'⟩, hcr⟩, hall⟩ := h
    intro x hx
    obtain ⟨ylo, yhi, j, h1, h2, h3, h4, rfl⟩ := hx
    rw [vkEv_val hE hlq] at h1
    rw [vkEv_val hE hhq] at h2
    have e1 := rep_gen_eq (vkEv_lt hlq) h1
    have e2 := rep_gen_eq (vkEv_lt hhq) h2
    subst e1 e2
    obtain ⟨⟨⟨hk, hd⟩, hl⟩, hh⟩ := hall (j - ylo) (by omega)
    rw [show ylo + (j - ylo) = j by omega] at hk hd hl hh
    have hm := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
    refine ⟨lr, hr, (kq + q.stride * j - kr) / r.stride, by rw [vkEv_val hE hlr]; exact rep_gen (by omega),
      by rw [vkEv_val hE hhr]; exact rep_gen hcr, hl, hh, ?_⟩
    have key : q.base.valW (vw σ) * ofK (addressOfIndex (q.stride * j)) =
        r.base.valW (vw σ) * ofK (addressOfIndex (r.stride * ((kq + q.stride * j - kr) / r.stride))) := by
      rw [vk_split_val (τ := τ) q.base, vk_split_val (τ := τ) r.base, hU, vkEv_val hE hkq, vkEv_val hE hkr,
        mul_assoc, mul_assoc, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← pow_add, ← pow_add, hm,
        show kr + (kq + q.stride * j - kr) = kq + q.stride * j by omega]
    rw [key]
  | .under _ r, h => fun _ ↦ vkAt_sound hE r h
  | .nz _, h | .sub _ _, h | .subP _ _, h => by simp [vkAt] at h

/-- A residual `vkAt` decides at every `τ ∈ [9, 28]` holds at an honest instance of `verify_keccak`. -/
theorem vkAll_inst (hQ : VkQAll) {r : Ref} (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T)
    {f : FnId} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {x : CRes}
    (h : (fn.id == fn_idx% «verify_keccak» && (List.range 20).all fun i ↦ vkAt (9 + i) x) = true) : x.Holds σ := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨τ, p, h9, h28, -, hE, -⟩ := vk_inst hQ hr hI ht hf h.1
  have := h.2 (τ - 9) (by omega)
  rw [show 9 + (τ - 9) = τ by omega] at this
  exact vkAt_sound hE x this

/-- **`verify_keccak`'s family holds** at an honest instance (`vkQC`): its reads past its layers' returned cursors
and its opening's last cursor inside its stream (`vk_inst`), and the residuals true at every `τ ∈ [9, 28]`
(`vkAt_sound`). -/
theorem vkQC_inst (hQ : VkQAll) {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T)
    {f : FnId} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) : ∀ x : CRes, vkQC fn x = true → x.Holds σ
  | .under gs r', h => fun _ ↦ vkQC_inst hQ hr hI ht hf r' h
  | .sub c q, h => by
    simp only [vkQC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hn, rfl⟩, h⟩ := h
    obtain ⟨τ, p, h9, h28, hroom, -, hcur, hop⟩ := vk_inst hQ hr hI ht hf hn
    have hcap : (8192 : ℕ) < CoreMode.capE := by rw [CoreMode.capE_eq]; norm_num
    obtain ⟨cb, co⟩ := c
    -- the cell `[x]·g^co`
    obtain ⟨x, rfl, h⟩ : ∃ x, cb = [(x, 1)] ∧
        (((List.range 12).any fun s ↦ Nat.beq (vkCurs.getD s 0) x && decide (co < CoreMode.vkRd)) ||
          (Nat.beq x CoreMode.vkOpen && decide (co < CoreMode.vkTail))) = true := by
      rcases cb with _ | ⟨⟨x, k⟩, _ | ⟨y, tl⟩⟩
      · simp at h
      · by_cases hk : k = 1
        · subst hk; exact ⟨x, rfl, h⟩
        · simp [hk] at h
      · simp at h
    -- `x` is the stream times `g^k`, `k + co < 8192`
    suffices H : ∃ k, vw σ x = vw σ (val% «verify_keccak» "stream") * gen ^ k ∧ k + co < 8192 by
      obtain ⟨k, hk, hkr⟩ := H
      refine ⟨0, 8192, k + co, CoreMode.rep_const (by rw [CoreMode.capE_eq]; norm_num), CoreMode.rep_const hcap,
        Nat.zero_le _, hkr, ?_⟩
      simp only [CoreMode.CCell.addrW, CoreMode.CCell.valW, CoreMode.prodW, pow_one, mul_one, one_mul, hk,
        ← Value.gen_pow_eq_ofK, addressOfIndex]
      rw [mul_assoc, ← pow_add]
      ring_nf
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq,
      decide_eq_true_eq] at h
    simp only [vkWords, CoreMode.vkTail] at hroom
    rcases h with ⟨s, hs, hx, hoff⟩ | ⟨hx, hoff⟩
    · refine ⟨_, by rw [← hx]; exact hcur s hs, ?_⟩
      simp only [CoreMode.vkRd] at hoff
      interval_cases s <;> omega
    · refine ⟨_, by rw [hx]; exact hop, ?_⟩
      simp only [CoreMode.vkTail] at hoff
      omega
  | .lt a b, h => vkAll_inst hQ hr hI ht hf h
  | .subR a b, h => vkAll_inst hQ hr hI ht hf h
  | .nz a, h => vkAll_inst hQ hr hI ht hf h
  | .subP a b, h => vkAll_inst hQ hr hI ht hf h

/-- **Its loop's cursor** at an honest instance: the stream at `verify_keccak`'s frame times `g^q`, room for a round
(`VkLQ`). -/
theorem vkL_cur (hQ : VkQAll) {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T) {bufs : List ℕ} {kids : List Tree}
    (ht : I.t = .node fn_idx% «verify_keccak_loop0» σ bufs kids) :
    ∃ a q, I.hdr.2 = ofK (addressOfIndex a) ∧ a + vkD < maxCells ∧
      σ (.n (val% «verify_keccak_loop0» "cur")) = refMem r.img (a + vkD) * gen ^ q ∧ q + 2 ≤ 8192 := by
  obtain ⟨a, j, n, q, hhd, haD, h0, -, hjn, -, hld, hroom⟩ :=
    vkLQ_all hr hQ (layRet_all _) I hI σ bufs kids ht
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  have hfs : ∀ f', 1 ≤ BytecodeLevel.fs f' := Res.fs_pos
  obtain ⟨-, hb⟩ := Res.holds_of_valid hfs hv vkL_find
  rw [vkL_body, holdsList_append, holdsList_flat _ vkLA_flat] at hb
  have hA := hb.1
  have e7 : σ (.n (val% «verify_keccak_loop0» "rd~0")) = σ (.n (val% «verify_keccak_loop0» "xt")) * σ (.n (val% «verify_keccak_loop0» "xt")) :=
    stmtOk_at hA 0 (.atom (.mul (.n (val% «verify_keccak_loop0» "rd~0")) (.n (val% «verify_keccak_loop0» "xt")) (.n (val% «verify_keccak_loop0» "xt")))) (by decide +kernel)
  have e8 : σ (.n (val% «verify_keccak_loop0» "rd~1")) = σ (.n (val% «verify_keccak_loop0» "rd~0")) * σ (.n (val% «verify_keccak_loop0» "rd~0")) :=
    stmtOk_at hA 1 (.atom (.mul (.n (val% «verify_keccak_loop0» "rd~1")) (.n (val% «verify_keccak_loop0» "rd~0")) (.n (val% «verify_keccak_loop0» "rd~0")))) (by decide +kernel)
  have e9 : σ (.n (val% «verify_keccak_loop0» "rd~2")) = σ (.n (val% «verify_keccak_loop0» "rd~1")) * σ (.n (val% «verify_keccak_loop0» "xt")) :=
    stmtOk_at hA 2 (.atom (.mul (.n (val% «verify_keccak_loop0» "rd~2")) (.n (val% «verify_keccak_loop0» "rd~1")) (.n (val% «verify_keccak_loop0» "xt")))) (by decide +kernel)
  have e10 : σ (.n (val% «verify_keccak_loop0» "rd")) = σ (.n (val% «verify_keccak_loop0» "rounds")) * σ (.n (val% «verify_keccak_loop0» "rd~2")) :=
    stmtOk_at hA 3 (.atom (.mul (.n (val% «verify_keccak_loop0» "rd")) (.n (val% «verify_keccak_loop0» "rounds")) (.n (val% «verify_keccak_loop0» "rd~2")))) (by decide +kernel)
  have l12 : LoadHolds r.img.read (σ (.n (val% «verify_keccak_loop0» "rd"))) 1 (σ (.n (val% «verify_keccak_loop0» "cur"))) :=
    stmtOk_at hA 5 (.atom (.load (.n (val% «verify_keccak_loop0» "cur")) (.n (val% «verify_keccak_loop0» "rd")) 1)) (by decide +kernel)
  rw [show σ (.n (val% «verify_keccak_loop0» "rd")) = σ (.n (val% «verify_keccak_loop0» "rounds")) * σ (.n (val% «verify_keccak_loop0» "xt")) ^ 5 by rw [e10, e9, e8, e7]; ring] at l12
  exact ⟨a, q, hhd, haD, loadHolds_unique l12 hld, by omega⟩

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.CoreMode.Own.verify_keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open Common.Parameters
open Common.Parameters (gen)

public section

/-- **Its exponent fact** (`VkQ`), given `VkQ` at its instances. -/
theorem expFacts_ok_of (hQ : VkQAll) : ∀ c ∈ expFacts, ExpOk c := by
  simp only [expFacts, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  intro r hr J hJ σ bufs kids ht fn hf v hv
  obtain rfl : fn = Fn.«verify_keccak».core := Option.some.inj (hf.symm.trans vk_find)
  have hv2 : (Fn.«verify_keccak».core).params[2]? = some (.n (val% «verify_keccak» "tau_g")) := rfl
  obtain rfl := Option.some.inj (hv2.symm.trans hv)
  obtain ⟨p, τ, -, e2, -, hτ, -⟩ := hQ r hr J hJ σ bufs kids ht
  exact ⟨τ, by simp only [vkTauMax] at hτ ⊢; omega, e2⟩

/-- **Its loop's cursor** (`vkL_cur`), given `VkQ` at its instances. -/
theorem stLoops_ok_of (hQ : VkQAll) : ∀ c ∈ stLoops, StLoopOk c := by
  simp only [stLoops, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact ⟨by decide, by unfold CoreMode.GB; decide, fun hr I hI σ bufs kids ht fn hf ↦ vkL_cur hQ hr hI ht⟩

/-- **Its family** (`vkQC_inst`), given `VkQ` at its instances. -/
theorem fams_ok_of (hQ : VkQAll) : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun hr I hI σ bufs kids ht fn hf x h ↦ vkQC_inst hQ hr hI ht hf x h

/-- **Its exponent fact**, its cursor and table height from `verify_sub` (`vkQ_all`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := expFacts_ok_of vkQ_all

/-- **Its loop's cursor**, from `verify_sub`'s (`vkQ_all`). -/
theorem stLoops_ok : ∀ c ∈ stLoops, StLoopOk c := stLoops_ok_of vkQ_all

/-- **Its family**, from `verify_sub`'s cursor (`vkQ_all`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := fams_ok_of vkQ_all

end

end LeanVM.Guest.CoreMode.Own.verify_keccak
