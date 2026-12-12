/-
  LeanVM.Guest.CoreMode.Fn.verify_keccak.ResSt

  `verify_keccak`'s cursor in the proof stream (`VkQ`), and its loop's records' cursors (`VkLQ`), carried down from it.
-/

module

public import LeanVM.Guest.CoreMode.Fn.verify_keccak.Body
public import LeanVM.Guest.CoreMode.Fn.verify_keccak.Data
public import LeanVM.Guest.CoreMode.Fn.verify_keccak.Fam
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.B2C.Cells
public import LeanVM.Guest.CoreMode.Fam.LoopDefs
public import LeanVM.Guest.Memory.StaticRun
public import LeanVM.Prover.ExecuteComplete
import LeanVM.Guest.CoreMode.Gen.TermCallers
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.LoopCtr
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B2C.FrameAll
import LeanVM.Guest.EndExecW
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import Mathlib.Tactic.Ring
import LeanVM.Guest.Data.ValNames.«verify_keccak_loop0»
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# `verify_keccak`'s cursor

`VkQ J`: at an instance of `verify_keccak`, its cursor is `stream·g^p`, its table's log-height `τ` (`tau_g = g^τ`,
`9 ≤ τ ≤ vkTauMax`), and `p + vkWords τ ≤ 8192`: room for the word before its first layer, its twelve layers, each
reading `84 + 2(τ - 3)` words, the pack rounds' `8`, its loop's two a round over `τ - 4` rounds, and the slot rounds'
and slices' `vkTail`. `VkQAll`, `VkQ` at every honest instance, is its caller `verify_sub`'s to give.

`VkLQ r J`: at an instance of its loop, its header names `verify_keccak`'s frame `a`, whose cell `2 + stream` holds
the stream `M`, its counter is `g^j` below its bound `g^n`, `n < 32`, its record `rounds·g^(5j)` holds the cursor
`M·g^q`, with room for the `2(n - j)` words of the rounds left. `vkLQ_all`: at every honest instance, given `VkQAll`
and `LayRet` (`keccak_layer`'s returned cursors). The loop's callers are `verify_keccak` and itself
(`Res.termCallers_all`); `verify_keccak` calls it at one site (`vk_sites`), from the counter `1` and its first record
(`vk_open`); a tail call keeps the header and steps the counter (`loop_tail_hdr`), the round moving the record's cursor
two words on (`vkLoop_sound`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B2C (idxOf FrameHolds fsN fn_of_idx cellJ kidHdr siteOf)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec

@[expose] public section

/-- The words `verify_keccak` reads at a table of log-height `τ`: one, twelve layers of `84 + 2(τ - 3)`, the pack
rounds' `8`, its loop's two a round over `τ - 4` rounds, the slot rounds' and slices' `vkTail`. -/
def vkWords (τ : ℕ) : ℕ := 1 + 12 * (84 + 2 * (τ - 3)) + 8 + 2 * (τ - 4) + CoreMode.vkTail

/-- **`verify_keccak`'s cursor in its stream**: `cursor = stream·g^p`, `tau_g = g^τ`, `9 ≤ τ ≤ vkTauMax`, and room
for its reads. -/
def VkQ (J : Inst) : Prop :=
  ∀ σ bufs kids, J.t = .node fn_idx% «verify_keccak» σ bufs kids →
    ∃ p τ, σ (.n (val% «verify_keccak» "cursor@1")) = σ (.n (val% «verify_keccak» "stream")) * gen ^ p ∧
      σ (.n (val% «verify_keccak» "tau_g")) = gen ^ τ ∧ 9 ≤ τ ∧ τ ≤ CoreMode.Own.verify_keccak.vkTauMax ∧
      p + vkWords τ ≤ 8192

/-- **`VkQ` at every honest instance**, of every reference that holds. -/
def VkQAll : Prop :=
  ∀ r : Ref, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, VkQ J

/-- `verify_keccak`'s frame cell of its stream. -/
abbrev vkD : ℕ := 2 + val% «verify_keccak» "stream"

/-- `verify_keccak`'s call of its loop's arguments. -/
def vkLArgs : List V := [.n (val% «verify_keccak» "s46#2"), .n (val% «verify_keccak» "pack_g"), .n (val% «verify_keccak» "rounds"),
  .n (val% «verify_keccak» "tabs"), .n (val% «verify_keccak» "s46#4"), .n (val% «verify_keccak» "last_point"),
  .n (val% «verify_keccak» "s46#6")]

/-- **Its loop's record's cursor in `verify_keccak`'s stream.** -/
def VkLQ (r : Ref) (J : Inst) : Prop :=
  ∀ σ bufs kids, J.t = .node fn_idx% «verify_keccak_loop0» σ bufs kids →
    ∃ a j n q, J.hdr.2 = ofK (addressOfIndex a) ∧ a + vkD < maxCells ∧ σ (.n (val% «verify_keccak_loop0» "xt")) = gen ^ j ∧
      σ (.n (val% «verify_keccak_loop0» "bound")) = gen ^ n ∧ j < n ∧ n < 32 ∧
      LoadHolds r.img.read (σ (.n (val% «verify_keccak_loop0» "rounds")) * σ (.n (val% «verify_keccak_loop0» "xt")) ^ 5) 1 (refMem r.img (a + vkD) * gen ^ q) ∧ q + 2 * (n - j) ≤ 8192

end

public section

variable {r : Ref}

theorem vk_idx : idxOf fn_idx% «verify_keccak» = some fn_idx% «verify_keccak» := by decide +kernel

theorem vk_idx_facts : cellJ fn_idx% «verify_keccak» (.n (val% «verify_keccak» "stream")) = vkD ∧
    vkD < fsN fn_idx% «verify_keccak» ∧ (coreOf fn_idx% «verify_keccak»).loop = false := by decide +kernel

/-- **`verify_keccak` calls its loop only at its site.** -/
theorem vk_sites : Res.sitesB (fun g args rets ↦ g != fn_idx% «verify_keccak_loop0» || (args == vkLArgs && rets == []))
    (coreOf fn_idx% «verify_keccak»).body = true := by decide +kernel

theorem vk_site {c : Call} (ha : c.args = vkLArgs) (hr : c.rets = []) :
    ∃ s, siteOf fn_idx% «verify_keccak» c = some s := by
  unfold siteOf
  rw [ha, hr]
  exact Option.isSome_iff_exists.mp (by decide +kernel)

theorem vkL_facts : (Fn.«verify_keccak_loop0».core).params = .n (val% «verify_keccak_loop0» "xt") :: .n (val% «verify_keccak_loop0» "bound") :: [.n (val% «verify_keccak_loop0» "rounds"), .n (val% «verify_keccak_loop0» "tabs"), .n (val% «verify_keccak_loop0» "z_pack"), .n (val% «verify_keccak_loop0» "last_point"), .n (val% «verify_keccak_loop0» "point")] ∧
    (Fn.«verify_keccak_loop0».core).loop = true ∧ Res.endOfFn Fn.«verify_keccak_loop0».core = some none ∧
    Stmt.blockCallees (loopBody Fn.«verify_keccak_loop0».core) = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Its loop's record's cursor passes down from `verify_keccak`, and from one round to the next.** -/
theorem vkLQ_step (hr : r.Ok) (hQ : VkQAll) (hL : LayRet r.img.read) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (VkLQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ hhdr hname hval hph hQI σ bufs kids hJt
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  obtain ⟨fn, hfn, hpar, -⟩ := hJv
  have hcf : c.f = fn_idx% «verify_keccak_loop0» := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  obtain rfl : fn = Fn.«verify_keccak_loop0».core := Option.some.inj (hfn.symm.trans vkL_find)
  obtain ⟨hpl, hll, hel, hbc⟩ := vkL_facts
  rw [hpl] at hpar
  have hfs : ∀ f', 1 ≤ B2C.fs f' := Res.fs_pos
  -- the counter below the bound, at the callee
  suffices H : ∃ a j n q, J.hdr.2 = ofK (addressOfIndex a) ∧ a + vkD < maxCells ∧ σ (.n (val% «verify_keccak_loop0» "xt")) = gen ^ j ∧
      σ (.n (val% «verify_keccak_loop0» "bound")) = gen ^ n ∧ j ≤ n ∧ n < 32 ∧
      LoadHolds r.img.read (σ (.n (val% «verify_keccak_loop0» "rounds")) * σ (.n (val% «verify_keccak_loop0» "xt")) ^ 5) 1 (refMem r.img (a + vkD) * gen ^ q) ∧
      q + 2 * (n - j) ≤ 8192 by
    obtain ⟨a, j, n, q, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
    obtain ⟨j', hj', h0'⟩ := loop_ctr_lt hr hJS hJt vkL_find hll hel hpl h4 (by omega)
    obtain rfl : j = j' := Value.gen_pow_inj (by omega) (by omega) (h3.symm.trans h0')
    exact ⟨a, j, n, q, h1, h2, h3, h4, hj', h6, h7, h8⟩
  -- the caller: `verify_keccak`, or the loop's tail
  have hmem : (fn_idx% «verify_keccak_loop0», fn_idx% «verify_keccak») ∈ Res.termCallers := by decide
  have hcal := List.all_eq_true.mp (Res.calls_sites (Res.termCallers_all fnI (List.mem_of_find?_eq_some hfI))
    hw c hc) _ hmem
  have hnI := Program.id_of_find? hfI
  rw [hcf] at hcal
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcal
  rcases hcal with hV | ⟨hS, hl⟩
  · -- `verify_keccak`'s call
    obtain rfl : fI = fn_idx% «verify_keccak» := hnI.symm.trans hV
    obtain ⟨i', hji, hi', -, hfi, hci', -⟩ := fn_of_idx vk_idx
    obtain rfl : fnI = coreOf fn_idx% «verify_keccak» := by rw [hci']; exact Option.some.inj (hfI.symm.trans hfi)
    obtain ⟨hD, hD', hloopV⟩ := vk_idx_facts
    have hD2 : 2 ≤ vkD := by decide
    -- the site
    have hs := Res.calls_sites (p := fun g args rets ↦ g != fn_idx% «verify_keccak_loop0» ||
      (args == vkLArgs && rets == [])) vk_sites hw c hc
    rw [hcf] at hs
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨hargs, hrets⟩ := hs
    obtain ⟨s, hsite⟩ := vk_site hargs hrets
    have hH := B2C.H_eq_kidHdr hIt vk_idx hw i
    unfold kidHdr at hH
    rw [hci] at hH
    dsimp only at hH
    rw [ite_eq_right (by rw [hloopV]; simp), hsite] at hH
    -- the stream at `verify_keccak`'s frame
    have hfb := inst_fb hr hI hIt vk_idx
    have hF0 := inst_frame hr hI hIt vk_idx hw
    have hp10 : V.n (val% «verify_keccak» "stream") ∈ (coreOf fn_idx% «verify_keccak»).params := by decide +kernel
    obtain ⟨hltD, hmD⟩ := ref_read hr (by rw [hD]; omega)
      (hF0.val _ (List.mem_append_left _ (List.mem_append_left _ hp10)) (by rw [hD]; omega) (by rw [hD]; omega))
    rw [hD] at hltD hmD
    -- its cursor and its loop's first record
    obtain ⟨p, τ, e1, e2, hτ9, hτ28, hroom⟩ := hQ r hr I hI σI bufsI kidsI hIt
    obtain ⟨args, rets, hv⟩ := inst_valid' hr hI hIt
    obtain ⟨-, hb⟩ := Res.holds_of_valid hfs hv vk_find
    have hA := vk_allOk hb
    have hτ28' : τ ≤ 28 := hτ28
    obtain ⟨-, h12, -⟩ := vk_exps hA hτ9 hτ28' e2
    have hlay := vk_layers (fun _ _ _ h ↦ Res.KidRel.rel h) hL hA hτ9 hτ28' e2 11 (by decide)
    obtain ⟨hrec, -⟩ := vk_open (fun _ _ _ h ↦ Res.KidRel.rel h) hA hτ9 hτ28' e2
    have h674 : σI (.n (val% «verify_keccak» "s46#2")) = word 1 0 :=
      stmtOk_at hA (pos% «verify_keccak» "s46#2") (.atom (.const (.n (val% «verify_keccak» "s46#2")) (word 1 0)))
        (by decide +kernel)
    have hhd : J.hdr.2 = ofK (addressOfIndex I.fp) := by rw [hhdr, hH]
    rw [hargs] at hpar
    simp only [vkLArgs, List.map_cons, List.map_nil, List.cons.injEq] at hpar
    obtain ⟨p0, p1, p2, -⟩ := hpar
    refine ⟨I.fp, 0, τ - 4, p + 1 + 12 * (84 + 2 * (τ - 3)) + 8, hhd, hltD, by rw [p0, h674, word_one, pow_zero],
      by rw [p1, h12], Nat.zero_le _, by omega, ?_, ?_⟩
    · have h0 := hrec 0 (Nat.zero_le _)
      rw [show (vkLayer.getD 11 (0, 0, 0, 0)).2.2.2 = val% «verify_keccak» "cursor@13" by decide] at hlay
      rw [p2, p0, h674, word_one, one_pow, mul_one, hmD]
      rw [pow_zero, one_pow, mul_one, hlay, e1] at h0
      refine (congrArg (fun w ↦ LoadHolds _ _ 1 w) ?_).mp h0
      ring
    · simp only [vkWords, CoreMode.vkTail] at hroom
      omega
  · -- the loop's tail call
    obtain rfl : fI = fn_idx% «verify_keccak_loop0» := hnI.symm.trans hS
    obtain rfl : fnI = Fn.«verify_keccak_loop0».core := Option.some.inj (hfI.symm.trans vkL_find)
    obtain ⟨i0, p0, prest, hps, hargs, hi0, hH⟩ :=
      loop_tail_hdr hfI hll (by rw [hbc]; exact List.not_mem_nil) hIt hw hh hci hcf
    rw [hpl] at hps
    obtain ⟨rfl, rfl⟩ := List.cons.inj hps
    rw [hargs] at hpar
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpar
    obtain ⟨p0, p1, p2, -⟩ := hpar
    -- the round's cursor
    obtain ⟨a, jI, n, q, hhdI, haD, h0I, h1I, hjn, hn, hldI, hroomI⟩ := hQI σI bufsI kidsI hIt
    obtain ⟨args, rets, hv⟩ := inst_valid' hr hI hIt
    have hrel := Tree.Valid.rel _ hv
    unfold Tree.Valid at hv
    obtain ⟨fn', hf'', hp', -⟩ := hv
    obtain rfl : fn' = Fn.«verify_keccak_loop0».core := Option.some.inj (hf''.symm.trans vkL_find)
    rw [hpl] at hp'
    simp only [List.map_cons, List.map_nil] at hp'
    rw [← hp'] at hrel
    simp only [Tree.name] at hrel
    rw [h0I] at hrel
    obtain rfl := vkL_rets hrel
    obtain ⟨m, hjm, -, -, hB⟩ := vkLoop_sound jI hrel
    have hB' := hB jI le_rfl hjm
    simp only [VkStep] at hB'
    have hstep := hB' _ (by rw [← h0I]; exact hldI)
    refine ⟨a, jI + 1, n, q + 2, by rw [hhdr, hH, hhdI], haD, ?_, by rw [p1, h1I], by omega, hn, ?_, by omega⟩
    · rw [p0, hi0, h0I, ← Value.gen_pow_eq_ofK, ← pow_add]
    · rw [p2, p0, hi0, h0I, ← Value.gen_pow_eq_ofK, pow_one, pow_add gen q, ← mul_assoc]
      exact hstep

/-- **Its loop's record's cursor at every honest instance**, given `VkQAll` and `keccak_layer`'s returned cursors. -/
theorem vkLQ_all (hr : r.Ok) (hQ : VkQAll) (hL : LayRet r.img.read) :
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, VkLQ r J := by
  refine insts_all hr (vkLQ_step hr hQ hL) fun J hm ↦ ?_
  intro σ bufs kids hJt
  have hn := hm _ _ _ _ hJt
  exact absurd hn (by decide)

end

end LeanVM.Guest.EndExec
