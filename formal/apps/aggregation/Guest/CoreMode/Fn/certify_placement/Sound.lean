/-
  Guest.CoreMode.Fn.certify_placement.Sound

  `certify_placement`'s own routing facts and families, sound (`CoreMode/FnReg.lean`): its divisor, its family.

  `certify_placement`'s residuals at its honest frames: a rank's key nonzero, and the hinted group
  order onto the groups, so its ranks write every cell of `group_base`.
-/

module

public import Guest.CoreMode.Fn.certify_placement.Data
public import Guest.CoreMode.Fn.certify_placement.Fam
import Guest.ValRef
import Guest.Data.ValNames.certify_placement
public import Guest.Data.NameStrings
public import Guest.EndExecCoreFn
import Guest.CoreMode.Fam.MonoChain
import Guest.EndExecW
import Guest.CoreMode.Fam.RefAll
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop
public import Guest.EndExecCoreRes
import Guest.CoreMode.HeapCRun
public import Guest.Functions.Placement.Certify
public import Guest.CoreMode.Fam.ResS
import Guest.Functions.Placement.Common
import Guest.Functions.Tables.Basic
import Clean.Circuit.Explicit
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# `certify_placement`'s residuals

At an honest frame (`TopAt`) the frame's function is `certify_placement`, an instance whose body
holds at its valuation (`Res.holds_of_valid`) and whose `g_squares` is the exponent tables
(`(certify_placement, 1, .tab)` in `Res.carried`, `carryQ_all`). B1's decomposition of the body
(`holds_cpGroup`, `CpFacts`) then gives (`cp_keys`): each group's key word, `g^(κ·RANK_STRIDE)`
over `INV_GEN^c₀`, nonzero, stored at `group_key[g^gi]`; each rank's group `g^(π r)`, `π r < 9`, read
from `group_order[g^r]`, and its key the word at `group_key[g^(π r)]`, each key `g^(e+1)` times
the next.

The keys strictly descend (`cp_desc`), so the ranks' keys are distinct, and the keys being the
words of their groups' cells, the ranks' groups are (`Value.cover_of_writeOnce`): `N_COL_GROUPS`
ranks into as many groups, onto (`cp_onto`), which the core route's `cpPerm` family reads (`EndExec.cpPerm_inst`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.BytecodeLevel (idxOf entryOf FrameHolds fsN fn_of_idx cellJ namedOf)
open LeanVM.Guest.Bridge (alignA)
open LeanVM.Guest.Functions.Tables
open LeanVM.Guest.Value (gen_pow_ne_zero)
open Common.Parameters (gen)
open LeanVM.Prover.Exec

public section

/-! ## The body's facts -/

/-- **What `certify_placement`'s body gives** on a memory of at most `2^32` words with the
exponent tables at `g_squares`: each group's key word nonzero at `group_key[g^gi]`, each rank's
facts, and each rank's group read from `group_order[g^r]`. -/
theorem cp_keys {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {rd : Reader} (hrd : rd = Lm.read) {C : CallRel}
    {σ : Core.Val} {kret : List E → Prop} (hpre : Stmt.HoldsList C rd σ cpPre True kret) (ht : Functions.ExpTables Lm.read (σ (.n (val% «certify_placement» "g_squares")))) :
    (∀ gi < 9, ∃ K, K ≠ 0 ∧ LoadHolds Lm.read (σ (.n (val% «certify_placement» "group_key"))) gi K) ∧ (∀ r < 9, CpFacts Lm.read σ r) ∧
      ∀ r < 9, LoadHolds Lm.read (σ (.n (val% «certify_placement» "group_order"))) r (σ (.n (cpRB r))) := by
  subst hrd
  simp only [cpPre, holdsList_append,
    tb_holdsList_range_flatten 8 (fun i ↦ [Stmt.atom (.load (.n (2 + i)) (.n (val% «certify_placement» "kappa_base")) i)]) (fun _ ↦ rfl),
    tb_holdsList_range_flatten 9 cpGroup cpGroup_noRet,
    tb_holdsList_range_flatten 8 (fun r ↦ cpRank (r + 1)) (fun _ ↦ rfl),
    tb_holdsList_range_flatten 9 cpCols cpCols_noRet, holds_cpRank, cpRank0,
    Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true, true_and] at hpre
  obtain ⟨-, hgroups, l138, c139, rc138, m143, l144, c145, m146, l145, m147, l148, hranks, -⟩ := hpre
  have hrk : ∀ k < 34, LoadHolds Lm.read (σ (.n (val% «certify_placement» "g_squares"))) (178 + k) (gen ^ (k * 264)) := fun k hk ↦ by
    have := ht.2.2.1 k hk
    simpa only [Functions.rankKeysAt, Functions.rankStride] using this
  refine ⟨fun gi hgi ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨-, hq, hrc, hload, hkey, hkeyL, -⟩ := holds_cpGroup hgi (hgroups gi hgi)
    obtain ⟨x, hx, ex⟩ := cp_rc34 hμ Lm hq hrc
    rw [ex, LeanVM.Guest.Functions.loadHolds_mul_gen_pow] at hload
    have e5 := LeanVM.Guest.Functions.loadHolds_unique hload (by rw [add_comm]; exact hrk x hx)
    refine ⟨_, ?_, hkeyL⟩
    rw [hkey, e5]
    intro h0
    have h1 := congrArg (· * gen ^ cpC0 gi) h0
    simp only [zero_mul] at h1
    rw [mul_assoc, cpInvWord_mul hgi, mul_one] at h1
    exact gen_pow_ne_zero _ h1
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · unfold CpFacts
      simp only [cpRB, cpRK, cpRP, cpRT, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      refine ⟨cp_rc9 hμ Lm c139 rc138, by rw [← m143]; exact l144, by rw [← m146]; exact l145,
        ⟨_, by rw [← m147]; exact l148, by rw [c145, LeanVM.Guest.Functions.word_one, one_mul]⟩,
        fun _ ↦ by rw [c145, LeanVM.Guest.Functions.word_one], fun h ↦ absurd h (by omega),
        fun h ↦ absurd h (by omega)⟩
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      exact cpFacts_succ hμ Lm (hranks r' (by omega))
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact l138
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have h := (hranks r' (by omega)).1
      simp only [cpRB, Nat.add_one_ne_zero, ↓reduceIte]
      exact h

/-! ## The order -/

/-- **Strictly descending keys**: each key `g^(e+1)` times the next, `e < 8976`, so an earlier
key is `g^D` times a later one, `1 ≤ D`. -/
theorem cp_desc {k : ℕ → E} (hd : ∀ r, r + 1 < 9 → ∃ e < 8976, k r = gen ^ (e + 1) * k (r + 1)) :
    ∀ r s, r < s → s < 9 → ∃ D, 1 ≤ D ∧ D ≤ 8976 * s ∧ k r = gen ^ D * k s := by
  intro r s hrs hs
  induction s with
  | zero => omega
  | succ s ih =>
    obtain ⟨e, he, hk⟩ := hd s hs
    rcases Nat.lt_or_ge r s with h | h
    · obtain ⟨D, hD1, hD2, hD⟩ := ih h (by omega)
      exact ⟨D + (e + 1), by omega, by omega, by rw [hD, hk, ← mul_assoc, ← pow_add]⟩
    · obtain rfl : r = s := by omega
      exact ⟨e + 1, by omega, by omega, hk⟩

/-- **The keys are distinct**: nonzero and strictly descending. -/
theorem cp_distinct {k : ℕ → E} (hnz : ∀ r < 9, k r ≠ 0)
    (hd : ∀ r, r + 1 < 9 → ∃ e < 8976, k r = gen ^ (e + 1) * k (r + 1)) :
    ∀ r < 9, ∀ s < 9, k r = k s → r = s := by
  have key : ∀ r s, r < s → s < 9 → k r ≠ k s := fun r s hrs hs he ↦ by
    obtain ⟨D, hD1, hD2, hD⟩ := cp_desc hd r s hrs hs
    rw [he] at hD
    have h1 : (gen ^ D - 1) * k s = 0 := by rw [sub_mul, ← hD, one_mul, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · have h2 : gen ^ D = gen ^ 0 := by rw [pow_zero]; exact sub_eq_zero.mp h
      have := tb_gen_pow_inj' (by omega) (by omega) h2
      omega
    · exact hnz s hs h
  intro r hr s hs he
  rcases Nat.lt_trichotomy r s with h | h | h
  · exact absurd he (key r s h hs)
  · exact h
  · exact absurd he.symm (key s r h hr)

/-- **The ranks' groups are onto**: from distinct keys, each the word of its group's cell. -/
theorem cp_onto {rd : K → Option E} {σ : Core.Val}
    (hK : ∀ gi < 9, ∃ K, K ≠ 0 ∧ LoadHolds rd (σ (.n (val% «certify_placement» "group_key"))) gi K) (hf : ∀ r < 9, CpFacts rd σ r) :
    ∃ π : ℕ → ℕ, (∀ r < 9, σ (.n (cpRB r)) = gen ^ π r) ∧ ∀ g < 9, ∃ r < 9, π r = g := by
  obtain ⟨π, hπ⟩ := tb_exists_fun_of_forall (n := 9) fun r hr ↦ (hf r hr).1
  obtain ⟨Kf, hKf⟩ := tb_exists_fun_of_forall (n := 9) hK
  have hkey : ∀ r < 9, σ (.n (cpRK r)) = Kf (π r) := fun r hr ↦ by
    have := (hf r hr).2.1
    rw [(hπ r hr).2, LeanVM.Guest.Functions.loadHolds_mul_gen_pow, Nat.add_zero] at this
    exact LeanVM.Guest.Functions.loadHolds_unique this (hKf _ (hπ r hr).1).2
  have hdist := cp_distinct (k := fun r ↦ σ (.n (cpRK r)))
    (fun r hr ↦ by rw [hkey r hr]; exact (hKf _ (hπ r hr).1).1)
    (fun r hr ↦ by
      obtain ⟨e, he, h⟩ := (hf (r + 1) hr).2.2.2.2.2.2 (by omega)
      rw [Nat.add_sub_cancel] at h
      exact ⟨e, he, h⟩)
  refine ⟨π, fun r hr ↦ (hπ r hr).2, fun g hg ↦ ?_⟩
  obtain ⟨r, ⟨hr, hrg⟩, -⟩ := Value.cover_of_writeOnce (N := 9) (M := 9) (slot := π)
    (mark := fun r ↦ σ (.n (cpRK r))) (mem := Kf) (fun r hr ↦ (hπ r hr).1) hdist
    (fun r hr ↦ (hkey r hr).symm) le_rfl g hg
  exact ⟨r, hr, hrg⟩


/-- **Rank `1`'s key is nonzero** at every honest instance: the word at its group's cell (`cp_keys`). -/
theorem nzVal_cpKey2 : NzVal fn_idx% «certify_placement» (.n (val% «certify_placement» "key@2")) := by
  intro r hr I hI σ bufs kids hIt
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨args0, rets0, hv⟩ := inst_valid' hr hI hIt
  obtain ⟨fn, hfn, hps, hbody⟩ := cpFound
  obtain ⟨-, hb⟩ := LeanVM.Guest.Res.holds_of_valid LeanVM.Guest.Res.fs_pos hv hfn
  rw [hbody, holdsList_append, holdsList_noRet _ cpPre_noRet] at hb
  have htab : Functions.ExpTables r.img.read (σ (.n (val% «certify_placement» "g_squares"))) :=
    (carryQ_all hr I hI _ σ bufs kids hIt fn hfn (fn_idx% «certify_placement», 1, .tab) (by decide) rfl (.n (val% «certify_placement» "g_squares"))
      (by rw [hps]; rfl)).1
  obtain ⟨hK, hf, -⟩ := cp_keys (by omega) r.img rfl hb.1 htab
  obtain ⟨⟨gi, hgi, hg⟩, hld, -⟩ := hf 1 (by omega)
  have eK : cpRK 1 = 155 := rfl
  rw [eK, hg, LeanVM.Guest.Functions.loadHolds_mul_gen_pow, Nat.add_zero] at hld
  obtain ⟨K, hK0, hKl⟩ := hK gi hgi
  rw [LeanVM.Guest.Functions.loadHolds_unique hld hKl]
  exact hK0

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.CoreMode (CFun CRes CIdx ResF LtF rep_of capE resFam idxC baseC vw csSub)

public section

/-- **`certify_placement`'s cell `[group_base]·g^k`, `k < 9`, is one of `[group_base]·[v]` over its ranks' groups** (`cpPerm`): the
ranks' groups are onto (`cp_onto`). -/
theorem cpPerm_inst {r : Ref} (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {x : CRes} (h : CoreMode.cpPerm fn x = true) : x.Holds σ := by
  match x, h with
  | .subP ⟨cb, k⟩ cs, h =>
    simp only [CoreMode.cpPerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, hcb⟩, hco⟩, rfl⟩ := h
    subst hcb
    have hf' : f = fn_idx% «certify_placement» := by rw [← Program.id_of_find? hf, hn]
    subst hf'
    obtain ⟨args0, rets0, hv⟩ := inst_valid' hr hI ht
    obtain ⟨fn0, hfn, hps, hbody⟩ := Functions.Tables.cpFound
    obtain rfl : fn = fn0 := Option.some.inj (hf.symm.trans hfn)
    obtain ⟨-, hb⟩ := LeanVM.Guest.Res.holds_of_valid LeanVM.Guest.Res.fs_pos hv hfn
    rw [hbody, holdsList_append, holdsList_noRet _ Functions.Tables.cpPre_noRet] at hb
    have htab : Functions.ExpTables r.img.read (σ (.n (val% «certify_placement» "g_squares"))) :=
      (carryQ_all hr I hI _ σ bufs kids ht fn hfn (fn_idx% «certify_placement», 1, .tab) (by decide) rfl (.n (val% «certify_placement» "g_squares"))
        (by rw [hps]; rfl)).1
    have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
    obtain ⟨hK, hfc, -⟩ := cp_keys (by omega) r.img rfl hb.1 htab
    obtain ⟨π, hπ, hon⟩ := cp_onto hK hfc
    obtain ⟨r0, hr0, hπr⟩ := hon k hco
    have hranks : CoreMode.cpRanks = (List.range 9).map Functions.Tables.cpRB := by decide
    refine ⟨⟨[(val% «certify_placement» "group_base", 1), (Functions.Tables.cpRB r0, 1)], 0⟩, ?_, ?_⟩
    · rw [hranks, List.map_map]
      exact List.mem_map.mpr ⟨r0, List.mem_range.mpr hr0, rfl⟩
    · simp only [CoreMode.CCell.addrW, CoreMode.CCell.valW, CoreMode.prodW, vw, pow_one, mul_one, hπ r0 hr0, hπr,
        Value.gen_pow_eq_ofK, addressOfIndex, pow_zero, show ofK (1 : Common.Parameters.K) = 1 from map_one (algebraMap Common.Parameters.K Common.Parameters.E)]
  | .lt _ _, h | .nz _, h | .sub _ _, h | .subR _ _, h | .under _ _, h => simp [CoreMode.cpPerm] at h

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.CoreMode.Own.certify_placement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open Common.Parameters
open Common.Parameters (gen)

public section

/-- **Its divisor, nonzero.** -/
theorem nzs_ok : ∀ c ∈ nzs, NzOk c := by
  simp only [nzs, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact nzVal_cpKey2

/-- **Its family.** -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun hr I hI σ bufs kids ht fn hf x h ↦ cpPerm_inst hr hI ht hf h

end

end LeanVM.Guest.CoreMode.Own.certify_placement
