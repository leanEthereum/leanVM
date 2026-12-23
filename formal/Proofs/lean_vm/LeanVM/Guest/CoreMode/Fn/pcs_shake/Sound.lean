/-
  LeanVM.Guest.CoreMode.Fn.pcs_shake.Sound

  `pcs_shake`'s own routing facts, sound (`CoreMode/FnReg.lean`): its and its tails' semantic
  contracts' obligations and its exponent fact, at the honest instances.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shake.Data
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.pcs_keccak.SemAt
import LeanVM.Guest.CoreMode.Fam.SemReg
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_shake»
import Clean.Circuit.Explicit

/-!
# `pcs_shake`'s registry entries, sound

* `shake_body`, `tails_ok`: the kernel's checks of its body (`hashBodyB`) and of its tails'
  (`tailBodyB`).
* `sem_shake`, `sem_tail`: its contract and its tails' in the registry.
* `semFns_ok`: its and its tails' obligations (`hash_semAt`, `tail_semAt`).
* `expFacts_ok`: its exponent fact (`hash_expOk`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_shake

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.CoreMode.Own.pcs_keccak (hashBodyB tailBodyB hash_semAt tail_semAt hash_expOk)

public section

/-- **The kernel's check of `pcs_shake`'s body.** -/
theorem shake_body : hashBodyB (fn% «pcs_shake») tails (.n (val% «pcs_shake» "st"))
    (.n (val% «pcs_shake» "blk")) 1 = true := by
  decide +kernel

/-- **The kernel's check of its tails.** -/
theorem tails_ok : ∀ p ∈ tails.zipIdx, tailBodyB 3 p.1 = true := by decide +kernel

/-- `pcs_shake`'s contract in the registry. -/
theorem sem_shake : FnReg.semOf fn_idx% «pcs_shake» = some pcsShakeSem :=
  semOf_of_mem (FnReg.sems_of_pcs_shake _ List.mem_cons_self)

/-- A tail's contract in the registry. -/
theorem sem_tail {p : FnId × ℕ} (hp : p ∈ tails.zipIdx) :
    FnReg.semOf p.1 = some (shakeTailSem p.2) :=
  semOf_of_mem (FnReg.sems_of_pcs_shake _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))

/-- **Its semantic contracts' obligations hold**, its tails' with them (`hash_semAt`, `tail_semAt`).
-/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  intro c hc
  simp only [semFns, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨p, hp, rfl⟩
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' hag _ hB
    have hfn : Cf.fn = fn% «pcs_shake» := Option.some.inj (hfind.symm.trans (find% «pcs_shake»))
    exact hash_semAt hr hI hIt hfind (by rw [hfn]; exact shake_body) (by decide)
        hsm sem_shake rfl rfl
      (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h)
      (fun j hj ↦ ⟨_, sem_tail (p := (tails[j], j))
        (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)), rfl, rfl,
            fun _ _ _ h ↦ h⟩)
      rfl hxpre hxpost hag hB
  · intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' _ _ _
    exact tail_semAt (tails_ok p hp) hfind hsm (sem_tail hp) rfl rfl (fun _ _ _ h ↦ h)
        (fun _ _ _ h ↦ h) hxpre
      hxpost

/-- **Its exponent fact holds** (`hash_expOk`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := by
  simp only [expFacts, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact hash_expOk (find% «pcs_shake») shake_body

end

end LeanVM.Guest.CoreMode.Own.pcs_shake
