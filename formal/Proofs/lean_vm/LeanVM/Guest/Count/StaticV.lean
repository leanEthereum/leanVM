/-
  LeanVM.Guest.Count.StaticV

  The instruction counts of `verify_sub`'s statically bounded callees and of
  `child_claim_list_digest`'s callees, by index, read off the `V` count certificates
  (`Memory/GuestCnt`), per opcode at `Deployed.ωArm Deployed.xmssArmC op`.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Memory.GuestCnt
public import LeanVM.Guest.Count.Words
public import LeanVM.Guest.Data.NameStrings

/-!
# Counts by function, from the `V` certificates

`kvSB op f` is the constant of `f`'s certificate counting `op`'s instructions, `kvSK op f` a loop
helper's per iteration (`0` otherwise). `kvOkB op j f` (`kvOkK op j f`) checks that core function
`j` is `f` and its certificate a constant (a loop's per iteration, ending at its argument `1`);
then `kvSB_weightLe` (`kvSK_loop`) bounds `f`'s weight. `ωArm_idx`: a frame's weight by its core
index; `ωArmFast`: the weights through the lookup by index. `kvCertFast` and `wcertFast`: the `V`
certificates and the words' through it.
-/

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Data

@[expose] public section

/-- The `V` certificates counting `op`'s instructions, by function. -/
noncomputable def kvCert (op : Opcode) : FnId → Cert := cntCert op

/-- The `V` certificates counting `op`'s instructions, by core index. -/
noncomputable def kvCertJ (op : Opcode) : ℕ → Cert := cntCertJ op

/-- **The `V` certificates counting `op`'s instructions check** at `Deployed.ωArm Deployed.xmssArmC op`. -/
theorem kv_checked (op : Opcode) :
    Checked coreProgram false (kvCert op) (Deployed.ωArm Deployed.xmssArmC op) :=
  cnt_checked op

theorem kvCert_idx {op : Opcode} {j : ℕ} {f : FnId} (h : (coreProgram[j]?).map Fn.id = some f) :
    kvCert op f = kvCertJ op j :=
  cntCert_idx h

/-- The constant of `f`'s certificate counting `op`'s instructions, `0` if none. -/
noncomputable def kvSB (op : Opcode) (f : FnId) : ℕ :=
  match kvCert op f with
  | .stat _ b _ => b.c
  | _ => 0

/-- A loop helper's instructions of `op` per iteration, `0` if none. -/
noncomputable def kvSK (op : Opcode) (f : FnId) : ℕ :=
  match kvCert op f with
  | .loop _ _ b _ => b.c
  | _ => 0

/-- `kvSB` by core index. -/
noncomputable def kvSBJ (op : Opcode) (j : ℕ) : ℕ :=
  match kvCertJ op j with
  | .stat _ b _ => b.c
  | _ => 0

/-- `kvSK` by core index. -/
noncomputable def kvSKJ (op : Opcode) (j : ℕ) : ℕ :=
  match kvCertJ op j with
  | .loop _ _ b _ => b.c
  | _ => 0

theorem kvSB_idx {op : Opcode} {j : ℕ} {f : FnId} (h : (coreProgram[j]?).map Fn.id = some f) :
    kvSB op f = kvSBJ op j := by
  unfold kvSB kvSBJ; rw [kvCert_idx h]

theorem kvSK_idx {op : Opcode} {j : ℕ} {f : FnId} (h : (coreProgram[j]?).map Fn.id = some f) :
    kvSK op f = kvSKJ op j := by
  unfold kvSK kvSKJ; rw [kvCert_idx h]

/-- Core function `j` has the index `f`, by the recursors: `coreProgram[j]?` reaches its entry through the list's
length and bound proof, which the kernel computes over the whole program at every index. -/
noncomputable def idAt (j : ℕ) (f : FnId) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun fn _ _ => Nat.beq fn.id f) (dropR coreProgram j)

theorem idAt_eq (j : ℕ) (f : FnId) : idAt j f = decide ((coreProgram[j]?).map Fn.id = some f) := by
  unfold idAt
  rw [dropR_eq]
  cases h : coreProgram.drop j with
  | nil =>
    have : coreProgram[j]? = none := by rw [← List.head?_drop, h]; rfl
    simp [this]
  | cons fn l =>
    have : coreProgram[j]? = some fn := by rw [← List.head?_drop, h]; rfl
    simp only [this, Option.map_some, Option.some.injEq]
    exact Bool.eq_iff_iff.2 (by simp)

/-- Core function `j` is `f`, its certificate counting `op`'s instructions constant. -/
noncomputable def kvOkB (op : Opcode) (j : ℕ) (f : FnId) : Bool :=
  decide ((coreProgram[j]?).map Fn.id = some f) && certConstB (kvCertJ op j)

/-- Core function `j` is `f`, its certificate counting `op`'s instructions a loop's, constant per
iteration and ending at its argument `1`. -/
noncomputable def kvOkK (op : Opcode) (j : ℕ) (f : FnId) : Bool :=
  decide ((coreProgram[j]?).map Fn.id = some f) && certLoopB (kvCertJ op j)

/-- **`f`'s instructions of `op` within `kvSB op f`.** -/
theorem kvSB_weightLe {op : Opcode} {j : ℕ} {f : FnId} (h : kvOkB op j f = true) :
    WeightLe coreProgram (Deployed.ωArm Deployed.xmssArmC op) f fun _ => kvSB op f := by
  simp only [kvOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hk⟩ := h
  have hc := kvCert_idx (op := op) hn
  rcases hw : kvCertJ op j with _ | ⟨pre, ⟨B, cs⟩, ks⟩ | _
  · rw [hw] at hk; cases hk
  · rw [hw] at hk
    simp only [certConstB, Bool.and_eq_true, List.isEmpty_iff] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hf : kvCert op f = .stat [] ⟨B, []⟩ ks := hc.trans hw
    have hB : kvSB op f = B := by unfold kvSB; rw [hf]
    rw [hB]
    exact weightLe_of_stat (kv_checked op) hf
  · rw [hw] at hk; cases hk

/-- **Loop helper `f`'s instructions of `op` within `kvSK op f` per iteration.** -/
theorem kvSK_loop {op : Opcode} {j : ℕ} {f : FnId} (h : kvOkK op j f = true) :
    LoopWeightLe (Deployed.ωArm Deployed.xmssArmC op) f (kvSK op f) := by
  simp only [kvOkK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hk⟩ := h
  have hc := kvCert_idx (op := op) hn
  rcases hw : kvCertJ op j with _ | _ | ⟨endc, pre, ⟨K, cs⟩, ks⟩
  · rw [hw] at hk; cases hk
  · rw [hw] at hk; cases hk
  · rw [hw] at hk
    simp only [certLoopB, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hk
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
    have hf : kvCert op f = .loop none [] ⟨K, []⟩ ks := hc.trans hw
    have hK : kvSK op f = K := by unfold kvSK; rw [hf]
    rw [hK]
    intro rd t args rets a e hn' hv hb ha he hae heo
    have := weight_le_of_loop (kv_checked op) hf hn' hv hb ha he hae heo
      (fun _ h => (List.not_mem_nil h).elim)
    simpa [Aff.eval] using this

/-- **A frame's weight by its core index**: `Deployed.pathMax`'s entry, but at `main_loop3`. -/
theorem ωArm_idx {C : Opcode → ℕ} {op : Opcode} {j : ℕ} {f : FnId}
    (h : (coreProgram[j]?).map Fn.id = some f) (hx : f ≠ (fn_idx% main_loop3)) :
    Deployed.ωArm C op f = (Deployed.pmaxOf (j + 1)).getD (LeanVM.Compiler.Complete.opIx op) 0 := by
  rcases hj : coreProgram[j]? with _ | fn
  · rw [hj] at h; cases h
  · rw [hj] at h
    obtain ⟨hlt, hfn⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [Option.map_some, Option.some.injEq] at h
    have hi := cnt_idxOf hlt
    rw [hfn, h] at hi
    unfold Deployed.ωArm Deployed.pathMax
    rw [hi]
    simp [hx]

/-- The xmss arm's frame weights, by the frame's core index (`main_loop3` aside). -/
noncomputable def ωArmFast (op : Opcode) (f : FnId) : ℕ :=
  match wNameIdx f with
  | some j => if f = fn_idx% main_loop3 then Deployed.ωArm Deployed.xmssArmC op f
      else (Deployed.pmaxOf (j + 1)).getD (LeanVM.Compiler.Complete.opIx op) 0
  | none => Deployed.ωArm Deployed.xmssArmC op f

theorem ωArmFast_eq : ωArmFast = Deployed.ωArm Deployed.xmssArmC := by
  funext op f
  unfold ωArmFast
  rcases h : wNameIdx f with _ | j
  · rfl
  · dsimp only
    split_ifs with hx
    · rfl
    · rw [ωArm_idx (wNameIdx_spec h) hx]

/-- `kvCert`, by the function's core index. -/
noncomputable def kvCertFast (op : Opcode) (f : FnId) : Cert :=
  match wNameIdx f with
  | some j => kvCertJ op j
  | none => kvCert op f

theorem kvCertFast_eq : kvCertFast = kvCert := by
  funext op f
  unfold kvCertFast
  rcases h : wNameIdx f with _ | j
  · rfl
  · dsimp only; rw [kvCert_idx (wNameIdx_spec h)]

/-- `wcertOf`, by the function's core index. -/
noncomputable def wcertFast (f : FnId) : Cert :=
  match wNameIdx f with
  | some j => wcertJ j
  | none => wcertOf f

theorem wcertFast_eq : wcertFast = wcertOf := by
  funext f
  unfold wcertFast
  rcases h : wNameIdx f with _ | j
  · rfl
  · dsimp only; rw [wcertOf_of_idx (wNameIdx_spec h)]

end
end LeanVM.Guest.Count
