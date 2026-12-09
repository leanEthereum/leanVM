/-
  LeanVM.Guest.CoreMode.Fam.RefTypedTrace

  A `KECCAK`'s token cells on the reference and its shadow (`TwoImg.ktok`) from B2's traces of the two runs: the
  run's `j`-th `KECCAK` step is the tree's `j`-th occurrence, whose values hold the tokens (`OccTok`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTyped
public import LeanVM.Guest.B2C.CplSpecT
import LeanVM.Guest.CoreMode.Fam.RefRetok
import LeanVM.Prover.ExecuteCompleteLog
import LeanVM.Semantics.Lemmas

/-!
# Token cells from the traces

`OccTok W cont occs`: the `j`-th occurrence's created value (under `more`) is `W j`, a linked one's token value
`W` of `cont j`, `cont j` none for one not linked. `ktok_of_traces`: from B2's traces of the reference and the
shadow (`B2C.b2_trace`, `Ref.trace`) and `OccTok` of their occurrences by `W` and `W + 1`, the field `TwoImg.ktok`:
where the shadow's run agrees so far, its `KECCAK` step has the reference's index, so both are the same
occurrence's, and the instruction's token cells hold the occurrence's values (`occ_cells`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Prover.Exec

@[expose] public section

/-- **The occurrences' token values**: the `j`-th's created value (under `more`) the token `j`, a linked one's
token value the token `cont j`; `cont j` none for one not linked. -/
def OccTok (W : ℕ → E) (cont : ℕ → Option ℕ) (occs : List B2C.KOcc) : Prop :=
  ∀ j o, occs[j]? = some o → (o.flags.more = true → o.σ (o.outs.getD 2 default) = W j) ∧
    (o.flags.linked = true → ∃ w, cont j = some w ∧ o.σ o.tok = W w) ∧
    (o.flags.linked = false → cont j = none)

/-- `Forall₂` read at an index of its right list. -/
theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {j : ℕ} {b : β}, l₂[j]? = some b →
      ∃ a, l₁[j]? = some a ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hab hl, j, b, h => by
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hab⟩
    | succ j => simp only [List.getElem?_cons_succ] at h ⊢; exact forall₂_getElem? hl h

/-- **A `KECCAK` step of a halting run is its `KECCAK` steps' entry at its index**. -/
theorem keccakSteps_getElem? {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {k m : ℕ} {R R' : Registers K}
    (hk : run prog L k Registers.initial = some R) {ins : LeanIsaInstruction} (hf : prog.fetch R.pc = some ins)
    (hkk : ins.opcode = .keccak) (hs : LeanVM.Semantics.step prog L R = some R') (hkm : k < m) :
    (keccakStepsInRun prog L m Registers.initial)[(keccakStepsInRun prog L k Registers.initial).length]? = some R := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + (d + 1) := ⟨m - k - 1, by omega⟩
  rw [keccakStepsInRun_add hk]
  simp [keccakStepsInRun, hf, hs, hkk]

/-- A state of a halting run other than the final one comes before the run's end. -/
theorem lt_of_run_ne_final {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {m k : ℕ} {R : Registers K}
    (hm : run prog L m Registers.initial = some (Registers.final prog)) (hk : run prog L k Registers.initial = some R)
    (hne : R ≠ Registers.final prog) : k < m := by
  by_contra hge
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
  rw [run_add, hm] at hk
  cases d with
  | zero => exact hne (Option.some.inj hk).symm
  | succ d =>
    change run prog L (d + 1) (Registers.final prog) = some R at hk
    rw [run_succ_of_eq rfl] at hk
    cases hk

/-- **An occurrence at a `KECCAK` step gives its cells' words**: its flags the instruction's, its created value
at the cell the instruction creates a token in, its token value at its token cell. -/
theorem occ_cells {adv : Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C) {κ : ℕ} {L : MemoryImage κ}
    {o : B2C.KOcc} {pc fp : ℕ} (hA : o.At L ⟨g ^ pc, g ^ fp⟩) {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {fl : KeccakFlags} (hop : C.ops[pc]? = some (.keccak ins tok out imm fl)) :
    o.flags = fl ∧ (fl.more = true → L.read (g ^ (fp + (out + 2))) = some (o.σ (o.outs.getD 2 default))) ∧
      (fl.linked = true → L.read (g ^ (fp + tok)) = some (o.σ o.tok)) := by
  obtain ⟨⟨p, ins', -, hfetch, ⟨m0, m1, m2, m3, m4, m5, run, b8, tok', out', rfl, -, -, htok, hout, -, -, hw2⟩,
    hreg⟩, hread⟩ := hA
  obtain ⟨i, op, hpc, hop', hOp, -⟩ := fetch_op hC hfetch
  have hpc' : pc = i := gpow_inj (pc_lt hC hop) (pc_lt hC hop') ((congrArg Registers.pc hreg).trans hpc)
  subst hpc'
  rw [hop, Option.some.injEq] at hop'
  subst hop'
  have hfp : g ^ fp = addressOfIndex o.fp := congrArg Registers.fp hreg
  obtain ⟨-, rfl, htk, hou, -⟩ := hOp
  refine ⟨rfl, fun hm ↦ ?_, fun hl ↦ ?_⟩
  · have hn : 2 < o.outs.length := by have := hw2 hm; omega
    have e : g ^ (fp + (out + 2)) = addressOfIndex (o.fp + B2C.cellJ o.j (o.outs.getD 2 default)) := by
      rw [← hout 2 hn, addressOfIndex, pow_add, pow_add, hfp, hou,
        addressOfIndex, addressOfIndex, ← pow_add, ← pow_add]
    rw [e]
    refine hread _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  · have e : g ^ (fp + tok) = addressOfIndex (o.fp + B2C.cellJ o.j o.tok) := by
      rw [← htok hl, addressOfIndex, pow_add, hfp, show g ^ tok = addressOfIndex tok' from htk, addressOfIndex,
        addressOfIndex, ← pow_add]
    rw [e]
    exact hread _ (List.mem_append_right _ List.mem_cons_self)

section

variable {κ1 κ2 : ℕ} {adv : Advice} {C : Ctx} {W : ℕ → E} {N : ℕ} {img1 : MemoryImage κ1}
  {img2 : MemoryImage κ2} {n n2 : ℕ} {cont : ℕ → Option ℕ}

/-- **A `KECCAK`'s token cells from the two traces** (`TwoImg.ktok`): where the shadow's run and `KECCAK` steps
agree with the reference's so far, a `KECCAK` step is the same occurrence of both trees, whose values hold the
tokens of `W` and of `W + 1`. -/
theorem ktok_of_traces (hC : Ctx.of guestProgram adv = .ok C)
    (hrun1 : run guestProgram img1 n Registers.initial = some (Registers.final guestProgram))
    (hrun2 : run guestProgram img2 n2 Registers.initial = some (Registers.final guestProgram))
    {occs1 occs2 : List B2C.KOcc}
    (tr1 : List.Forall₂ (B2C.KOcc.At img1) occs1 (keccakStepsInRun guestProgram img1 n Registers.initial))
    (tr2 : List.Forall₂ (B2C.KOcc.At img2) occs2 (keccakStepsInRun guestProgram img2 n2 Registers.initial))
    (ok1 : OccTok W cont occs1) (ok2 : OccTok (fun j ↦ W j + 1) cont occs2)
    (hN : (keccakStepsInRun guestProgram img1 n Registers.initial).length = N) (hb : ∀ j w, cont j = some w → w < j) :
    ∀ k < n, run guestProgram img2 k Registers.initial = run guestProgram img1 k Registers.initial →
      keccakStepsInRun guestProgram img2 k Registers.initial = keccakStepsInRun guestProgram img1 k Registers.initial →
      ∀ pc fp op, fp < maxCells → run guestProgram img1 k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
        C.ops[pc]? = some op →
        KTokAt W N img1 img2 fp (Mode.kIdx guestProgram img1 k) (cont (Mode.kIdx guestProgram img1 k)) op := by
  intro k hk heq hks pc fp op _ hR hop
  cases op with
  | keccak ins tok out imm fl =>
    obtain ⟨ins', hf, hio, -⟩ := op_fetch hC hop
    have hkk := opcode_of_keccak hio
    have hne := ne_final_of_lt hR hrun1 hk
    obtain ⟨R1, hs1⟩ := step_some_of_run hR hrun1 hne
    obtain ⟨R2, hs2⟩ := step_some_of_run (heq.trans hR) hrun2 hne
    -- the step's index among each run's `KECCAK` steps
    have hk2 : k < n2 := lt_of_run_ne_final hrun2 (heq.trans hR) hne
    have g1 := keccakSteps_getElem? hR hf hkk hs1 hk
    have g2 := keccakSteps_getElem? (heq.trans hR) hf hkk hs2 hk2
    rw [hks] at g2
    obtain ⟨o1, ho1, hA1⟩ := forall₂_getElem? tr1 g1
    obtain ⟨o2, ho2, hA2⟩ := forall₂_getElem? tr2 g2
    obtain ⟨hf1, hm1, hl1⟩ := occ_cells hC hA1 hop
    obtain ⟨hf2, hm2, hl2⟩ := occ_cells hC hA2 hop
    have t1 := ok1 _ _ ho1
    have t2 := ok2 _ _ ho2
    rw [hf1] at t1
    rw [hf2] at t2
    show KTokAt W N img1 img2 fp (keccakStepsInRun guestProgram img1 k Registers.initial).length
      (cont (keccakStepsInRun guestProgram img1 k Registers.initial).length) (.keccak ins tok out imm fl)
    have hjN : (keccakStepsInRun guestProgram img1 k Registers.initial).length < N := by
      rw [← hN]; exact (List.getElem?_eq_some_iff.mp g1).1
    refine ⟨fun hm ↦ ⟨hjN, ?_, ?_⟩, fun hl ↦ ?_, t1.2.2⟩
    · rw [hm1 hm, t1.1 hm]
    · rw [hm2 hm, t2.1 hm]
    · obtain ⟨w, hw, e1⟩ := t1.2.1 hl
      obtain ⟨w', hw', e2⟩ := t2.2.1 hl
      rw [hw, Option.some.injEq] at hw'
      subst hw'
      exact ⟨w, hw, by have := hb _ _ hw; omega, by rw [hl1 hl, e1], by rw [hl2 hl, e2]⟩
  | _ => trivial

end

end

end LeanVM.Guest.EndExec
