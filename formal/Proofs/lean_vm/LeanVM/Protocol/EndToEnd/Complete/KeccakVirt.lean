/-
  LeanVM.Protocol.EndToEnd.Complete.KeccakVirt

  The claims the Keccak phase of the verifier program checks, on the honest run: the bus's and
  the public input's claims are on the framework's columns, so the virtual claims are the table's,
  and the check on them passes.
-/

module

public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.EndToEnd.Complete.Table
import LeanVM.Protocol.EndToEnd.Complete.BusLayout
public import LeanVM.Protocol.EndToEnd.Front.KeccakVirtual
public import LeanVM.Protocol.EndToEnd.Sound.Returns
public import LeanVM.Protocol.EndToEnd.Front.RingFidelity
import LeanVM.Facts.LayoutNumbers

/-!
# The virtual claims of the honest run

Step 6 of `verify_execution` (`keccakPhaseClaims`, `crates/verifier/src/lib.rs`) takes the claims
on the virtual columns of `KECCAK` (the output words, the input words) out of the batch and
checks that they are the virtual columns in order at one point.

Against the honest prover the virtual claims are the table phase's honest claims (`honestVirt`,
from `follows_tablePhase`): the bus and the public input claim no virtual column, whatever the run
(`retOK_busColumns`, `retOK_publicColumns`, through `follows_retOK`; `virtOf_honest`). So the check
passes (`virtOk_honest`). The honest stack is read on the verifier's layout by `fromI`
(`toI_fromI`), its `q_keccak` words being `qkH` (`qkOf_fromI`).
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Prover (Script)

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Complete
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-- A column read on equal variables and back is itself. -/
theorem castColumn_symm {a b : ℕ} (h : a = b) (q : Column b) :
    castColumn h (castColumn h.symm q) = q := by
  subst h
  simp [castColumn]

/-! ## What the program returns, in a simulation -/

open LeanVM.Protocol.EndToEnd.Sound (RetOK RetOK.ret RetOK.bind_true) in
/-- **A simulation returns what the program returns**: a property of every return of the
program holds of the simulation's results. -/
theorem follows_retOK {α β : Type} {R : Commits → α → β → Prop} {Q : β → Prop} :
    ∀ (H : Script α) (P : VerifierProgram β) (cs : Commits), Follows R H P cs → RetOK Q P →
      Follows (fun cs a b ↦ R cs a b ∧ Q b) H P cs := by
  intro H
  induction H with
  | ret a =>
    intro P cs h hq
    cases P <;> simp only [Follows] at h ⊢
    exact ⟨h, hq [] _ rfl⟩
  | send x k ih =>
    intro P cs h hq
    cases P <;> simp only [Follows] at h ⊢
    exact ih _ _ h fun l a hl ↦ hq (Ev.read x :: l) a (by simpa [VerifierProgram.after] using hl)
  | sample k ih =>
    intro P cs h hq
    cases P <;> simp only [Follows] at h ⊢
    exact fun c ↦ ih c _ _ (h c) fun l a hl ↦ hq (Ev.sample c :: l) a
      (by simpa [VerifierProgram.after] using hl)
  | grind k ih =>
    intro P cs h hq
    cases P with
    | grind b k' =>
      simp only [Follows] at h ⊢
      exact ih _ _ h fun l a hl ↦ hq (Ev.grind b :: l) a (by simpa [VerifierProgram.after] using hl)
    | _ => simp only [Follows] at h
  | commit W k ih =>
    intro P cs h hq
    cases P with
    | commit ht w k' =>
      simp only [Follows] at h ⊢
      exact ⟨h.1, ih _ _ h.2 fun l a hl ↦ hq (Ev.commit ht w W :: l) a
        (by simpa [VerifierProgram.after] using hl)⟩
    | _ => simp only [Follows] at h
  | query k ih =>
    intro P cs h hq
    cases P with
    | query i ps k' =>
      simp only [Follows] at h ⊢
      obtain ⟨rows, h1, hr, h2⟩ := h
      exact ⟨rows, h1, hr, ih rows _ _ h2 fun l a hl ↦ hq (Ev.query rows :: l) a
        (by simpa [VerifierProgram.after] using hl)⟩
    | _ => simp only [Follows] at h

open LeanVM.Protocol.EndToEnd.Sound (RetOK RetOK.ret RetOK.bind_true) in
/-- The bus phase claims the framework's columns only. -/
theorem retOK_busColumns (layout : Verifier.Layout) :
    RetOK (fun bus : BusResult ↦ ∀ c ∈ bus.claims, c.column < 6)
      (verifyBusBalance layout) := by
  rw [verifyBusBalance_eq]
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.bind_true fun memory ↦
      RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun r ↦ ?_
  obtain ⟨share, bp, value⟩ := r
  refine RetOK.ret ?_
  intro c hc
  simp only [busOut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | rfl | rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    simp only [List.getElem_zipWith, List.length_zipWith] at hi ⊢
    have : i < 3 := by simp at hi; omega
    interval_cases i <;> simp [memory0, memory1, memory2]
  · show memoryFinalCounters < 6; decide
  · show bytecodeFinalCounters < 6; decide

open LeanVM.Protocol.EndToEnd.Sound (RetOK RetOK.ret RetOK.bind_true) in
/-- The public-input phase claims the memory columns only. -/
theorem retOK_publicColumns (layout : Verifier.Layout) (publicInput : Digest256) :
    RetOK (fun claims : List Verifier.ColumnClaim ↦ ∀ c ∈ claims, c.column < 6)
      (publicInputPhase layout publicInput) := by
  unfold publicInputPhase
  refine RetOK.bind_true fun _ ↦ RetOK.ret ?_
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  simp only [List.getElem_zipWith, List.length_zipWith] at hi ⊢
  have : i < 3 := by simp at hi; omega
  interval_cases i <;> simp [memory0, memory1, memory2]

variable (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))

/-- The honest stack read on the verifier's layout. -/
def fromI : Column (verifierLayout prog s).stackLog :=
  castColumn (stackLog_verifierLayout prog s).symm q

theorem toI_fromI : toI prog s (fromI prog s q) = q :=
  castColumn_symm _ q

/-- `q_keccak`'s words on the honest stack: its cells past `QKECCAK`'s offset. -/
abbrev qkH : ℕ → K := Front.qkAt ((blocks prog s).offset (keccakBlock prog s)) q

theorem qkOf_fromI : qkOf (verifierLayout prog s) (fromI prog s q) = qkH prog s q := by
  funext n
  rw [qkOf_eq, toI_fromI]
  rfl

/-! ## The virtual claims' check -/

/-- The claims on the virtual columns. -/
def virtOf (claims : List Verifier.ColumnClaim) : List Verifier.ColumnClaim :=
  claims.filter fun c ↦ c.column ∈ keccakVirtualColumns

/-- The honest virtual claims' columns are the virtual columns, in order. -/
theorem honestVirt_columns (z : Vector E (s.τ 5)) :
    (honestVirt prog s q z).map (·.column) = keccakVirtualColumns := by
  rw [honestVirt, List.map_map]
  show (List.finRange lit% nVirtualCols).map
    (fun j : Fin lit% nVirtualCols ↦ globalColumnBases.getD 5 0 + lit% keccakOut + j.val) = _
  decide +kernel

/-- The honest virtual claims' point. -/
theorem honestVirt_point (z : Vector E (s.τ 5)) :
    ((honestVirt prog s q z).headD default).point = z.toList := by
  have h0 : (List.finRange lit% nVirtualCols).head? = some 0 := rfl
  simp [honestVirt, h0]

/-- **The check on the honest virtual claims passes.** -/
theorem virtOk_honest (z : Vector E (s.τ 5)) :
    (honestVirt prog s q z).map (·.column) = keccakVirtualColumns ∧
      ∀ c ∈ honestVirt prog s q z, c.point = ((honestVirt prog s q z).headD default).point := by
  refine ⟨honestVirt_columns prog s q z, fun c hc ↦ ?_⟩
  rw [honestVirt_point]
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
  rfl

/-- Claims on columns below `keccakOutAt` hold no virtual column. -/
theorem filter_virt_of_lt {l : List Verifier.ColumnClaim}
    (h : ∀ c ∈ l, c.column < lit% keccakOutAt) : virtOf l = [] := by
  refine List.filter_eq_nil_iff.mpr fun c hc ↦ ?_
  have := h c hc
  have hv : ∀ v ∈ keccakVirtualColumns, lit% keccakOutAt ≤ v := by decide +kernel
  simp only [decide_eq_true_eq]
  exact fun hm ↦ absurd (hv _ hm) (by omega)

/-- **The honest run's virtual claims**: the bus's and the public input's claims, on the
framework's columns, hold no virtual column, so they are the table's. -/
theorem virtOf_honest {bc tc pc : List Verifier.ColumnClaim}
    (hb : ∀ c ∈ bc, c.column < lit% keccakOutAt) (hp : ∀ c ∈ pc, c.column < lit% keccakOutAt)
    (z : Vector E (s.τ 5))
    (ht : tc.filter (fun c ↦ c.column ∈ keccakVirtualColumns) = honestVirt prog s q z) :
    virtOf (bc ++ tc ++ pc) = honestVirt prog s q z := by
  have h1 := filter_virt_of_lt hb
  have h2 := filter_virt_of_lt hp
  simp only [virtOf] at h1 h2 ⊢
  simp only [List.filter_append, h1, h2, ht, List.nil_append, List.append_nil]

end
end LeanVM.Protocol.EndToEnd.Complete
