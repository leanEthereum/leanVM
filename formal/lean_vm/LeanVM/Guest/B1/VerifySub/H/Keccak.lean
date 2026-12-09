/-
  LeanVM.Guest.B1.VerifySub.H.Keccak

  An honest child's Keccak reduction as `verify_keccak` takes it: the output words of
  `verify_tables`' claims, the reduction's run from `verify_tables`' last sponge, its point and
  slices.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.TermCtx
import LeanVM.Protocol.EndToEnd.Front.KeccakBridge
public import LeanVM.Protocol.Verifier.Deferred
public import LeanVM.Protocol.EndToEnd.Sound.Returns
public import LeanVM.Guest.B1.VerifySub.H.Claims
public import LeanVM.Guest.B1.VerifySub.H.Kids
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.RunId
import LeanVM.Guest.B1.VerifySub.Lanes

/-!
# The Keccak reduction

`lanes_slice`: claims on `claimColumns` have their output words at positions `114 .. 147`
(`filter_lanes_eq`).
`ChildSegs.lanes`: on an honest child the output words' claims are `keccakOutputWords`, on
`keccakOutputColumns`, at `chi` cut to the `KECCAK` table's height `τ`, their values the tables'
evaluations `110 .. 143`. `ChildSegs.keccak_run`: the Keccak phase's run is
`verifyKeccak (chi.take τ) outs` from `verify_tables`' last capacity; the opened claims are the
output words' complement. `ChildSegs.keccak_facts`: the bounds and lengths `verify_keccak`'s
completeness (`VkCompleteAtBK`) and the terminal take (`retOK_verifyKeccak_point`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-- A program that may return `a` returns it along some history. -/
theorem after_of_returns {α : Type} {p : VerifierProgram α} {a : α}
    (h : VerifierProgram.Returns p a) : ∃ l, p.after l = some (.ret a) := by
  induction h with
  | ret a => exact ⟨[], rfl⟩
  | read x _ ih => obtain ⟨l, hl⟩ := ih; exact ⟨Ev.read x :: l, hl⟩
  | sample x _ ih => obtain ⟨l, hl⟩ := ih; exact ⟨Ev.sample x :: l, hl⟩
  | grind bits _ ih =>
    obtain ⟨l, hl⟩ := ih; exact ⟨Ev.grind bits :: l, by simp [VerifierProgram.after, hl]⟩
  | commit h w r _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨Ev.commit h w (fun _ ↦ []) :: l, by simp [VerifierProgram.after, hl]⟩
  | query i ps rows _ ih => obtain ⟨l, hl⟩ := ih; exact ⟨Ev.query rows :: l, hl⟩

/-- **A run returns what every return satisfies.** -/
theorem runsTo_retOK {α : Type} {p : VerifierProgram α} {Q : α → Prop}
    (hQ : EndToEnd.Sound.RetOK Q p) {s s' : Fs} {xs : List E} {a : α} (h : RunsTo p s xs a s')
    (hc : ∃ sp, s.Carries sp) : Q a := by
  obtain ⟨sp, hsp⟩ := hc
  obtain ⟨sp', -, e⟩ := h sp hsp [] [] []
  obtain ⟨l, hl⟩ := after_of_returns (returns_of_runId e)
  exact hQ l a hl

/-- **The output words' claims are claims `114 .. 147`.** -/
theorem lanes_slice {l : List ColumnClaim} (h : l.map (·.column) = Tables.claimColumns) :
    lanesOf l = (l.drop 114).take 34 := by
  unfold lanesOf
  exact filter_lanes_eq h

theorem vsEvTab_lanes : ∀ i < 34, Tables.vsEvTab (110 + i) = 5 := by decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

theorem τ_eq : S.τ = Tables.vtHt S.rowsN 5 := by
  show S.layout.tableLogHeights.getD opKeccak 0 = _
  rw [S.hlayout]
  rfl

/-- **The honest output words' claims**: `keccakOutputWords`, on `keccakOutputColumns`, at `chi`
cut to `τ`, their values the tables' evaluations `110 .. 143`. -/
theorem lanes (hbl : bytecode.length = 2 ^ 23) :
    (lanesOf S.claims).length = keccakOutputWords ∧
      (lanesOf S.claims).map (·.column) = keccakOutputColumns ∧
      (∀ c ∈ lanesOf S.claims, c.point = S.H.chiW.take S.τ) ∧
      S.outs = (S.H.evsT.flatten.drop 110).take 34 := by
  obtain ⟨h, -, -, -⟩ := S.H_run hbl
  have hr : S.H.rows.length = 6 := S.hrowsL
  have hcol : S.claims.map (·.column) = Tables.claimColumns := Tables.VtHonest.vtH_columns h hr
  have hl : S.claims.length = 177 := by
    rw [← List.length_map (f := (·.column)), hcol, claimColumns_length]
  have hs := lanes_slice hcol
  have hev : S.H.evsT.flatten.length = 171 := by
    have := (S.H_run hbl).2.2.2
    rw [(S.H_run hbl).2.1] at this
    simp only [Tables.VtHonest.curW, List.length_append, List.length_singleton, h.hx4, h.hbcW,
      h.hxR] at this
    have hn : S.H.n = S.nT := rfl
    omega
  refine ⟨by rw [hs]; simp [hl]; decide,
    by rw [hs, List.map_take, List.map_drop, hcol, claimColumns_lanes], fun c hc ↦ ?_, ?_⟩
  · rw [hs] at hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    simp only [List.length_take, List.length_drop, hl] at hj
    have hj34 : j < 34 := by omega
    simp only [List.getElem_take, List.getElem_drop]
    have hp := Tables.VtHonest.vtH_points h hr hbl
    have e := congrArg (fun l ↦ l[114 + j]?) hp
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (show 114 + j < S.H.claims.length by
        show 114 + j < S.claims.length; omega), Option.map_some] at e
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)] at e
    simp only [List.length_replicate, List.length_cons, List.length_nil, List.getElem?_map,
      List.getElem?_range (show 114 + j - 3 - 1 < 171 by omega), Option.map_some,
      Option.some.injEq] at e
    rw [show 114 + j - 3 - 1 = 110 + j by omega, vsEvTab_lanes j hj34] at e
    rw [S.τ_eq]
    exact e
  · show (lanesOf S.claims).map (·.value) = _
    rw [hs, List.map_take, List.map_drop]
    have hv := Tables.VtHonest.vtH_values h
    have hv' : S.claims.map (·.value) = S.H.xs4 ++ S.H.evsT.flatten ++ S.H.pcW := hv
    rw [hv', List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by simp [h.hx4]), List.nil_append, h.hx4,
      List.drop_append_of_le_length (by rw [hev]; omega),
      List.take_append_of_le_length (by simp [hev])]

/-- `chi` has one challenge per round of the table sumcheck. -/
theorem chiW_length : S.H.chiW.length = S.nT := Tables.VtHonest.chiW_length _

/-- The slot point has four coordinates. -/
theorem slots_length : S.H.slots.length = 4 := by
  simp [Tables.VtHonest.slots, Tables.bcSlots, busBits]

/-- **The output words' values in the stream**: words `110 .. 143` of the tables' evaluations,
past the four framework words, the share's ten, the grind's nonce and the sumcheck's `3 nT`. -/
theorem outs_stream (hbl : bytecode.length = 2 ^ 23) :
    S.outs = (S.xsT.drop (15 + 3 * S.nT + 110)).take 34 ∧
      S.xsT.length = 15 + 3 * S.nT + 171 := by
  obtain ⟨h, hcur, -, hlen⟩ := S.H_run hbl
  have hn : S.H.n = S.nT := rfl
  have hpre : (S.H.xs4 ++ S.H.bcW ++ [S.H.nc] ++ S.H.xsR).length = 15 + 3 * S.nT := by
    simp only [List.length_append, List.length_singleton, h.hx4, h.hbcW, h.hxR, hn]
  have hd : S.xsT.drop (15 + 3 * S.nT) = S.H.evsT.flatten := by
    rw [hcur]
    exact List.drop_left' hpre
  refine ⟨?_, hlen⟩
  rw [(S.lanes hbl).2.2.2, ← List.drop_drop, hd]

/-- **The Keccak phase's run**: `verifyKeccak (chi.take τ) outs` from `verify_tables`' last
capacity; the opened claims are the output words' complement. -/
theorem keccak_run (hbl : bytecode.length = 2 ^ 23) :
    S.kc.1 = S.claims.filter (fun c ↦ c.column ∉ keccakOutputColumns) ∧
      RunsTo (verifyKeccak (S.H.chiW.take S.τ) S.outs) ⟨S.H.s3.squeeze.2.cap, []⟩ S.xsK
        (S.kc.2.1, S.kc.2.2) S.s6 := by
  obtain ⟨-, -, h5⟩ := S.H_spec hbl
  obtain ⟨hl34, -, hpt, -⟩ := S.lanes hbl
  have c5 : ∃ sp, (⟨S.H.s3.squeeze.2.cap, []⟩ : Fs).Carries sp := by rw [← h5]; exact S.c5
  have hrun : RunsTo (keccakPhaseClaims S.claims) ⟨S.H.s3.squeeze.2.cap, []⟩ S.xsK S.kc
      S.s6 := by rw [← h5]; exact S.runK
  unfold keccakPhaseClaims at hrun
  obtain ⟨u, xs1, xs2, t1, g1, hx, r1, k1⟩ := Tables.RunsG.unbind (Tables.RunsTo.toG hrun) c5
  obtain ⟨-, rfl, rfl, rfl⟩ := Tables.runsG_require_inv' r1 c5
  obtain ⟨⟨point, slices⟩, xs3, xs4, t2, g2, hx2, r2, k2⟩ := Tables.RunsG.unbind k1 c5
  dsimp only at k2
  obtain ⟨hk, rfl, rfl, rfl⟩ := Tables.RunsG.ret_inv k2 (Tables.RunsG.carries r2 c5)
  have hkc : S.kc = (S.claims.filter (fun c ↦ c.column ∉ keccakOutputColumns), point, slices) :=
    hk
  -- the output words' point
  obtain ⟨a, l', hal⟩ : ∃ a l', lanesOf S.claims = a :: l' := by
    cases hh : lanesOf S.claims with
    | nil => rw [hh] at hl34; exact absurd hl34 (by decide)
    | cons a l' => exact ⟨a, l', rfl⟩
  have hp0 : ((lanesOf S.claims).headD default).point = S.H.chiW.take S.τ := by
    rw [hal]; exact hpt a (by rw [hal]; exact List.mem_cons_self)
  refine ⟨by rw [hkc], ?_⟩
  rw [hkc]
  rw [hx, hx2, List.nil_append, List.append_nil, ← hp0]
  exact r2

/-- **The Keccak reduction's bounds and lengths.** -/
theorem keccak_facts (hbl : bytecode.length = 2 ^ 23) :
    9 ≤ S.τ ∧ S.τ ≤ 24 ∧ S.τ ≤ S.H.chiW.length ∧ S.outs.length = keccakOutputWords ∧
      S.H.s3.squeeze.2.cap.length = 5 ∧ S.kc.2.1.length = S.τ + keccakLaneBits ∧
      S.kc.2.2.length = 64 := by
  have h22 := (S.hs_bounds hbl).2
  have hτ : S.τ = S.hs.getD 5 0 := S.τ_eq
  have h9 : 9 ≤ S.τ := by
    rw [S.τ_eq, Tables.vtHt_eq S.hrowsL (by norm_num)]
    exact le_max_of_le_right (by decide)
  have hn : S.τ ≤ S.H.chiW.length := by
    rw [Tables.VtHonest.chiW_length, S.τ_eq]
    exact Tables.vt_n_ge (H := S.H) S.hrowsL (t := 5) (by norm_num)
  have ho : S.outs.length = keccakOutputWords := by
    show ((lanesOf S.claims).map (·.value)).length = _
    rw [List.length_map]; exact (S.lanes hbl).1
  have hf : S.H.s3.squeeze.2.cap.length = 5 := by simp [Fs.squeeze, capOf]
  obtain ⟨-, hrun⟩ := S.keccak_run hbl
  have hi : (S.H.chiW.take S.τ).length = S.τ := by rw [List.length_take]; omega
  have hl := runsTo_retOK
    (EndToEnd.Front.retOK_verifyKeccak_point (S.H.chiW.take S.τ) S.outs (by rw [hi]; omega)) hrun
    (by rw [← (S.H_spec hbl).2.2]; exact S.c5)
  rw [hi] at hl
  exact ⟨h9, by omega, hn, ho, hf, hl.1, hl.2⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
