/-
  LeanVM.Guest.B1.Digest.StatementKO

  `statement_digest`'s valid trees returning the statement's digest: decorated over every heap and covered.
-/

module

public import LeanVM.Guest.B1.Digest.StatementKNode
public import LeanVM.Guest.B1.Common.KSpecLocal
public import LeanVM.Guest.Memory.RetokScope
import LeanVM.Guest.B1.Opening.LqNodeK
import LeanVM.Guest.Exact.Every

/-!
# `statement_digest`, decorated and covered

`sdD_of_out`: a path holding on the memory and returning the statement's digest (`StatementDigestOut`) returns the
digest of its cells (`SdD`). `sdSp σ`: the sponge's tokens `43`, `44`, `45` naming the states after one, two and three
blocks (`SdSp`). `statement_digest_kspec`: a valid tree of `statement_digest` returning the statement's digest is
decorated over every heap (`Tree.KSpecAll`, its node `NodeK` at `sdSp`) and covered (`Tree.TokCover`: it loads no
token).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- **A path returning the statement's digest returns the digest of its cells.** -/
theorem sdD_of_out {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «statement_digest»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : StatementDigestOut rdm ((fn% «statement_digest»).params.map σ) (vs.map σ)) : SdD σ := by
  have hw0 := walk_straight (σ := σ) sd_straight
  rw [hw0] at hw
  obtain ⟨rfl, rfl⟩ : sdAtoms.map Ev.atom = es ∧ [V.n 51, V.n 52] = vs := by
    simpa only [Out.ret.injEq] using hw
  have hat : ∀ a ∈ sdReads, a.Holds rdm σ := fun a ha => hes (.atom a) (List.mem_map_of_mem (sd_reads a ha))
  have hld : ∀ i < 24, LoadHolds rdm (σ (.n 8)) i (σ (.n (17 + i))) := fun i hi =>
    hat (.load (.n (17 + i)) (.n 8) i)
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have hp : (fn% «statement_digest»).params.map σ =
      [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)] := rfl
  rw [hp] at hout
  obtain ⟨cells, hlen, hrd, hdig⟩ := hout
  have hcells : cells = (List.range 24).map fun i => σ (.n (17 + i)) := by
    refine List.ext_getElem (by simpa using hlen) fun i h1 _ => ?_
    have hi : i < 24 := by simpa [hlen] using h1
    rw [List.getElem_map, List.getElem_range]
    exact Option.some.inj ((hrd i h1).2.symm.trans (hld i hi).2)
  have hsb : stmtBytes [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7)] cells =
      cellsBytes (sdCells σ) := by
    have e : sdCells σ =
        [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7)] ++ cells := by
      rw [hcells]; rfl
    rw [stmtBytes, e, cellsBytes_append]
    rfl
  rw [SdD, ← hsb]
  exact hdig

/-- The sponge's states: token `43 + k` the state after `k + 1` blocks. -/
noncomputable def sdSp (σ : Val) (v : V) : KeccakState :=
  if v = .n 43 then sdState σ 1 else if v = .n 44 then sdState σ 2 else sdState σ 3

theorem sdSp_spec (σ : Val) : SdSp (sdSp σ) σ := by
  intro k hk
  interval_cases k <;> simp [sdSp]

/-- **A valid tree of `statement_digest` returning the statement's digest is decorated over every heap and
covered.** -/
theorem statement_digest_kspec {rd : Reader} {t : Tree} {args rets : List E}
    (hn : t.name = fn_idx% «statement_digest») (hv : t.Valid coreProgram rd args rets)
    (hout : StatementDigestOut rd args rets) :
    t.KSpecAll coreProgram guestTk ∧ t.TokCover coreProgram guestTk := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
    obtain rfl : f = fn_idx% «statement_digest» := hn
    have hv' := hv
    obtain ⟨fn, hf, hpa, es, vs, hw, hvs, hes, hkv⟩ := hv'
    rw [find_statement_digest] at hf
    cases hf
    rw [← hpa, ← hvs] at hout
    have hD := sdD_of_out hw hes hout
    have hw0 := walk_straight (σ := σ) sd_straight
    rw [hw0] at hw
    obtain ⟨rfl, rfl⟩ : sdAtoms.map Ev.atom = es ∧ [V.n 51, V.n 52] = vs := by
      simpa only [Out.ret.injEq] using hw
    have hc : calls (sdAtoms.map Ev.atom) = [] := by simp [calls, Ev.call?]
    rw [hc] at hkv
    cases ks with
    | cons => exact hkv.elim
    | nil =>
      have hs : nodeKStaticB fn_idx% «statement_digest» = true := by decide +kernel
      have hK : NodeK coreProgram guestTk fn_idx% «statement_digest» σ :=
        nodeK_of_static hs (statement_digest_knodeG (sdSp_spec σ) hD)
      refine ⟨Tree.KSpec.of_local _ hv (Tree.every_node.mpr ⟨hK, by rw [Tree.EveryKids]; trivial⟩), ?_⟩
      obtain ⟨sp, -, hl⟩ := hK
      have hld := (hl _ _ _ find_statement_digest hw0).2.2.2
      have hev : (Memory.Tree.node fn_idx% «statement_digest» σ bufs []).events coreProgram =
          sdAtoms.map Ev.atom := by
        simp only [Memory.Tree.events, Memory.Tree.name, Memory.Tree.val, find_statement_digest, hw0]
      refine tokCover_node.mpr (Or.inr ⟨fun e he => ?_, by rw [Tree.TokCoverKids]; trivial⟩)
      rw [hev] at he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      cases a with
      | load x p off => exact hld x p off (List.mem_map_of_mem ha)
      | _ => trivial

end
end LeanVM.Guest.B1.Digest
