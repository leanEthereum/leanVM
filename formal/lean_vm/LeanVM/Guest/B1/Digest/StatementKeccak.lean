/-
  LeanVM.Guest.B1.Digest.StatementKeccak

  `statement_digest`'s `KECCAK` chain is exact: the worked example of a function's obligation of
  `KeccakChainExact` (`CoreMode/Fam/RefKeccak.lean`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKeccak
public import LeanVM.Guest.B1.Digest.Interface
public import LeanVM.Guest.Ref.Keccak

/-!
# `statement_digest`'s chain

`statement_digest` is straight code (`sd_straight`): it copies the eight header parameters, loads the 24 deferred
cells and hashes the 32 cells (`sdCells`) in four `KECCAK`s (`sdKeccaks`), the first fresh, each later one
continuing the one before through the tokens `43`, `44`, `45`, the last writing the two returned cells.

`statement_digest_keccakExact`: a node of it whose path holds on a reader of the memory, returning the statement's
digest (`StatementDigestOut`, what `main` asks of the call), whose tokens name the sponge's states after one, two
and three blocks (`sdState`) on the table of `rd`, has its four `KECCAK`s exact on `rd`. Each is
`keccakExact_block` on block `k` of the padded cells (`sd_pad`), the last one's cells the digest's (`sd_digest`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak LeanVM.Guest.Ref

@[expose] public section

/-- `statement_digest`'s atoms, in order. -/
noncomputable def sdAtoms : List Atom := ((straightOf (fn% «statement_digest»).body).map Prod.fst).getD []

/-- **`statement_digest` is straight code** returning the values `51`, `52`. -/
theorem sd_straight : straightOf (fn% «statement_digest»).body = some (sdAtoms, [.n 51, .n 52]) := by
  decide +kernel

/-- `statement_digest`'s four `KECCAK`s. -/
def sdKeccaks : List Atom :=
  [.keccak [.n 9, .n 10, .n 11, .n 12, .n 13, .n 14, .n 15, .n 16, .n 17] (.n 17) [.n 41, .n 42, .n 43] 0
      (.ofBits { more := true }),
    .keccak [.n 17, .n 18, .n 19, .n 20, .n 21, .n 22, .n 23, .n 24, .n 25] (.n 43) [.n 42, .n 43, .n 44] 0
      (.ofBits { odd := true, more := true, cont := true }),
    .keccak [.n 26, .n 27, .n 28, .n 29, .n 30, .n 31, .n 32, .n 33, .n 34] (.n 44) [.n 43, .n 44, .n 45] 0
      (.ofBits { more := true, cont := true }),
    .keccak [.n 34, .n 35, .n 36, .n 37, .n 38, .n 39, .n 46, .n 47, .n 48] (.n 45) [.n 49, .n 50] 0
      (.ofBits { odd := true, w0 := true, w1 := true, cont := true })]

theorem sd_keccaks : sdAtoms.filter Atom.isKeccak = sdKeccaks := by decide +kernel

/-- The atoms giving the words `statement_digest`'s `KECCAK`s read and write: the header copies, the padding cells,
the returned copies, the deferred cells' loads. -/
def sdReads : List Atom :=
  [.copy (.n 9) (.n 0), .copy (.n 10) (.n 1), .copy (.n 11) (.n 2), .copy (.n 12) (.n 3), .copy (.n 13) (.n 4),
    .copy (.n 14) (.n 5), .copy (.n 15) (.n 6), .copy (.n 16) (.n 7), .copy (.n 46) (.n 40),
    .const (.n 47) (word 1 0), .const (.n 48) (word 0 9223372036854775808), .copy (.n 51) (.n 49),
    .copy (.n 52) (.n 50)] ++ (List.range 24).map fun i => .load (.n (17 + i)) (.n 8) i

theorem sd_reads : ∀ a ∈ sdReads, a ∈ sdAtoms := by decide +kernel

/-- The padding of 32 cells: `0x01` at byte `512`, `0x80` at byte `543`. -/
theorem padTail_32 : padTail 32 = [word 1 0, word 0 9223372036854775808] := by decide +kernel

/-- **The 32 cells `statement_digest` hashes**, on a node's values: the header parameters, the loaded deferred
cells. -/
def sdCells (σ : Val) : List E :=
  [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 17), σ (.n 18),
    σ (.n 19), σ (.n 20), σ (.n 21), σ (.n 22), σ (.n 23), σ (.n 24), σ (.n 25), σ (.n 26), σ (.n 27), σ (.n 28),
    σ (.n 29), σ (.n 30), σ (.n 31), σ (.n 32), σ (.n 33), σ (.n 34), σ (.n 35), σ (.n 36), σ (.n 37), σ (.n 38),
    σ (.n 39), σ (.n 40)]

/-- **The state after `k` blocks** of `statement_digest`'s sponge. -/
noncomputable def sdState (σ : Val) (k : ℕ) : KeccakState :=
  absorbChunks k zeroState (cellsBytes (padCells (sdCells σ) 512))

theorem sdCells_length (σ : Val) : (sdCells σ).length = 32 := rfl

/-- The padded cells: the 32 cells, then the padding. -/
theorem sd_pad (σ : Val) : padCells (sdCells σ) 512 = sdCells σ ++ [word 1 0, word 0 9223372036854775808] := by
  have h := padCells_eq (sdCells σ)
  rw [sdCells_length, padTail_32] at h
  exact h

/-- **The last block's output is the digest** of the 32 cells. -/
theorem sd_digest (σ : Val) : digestOf (sdState σ 4) = keccak256 (cellsBytes (sdCells σ)) := by
  have h := final_chain (cells := sdCells σ) (len := 512) (pre := []) (n := 0) (O := fun k => sdState σ (k + 1))
    rfl (le_of_eq (by rw [sdCells_length])) (getD_cellsBytes_of_le (le_of_eq (by rw [sdCells_length])))
    (fun k _ => by
      show sdState σ (k + 1) = _
      rw [sdState, ← absorb_step]
      congr 1
      rcases k with _ | k
      · rfl
      · simp [chainPrev, sdState])
  have e : (cellsBytes (sdCells σ)).take 512 = cellsBytes (sdCells σ) :=
    List.take_of_length_le (by rw [length_cellsBytes, sdCells_length])
  have h2 := h.2
  rw [List.nil_append, e] at h2
  exact h2

/-- **`statement_digest`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory,
returning the digest of its 32 cells, whose tokens `43 + k` name the states after `k + 1` blocks on the table of
`rd`. -/
theorem statement_digest_keccakExactV {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «statement_digest»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hdig : [σ (.n 51), σ (.n 52)] = digestCells (keccak256 (cellsBytes (sdCells σ))))
    (htok : ∀ k < 3, rd.TokenOf (σ (.n (43 + k))) (sdState σ (k + 1))) :
    KeccakExactAt coreProgram rd fn_idx% «statement_digest» σ := by
  have hw0 := walk_straight (σ := σ) sd_straight
  rw [hw0] at hw
  obtain ⟨rfl, rfl⟩ : sdAtoms.map Ev.atom = es ∧ [V.n 51, V.n 52] = vs := by
    simpa only [Out.ret.injEq] using hw
  -- The words: the header copies, the padding, the returned copies, the deferred cells.
  have hat : ∀ a ∈ sdReads, a.Holds rdm σ := fun a ha => hes (.atom a) (List.mem_map_of_mem (sd_reads a ha))
  have hcp : ∀ d s, Atom.copy d s ∈ sdReads → σ d = σ s := fun d s h => hat _ h
  have h9 := hcp (.n 9) (.n 0) (by decide +kernel)
  have h10 := hcp (.n 10) (.n 1) (by decide +kernel)
  have h11 := hcp (.n 11) (.n 2) (by decide +kernel)
  have h12 := hcp (.n 12) (.n 3) (by decide +kernel)
  have h13 := hcp (.n 13) (.n 4) (by decide +kernel)
  have h14 := hcp (.n 14) (.n 5) (by decide +kernel)
  have h15 := hcp (.n 15) (.n 6) (by decide +kernel)
  have h16 := hcp (.n 16) (.n 7) (by decide +kernel)
  have h46 := hcp (.n 46) (.n 40) (by decide +kernel)
  have h51 := hcp (.n 51) (.n 49) (by decide +kernel)
  have h52 := hcp (.n 52) (.n 50) (by decide +kernel)
  have h47 : σ (.n 47) = word 1 0 := hat (.const (.n 47) (word 1 0)) (by decide +kernel)
  have h48 : σ (.n 48) = word 0 9223372036854775808 :=
    hat (.const (.n 48) (word 0 9223372036854775808)) (by decide +kernel)
  rw [← sd_digest, digestCells, digestHalves_digestOf] at hdig
  simp only [List.cons.injEq, and_true] at hdig
  have h49 : σ (.n 49) = firstOutputCell (sdState σ 4) := h51.symm.trans hdig.1
  have h50 : σ (.n 50) = secondOutputCell false (sdState σ 4) := h52.symm.trans hdig.2
  -- The four blocks.
  unfold KeccakExactAt
  intro a ha
  have hev : (Memory.Tree.node fn_idx% «statement_digest» σ [] []).events coreProgram = sdAtoms.map Ev.atom := by
    simp only [Memory.Tree.events, Memory.Tree.name, Memory.Tree.val, find_statement_digest, hw0]
  rw [hev] at ha
  obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
  rw [← Ev.atom.inj he]
  cases hk : b.isKeccak
  · exact keccakExact_of_not hk
  have hm : b ∈ sdKeccaks := sd_keccaks ▸ List.mem_filter.mpr ⟨hb, hk⟩
  simp only [sdKeccaks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact keccakExact_block (P := padCells (sdCells σ) 512) (S0 := zeroState) (k := 0) (by decide) (by decide)
      (by
        rw [withImmediate_zero, sd_pad]
        apply cells9_eq_blockMsg
        simp only [List.map_cons, List.map_nil, h9, h10, h11, h12, h13, h14, h15, h16]
        rfl)
      (fun h => absurd h (by decide)) (fun _ => rfl) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 0 (by norm_num))
  · exact keccakExact_block (P := padCells (sdCells σ) 512) (S0 := zeroState) (k := 1) (by decide) (by decide)
      (by
        rw [withImmediate_zero, sd_pad]
        apply cells9_eq_blockMsg
        rfl)
      (fun _ => htok 0 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 1 (by norm_num))
  · exact keccakExact_block (P := padCells (sdCells σ) 512) (S0 := zeroState) (k := 2) (by decide) (by decide)
      (by
        rw [withImmediate_zero, sd_pad]
        apply cells9_eq_blockMsg
        rfl)
      (fun _ => htok 1 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 2 (by norm_num))
  · exact keccakExact_block (P := padCells (sdCells σ) 512) (S0 := zeroState) (k := 3) (by decide) (by decide)
      (by
        rw [withImmediate_zero, sd_pad]
        apply cells9_eq_blockMsg
        simp only [List.map_cons, List.map_nil, h46, h47, h48]
        rfl)
      (fun _ => htok 2 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun _ => h49) (fun _ => h50)
      (fun h => absurd h (by decide))

/-- **`statement_digest`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory,
returning the statement's digest, whose tokens `43 + k` name the states after `k + 1` blocks on the table of
`rd`. -/
theorem statement_digest_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «statement_digest»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : StatementDigestOut rdm ((fn% «statement_digest»).params.map σ) (vs.map σ))
    (htok : ∀ k < 3, rd.TokenOf (σ (.n (43 + k))) (sdState σ (k + 1))) :
    KeccakExactAt coreProgram rd fn_idx% «statement_digest» σ := by
  have hw0 := walk_straight (σ := σ) sd_straight
  have hw' := hw
  rw [hw0] at hw'
  obtain ⟨rfl, rfl⟩ : sdAtoms.map Ev.atom = es ∧ [V.n 51, V.n 52] = vs := by
    simpa only [Out.ret.injEq] using hw'
  refine statement_digest_keccakExactV hw hes ?_ htok
  have hat : ∀ a ∈ sdReads, a.Holds rdm σ := fun a ha => hes (.atom a) (List.mem_map_of_mem (sd_reads a ha))
  have hld : ∀ i < 24, LoadHolds rdm (σ (.n 8)) i (σ (.n (17 + i))) := fun i hi =>
    hat (.load (.n (17 + i)) (.n 8) i)
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  -- The returned cells are the last block's output cells.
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
  rw [← hsb]
  exact hdig

end
end LeanVM.Guest.B1.Digest
