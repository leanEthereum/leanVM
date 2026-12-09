/-
  LeanVM.Guest.B1.Da.DaKeccak

  The `KECCAK` atoms of `da_verify`, of `da_levels`' loops and of `da_verify_cell`, exact.
-/

module

public import LeanVM.Guest.B1.Common.PathKeccak
public import LeanVM.Guest.B1.Da.Interface
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«da_verify»
import LeanVM.Guest.Data.ValNames.«da_verify_cell»

/-!
# LeanDA's hashes, exact

* `da_verify` hashes the root of its tree over the blob roots with the count's word in one fresh pair hash
  (`da_verify_keccakExact`), and each loop of `da_levels` hashes two nodes into their parent
  (`da_levels_loop_keccakExact`, for the twelve loops of `dlPairs`): each is `keccakExactAt_pair`, the written
  cells the pair's digest.
* `da_verify_cell` hashes its `128` hinted symbols in a sponge of `16` blocks (`dc_keccaks`), each continuing the one
  before through the tokens `514` to `528`, the last writing the two cells it returns: block `k` is
  `keccakExact_block` on the padded symbols (`dc_pad`), the last one's cells the digest's (`dc_digest`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak LeanVM.Guest.Ref

@[expose] public section

/-! ## `da_verify` -/

/-- `da_verify`'s only `KECCAK` is a fresh pair hash of the tree's root `14, 15` with the count's word `17` and a
zero `19`, written to `22, 23`. -/
theorem dv_pair : pairBodyOk (fn% «da_verify»).body (.n (val% «da_verify» "r0")) (.n (val% «da_verify» "r1"))
    (.n (val% «da_verify» "s10#1")) (.n (val% «da_verify» "s10#2[1]")) (.n (val% «da_verify» "s10#2"))
    (.n (val% «da_verify» "s10#2[1]")) (.n (val% «da_verify» "s10#2[2]"))
    (.n (val% «da_verify» "s10#3")) (.n (val% «da_verify» "s10#3")) (.n (val% «da_verify» "commitment[0]"))
      (.n (val% «da_verify» "commitment[1]")) = true := by
  decide +kernel

/-- **`da_verify`'s `KECCAK` is exact**: on a node whose path holds on a reader `rdm` of the memory and whose pair
hash writes the digest of the root's cells, the count's word and the zero. -/
theorem da_verify_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «da_verify»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : HashesPair (σ (.n (val% «da_verify» "r0"))) (σ (.n (val% «da_verify» "r1")))
      (σ (.n (val% «da_verify» "s10#1"))) (σ (.n (val% «da_verify» "s10#2[1]")))
      (σ (.n (val% «da_verify» "commitment[0]"))) (σ (.n (val% «da_verify» "commitment[1]")))) :
    KeccakExactAt coreProgram rd fn_idx% «da_verify» σ :=
  keccakExactAt_pair find_da_verify dv_pair hw hes hout

/-! ## `da_levels`' loops -/

/-- `da_levels`' loops with their pair hash's first message value `b`: the message values `b` to `b + 3`, the
padding constants `b + 4` to `b + 7`, the written values `b + 8`, `b + 9`. -/
def dlPairs : List (FnId × ℕ) :=
  [(fn_idx% «da_levels__L32_L5_loop0», 10), (fn_idx% «da_levels__L32_L5_loop1», 12),
    (fn_idx% «da_levels__L32_L5_loop2», 12), (fn_idx% «da_levels__L32_L5_loop3», 12),
    (fn_idx% «da_levels__L32_L5_loop4», 12), (fn_idx% «da_levels__L128_L7_loop0», 10),
    (fn_idx% «da_levels__L128_L7_loop1», 12), (fn_idx% «da_levels__L128_L7_loop2», 12),
    (fn_idx% «da_levels__L128_L7_loop3», 12), (fn_idx% «da_levels__L128_L7_loop4», 12),
    (fn_idx% «da_levels__L128_L7_loop5», 12), (fn_idx% «da_levels__L128_L7_loop6», 12)]

/-- A loop's pair-hash body, at its first message value `b`. -/
def dlPairOk (fn : Fn) (b : ℕ) : Bool :=
  pairBodyOk fn.body (.n b) (.n (b + 1)) (.n (b + 2)) (.n (b + 3)) (.n (b + 4)) (.n (b + 5)) (.n (b + 6))
    (.n (b + 7)) (.n (b + 7)) (.n (b + 8)) (.n (b + 9))

/-- **Each loop of `dlPairs` is found and is a pair-hash body.** -/
theorem dl_pairs : dlPairs.all (fun p => (coreProgram.find? p.1).any (dlPairOk · p.2)) = true := by
  decide +kernel

/-- **`da_levels`' loops' `KECCAK`s are exact**: on a node of a loop of `dlPairs` whose path holds on a reader `rdm`
of the memory and whose pair hash writes the digest of the two children's cells it read. -/
theorem da_levels_loop_keccakExact {f : FnId} {b : ℕ} (hfb : (f, b) ∈ dlPairs) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : HashesPair (σ (.n b)) (σ (.n (b + 1))) (σ (.n (b + 2))) (σ (.n (b + 3))) (σ (.n (b + 8)))
      (σ (.n (b + 9)))) :
    KeccakExactAt coreProgram rd f σ := by
  have h := List.all_eq_true.mp dl_pairs _ hfb
  simp only [hf, Option.any_some] at h
  exact keccakExactAt_pair hf h hw hes hout

/-! ## `da_verify_cell` -/

/-- `da_verify_cell`'s atoms, in order. -/
noncomputable def dcAtoms : List Atom := ((straightOf (fn% «da_verify_cell»).body).map Prod.fst).getD []

/-- **`da_verify_cell` is straight code** returning the values `535`, `536`, `537`. -/
theorem dc_straight : straightOf (fn% «da_verify_cell»).body = some (dcAtoms, [.n (val% «da_verify_cell» "s6#0"),
    .n (val% «da_verify_cell» "s6#0[1]"), .n (val% «da_verify_cell» "s6#0[2]")]) := by
  decide +kernel

/-- `da_verify_cell`'s sixteen `KECCAK`s. -/
def dcKeccaks : List Atom :=
  [.keccak [.n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9] (.n 9) [.n 512, .n 513, .n 514] 0
      (.ofBits { more := true }),
    .keccak [.n 9, .n 10, .n 11, .n 12, .n 13, .n 14, .n 15, .n 16, .n 17] (.n 514) [.n 513, .n 514, .n 515] 0
      (.ofBits { odd := true, more := true, cont := true }),
    .keccak [.n 18, .n 19, .n 20, .n 21, .n 22, .n 23, .n 24, .n 25, .n 26] (.n 515) [.n 514, .n 515, .n 516] 0
      (.ofBits { more := true, cont := true }),
    .keccak [.n 26, .n 27, .n 28, .n 29, .n 30, .n 31, .n 32, .n 33, .n 34] (.n 516) [.n 515, .n 516, .n 517] 0
      (.ofBits { odd := true, more := true, cont := true }),
    .keccak [.n 35, .n 36, .n 37, .n 38, .n 39, .n 40, .n 41, .n 42, .n 43] (.n 517) [.n 516, .n 517, .n 518] 0
      (.ofBits { more := true, cont := true }),
    .keccak [.n 43, .n 44, .n 45, .n 46, .n 47, .n 48, .n 49, .n 50, .n 51] (.n 518) [.n 517, .n 518, .n 519] 0
      (.ofBits { odd := true, more := true, cont := true }),
    .keccak [.n 52, .n 53, .n 54, .n 55, .n 56, .n 57, .n 58, .n 59, .n 60] (.n 519) [.n 518, .n 519, .n 520] 0
      (.ofBits { more := true, cont := true }),
    .keccak [.n 60, .n 61, .n 62, .n 63, .n 64, .n 65, .n 66, .n 67, .n 68] (.n 520) [.n 519, .n 520, .n 521] 0
      (.ofBits { odd := true, more := true, cont := true }),
    .keccak [.n 69, .n 70, .n 71, .n 72, .n 73, .n 74, .n 75, .n 76, .n 77] (.n 521) [.n 520, .n 521, .n 522] 0
      (.ofBits { more := true, cont := true }),
    .keccak [.n 77, .n 78, .n 79, .n 80, .n 81, .n 82, .n 83, .n 84, .n 85] (.n 522) [.n 521, .n 522, .n 523] 0
      (.ofBits { odd := true, more := true, cont := true }),
    .keccak [.n 86, .n 87, .n 88, .n 89, .n 90, .n 91, .n 92, .n 93, .n 94] (.n 523) [.n 522, .n 523, .n 524] 0
      (.ofBits { more := true, cont := true }),
    .keccak [.n 94, .n 95, .n 96, .n 97, .n 98, .n 99, .n 100, .n 101, .n 102] (.n 524) [.n 523, .n 524, .n 525] 0
      (.ofBits { odd := true, more := true, cont := true }),
    .keccak [.n 103, .n 104, .n 105, .n 106, .n 107, .n 108, .n 109, .n 110, .n 111] (.n 525)
      [.n 524, .n 525, .n 526] 0 (.ofBits { more := true, cont := true }),
    .keccak [.n 111, .n 112, .n 113, .n 114, .n 115, .n 116, .n 117, .n 118, .n 119] (.n 526)
      [.n 525, .n 526, .n 527] 0 (.ofBits { odd := true, more := true, cont := true }),
    .keccak [.n 120, .n 121, .n 122, .n 123, .n 124, .n 125, .n 126, .n 127, .n 128] (.n 527)
      [.n 526, .n 527, .n 528] 0 (.ofBits { more := true, cont := true }),
    .keccak [.n 128, .n 529, .n 530, .n 530, .n 530, .n 530, .n 530, .n 531, .n 532] (.n 528) [.n 533, .n 534] 0
      (.ofBits { odd := true, w0 := true, w1 := true, cont := true })]

theorem dc_keccaks : dcAtoms.filter Atom.isKeccak = dcKeccaks := by decide +kernel

/-- The atoms giving the words `da_verify_cell`'s last `KECCAK` reads and writes: the padding cells, the returned
copies. -/
def dcReads : List Atom :=
  [.const (.n 529) (word 1 0), .const (.n 530) (word 0 0), .const (.n 531) (word 0 0),
    .const (.n 532) (word 0 9223372036854775808), .copy (.n 535) (.n 533), .copy (.n 536) (.n 534)]

theorem dc_reads : ∀ a ∈ dcReads, a ∈ dcAtoms := by decide +kernel

/-- The padding of `128` cells: `0x01` at byte `2048`, `0x80` at byte `2175`. -/
theorem padTail_128 : padTail 128 = [word 1 0, word 0 0, word 0 0, word 0 0, word 0 0, word 0 0, word 0 0,
    word 0 9223372036854775808] := by
  decide +kernel

/-- **The `128` symbols `da_verify_cell` hashes**, on a node's values. -/
def dcSyms (σ : Val) : List E :=
  [σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8), σ (.n 9), σ (.n 10), σ (.n 11),
    σ (.n 12), σ (.n 13), σ (.n 14), σ (.n 15), σ (.n 16), σ (.n 17), σ (.n 18), σ (.n 19), σ (.n 20), σ (.n 21),
    σ (.n 22), σ (.n 23), σ (.n 24), σ (.n 25), σ (.n 26), σ (.n 27), σ (.n 28), σ (.n 29), σ (.n 30), σ (.n 31),
    σ (.n 32), σ (.n 33), σ (.n 34), σ (.n 35), σ (.n 36), σ (.n 37), σ (.n 38), σ (.n 39), σ (.n 40), σ (.n 41),
    σ (.n 42), σ (.n 43), σ (.n 44), σ (.n 45), σ (.n 46), σ (.n 47), σ (.n 48), σ (.n 49), σ (.n 50), σ (.n 51),
    σ (.n 52), σ (.n 53), σ (.n 54), σ (.n 55), σ (.n 56), σ (.n 57), σ (.n 58), σ (.n 59), σ (.n 60), σ (.n 61),
    σ (.n 62), σ (.n 63), σ (.n 64), σ (.n 65), σ (.n 66), σ (.n 67), σ (.n 68), σ (.n 69), σ (.n 70), σ (.n 71),
    σ (.n 72), σ (.n 73), σ (.n 74), σ (.n 75), σ (.n 76), σ (.n 77), σ (.n 78), σ (.n 79), σ (.n 80), σ (.n 81),
    σ (.n 82), σ (.n 83), σ (.n 84), σ (.n 85), σ (.n 86), σ (.n 87), σ (.n 88), σ (.n 89), σ (.n 90), σ (.n 91),
    σ (.n 92), σ (.n 93), σ (.n 94), σ (.n 95), σ (.n 96), σ (.n 97), σ (.n 98), σ (.n 99), σ (.n 100), σ (.n 101),
    σ (.n 102), σ (.n 103), σ (.n 104), σ (.n 105), σ (.n 106), σ (.n 107), σ (.n 108), σ (.n 109), σ (.n 110),
    σ (.n 111), σ (.n 112), σ (.n 113), σ (.n 114), σ (.n 115), σ (.n 116), σ (.n 117), σ (.n 118), σ (.n 119),
    σ (.n 120), σ (.n 121), σ (.n 122), σ (.n 123), σ (.n 124), σ (.n 125), σ (.n 126), σ (.n 127), σ (.n 128)]

/-- **The state after `k` blocks** of `da_verify_cell`'s sponge. -/
noncomputable def dcState (σ : Val) (k : ℕ) : KeccakState :=
  absorbChunks k zeroState (cellsBytes (padCells (dcSyms σ) 2048))

theorem dcSyms_length (σ : Val) : (dcSyms σ).length = 128 := by simp only [dcSyms, List.length_cons, List.length_nil]

/-- The padded symbols: the `128` symbols, then the padding. -/
theorem dc_pad (σ : Val) : padCells (dcSyms σ) 2048 = dcSyms σ ++ [word 1 0, word 0 0, word 0 0, word 0 0,
    word 0 0, word 0 0, word 0 0, word 0 9223372036854775808] := by
  have h := padCells_eq (dcSyms σ)
  rw [dcSyms_length, padTail_128] at h
  exact h

/-- **The last block's output is the digest** of the `128` symbols. -/
theorem dc_digest (σ : Val) : digestOf (dcState σ 16) = keccak256 (cellsBytes (dcSyms σ)) := by
  have h := final_chain (cells := dcSyms σ) (len := 2048) (pre := []) (n := 0) (O := fun k => dcState σ (k + 1))
    rfl (le_of_eq (by rw [dcSyms_length])) (getD_cellsBytes_of_le (le_of_eq (by rw [dcSyms_length])))
    (fun k _ => by
      show dcState σ (k + 1) = _
      rw [dcState, ← absorb_step]
      congr 1
      rcases k with _ | k
      · rfl
      · simp [chainPrev, dcState])
  have e : (cellsBytes (dcSyms σ)).take 2048 = cellsBytes (dcSyms σ) :=
    List.take_of_length_le (by rw [length_cellsBytes, dcSyms_length])
  have h2 := h.2
  rw [List.nil_append, e] at h2
  exact h2

/-- **`da_verify_cell`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory,
returning the digest of its `128` symbols in its first two words, whose tokens `514 + k` name the states after
`k + 1` blocks on the table of `rd`. -/
theorem da_verify_cell_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «da_verify_cell»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : (vs.map σ).take 2 = digestCells (keccak256 (cellsBytes (dcSyms σ))))
    (htok : ∀ k < 15, rd.TokenOf (σ (.n ((val% «da_verify_cell» "s5#0[2]") + k))) (dcState σ (k + 1))) :
    KeccakExactAt coreProgram rd fn_idx% «da_verify_cell» σ := by
  have hw0 := walk_straight (σ := σ) dc_straight
  rw [hw0] at hw
  obtain ⟨rfl, rfl⟩ : dcAtoms.map Ev.atom = es ∧ [V.n (val% «da_verify_cell» "s6#0"),
    V.n (val% «da_verify_cell» "s6#0[1]"), V.n (val% «da_verify_cell» "s6#0[2]")] = vs := by
    simpa only [Out.ret.injEq] using hw
  -- The padding cells, the returned copies.
  have hat : ∀ a ∈ dcReads, a.Holds rdm σ := fun a ha => hes (.atom a) (List.mem_map_of_mem (dc_reads a ha))
  have h529 : σ (.n (val% «da_verify_cell» "s5#1")) = word 1 0 := hat (.const (.n (val% «da_verify_cell» "s5#1")) (word
    1 0)) (by decide +kernel)
  have h530 : σ (.n (val% «da_verify_cell» "s5#1[1]")) = word 0 0 := hat (.const (.n (val% «da_verify_cell» "s5#1[1]"))
    (word 0 0)) (by decide +kernel)
  have h531 : σ (.n (val% «da_verify_cell» "s5#1[2]")) = word 0 0 := hat (.const (.n (val% «da_verify_cell» "s5#1[2]"))
    (word 0 0)) (by decide +kernel)
  have h532 : σ (.n (val% «da_verify_cell» "s5#2")) = word 0 9223372036854775808 :=
    hat (.const (.n (val% «da_verify_cell» "s5#2")) (word 0 9223372036854775808)) (by decide +kernel)
  have h535 : σ (.n (val% «da_verify_cell» "s6#0")) = σ (.n (val% «da_verify_cell» "st[0]")) := hat (.copy
    (.n (val% «da_verify_cell» "s6#0")) (.n (val% «da_verify_cell» "st[0]"))) (by decide +kernel)
  have h536 : σ (.n (val% «da_verify_cell» "s6#0[1]")) = σ (.n (val% «da_verify_cell» "st[1]")) := hat (.copy
    (.n (val% «da_verify_cell» "s6#0[1]")) (.n (val% «da_verify_cell» "st[1]"))) (by decide +kernel)
  -- The returned cells are the last block's output cells.
  rw [← dc_digest, digestCells, digestHalves_digestOf] at hout
  simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hout
  have h533 : σ (.n (val% «da_verify_cell» "st[0]")) = firstOutputCell (dcState σ 16) := h535.symm.trans hout.1
  have h534 : σ (.n (val% «da_verify_cell» "st[1]")) = secondOutputCell false (dcState σ 16) := h536.symm.trans hout.2
  -- The sixteen blocks.
  unfold KeccakExactAt
  intro a ha
  have hev : (Memory.Tree.node fn_idx% «da_verify_cell» σ [] []).events coreProgram = dcAtoms.map Ev.atom :=
    events_node find_da_verify_cell hw0
  rw [hev] at ha
  obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
  rw [← Ev.atom.inj he]
  cases hk : b.isKeccak
  · exact keccakExact_of_not hk
  have hm : b ∈ dcKeccaks := dc_keccaks ▸ List.mem_filter.mpr ⟨hb, hk⟩
  simp only [dcKeccaks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 0) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun h => absurd h (by decide)) (fun _ => rfl) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 0 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 1) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 0 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 1 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 2) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 1 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 2 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 3) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 2 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 3 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 4) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 3 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 4 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 5) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 4 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 5 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 6) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 5 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 6 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 7) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 6 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 7 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 8) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 7 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 8 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 9) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 8 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 9 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 10) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 9 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 10 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 11) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 10 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 11 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 12) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 11 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 12 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 13) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 12 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 13 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 14) (by decide) (by decide)
      (by rw [withImmediate_zero, dc_pad]; apply cells9_eq_blockMsg; rfl)
      (fun _ => htok 13 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) (fun _ => htok 14 (by norm_num))
  · exact keccakExact_block (P := padCells (dcSyms σ) 2048) (S0 := zeroState) (k := 15) (by decide) (by decide)
      (by
        rw [withImmediate_zero, dc_pad]
        apply cells9_eq_blockMsg
        simp only [List.map_cons, List.map_nil, h529, h530, h531, h532]
        rfl)
      (fun _ => htok 14 (by norm_num)) (fun h => absurd h (by decide)) (by decide) (fun _ => h533) (fun _ => h534)
      (fun h => absurd h (by decide))

end
end LeanVM.Guest.B1.Da
