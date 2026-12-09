/-
  LeanVM.Guest.Ref.Keccak

  The `keccak` builtins on message cells, as commands of reference functions: the chain of
  `KECCAK`s the compiler lowers them to, linked by tokens, and the digest it computes.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Guest.Value.KeccakChain
public import LeanVM.Guest.B1.Common.Basic
import Mathlib.Order.SuccPred.Nat

/-!
# The sponge, as commands

`keccak_cells(cells, out)` and `keccak(a, b, out)` (`crates/zkdsl_compiler/zkDSL.md`) hash the
bytes of their message cells with Keccak-256 and write the digest's first one or two cells. The
compiler lowers them to a chain of `KECCAK` instructions (`emit_keccak_message`, as
`LeanVM.Guest.Value.KeccakSponge` transcribes it): the message's `16 m` bytes padded
(`padCells`), block `b` reading its nine message cells from cell `17b / 2` in the layout of `b`'s
parity, the first fresh, each later one continuing the one before through a token: block `b`
writes its token into cell `b + 2` of a run of tokens, the next block reads it there; the last
block writes the output cells.

* `sponge tk msg m out`: that chain over the `m` message cells, the token run's cells named `tk j`,
  the padding cells constants;
* `sponge_digest`: when its commands hold, in a table of at most `2^30` rows, the one or two cells
  `out` are the first of the Keccak-256 digest of the message's bytes.
-/

namespace LeanVM.Guest.Ref

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

variable {X : Type}

/-- The padding cells after `m` message cells: `padCells` of `16 m` bytes past the message. -/
def padTail (m : Nat) : List E := (padCells (List.replicate m 0) (16 * m)).drop m

/-- The blocks a message of `m` cells takes. -/
def blocks (m : Nat) : Nat := 16 * m / rate + 1

/-- Block `b`'s nine message cells over the padded cells `P`, from cell `17b / 2`. -/
def spongeMsgs (P : List (Tm X)) (b : Nat) : List (Tm X) :=
  (List.range 9).map fun c => P.getD (17 * b / 2 + c) (.const 0)

/-- Block `b`'s flags among `B`: fresh in the even layout first, else a sponge block in `b`'s
layout; the last writes the digest's first cell and, for a two-cell `out`, its second, the others
a token. -/
def spongeFlags (B b outCells : Nat) : KeccakFlags :=
  ⟨{ odd := inLayout b, cont := decide (b ≠ 0), w0 := decide (b + 1 = B),
     w1 := decide (b + 1 = B ∧ outCells = 2), more := decide (b + 1 ≠ B) },
    by simp [KeccakFlagBits.valid]⟩

theorem spongeFlags_plain (B b outCells : Nat) : plainFlags (spongeFlags B b outCells) = true := by
  simp [plainFlags, spongeFlags]

/-- **`keccak_cells(msg, out)`**, `msg` of `m` cells: one `KECCAK` a block, the last into `out`,
the others into the token run `tk` (block `b` its cells `b` to `b + 2`, the token at `b + 2`); a
later block reads its token at `tk (b + 1)`, the first its own last message cell. The padding is
a function of `m` alone, so the kernel evaluates it once per length. -/
def sponge (tk : Nat → Tm X) (msg : List (Tm X)) (m : Nat) (out : List (Tm X)) : List (Cmd X) :=
  unroll 0 (blocks m) fun b =>
    [.keccak (spongeMsgs (appR msg ((padTail m).map Tm.const)) b)
      (if b = 0 then (spongeMsgs (appR msg ((padTail m).map Tm.const)) b).getD 8 (.const 0)
        else tk (b + 1))
      (if b + 1 = blocks m then out else [tk b, tk (b + 1), tk (b + 2)]) 0
      (spongeFlags (blocks m) b out.length)]

private theorem modify_append_ge {α : Type} (r : List α) (f : α → α) :
    ∀ (l : List α) {i : Nat}, l.length ≤ i → (l ++ r).modify i f = l ++ r.modify (i - l.length) f
  | [], i, _ => by simp
  | a :: l, i + 1, h => by
    simp [List.modify_succ_cons, modify_append_ge r f l (i := i) (by simpa using h)]

theorem padCells_eq (cs : List E) : padCells cs (16 * cs.length) = cs ++ padTail cs.length := by
  have h1 : cs.length ≤ 16 * cs.length / 16 := by omega
  have h2 : cs.length ≤ (rate * (16 * cs.length / rate + 1) - 1) / 16 := by simp only [rate]; omega
  have e : ∀ l : List E, l.length = cs.length → padCells l (16 * cs.length) = l ++
      ((List.replicate (padRead (16 * cs.length) - cs.length) 0).modify
        (16 * cs.length / 16 - cs.length) (· + byteCell (16 * cs.length) 1)).modify
          ((rate * (16 * cs.length / rate + 1) - 1) / 16 - cs.length)
          (· + byteCell (rate * (16 * cs.length / rate + 1) - 1) 0x80) := fun l hl => by
    rw [padCells, xorByte, xorByte, hl, modify_append_ge _ _ _ (hl ▸ h1), modify_append_ge _ _ _ (by
      simpa [hl] using h2), hl]
  rw [padTail, e cs rfl, e _ (List.length_replicate ..), List.drop_left' (List.length_replicate ..)]

private theorem eval_getD (ρ : X → E) (P : List (Tm X)) (i : Nat) :
    (P.getD i (.const 0)).eval ρ = (P.map (Tm.eval ρ)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> rfl

/-- A block's message words are the padded cells' from `17b / 2`. -/
private theorem cells_spongeMsgs (ρ : X → E) (P : List (Tm X)) (b : Nat) :
    withImmediate (cells9 ((spongeMsgs P b).map (Tm.eval ρ))) (K.ofBits 0) =
      blockMsg ((P.map (Tm.eval ρ)).drop (17 * b / 2)) := by
  rw [withImmediate_zero]
  funext c
  simp only [cells9, blockMsg, spongeMsgs, List.map_map, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range c.isLt, Option.map_some, Option.getD_some,
    Function.comp_apply, List.getElem?_drop]
  cases P[17 * b / 2 + c.val]? <;> rfl

/-- **The sponge's digest**: when its commands hold, on a reader that is not free, in a table of at
most `2^30` rows, the one or two cells `out` are the first of the Keccak-256 digest of the message's
bytes. -/
theorem sponge_digest {rd : Reader} {ρ : X → E} (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (tk : Nat → Tm X)
    (msg : List (Tm X)) {m : Nat} (hm : msg.length = m) (out : List (Tm X))
    (ho : out.length = 1 ∨ out.length = 2) (h : Cmd.SatList rd ρ (sponge tk msg m out)) :
    out.map (Tm.eval ρ) =
      [(digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))).1,
        (digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))).2].take out.length := by
  subst hm
  set B := blocks msg.length with hB
  set P := appR msg ((padTail msg.length).map Tm.const) with hPdef
  set cs := msg.map (Tm.eval ρ)
  have hP : P.map (Tm.eval ρ) = padCells cs (16 * cs.length) := by
    have e := padCells_eq cs
    simp only [cs, List.length_map] at e
    simp [P, appR_eq, e, cs, Function.comp_def, Tm.eval]
  simp only [sponge, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    KeccakWords] at h
  have hrow : ∀ b, ∃ p, b < B → p < rd.rows ∧ KeccakAt rd p ((spongeMsgs P b).map (Tm.eval ρ))
      (Tm.eval ρ (if b = 0 then (spongeMsgs P b).getD 8 (.const 0) else tk (b + 1)))
      ((if b + 1 = B then out else [tk b, tk (b + 1), tk (b + 2)]).map (Tm.eval ρ)) 0
      (spongeFlags B b out.length) := fun b ↦ by
    by_cases hb : b < B
    · obtain ⟨-, -, hf | ⟨p, hp, hK⟩⟩ := h b (Nat.zero_le b) hb
      · rw [hfree] at hf; cases hf
      exact ⟨p, fun _ ↦ ⟨hp, hK⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hb⟩
  choose p hp using hrow
  let O : ℕ → KeccakState := fun b ↦ rd.out (p b)
  have hO : ∀ k < 16 * cs.length / rate + 1, O k = absorbBlock (chainPrev (absorbChunks 0
      zeroState []) O k) (blockBytes (inLayout k) ((padCells cs (16 * cs.length)).drop
      (17 * k / 2))) := by
    intro k hk
    have hkB : k < B := by simp only [B, blocks, cs, List.length_map] at hk ⊢; omega
    obtain ⟨hpk, hK⟩ := hp k hkB
    have hcells := cells_spongeMsgs ρ P k
    rw [hP] at hcells
    show rd.out (p k) = _
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have := hK.out_fresh (spongeFlags_plain ..) (by simp [spongeFlags]) (odd := false)
        (by simp [spongeFlags, inLayout]) hcells
      simpa [chainPrev, absorbChunks, inLayout] using this
    · obtain ⟨hpk', hK'⟩ := hp (k - 1) (by omega)
      have htok : rd.TokenOf (Tm.eval ρ (tk (k + 1))) (O (k - 1)) := by
        have := hK'.tokenOf_more hpk' (by simp [spongeFlags]; omega)
        rwa [ite_eq_right (show ¬ (k - 1 + 1 = B) by omega), List.map_cons, List.map_cons,
          List.map_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
          show k - 1 + 2 = k + 1 by omega] at this
      rw [ite_eq_right (show k ≠ 0 by omega)] at hK
      rw [hK.out_cont hrows hpk (spongeFlags_plain ..) (by simp [spongeFlags, show k ≠ 0 by omega])
        (odd := inLayout k) (by simp [spongeFlags]) htok hcells]
      simp [chainPrev, show k ≠ 0 by omega, O]
  have hfin := final_chain (cells := cs) (len := 16 * cs.length) (pre := []) (n := 0) rfl
    (by omega) (getD_cellsBytes_of_le le_rfl) hO
  have hB0 : 0 < B := by rw [hB]; exact Nat.succ_pos _
  have hlast : 16 * cs.length / rate = B - 1 := by
    rw [hB]
    show 16 * cs.length / rate = 16 * msg.length / rate + 1 - 1
    simp [cs]
  rw [hlast, List.nil_append, List.take_of_length_le (by simp)] at hfin
  obtain ⟨hpl, hKl⟩ := hp (B - 1) (by omega)
  rw [ite_eq_left (show B - 1 + 1 = B by omega)] at hKl
  have h0 := hKl.first (by simp [spongeFlags]) (by simp [spongeFlags]; omega)
  rw [hfin.2] at h0
  rcases ho with ho | ho
  · match out, ho with
    | [o], _ => simpa using h0
  · have h1 := hKl.second_full (by simp [spongeFlags]) (by simp [spongeFlags, ho]; omega)
      (by simp [spongeFlags])
    rw [hfin.2] at h1
    match out, ho with
    | [o0, o1], _ => simp_all

/-! ## One `KECCAK` of 64 bytes -/

/-- The compiler's padded cells of a 64-byte message are `hash2Msgs`. -/
theorem padCells_pair (a0 a1 b0 b1 : E) :
    padCells [a0, a1, b0, b1] 64 = hash2Msgs a0 a1 b0 b1 := by
  simp [padCells, xorByte, padRead, rate, byteCell, hash2Msgs, List.modify, word]

/-- **`Cmd.hash2` hashes the pair**: one fresh `KECCAK` of the 64 bytes and their padding writes
the digest's two cells. -/
theorem hash2_pair {rd : Reader} {l0 l1 r0 r1 o0 o1 : E} (hfree : rd.free = false)
    (h : ∃ t, KeccakWords rd (hash2Msgs l0 l1 r0 r1) t [o0, o1] 0 hash2Flags) :
    HashesPair l0 l1 r0 r1 o0 o1 := by
  obtain ⟨t, -, -, hf | ⟨p, -, hK⟩⟩ := h
  · rw [hfree] at hf; cases hf
  have hcells : withImmediate (cells9 (hash2Msgs l0 l1 r0 r1)) (K.ofBits 0) =
      blockMsg (padCells [l0, l1, r0, r1] 64) := by
    rw [withImmediate_zero, padCells_pair]; rfl
  have hO := hK.out_fresh (by decide) rfl (odd := false) rfl hcells
  have hb := one_block (cells := [l0, l1, r0, r1]) (len := 64) (by simp) (by decide)
    (getD_cellsBytes_of_le (by simp)) hO
  rw [List.take_of_length_le (by simp)] at hb
  have h0 := hK.first rfl rfl
  have h1 := hK.second_full rfl rfl rfl
  rw [hb.2] at h0 h1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  rw [HashesPair, h0, h1]

end
end LeanVM.Guest.Ref
