/-
  LeanVM.Guest.B1.Sig.SpSponge

  `keccak_cells(cells, out, len=, window=)` as commands of a reference function: the chain of
  `KECCAK`s the compiler lowers it to, the last in window mode, and the hash its window holds.
-/

module

public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.B1.Sig.Place

/-!
# A windowed sponge

`keccak_cells(cells, out, len=n, window=2k)` (`crates/zkdsl_compiler/zkDSL.md`) hashes the first
`n` bytes of its message cells with Keccak-256 and writes the window at byte `2k` of the digest's
first 18 bytes into the two cells `out` (`windowCells`). The compiler pads the message in place
(`emit_keccak_message`, `xor_byte`): a cell that is a message cell gains one `XOR` with the byte's
cell, a literal cell (zero past the message) the byte's sum.

* `padTerms msg n`: the padded cells as terms, `eval_padTerms` their words, `padCells`;
* `spongeW st msg n k out`: the chain of `KECCAK`s, the cells of the state before block `b` named
  `st b c`, the last block in window mode;
* `satList_spongeW`: its commands hold exactly when the states are the absorbed blocks'
  (`spongeSt`) and `out` is the window of the last permutation's output (`spongeLast`);
* `windowValue_spongeLast`: that output's first 18 bytes are the truncated hash of the message's
  first `n` bytes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

variable {X : Type}

/-! ## The padded cells -/

/-- `xor_byte` on a cell's term: a literal's sum, else one `XOR` with the byte's cell. -/
def padTm (pos v : ℕ) : Tm X → Tm X
  | .const w => .const (w + byteCell pos v)
  | .v x => .add (.v x) (.const (byteCell pos v))
  | .add a b => .add (.add a b) (.const (byteCell pos v))
  | .mul a b => .add (.mul a b) (.const (byteCell pos v))

theorem eval_padTm (ρ : X → E) (pos v : ℕ) (t : Tm X) :
    (padTm pos v t).eval ρ = t.eval ρ + byteCell pos v := by
  cases t <;> rfl

/-- The last block's last byte, where the padding's `0x80` goes: `len / 136 + 1` blocks. -/
def padLast (len : ℕ) : ℕ := rate * (len / rate + 1) - 1

/-- **`emit_keccak_message`'s cells as terms**: the message zero-extended to `padRead len`, then
`0x01` into byte `len` and `0x80` into the last block's last byte. -/
def padTerms (msg : List (Tm X)) (len : ℕ) : List (Tm X) :=
  ((msg ++ List.replicate (padRead len - msg.length) (Tm.const 0)).modify (len / 16) (padTm len 1)).modify
    (padLast len / 16) (padTm (padLast len) 0x80)

private theorem map_modify {α β : Type} (g : α → β) (f : α → α) (f' : β → β)
    (h : ∀ a, g (f a) = f' (g a)) : ∀ (l : List α) (i : ℕ), (l.modify i f).map g = (l.map g).modify i f'
  | [], _ => by simp
  | a :: l, 0 => by simp [List.modify_zero_cons, h]
  | a :: l, i + 1 => by simp [List.modify_succ_cons, map_modify g f f' h l i]

/-- **The padded terms' words are `padCells` of the message's words.** -/
theorem eval_padTerms (ρ : X → E) (msg : List (Tm X)) (len : ℕ) :
    (padTerms msg len).map (Tm.eval ρ) = padCells (msg.map (Tm.eval ρ)) len := by
  rw [padTerms, padCells, xorByte, xorByte, padLast,
    map_modify _ _ (· + byteCell _ 0x80) (fun t => eval_padTm ρ _ _ t),
    map_modify _ _ (· + byteCell len 1) (fun t => eval_padTm ρ _ _ t)]
  simp [List.map_replicate, Tm.eval]

/-! ## The chain -/

/-- **`keccak_cells(msg, out, len=len, window=2k)`**: one `KECCAK` a block of the padded cells,
the last in window mode `k` into `out`, the others writing the next state `st (b + 1)`. -/
def spongeW (st : ℕ → ℕ → Tm X) (msg : List (Tm X)) (len : ℕ) (k : Fin 8) (out : List (Tm X)) :
    List (Cmd X) :=
  unroll 0 (len / rate + 1) fun b =>
    [if b + 1 = len / rate + 1 then
      .keccakM (spongeIn st (padTerms msg len) b) out (.window (inLayout b) k)
    else
      .keccak (spongeIn st (padTerms msg len) b) ((List.range 13).map (st (b + 1))) (inLayout b)
        (outLayout (len / rate + 1) b)]

/-- The last block's output: the permutation of its read cells. -/
def spongeLast (P : List E) (B : ℕ) : KeccakState :=
  keccakF1600 (stateOfCells (blockIn P (B - 1) (spongeSt P B (B - 1))) (inLayout (B - 1)))

private theorem cells13_spongeIn' {ρ : X → E} {st : ℕ → ℕ → Tm X} {P : List (Tm X)} {b : ℕ}
    {S : Fin 13 → E} (hS : b = 0 ∧ S = 0 ∨ b ≠ 0 ∧ ∀ c : Fin 13, (st b c).eval ρ = S c) :
    cells13 ((spongeIn st P b).map (Tm.eval ρ)) = blockIn (P.map (Tm.eval ρ)) b S := by
  funext c
  simp only [cells13, spongeIn_eq, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Function.comp_apply, blockIn]
  have ev : ∀ i : ℕ, (P[i]?.getD (Tm.const 0)).eval ρ = (Option.map (Tm.eval ρ) P[i]?).getD 0 := fun i => by
    cases P[i]? <;> rfl
  have ea : ∀ a q : Tm X, (addCell a q).eval ρ = a.eval ρ + q.eval ρ := fun a q => by
    unfold addCell
    split
    · rename_i w
      cases h : eEqb w 0
      exacts [rfl, by simp [Tm.eval, eEqb_sound h]]
    · rfl
  rcases hS with ⟨rfl, rfl⟩ | ⟨hb, hS⟩ <;> split_ifs <;> simp_all [Tm.eval]

private theorem length_spongeIn' (st : ℕ → ℕ → Tm X) (P : List (Tm X)) (b : ℕ) :
    (spongeIn st P b).length = 13 := by simp [spongeIn_eq]

/-- **The windowed sponge's commands hold exactly when** its states are the absorbed blocks' and
`out` is the window at byte `2k` of the last block's output. -/
theorem satList_spongeW {rd : Reader} {ρ : X → E} (st : ℕ → ℕ → Tm X) (msg : List (Tm X))
    (len : ℕ) (k : Fin 8) (out : List (Tm X)) (ho : out.length = 2) :
    Cmd.SatList rd ρ (spongeW st msg len k out) ↔
      (∀ b, 0 < b → b < len / rate + 1 → ∀ c : Fin 13, (st b c).eval ρ =
          spongeSt (padCells (msg.map (Tm.eval ρ)) len) (len / rate + 1) b c) ∧
        out.map (Tm.eval ρ) =
          [windowCells k (spongeLast (padCells (msg.map (Tm.eval ρ)) len) (len / rate + 1)) 0,
            windowCells k (spongeLast (padCells (msg.map (Tm.eval ρ)) len) (len / rate + 1)) 1] := by
  simp only [spongeW, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, zero_le,
    forall_const]
  set B := len / rate + 1
  set P := padCells (msg.map (Tm.eval ρ)) len
  have hB : 0 < B := Nat.succ_pos _
  have hP := eval_padTerms ρ msg len
  have cell : ∀ b, (b = 0 ∨ ∀ c : Fin 13, (st b c).eval ρ = spongeSt P B b c) →
      cells13 ((spongeIn st (padTerms msg len) b).map (Tm.eval ρ)) =
        blockIn P b (spongeSt P B b) := fun b hb => by
    rw [cells13_spongeIn' (S := spongeSt P B b), hP]
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨by omega, hb.resolve_left (by omega)⟩]
  have hout : ∀ I : Fin 13 → E, KeccakWordsM ((spongeIn st (padTerms msg len) (B - 1)).map (Tm.eval ρ))
      (out.map (Tm.eval ρ)) (.window (inLayout (B - 1)) k) →
      cells13 ((spongeIn st (padTerms msg len) (B - 1)).map (Tm.eval ρ)) = I →
      out.map (Tm.eval ρ) = [windowCells k (keccakF1600 (stateOfCells I (inLayout (B - 1)))) 0,
        windowCells k (keccakF1600 (stateOfCells I (inLayout (B - 1)))) 1] := by
    intro I ⟨_, hl, hK⟩ hI
    rw [hI] at hK
    match out, ho with
    | [a, b], _ =>
      have h0 := hK 0 (by simp [KeccakMode.cellCount])
      have h1 := hK 1 (by simp [KeccakMode.cellCount])
      simp only [cells13, List.map_cons, List.map_nil, keccakWrittenCells] at h0 h1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact ⟨by simpa using h0, by simpa using h1⟩
  constructor
  · intro h
    have hst : ∀ b, b < B → b = 0 ∨ ∀ c : Fin 13, (st b c).eval ρ = spongeSt P B b c := by
      intro b
      induction b with
      | zero => exact fun _ => .inl rfl
      | succ b ih =>
        intro hb
        have hK := h b (by omega)
        rw [ite_eq_right (show ¬ b + 1 = B by omega)] at hK
        obtain ⟨-, oc, hoc, hK⟩ := hK
        rw [List.length_map, List.length_map, List.length_range] at hoc
        refine .inr fun c => ?_
        have := hK c (by rw [KeccakMode.cellCount_cells, ← hoc]; exact c.isLt)
        rw [cell b (ih (by omega))] at this
        simp only [cells13, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.isLt,
          Option.map_some, Option.getD_some, keccakWrittenCells] at this
        exact this
    refine ⟨fun b hb hbB => (hst b hbB).resolve_left (by omega), ?_⟩
    have hK := h (B - 1) (by omega)
    rw [ite_eq_left (show B - 1 + 1 = B by omega)] at hK
    exact hout _ hK (cell (B - 1) (hst (B - 1) (by omega)))
  · rintro ⟨hs, ho'⟩ b hb
    have hc := cell b ((Nat.eq_zero_or_pos b).imp_right fun h => hs b h hb)
    by_cases e : b + 1 = B
    · rw [ite_eq_left e]
      obtain rfl : b = B - 1 := by omega
      refine ⟨by rw [List.length_map, length_spongeIn'], by rw [List.length_map, ho]; rfl, ?_⟩
      intro c hc2
      rw [hc, ho']
      change c.val < 2 at hc2
      match c, hc2 with
      | ⟨0, _⟩, _ => rfl
      | ⟨1, _⟩, _ => rfl
    · rw [ite_eq_right e]
      refine ⟨by rw [List.length_map, length_spongeIn'], .all, by simp; rfl, fun c _ => ?_⟩
      rw [hc]
      simp only [cells13, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Function.comp_apply]
      rw [hs (b + 1) (by omega) (by omega) c]
      rfl

/-! ## The hash the window holds -/

/-- **The last block's output holds the truncated hash**: its first 18 bytes are
`truncateHash (keccakBits m)`, `m` the message cells' first `len` bytes, the bytes past `len`
zero. -/
theorem windowValue_spongeLast {cells : List E} {len : ℕ} (hlen : len ≤ 16 * cells.length)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0) :
    windowValue (spongeLast (padCells cells len) (len / rate + 1)) =
      (HashSig.truncateHash (Node.keccakBits ((cellsBytes cells).take len))).toNat := by
  set P := padCells cells len
  set B := len / rate + 1
  have hB : 0 < B := Nat.succ_pos _
  let O : ℕ → Fin 13 → E := fun b => if b < B then spongeSt P B b else
    cellsOfState (spongeLast P B) false
  let I : ℕ → Fin 13 → E := fun b => blockIn P b (spongeSt P B b)
  have h0 : O 0 = cellsOfState (absorbChunks 0 zeroState []) false := by
    simp only [O, ite_eq_left hB]
    funext c
    exact (cellsOfState_zero false c).symm
  have hrate : ∀ b < B, ∀ c : Fin 13, c.val < 9 → I b c = O b c + P.getD (17 * b / 2 + c) 0 := by
    intro b hb c hc
    simp only [I, O, ite_eq_left hb, blockIn, ite_eq_left hc]
  have hcap : ∀ b < B, ∀ c : Fin 13, 9 ≤ c.val → I b c = O b c := by
    intro b hb c hc
    simp only [I, O, ite_eq_left hb, blockIn, ite_eq_right (show ¬ c.val < 9 by omega), add_zero]
  have hK : ∀ b < B, KeccakCellsRelation (I b) (O (b + 1)) (.cells (inLayout b) (outLayout B b) .all) := by
    intro b hb c _
    by_cases e : b + 1 < B
    · simp only [O, ite_eq_left e, I, spongeSt, keccakWrittenCells]
    · obtain rfl : b = B - 1 := by omega
      have hl : outLayout B (B - 1) = false := by
        rw [outLayout_eq (by omega), ite_eq_right e]
      simp only [O, ite_eq_right e, I, keccakWrittenCells, hl, spongeLast]
  have hd := keccak_final_digest (pre := []) (n := 0) rfl hlen hz h0 hrate hcap hK
  have hOB : O B = cellsOfState (spongeLast P B) false := by
    simp only [O, lt_irrefl, ite_false]
  change (O B 0, O B 1) = _ at hd
  rw [hOB, List.nil_append] at hd
  rw [windowValue_eq_cellsOfState, truncateHash_keccakBits, ← hd]
  rfl

end
end LeanVM.Guest.B1.Sig
