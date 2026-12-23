module

public import ProverAsm.Model.Shim.Basic
public import ProverAsm.Model.Execute.Decode
public import ProverAsm.Model.Execute.GInj
import Mathlib.Tactic.FinCases

/-!
# The shim decodes the statement's instruction records

`decodeFlags_word`: a `KECCAK`'s flag word (`keccakFlagWord`) decodes back to its flags, and the
verifier's check accepts it; `RustFlags.bits_valid`: where the Rust's check (`KeccakFlags::word`)
accepts, the statement's validity holds, so `decodeFlags`' last branch is dead. Both are checks
over the `288` flag combinations (`flagsChecked`, `rustFlagsChecked`).

`decodeOp_opRec`: an instruction record of the statement (`OpRec`) decodes to an instruction whose
encoding is the statement's (`Op.toIsa`), and which fits (`Op.Fits`) where the statement decodes
it.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Arithmetization
open ProverAsm.Model.Execute

@[expose] public section

/-! ## Flags -/

/-- The flag word of the bits, as a number (`keccakFlagWord`'s). -/
def flagNat (f : KeccakFlagBits) : Nat :=
  f.odd.toNat + 2 * f.outOdd.toNat + 4 * f.val.toNat + 8 * f.state.toNat + 16 * f.two.toNat +
    (f.place.map fun c ↦ 2 ^ (5 + c.val)).getD 0

theorem flagNat_lt (f : KeccakFlagBits) : flagNat f < 2 ^ 13 := by
  rcases f with ⟨a, b, c, d, e, p⟩
  have hp : (p.map fun c : Fin 8 ↦ 2 ^ (5 + c.val)).getD 0 ≤ 2 ^ 12 := by
    cases p with
    | none => simp
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      exact Nat.pow_le_pow_right (by decide) (by have := c.isLt; omega)
  unfold flagNat
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp only [Bool.toNat, Bool.cond_true, Bool.cond_false] <;> omega

theorem keccakFlagWord_lane (f : KeccakFlags) :
    (keccakFlagWord f).lane.toNat = flagNat f.toKeccakFlagBits := by
  unfold keccakFlagWord K.ofBits
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (lt_trans (flagNat_lt f.toKeccakFlagBits) (by decide))

/-- Every combination of the flag bits. -/
def allFlagBits : List KeccakFlagBits := do
  let odd ← [false, true]
  let outOdd ← [false, true]
  let val ← [false, true]
  let state ← [false, true]
  let two ← [false, true]
  let place ← none :: (List.finRange 8).map some
  pure { odd, outOdd, val, state, two, place }

theorem mem_allFlagBits (f : KeccakFlagBits) : f ∈ allFlagBits := by
  rcases f with ⟨a, b, c, d, e, p⟩
  have hp : p ∈ (none :: (List.finRange 8).map some) := by
    cases p with
    | none => exact List.mem_cons_self
    | some q => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)
  simp only [allFlagBits, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
    List.mem_singleton]
  exact ⟨a, by cases a <;> simp, b, by cases b <;> simp, c, by cases c <;> simp, d,
    by cases d <;> simp, e, by cases e <;> simp, p, hp, rfl⟩

/-- A valid combination's word decodes back to it, and the verifier accepts the word. -/
def flagsChecked (f : KeccakFlagBits) : Bool :=
  !f.valid ||
    ((match decodeFlags (flagNat f) with
      | .ok g => g.toKeccakFlagBits == f
      | .error _ => false) && keccakFlagsAreValid (flagNat f))

theorem flagsChecked_all : allFlagBits.all flagsChecked = true := by decide +kernel

/-- **A `KECCAK`'s flag word decodes back to its flags**, and the verifier's check accepts it. -/
theorem decodeFlags_word (f : KeccakFlags) :
    decodeFlags (keccakFlagWord f).lane.toNat = .ok f ∧
      keccakFlagsAreValid (keccakFlagWord f).lane.toNat = true := by
  have h := List.all_eq_true.mp flagsChecked_all f.toKeccakFlagBits (mem_allFlagBits _)
  rw [keccakFlagWord_lane]
  unfold flagsChecked at h
  rw [f.valid, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  split at h1
  · rename_i g hg
    rw [hg]
    have : g.toKeccakFlagBits = f.toKeccakFlagBits := by simpa using h1
    rcases g with ⟨gb, gv⟩
    rcases f with ⟨fb, fv⟩
    simp only at this
    subst this
    rfl
  · cases h1

/-- The Rust's flags `decodeFlags` builds: a placed write at an even byte below `16`, or none. -/
def allRustFlags : List RustFlags := do
  let inOdd ← [false, true]
  let outOdd ← [false, true]
  let val ← [false, true]
  let state ← [false, true]
  let two ← [false, true]
  let place ← none :: (List.range 8).map fun t ↦ some (2 * t)
  pure { inOdd, outOdd, val, state, two, place }

/-- Where `KeccakFlags::word` gives a word, the bits are a valid combination. -/
def rustFlagsChecked (f : RustFlags) : Bool := f.word.isNone || f.bits.valid

theorem rustFlagsChecked_all : allRustFlags.all rustFlagsChecked = true := by decide +kernel

/-- **`KeccakFlags::word`'s check implies the statement's validity**, on the flags `decodeFlags`
builds: its last branch is dead. -/
theorem RustFlags.bits_valid {f : RustFlags} (hp : ∀ o, f.place = some o → ∃ t < 8, o = 2 * t)
    {w : Nat} (h : f.word = some w) : f.bits.valid = true := by
  have hm : f ∈ allRustFlags := by
    rcases f with ⟨a, b, c, d, e, p⟩
    cases p with
    | none => cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [allRustFlags]
    | some o =>
      obtain ⟨t, ht, rfl⟩ := hp o rfl
      have hm : some (2 * t) ∈ (none :: (List.range 8).map fun t ↦ some (2 * t)) :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
      simp only [allRustFlags, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_singleton]
      exact ⟨a, by cases a <;> simp, b, by cases b <;> simp, c, by cases c <;> simp, d,
        by cases d <;> simp, e, by cases e <;> simp, some (2 * t), hm, rfl⟩
  have := List.all_eq_true.mp rustFlagsChecked_all f hm
  unfold rustFlagsChecked at this
  rw [h] at this
  simpa using this

/-! ## Offsets -/

/-- An offset below `g`'s order the statement reads back lies below `2^28`. -/
theorem lt_of_offOf (hg : GInj) {n : Nat} (hn : n < 2 ^ 64 - 1) (h : (Exec.offOf (g ^ n)).isSome) :
    n < 2 ^ 28 := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hrx, hrb⟩ := boundedDlog_sound hr
  have : (2 : Nat) ^ 17 * (0 + if 17 < 28 then 2 ^ (28 - 17) else 1) = 2 ^ 28 := by decide
  have := pow_inj hg (by omega) (by omega) hrx
  omega

/-- `mapM` in `Option` that succeeds succeeds at each element. -/
theorem isSome_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.mapM f).isSome → ∀ a ∈ l, (f a).isSome
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hb : f b with
    | none => rw [hb] at h; cases h
    | some y =>
      rw [hb] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hb]; rfl
      · cases hl : l.mapM f with
        | none => rw [hl] at h; cases h
        | some ys => exact isSome_of_mapM (by rw [hl]; rfl) a ha

/-! ## Instructions -/

/-- The four values `quad` gives are the function's. -/
theorem quad_eq {α : Type} (f : Fin 4 → α) : quad (f 0) (f 1) (f 2) (f 3) = f := by
  funext j; fin_cases j <;> rfl

theorem pair_eq {α : Type} (f : Fin 2 → α) : pair (f 0) (f 1) = f := by
  funext j; fin_cases j <;> rfl

/-- An offset the statement reads back from `some`. -/
private theorem lt_of_offOf_some (hg : GInj) {n : Nat} (hn : n < 2 ^ 32) {r : Nat}
    (h : Exec.offOf (g ^ n) = some r) : n < 2 ^ 28 :=
  lt_of_offOf hg (by omega) (by rw [h]; rfl)

/-- `Option.bind` succeeds where its first step does and its second on that. -/
theorem isSome_bind_iff {α β : Type} {o : Option α} {f : α → Option β} :
    (o.bind f).isSome ↔ ∃ a, o = some a ∧ (f a).isSome := by
  cases o <;> simp

/-- **An instruction record decodes** to an instruction whose encoding is the statement's, which
fits where the statement decodes it. -/
theorem decodeOp_opRec (hg : GInj) {rec : List Nat} {ins : LeanIsaInstruction}
    (h : ProverAsm.Statement.OpRec rec ins) :
    ∃ op, decodeOp rec = .ok op ∧ op.toIsa = ins ∧ ((Exec.decode ins).isSome → op.Fits) := by
  cases ins with
  | xor a b c =>
    obtain ⟨na, nb, nc, ⟨ha, rfl⟩, ⟨hb, rfl⟩, ⟨hc, rfl⟩, rfl⟩ := h
    refine ⟨.xor na nb nc, ?_, rfl, fun hd ↦ ?_⟩
    · simp [decodeOp, u32Of_eq ha, u32Of_eq hb, u32Of_eq hc, ProverAsm.Statement.zeros]; rfl
    · simp only [Exec.decode, Option.bind_eq_bind] at hd
      obtain ⟨x, h1, hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨y, h2, hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨z, h3, -⟩ := isSome_bind_iff.mp hd
      exact ⟨lt_of_offOf_some hg ha h1, lt_of_offOf_some hg hb h2, lt_of_offOf_some hg hc h3⟩
  | mulNative a b c =>
    obtain ⟨na, nb, nc, ⟨ha, rfl⟩, ⟨hb, rfl⟩, ⟨hc, rfl⟩, rfl⟩ := h
    refine ⟨.mul na nb nc, ?_, rfl, fun hd ↦ ?_⟩
    · simp [decodeOp, u32Of_eq ha, u32Of_eq hb, u32Of_eq hc, ProverAsm.Statement.zeros]; rfl
    · simp only [Exec.decode, Option.bind_eq_bind] at hd
      obtain ⟨x, h1, hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨y, h2, hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨z, h3, -⟩ := isSome_bind_iff.mp hd
      exact ⟨lt_of_offOf_some hg ha h1, lt_of_offOf_some hg hb h2, lt_of_offOf_some hg hc h3⟩
  | jump a b c =>
    obtain ⟨na, nb, nc, ⟨ha, rfl⟩, ⟨hb, rfl⟩, ⟨hc, rfl⟩, rfl⟩ := h
    refine ⟨.jump na nb nc, ?_, rfl, fun hd ↦ ?_⟩
    · simp [decodeOp, u32Of_eq ha, u32Of_eq hb, u32Of_eq hc, ProverAsm.Statement.zeros]; rfl
    · simp only [Exec.decode, Option.bind_eq_bind] at hd
      obtain ⟨x, h1, hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨y, h2, hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨z, h3, -⟩ := isSome_bind_iff.mp hd
      exact ⟨lt_of_offOf_some hg ha h1, lt_of_offOf_some hg hb h2, lt_of_offOf_some hg hc h3⟩
  | setConstant o k =>
    obtain ⟨n, ⟨hn, rfl⟩, rfl⟩ := h
    refine ⟨.set n k, ?_, rfl, fun hd ↦ ?_⟩
    · simp [decodeOp, u32Of_eq hn, ProverAsm.Statement.zeros, ProverAsm.Statement.limbWords]
      rw [show eOf [k.c0.lane.toNat, k.c1.lane.toNat, k.c2.lane.toNat] = k from eOf_limbWords k]
      rfl
    · simp only [Exec.decode, Option.bind_eq_bind] at hd
      obtain ⟨x, h1, -⟩ := isSome_bind_iff.mp hd
      exact lt_of_offOf_some hg hn h1
  | deref o1 o2 o3 mode =>
    obtain ⟨n1, n2, n3, ⟨h1, rfl⟩, ⟨h2, rfl⟩, ⟨h3, rfl⟩, rfl⟩ := h
    refine ⟨.deref n1 n2 n3 mode, ?_, rfl, fun hd ↦ ?_⟩
    · cases mode <;>
        simp [decodeOp, u32Of_eq h1, u32Of_eq h2, u32Of_eq h3, ProverAsm.Statement.zeros,
          ProverAsm.Statement.derefModeWord, derefModeOf] <;> rfl
    · simp only [Exec.decode, Option.bind_eq_bind] at hd
      obtain ⟨x, e1, hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨y, e2, hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨z, e3, -⟩ := isSome_bind_iff.mp hd
      exact ⟨lt_of_offOf_some hg h1 e1, lt_of_offOf_some hg h2 e2, lt_of_offOf_some hg h3 e3⟩
  | keccak om otail ob8 ocap oout ox flags =>
    obtain ⟨m, nt, nb, nc, no, nx, hm, ⟨ht, rfl⟩, ⟨hb, rfl⟩, ⟨hc, rfl⟩, ⟨ho, rfl⟩, hx, rfl⟩ := h
    have hom : om = quad (g ^ m 0) (g ^ m 1) (g ^ m 2) (g ^ m 3) := by
      rw [← quad_eq om]; simp only [(hm 0).2, (hm 1).2, (hm 2).2, (hm 3).2]
    have hox : ox = pair (g ^ nx 0) (g ^ nx 1) := by
      rw [← pair_eq ox]; simp only [(hx 0).2, (hx 1).2]
    subst hom hox
    let mv : Vector Nat 4 := #v[m 0, m 1, m 2, m 3]
    let xv : Vector Nat 2 := #v[nx 0, nx 1]
    refine ⟨.keccak mv nt nb nc no xv flags, ?_, rfl, fun hd ↦ ?_⟩
    · simp [decodeOp, (decodeFlags_word flags).1, u32Of_eq (hm 0).1, u32Of_eq (hm 1).1,
        u32Of_eq (hm 2).1, u32Of_eq (hm 3).1, u32Of_eq ht, u32Of_eq hb, u32Of_eq hc, u32Of_eq ho,
        u32Of_eq (hx 0).1, u32Of_eq (hx 1).1, mv, xv]
    · simp only [Exec.decode, Option.bind_eq_bind] at hd
      obtain ⟨ins, hins', hd⟩ := isSome_bind_iff.mp hd
      obtain ⟨o', hout, -⟩ := isSome_bind_iff.mp hd
      have hins := Option.isSome_iff_exists.mpr ⟨ins, hins'⟩
      -- Each of the seventeen read cells reads back.
      have hcell : ∀ c : Fin 17,
          (let (o, s) := cellParts (keccakOffsets mv nt nb nc no xv) c.val; o + s) < 2 ^ 28 := by
        intro c
        have hs := isSome_of_mapM hins c (List.mem_finRange c)
        rw [show (g ^ m 0) = g ^ mv[0] from rfl, show (g ^ m 1) = g ^ mv[1] from rfl,
          show (g ^ m 2) = g ^ mv[2] from rfl, show (g ^ m 3) = g ^ mv[3] from rfl,
          show (g ^ nx 0) = g ^ xv[0] from rfl, show (g ^ nx 1) = g ^ xv[1] from rfl,
          keccakInputCellOffset_pow mv nt nb nc no xv c] at hs
        refine lt_of_offOf hg ?_ hs
        have := (hm 0).1; have := (hm 1).1; have := (hm 2).1; have := (hm 3).1
        have := (hx 0).1; have := (hx 1).1
        fin_cases c <;> simp [cellParts, keccakCells, keccakOffsets, mv, xv] <;> omega
      have c7 := hcell 7
      have c8 := hcell 8
      have c12 := hcell 12
      have c14 := hcell 14
      have c16 := hcell 16
      simp [cellParts, keccakCells, keccakOffsets, xv] at c7 c8 c12 c14 c16
      refine ⟨fun i ↦ ?_, by omega, by omega, by omega,
        lt_of_offOf_some hg ho hout,
        by simpa [xv] using c14, by simpa [xv] using c16⟩
      have := hcell (Fin.castLE (by decide) i)
      fin_cases i <;> simpa [cellParts, keccakCells, keccakOffsets, mv] using this

end

end ProverAsm.Model.Shim
