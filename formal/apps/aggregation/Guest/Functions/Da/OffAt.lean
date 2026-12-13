/-
  Guest.Functions.Da.OffAt

  `da_column_offsets` placed: its `HeapBuf`s (the offsets, each bit's steps), its
  seven doubling loops, the offsets returned, within its frame, its buffers and its loops' static
  bounds.
-/

module

public import Guest.Functions.Da.HonestDefs
public import Guest.Functions.Da.AtTB
import Guest.Functions.Tables.FlatAtT
import Guest.ValRef
import Guest.Data.ValNames.da_column_offsets
public import Guest.Data.NameStrings
public import Guest.CompletenessBounds.Bounded
import Guest.Functions.Da.OffsetsChk
public import Guest.Functions.ForwardEval.Canon
public import Guest.Functions.Tables.FlatAt
public import Guest.Functions.Da.LoopsComplete
import Guest.Functions.Da.AtBase
import Guest.Value.Bits

/-!
# `da_column_offsets`, placed

The buffers at `b0 = fp + fs f`: the offsets (`offCells Z`, `896` words), then bit `b`'s steps
(`stepCells Z b`) at `b0 + 896 + 7 b`. `offLoop_rel`: bit `b`'s loop runs to its end on them
(`off_block`, `wK_two_pow_add`). The body is evaluated (`ForwardEval.ev`); its loads read `zs`, its stores
find the zeros and the steps. `off_completeAtB`: complete, placed, within its frame, its buffers
and `offKB fs SK`, its loops' `2^b` iterations each and their runs' phantom frames, returning
the offsets (`offOut`).
-/

/-!
# The offsets' loops, completely

`offLoops_body`: bit `b`'s loop is its atoms `offLoopA b` then the closing tail call (kernel
evaluation). `off_block`: its block at the counter `x` holds when, for each `j < 7`, the region
`offsets·x^7` holds a word at `j`, `steps` a word at `j`, and the region their sum at
`7·2^b + j`.
-/

namespace LeanVM.Guest.Functions.Da

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.Main

@[expose] public section

variable {rd : Reader}

theorem offLoops_body : ∀ b < 7, stmtsEqb (Fn.body (coreProgram.getD
    (idx% «da_column_offsets_loop0» + b) default))
    ((offLoopA b).map Stmt.atom ++ tailAt (offLoopName b) 30 3) = true := by
  decide +kernel

theorem find_off {b : ℕ} (hb : b < 7) :
    coreProgram.find? (offLoopName b) = some (coreProgram.getD (idx% «da_column_offsets_loop0» + b)
        default) :=
  offLoop_idx b hb

/-- The words of the block's run: the counter's powers and the region, then each `j`'s source,
step and sum, then the step to the next counter. -/
def offVals (x N off st : E) (sv tv : ℕ → E) : List E :=
  [x, N, off, st, x * x, x * x * x, x * x * x * (x * x * x), x * x * x * (x * x * x) * x,
    off * (x * x * x * (x * x * x) * x)] ++
  (List.range 7).flatMap (fun j ↦ [sv j, tv j, sv j + tv j]) ++
  [word 2 0, x * word 2 0, x * word 2 0 + N, word 2 0, x * word 2 0]

theorem offVals_mid {x N off st : E} {sv tv : ℕ → E} {j : ℕ} (hj : j < 7) :
    (offVals x N off st sv tv).getD (9 + 3 * j) 0 = sv j ∧
      (offVals x N off st sv tv).getD (10 + 3 * j) 0 = tv j ∧
      (offVals x N off st sv tv).getD (11 + 3 * j) 0 = sv j + tv j := by
  interval_cases j <;> exact ⟨rfl, rfl, rfl⟩

/-- **Bit `b`'s loop block**: `dst[j] = src[j] + steps[j]` for each `j < 7`, `dst` at `7·2^b`
past `src = offsets·x^7`. -/
theorem off_block {b : ℕ} (hb : b < 7) {x N off st : E} (sv tv : ℕ → E)
    (h1 : ∀ j < 7, LoadHolds rd (off * (x * x * x * (x * x * x) * x)) j (sv j))
    (h2 : ∀ j < 7, LoadHolds rd st j (tv j))
    (h3 : ∀ j < 7, LoadHolds rd (off * (x * x * x * (x * x * x) * x)) (7 * 2 ^ b + j)
      (sv j + tv j)) :
    LoopBlock rd (coreProgram.getD (idx% «da_column_offsets_loop0» + b) default) x N [off, st] := by
  have hok := offLoop_ok b hb
  simp only [offLoopOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hs, hl⟩, -⟩ := hok
  refine ⟨Val.ofArgs (offVals x N off st sv tv), by rw [params_of_shape hs hl]; rfl, ?_⟩
  rw [loopPre_of_body (stmtsEqb_sound (offLoops_body b hb)) (by
    simp only [List.all_map, List.all_eq_true]; intro a _; rfl)]
  intro s hs'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs'
  simp only [Stmt.Holds, and_true]
  simp only [offLoopA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at ha
  rcases ha with ((rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl | rfl | rfl⟩) | (rfl | rfl | rfl | rfl | rfl)
  all_goals simp only [Atom.Holds, ofArgs_n]
  any_goals rfl
  · obtain ⟨e1, -, -⟩ := offVals_mid (x := x) (N := N) (off := off) (st := st) (sv := sv) (tv := tv) hj
    rw [e1]; exact h1 j hj
  · obtain ⟨-, e2, -⟩ := offVals_mid (x := x) (N := N) (off := off) (st := st) (sv := sv) (tv := tv) hj
    rw [e2]; exact h2 j hj
  · obtain ⟨e1, e2, e3⟩ := offVals_mid (x := x) (N := N) (off := off) (st := st) (sv := sv) (tv := tv) hj
    rw [e1, e2, e3]
  · obtain ⟨-, -, e3⟩ := offVals_mid (x := x) (N := N) (off := off) (st := st) (sv := sv) (tv := tv) hj
    rw [e3]; exact h3 j hj

end
end LeanVM.Guest.Functions.Da

namespace LeanVM.Guest.Functions.Da

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval LeanVM.Guest.Functions.Digest

@[expose] public section

/-- A statement's atom. -/
def atomOfS : Stmt → Option Atom
  | .atom a => some a
  | _ => none

/-- `da_column_offsets`' atoms. -/
def offAtoms : List Atom := offP.filterMap atomOfS

/-- Its stores: the seven zeros, then each bit's steps. -/
def offStores : List Atom :=
  (List.range 7).map (fun j => .load (.n ((val% «da_column_offsets» "s1.u0.s0#0") + j)) (.n (val% «da_column_offsets» "offsets")) j) ++
    (List.range 7).flatMap fun b => (List.range 7).map fun j =>
      .load (.n (offB b + 1 + 3 * j + 2)) (.n (offB b)) j

/-- A load of one of its three shapes: a zero into `offsets[j]`, `zs[j]` for a bit's step, a
step into `steps[j]`. -/
def isOffLoad (d p : V) (off : ℕ) : Bool :=
  decide (off < 7) && ((decide (p = .n (val% «da_column_offsets» "offsets")) && decide (d = .n (2 + off))) ||
    (decide (p = .n (val% «da_column_offsets» "zs")) && (List.range 7).any fun b => decide (d = .n (offB b + 1 + 3 * off))) ||
    (List.range 7).any fun b => decide (p = .n (offB b)) && decide (d = .n (offB b + 1 + 3 * off + 2)))

/-- Bit `b`'s loop call. -/
def offCallS (b : ℕ) : Stmt :=
  .callIf (.n (offB b + 24)) (offLoopName b) [.n (offB b + 25), .n (offB b + 26), .n (val% «da_column_offsets» "offsets"), .n (offB b)]

/-- A statement of `da_column_offsets`: an atom or a loop's call. -/
def isOffStmt : Stmt → Bool
  | .atom _ => true
  | s => (List.range 7).any fun b => stmtsEqb [s] [offCallS b]

/-- Its `HeapBuf`s. -/
def offAllocs : List (V × (ℕ ⊕ V)) := (.n (val% «da_column_offsets» "offsets"), .inl 896) :: (List.range 7).map fun b => (.n (offB b), .inl 7)

/-- Its calls. -/
def offCalls : List (Option V × FnId × List V × List V) := (List.range 7).map fun b =>
  (some (.n (offB b + 24)), offLoopName b, [.n (offB b + 25), .n (offB b + 26), .n (val% «da_column_offsets» "offsets"), .n (offB b)], [])

/-- **`da_column_offsets`, evaluated.** -/
def offCOk : Bool :=
  (chk 1 offP).isSome && atomsEqb (storesOf 1 offP) offStores &&
  offAtoms.all (fun a => !needsSide a || (atomLoad? a).isSome) &&
  offAtoms.all (fun a => match a with | .load d p off => isOffLoad d p off | _ => true) &&
  offP.all isOffStmt && offP.all Core.Stmt.flat && decide (offP.filterMap Stmt.addrS = []) &&
  decide (offP.filterMap Stmt.allocSz = offAllocs) && decide (offP.filterMap Main.Stmt.callS = offCalls) &&
  offP.all Functions.noLoadIte

theorem off_cok : offCOk = true := by decide +kernel

end
end LeanVM.Guest.Functions.Da

/-!
# Callees over a list

`kidsDTB_map`: callees `kf i`, `i ∈ l`, each entered and complete within `B i` by a tree of `True`.
`kidsBoundL_map`: their bound is `Σ B i`. `callsMatch_map`: their frames match calls `cf i` whose
arguments are theirs and whose results are none.
-/

namespace LeanVM.Guest.Functions.Da

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions (CompleteAtDTB KidsDTB kidsBoundL Kid CallsMatch OutsOk RegionsOk Returns)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {ι : Type}

theorem kidsDTB_map {κ : ℕ} (kf : ι → Kid) (B : ι → ℕ) :
    ∀ l : List ι, (∀ i ∈ l, (kf i).taken = true →
      CompleteAtDTB fs cert κ (kf i).f (kf i).Lin (kf i).args (kf i).Out (fun _ => True) (B i)) →
      KidsDTB fs cert κ (l.map kf) (l.map fun _ => fun _ => True) (l.map B)
  | [], _ => trivial
  | i :: l, h => ⟨h i List.mem_cons_self, kidsDTB_map kf B l fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

theorem kidsBoundL_map (kf : ι → Kid) (B : ι → ℕ) :
    ∀ l : List ι, (∀ i ∈ l, (kf i).taken = true) → kidsBoundL fs (l.map kf) (l.map B) = (l.map B).sum
  | [], _ => rfl
  | i :: l, h => by
    simp only [List.map_cons, kidsBoundL, h i List.mem_cons_self, ↓reduceIte, List.headD_cons,
      List.tail_cons, List.sum_cons]
    rw [kidsBoundL_map kf B l fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem callsMatch_map {σ : Val} (cf : ι → Call) (kf : ι → Kid) :
    ∀ (l : List ι) (outs : List (List E × Layout)), outs.length = l.length →
      OutsOk (l.map kf) outs →
      (∀ i ∈ l, (cf i).f = (kf i).f ∧ (cf i).taken = (kf i).taken ∧ (kf i).Out = Returns [] ∧
        (cf i).rets = [] ∧ ((kf i).taken = true → (cf i).args.map σ = (kf i).args)) →
      CallsMatch σ (l.map cf) (l.map kf) outs
  | [], [], _, _, _ => trivial
  | i :: l, o :: os, hlen, ⟨ho, hos⟩, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h i List.mem_cons_self
    refine ⟨h1, h2, fun ht => ⟨h5 ht, ?_⟩, callsMatch_map cf kf l os (by simpa using hlen) hos
      fun j hj => h j (List.mem_cons_of_mem _ hj)⟩
    have := ho ht
    rw [h3] at this
    rw [h4, this.1]
    rfl
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

theorem outsOk_length (kf : ι → Kid) : ∀ (l : List ι) (outs : List (List E × Layout)),
    OutsOk (l.map kf) outs → outs.length = l.length
  | [], [], _ => rfl
  | _ :: l, _ :: os, ⟨_, h⟩ => by simp [outsOk_length kf l os h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

end
end LeanVM.Guest.Functions.Da

namespace LeanVM.Guest.Functions.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.Parameters
open Common.Parameters (gen eOfNat)
open LeanVM.Guest.Functions.ForwardEval LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Functions (CompleteAtDTB completeAt_flatOutDTB flatCalls flatMap_loadsEv Kid Returns)
open LeanVM.Guest.Functions.Main (Layout MemL RegionL iterK)

@[expose] public section

/-- `da_column_offsets`' `HeapBuf`s' sizes. -/
def offSizes : List ℕ := [896, 7, 7, 7, 7, 7, 7, 7]

/-- Their honest words: the offsets, each bit's steps. -/
def offOwn (Z : ℕ → E) : List (List E) := offCells Z :: (List.range 7).map (stepCells Z)

/-- Bit `b`'s loop, on the offsets at `b0` and its steps after them. -/
def offKid (Z : ℕ → E) (b0 b : ℕ) : Kid :=
  ⟨offLoopName b, true, [1, gen ^ 2 ^ b, gen ^ b0, gen ^ (b0 + 896 + 7 * b)],
    [(b0, offCells Z), (b0 + 896 + 7 * b, stepCells Z b)], Returns []⟩

/-- **The loops' words bound**: bit `b`'s `2^b` iterations and its run's phantom frame. -/
def offKB (fs SK : FnId → ℕ) : ℕ :=
  ((List.range 7).map fun b => 2 ^ b * iterK fs SK (offLoopName b) + fs (offLoopName b)).sum

theorem bufL_off (Z : ℕ → E) (b0 : ℕ) : bufL b0 offSizes (offOwn Z) =
    (b0, offCells Z) :: (List.range 7).map fun b => (b0 + 896 + 7 * b, stepCells Z b) := by
  simp [bufL, bases, offSizes, offOwn, List.range_succ, Nat.add_assoc]

theorem offCells_get {Z : ℕ → E} {k : ℕ} (hk : k < 896) :
    (offCells Z)[k]'(by simp [offCells]; exact hk) = Z (k % 7) * ofK (wK (k % 7) (128 * (k / 7))) := by
  simp [offCells]

theorem stepCells_get {Z : ℕ → E} {b j : ℕ} (hj : j < 7) :
    (stepCells Z b)[j]'(by simp [stepCells]; exact hj) = Z j * ofK (wK j (2 ^ (7 + b))) := by
  simp [stepCells]

theorem pow7_eq (j : ℕ) : gen ^ j * gen ^ j * gen ^ j * (gen ^ j * gen ^ j * gen ^ j) * gen ^ j =
    gen ^ (7 * j) := by
  rw [show 7 * j = j + j + j + (j + j + j) + j by ring]
  simp only [pow_add]

variable {rd : Reader}

/-- **Bit `b`'s loop runs to its end** on the honest offsets and steps. -/
theorem offLoop_rel {b : ℕ} (hb : b < 7) {Z : ℕ → E} {b0 bs : ℕ}
    (h1 : ReadsAt rd (gen ^ b0) (offCells Z)) (h2 : ReadsAt rd (gen ^ bs) (stepCells Z b)) :
    coreProgram.Rel rd (offLoopName b) [1, gen ^ 2 ^ b, gen ^ b0, gen ^ bs] [] := by
  have hok := offLoop_ok b hb
  simp only [offLoopOk, Bool.and_eq_true] at hok
  have hb64 : 2 ^ b ≤ 64 :=
    le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (show b ≤ 6 by omega)) (by norm_num)
  have hblk : ∀ j < 2 ^ b, Digest.LoopBlock rd (coreProgram.getD (idx% «da_column_offsets_loop0» +
      b) default) (gen ^ j)
      (gen ^ 2 ^ b) [gen ^ b0, gen ^ bs] := by
    intro j hj
    have hl : ∀ i < 7, 7 * j + i < 896 := fun i hi => by omega
    have hl' : ∀ i < 7, 7 * j + (7 * 2 ^ b + i) < 896 := fun i hi => by omega
    refine off_block hb (fun i => Z i * ofK (wK i (128 * j)))
      (fun i => Z i * ofK (wK i (2 ^ (7 + b)))) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    · rw [pow7_eq, loadHolds_mul_gen_pow]
      have := h1 (7 * j + i) (by simp [offCells]; exact hl i hi)
      rwa [offCells_get (hl i hi), show (7 * j + i) % 7 = i by omega,
        show (7 * j + i) / 7 = j by omega] at this
    · have := h2 i (by simp [stepCells]; exact hi)
      rwa [stepCells_get hi] at this
    · rw [pow7_eq, loadHolds_mul_gen_pow]
      have := h1 (7 * j + (7 * 2 ^ b + i)) (by simp [offCells]; exact hl' i hi)
      rw [offCells_get (hl' i hi), show (7 * j + (7 * 2 ^ b + i)) % 7 = i by omega,
        show (7 * j + (7 * 2 ^ b + i)) / 7 = j + 2 ^ b by omega] at this
      have hw : wK i (128 * (j + 2 ^ b)) = wK i (128 * j) + wK i (2 ^ (7 + b)) := by
        rw [show 128 * (j + 2 ^ b) = 2 ^ (7 + b) + 128 * j by rw [pow_add]; ring]
        exact wK_two_pow_add i (by rw [pow_add]; omega)
      rwa [hw, ofK_add, mul_add] at this
  have := loopF_complete (find_off hb) hok.1.1 (N := gen ^ 2 ^ b) (rest := [gen ^ b0, gen ^ bs])
    (m := 2 ^ b) rfl hblk 0 (Nat.two_pow_pos b)
  rwa [pow_zero] at this

theorem isOffLoad_spec {d p : V} {off : ℕ} (h : isOffLoad d p off = true) :
    off < 7 ∧ ((p = .n (val% «da_column_offsets» "offsets") ∧ d = .n (2 + off)) ∨ (p = .n (val% «da_column_offsets» "zs") ∧ ∃ b < 7, d = .n (offB b + 1 + 3 * off)) ∨
      ∃ b < 7, p = .n (offB b) ∧ d = .n (offB b + 1 + 3 * off + 2)) := by
  simp only [isOffLoad, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨h0, (h | h) | h⟩ := h
  · exact ⟨h0, Or.inl h⟩
  · exact ⟨h0, Or.inr (Or.inl h)⟩
  · obtain ⟨b, hb, h1, h2⟩ := h
    exact ⟨h0, Or.inr (Or.inr ⟨b, hb, h1, h2⟩)⟩

theorem isOffStmt_spec {s : Stmt} (h : isOffStmt s = true) :
    (∃ a, s = .atom a) ∨ ∃ b < 7, s = offCallS b := by
  cases s with
  | atom a => exact Or.inl ⟨a, rfl⟩
  | _ =>
    simp only [isOffStmt, List.any_eq_true, List.mem_range] at h
    obtain ⟨b, hb, h⟩ := h
    have := stmtsEqb_sound h
    simp only [List.cons.injEq, and_true] at this
    exact Or.inr ⟨b, hb, this⟩

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`da_column_offsets` is complete, placed, within its frame, its buffers and `offKB fs SK`**,
returning its offsets, the powers `Z` read at `g^c`. -/
theorem off_completeAtB {Lin : Layout} {c : ℕ} {Z : ℕ → E}
    (hzs : ∀ rd, MemL rd Lin → ∀ j < 7, LoadHolds rd (gen ^ c) j (Z j))
    (hzr : ∀ j < 7, RegionL Lin (c + j)) {SK : FnId → ℕ}
    (hT : ∀ b < 7, TotalLeOn coreProgram fs (offLoopName b) LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK (offLoopName b) + fs (offLoopName b))) :
    CompleteAtDTB fs cert 16 fn_idx% «da_column_offsets» Lin [gen ^ c] (offOut Z) (fun _ => True)
      (fs fn_idx% «da_column_offsets» + 945 + offKB fs SK) := by
  have hok := off_ok
  unfold offOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨hparams, hbody⟩, -⟩, hN⟩ := hok
  have hb := stmtsEqb_sound hbody
  have hcok := off_cok
  unfold offCOk at hcok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hcok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c', hchk⟩, hst⟩, hside⟩, hloads⟩, hstmts⟩, hflat⟩, haddr⟩, halloc⟩,
    hcalls⟩, hnli⟩ := hcok
  have hS := atomsEqb_sound hst
  have hNb : ∀ b < 7, word (offN b) 0 = gen ^ 2 ^ b := fun b hb' => by
    rw [word_eOfNat, eOfNat, hN b hb', gen_pow_eq_ofK]
  have hKB : ((List.range 7).map fun b => 2 ^ b * iterK fs SK (offLoopName b) +
      fs (offLoopName b)).sum = offKB fs SK := rfl
  rw [show 945 = offSizes.sum from rfl, ← hKB]
  refine (completeAt_flatOutDTB (fs := fs) (cert := cert) find_da_column_offsets
    (by rw [Program.loop_of_find? find_da_column_offsets]; decide +kernel) 16 Lin [gen ^ c]
    (fun fp ↦ [ofK (addressOfIndex (fp + fs fn_idx% «da_column_offsets»))]) (offOut Z) hb hflat haddr
    offSizes (fun _ ↦ offOwn Z) (fun _ ↦ .cons (by simp [offCells]) (by simp [stepCells, List.range_succ]))
    (fun fp ↦ ⟨fp + fs fn_idx% «da_column_offsets», by rw [gen_pow_eq_ofK], by
      rw [bufL_off]; exact List.mem_cons_self ..⟩)
    (fun fp ↦ (List.range 7).map (offKid Z (fp + fs fn_idx% «da_column_offsets»)))
    (fun _ ↦ True) ((List.range 7).map fun _ => fun _ => True)
    ((List.range 7).map fun b => 2 ^ b * iterK fs SK (offLoopName b) + fs (offLoopName b)) _
    (fun fp ↦ kidsDTB_map _ _ _ fun b hb' _ => ?_)
    (fun fp ↦ le_of_eq (kidsBoundL_map _ _ _ fun _ _ => rfl)) (fun _ ↦ by simp)
    (fun fp k hk _ i hi => ?_) (fun fp rd hB _ k hk => ?_) ?_).mono (by simp) fun _ _ ↦ trivial
  · -- each loop
    have hb7 := List.mem_range.mp hb'
    refine pureB_loop daPure (by interval_cases b <;> simp [daPureSet, offKid, offLoopName])
      (fun rd hm => offLoop_rel hb7 (reads_of_memL hm List.mem_cons_self)
        (reads_of_memL hm (List.mem_cons_of_mem _ List.mem_cons_self))) (hT b hb7)
      (Nat.two_pow_pos b) (by
        have : 2 ^ b ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
  · -- what the loops read is the buffers
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hk
    obtain ⟨q, hq, h1, h2⟩ := hi
    refine Or.inr ⟨q, ?_, h1, h2⟩
    rw [bufL_off]
    simp only [offKid, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb', rfl⟩)
  · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hk
    intro q hq
    simp only [offKid, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [bufL_off] at hB
    rcases hq with rfl | rfl
    · exact hB _ List.mem_cons_self
    · exact hB _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb', rfl⟩))
  -- the valuation
  intro fp outs ho rd _ hB hLin
  set b0 := fp + fs fn_idx% «da_column_offsets» with hb0
  rw [bufL_off] at hB
  have hRo : ReadsAt rd (gen ^ b0) (offCells Z) := reads_of_memL hB List.mem_cons_self
  have hRs : ∀ b < 7, ReadsAt rd (gen ^ (b0 + 896 + 7 * b)) (stepCells Z b) := fun b hb' =>
    reads_of_memL hB (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb', rfl⟩))
  let w : ℕ → E := fun i => if i = 1 then gen ^ b0 else gen ^ (b0 + 896 + 7 * ((i - 9) / 27))
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, σ = Functions.Val.ofArgs (ev rd w [gen ^ c] offP) := ⟨_, rfl⟩
  obtain ⟨-, -, hgs⟩ := ev_spec rd w offP [gen ^ c] hchk
  rw [show [gen ^ c].length = 1 from rfl, hS, ← hσ] at hgs
  have hgA : ∀ a, Stmt.atom a ∈ offP → Good rd offStores w σ a := fun a h => hgs (.atom a) h
  have e0 : σ (.n (val% «da_column_offsets» "zs")) = gen ^ c := by rw [hσ]; exact ev_params rd w (l := [gen ^ c]) hchk (by simp)
  -- the buffers' pointers
  have e1 : σ (.n (val% «da_column_offsets» "offsets")) = gen ^ b0 := by
    have := hgA (.hint (.alloc (.n (val% «da_column_offsets» "offsets")) 896)) (List.mem_append_left _ (List.mem_append_left _
      List.mem_cons_self))
    simpa [Good, w] using this
  have eB : ∀ b < 7, σ (.n (offB b)) = gen ^ (b0 + 896 + 7 * b) := by
    intro b hb'
    have := hgA (.hint (.alloc (.n (offB b)) 7)) (mem_offP_block hb' List.mem_cons_self)
    simp only [Good] at this
    rw [this]
    simp only [w, offB, show 9 + 27 * b ≠ 1 by omega, ↓reduceIte,
      show (9 + 27 * b - 9) / 27 = b by omega]
  -- the steps' words
  have hstep : ∀ b < 7, ∀ j < 7, σ (.n (offB b + 1 + 3 * j)) = Z j ∧
      σ (.n (offB b + 1 + 3 * j + 2)) = Z j * ofK (wK j (2 ^ (7 + b))) := by
    intro b hb' j hj
    have e := fun a (ha : a ∈ offStepA b j) => hgA a (mem_offP_block hb' (mem_offBlock_step hj ha))
    have l1 := e (.load (.n (offB b + 1 + 3 * j)) (.n (val% «da_column_offsets» "zs")) j) (by simp [offStepA])
    have c1 := e (.const (.n (offB b + 1 + 3 * j + 1)) (word (offC b j) 0)) (by simp [offStepA])
    have m1 := e (.mul (.n (offB b + 1 + 3 * j + 2)) (.n (offB b + 1 + 3 * j))
      (.n (offB b + 1 + 3 * j + 1))) (by simp [offStepA])
    simp only [Good] at l1 c1 m1
    rw [ite_pos' (show offB b + 1 + 3 * j < offB b + 1 + 3 * j + 2 ∧
      offB b + 1 + 3 * j + 1 < offB b + 1 + 3 * j + 2 by constructor <;> omega)] at m1
    have hz : σ (.n (offB b + 1 + 3 * j)) = Z j := by
      rcases l1 with h | h
      · simp [offStores, offB] at h
      · rw [h, e0]
        unfold rdAt
        rw [(hzs rd hLin j hj).2]
        rfl
    exact ⟨hz, by rw [m1, c1, hz, offC_word]⟩
  -- the guards
  have hguard : ∀ b < 7, σ (.n (offB b + 24)) = 1 + gen ^ 2 ^ b ∧ σ (.n (offB b + 25)) = 1 ∧
      σ (.n (offB b + 26)) = gen ^ 2 ^ b := by
    intro b hb'
    have e := fun a (ha : Stmt.atom a ∈ offBlockS b) => hgA a (mem_offP_block hb' ha)
    have c22 := e (.const (.n (offB b + 22)) (word 1 0)) (by simp [offBlockS])
    have c23 := e (.const (.n (offB b + 23)) (word (offN b) 0)) (by simp [offBlockS])
    have a24 := e (.add (.n (offB b + 24)) (.n (offB b + 22)) (.n (offB b + 23))) (by simp [offBlockS])
    have c25 := e (.const (.n (offB b + 25)) (word 1 0)) (by simp [offBlockS])
    have c26 := e (.const (.n (offB b + 26)) (word (offN b) 0)) (by simp [offBlockS])
    simp only [Good] at c22 c23 a24 c25 c26
    rw [hNb b hb', word_one] at *
    exact ⟨by rw [a24, c22, c23], c25, c26⟩
  have hcopy : σ (.n (val% «da_column_offsets» "s3#0")) = σ (.n (val% «da_column_offsets» "offsets")) :=
    hgA (.copy (.n (val% «da_column_offsets» "s3#0")) (.n (val% «da_column_offsets» "offsets"))) (List.mem_append_right _ (List.mem_singleton_self _))
  -- the atoms
  have hat : ∀ a ∈ offAtoms, a.Holds rd σ := by
    refine atoms_holds (S := offStores) (w := w) (fun a ha => ?_) fun a ha hns => Or.inl ?_
    · obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.mp ha
      cases s <;> simp only [atomOfS, Option.some.injEq, reduceCtorEq] at hsa
      subst hsa
      exact hgA _ hs
    have hld := List.all_eq_true.mp hside a ha
    rw [hns] at hld
    have hsh := List.all_eq_true.mp hloads a ha
    cases a with
    | load d p off =>
      obtain ⟨ho8, ⟨rfl, rfl⟩ | ⟨rfl, b, hb', rfl⟩ | ⟨b, hb', rfl, rfl⟩⟩ := isOffLoad_spec hsh
      · -- a zero
        have hc := hgA (.const (.n (2 + off)) (word 0 0)) (mem_offP_zero ho8 (by simp [offZeroA]))
        simp only [Good] at hc
        show LoadHolds rd (σ (.n (val% «da_column_offsets» "offsets"))) off (σ (.n (2 + off)))
        rw [e1, hc, word_zero]
        have := hRo off (by simp [offCells]; omega)
        rwa [offCells_get (by omega), show off / 7 = 0 by omega, Nat.mul_zero, wK_zero, ofK_zero,
          mul_zero] at this
      · show LoadHolds rd (σ (.n (val% «da_column_offsets» "zs"))) off (σ (.n (offB b + 1 + 3 * off)))
        rw [e0, (hstep b hb' off ho8).1]
        exact hzs rd hLin off ho8
      · show LoadHolds rd (σ (.n (offB b))) off (σ (.n (offB b + 1 + 3 * off + 2)))
        rw [eB b hb', (hstep b hb' off ho8).2]
        have := hRs b hb' off (by simp [stepCells]; exact ho8)
        rwa [stepCells_get ho8] at this
    | _ => simp [atomLoad?] at hld
  -- the loops
  have hrel : ∀ b < 7, coreProgram.Rel rd (offLoopName b)
      [1, gen ^ 2 ^ b, gen ^ b0, gen ^ (b0 + 896 + 7 * b)] [] := fun b hb' =>
    offLoop_rel hb' hRo (hRs b hb')
  have hne : ∀ b < 7, (1 : E) + gen ^ 2 ^ b ≠ 0 := fun b hb' =>
    one_add_gen_pow_ne_zero (Nat.two_pow_pos b) (by
      have : 2 ^ b ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold ordG; omega)
  have hsh : ∀ s ∈ offP, SHolds (coreProgram.Rel rd) rd σ s := by
    intro s hs
    rcases isOffStmt_spec (List.all_eq_true.mp hstmts s hs) with ⟨a, rfl⟩ | ⟨b, hb', rfl⟩
    · exact hat a (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)
    · obtain ⟨g27, g28, g29⟩ := hguard b hb'
      refine ⟨by rw [g27, ← pow_zero gen]; exact gen_pow_add_isInK _ _, fun _ => ?_⟩
      simp only [List.map_cons, List.map_nil, g28, g29, e1, eB b hb']
      exact hrel b hb'
  have hcallsS : offP.filterMap (Stmt.callSF σ) = offCalls := by
    rw [← hcalls]
    refine List.filterMap_congr fun s hs => ?_
    rcases isOffStmt_spec (List.all_eq_true.mp hstmts s hs) with ⟨a, rfl⟩ | ⟨b, hb', rfl⟩ <;> rfl
  refine ⟨σ, by rw [hparams]; simp [e0], fun s _ => ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rcases isOffStmt_spec (List.all_eq_true.mp hstmts s (by assumption)) with ⟨a, rfl⟩ | ⟨b, _, rfl⟩
      <;> trivial
  · rw [hb]
    refine holdsList_straight _ _ _ _ hsh ?_
    simp [hcopy, e1, gen_pow_eq_ofK]
  · rw [halloc]; rfl
  · rw [halloc]
    simp only [offAllocs, List.map_cons, List.map_map, e1, bases, offSizes]
    simp [gen_pow_eq_ofK, eB, List.range_succ, Nat.add_assoc]
  · simp only [flatCalls, hcallsS, offCalls, List.map_map]
    refine callsMatch_map _ _ _ outs (outsOk_length _ _ _ ho) ho fun b hb' => ?_
    have hb7 := List.mem_range.mp hb'
    obtain ⟨g27, g28, g29⟩ := hguard b hb7
    refine ⟨rfl, ?_, rfl, rfl, fun _ => ?_⟩
    · simp only [Function.comp, Main.mkCall, offKid, g27, ne_eq, hne b hb7, not_false_eq_true,
        decide_true]
    · simp only [Function.comp, Main.mkCall, offKid, List.map_cons, List.map_nil, g28, g29, e1,
        eB b hb7]
  · rw [flatMap_loadsEv _ _ hnli]
    intro q hq
    obtain ⟨s, hs, hq⟩ := List.mem_filterMap.mp hq
    rcases isOffStmt_spec (List.all_eq_true.mp hstmts s hs) with ⟨a, rfl⟩ | ⟨b, _, rfl⟩
    · cases a with
      | load d p off =>
        simp only [Stmt.loadS, Option.some.injEq] at hq
        subst hq
        have ha : Atom.load d p off ∈ offAtoms := List.mem_filterMap.mpr ⟨_, hs, rfl⟩
        obtain ⟨ho8, ⟨rfl, rfl⟩ | ⟨rfl, b, hb', rfl⟩ | ⟨b, hb', rfl, rfl⟩⟩ :=
          isOffLoad_spec (List.all_eq_true.mp hloads _ ha)
        · exact ⟨b0 + off, by rw [e1, limb0_gen_pow_mul], Or.inr (by
            rw [bufL_off]
            exact regionL_of_mem List.mem_cons_self (by simp [offCells]; omega))⟩
        · exact ⟨c + off, by rw [e0, limb0_gen_pow_mul], Or.inl (hzr off ho8)⟩
        · exact ⟨b0 + 896 + 7 * b + off, by rw [eB b hb', limb0_gen_pow_mul], Or.inr (by
            rw [bufL_off]
            exact regionL_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨b, List.mem_range.mpr hb', rfl⟩)) (by simp [stepCells]; omega))⟩
      | _ => simp [Stmt.loadS] at hq
    · simp [offCallS, Stmt.loadS] at hq

end
end LeanVM.Guest.Functions.Da
