/-
  LeanVM.Guest.B1.Main.AggL0

  `aggregate_claims_loop0` complete, placed: its iterations' runs in their frames, their addresses
  stored into the absorbing table's rows.
-/

module

public import LeanVM.Guest.B1.Main.AggComplete
public import LeanVM.Guest.B1.Common.Demands
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.aggregate_claims_loop0
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Vc
import LeanVM.KernelRfl
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.Tower
import LeanVM.Core.Memory.Restrict
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.FieldBits
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.Exact.Pins
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.Exact.Free
public import LeanVM.Core.Memory.Atoms

/-!
# `aggregate_claims_loop0`, placed

Iteration `c` of `aggregate_claims_loop0`, framed at `p`, writes the run of its last permutation in its
frame (`l0Run cert p`) and stores that run's address first in row `c + 1` of the absorbing table. The
loop framed from `p`, its iterations' frames follow one another, so the table's words are
`absWords … q0 p`: row `0` names the run at `q0`, row `c + 1` the run of the iteration framed at
`p + c · fs` (`rowRun`), each then its waiting scalars' rate cells (`rowWords`).

`l0FnW` is the loop with the values its placement names pinned (`l0PinVs`), and `l0W_iff` its
condition (`L0W`, `vc`, then the kernel compares): the row's permutation, the first block
(`L0Head`), the packed blocks (`L25Blocks`), the last state's run and the next row (`L0Tail`). `l0W_complete`: on a memory holding rows `c` and `c + 1`, their runs,
the pointer tables' cells and child `c`'s words, the honest pins (`l0PinsAt`) satisfy it.

`l0_step`: iteration `c` on the rest (`Common.Demands.loop_stepDem`), its valuation the pinned body's
(`l0W_val`), its loads in the words it reads (the child's words in `Lc`'s cells, read through a
reader restricted to them); `L0From c`: the iterations from `c`, row `j > c`'s run the iteration's
`j - c - 1` frames on. `l25_completeAt`: on `m` children whose words the caller's `Lc` holds, the
loop is complete, placed, framed from any `p`, on the words `l0Lin … p` (the table, row `0`'s run,
the pointer tables, `Lc`), returning the last iteration's run.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (gen BytecodeClaim)
open LeanVM.Guest.B1.Digest LeanVM.Node
open LeanVM.Guest.B1 (CompleteAtDem)
open LeanVM.Core.Value.Keccak (stateOfCells)

@[expose] public section

/-- The frame cell of the run that the iteration of `aggregate_claims_loop0` framed at `p` writes. -/
def l0Run (cert : FnId → V → ℕ) (p : ℕ) : ℕ :=
  p + cert fn_idx% «aggregate_claims_loop0»
    (.n (val% «aggregate_claims_loop0» "s8.u48.s0.t.s0.t.s0.i0:fs_perm.s0#0"))

/-- Row `c`'s run, the loop framed from `p`: `q0` for row `0`, iteration `c - 1`'s otherwise. -/
def rowRun (fs : FnId → ℕ) (cert : FnId → V → ℕ) (q0 p c : ℕ) : ℕ :=
  if c = 0 then q0 else l0Run cert (p + (c - 1) * fs fn_idx% «aggregate_claims_loop0»)

/-- A row's words: the address `q` of its sponge's state's run, its waiting scalars' rate cells. -/
def rowWords (q : ℕ) (s : Fs) : List E := ofK (addressOfIndex q) :: rateOf s.pend

/-- The absorbing table's `m + 1` rows, the loop framed from `p`, row `0`'s run at `q0`. -/
def absWords (fs : FnId → ℕ) (cert : FnId → V → ℕ) (m q0 p : ℕ) (cs : List ChildClaims) : List E :=
  (List.range (m + 1)).flatMap fun c ↦ rowWords (rowRun fs cert q0 p c) (aggRow cs c)

/-- The pointer table of `m` claims from `base`, `24` words apart. -/
def ptrTab (m : ℕ) (base : E) : List E := (List.range m).map fun c ↦ base * gen ^ (24 * c)

/-- The words `aggregate_claims_loop0` framed at `p` reads: the absorbing table at `ab`, row `0`'s run at
`q0`, the pointer tables at `lfB`, `lcB`, the caller's `Lc`. -/
def l0Lin (fs : FnId → ℕ) (cert : FnId → V → ℕ) (m ab lfB lcB q0 : ℕ) (cf cc : E) (cs : List ChildClaims)
    (Lc : Layout) (p : ℕ) : Layout :=
  (ab, absWords fs cert m q0 p cs) :: (q0, cellsList (aggRow cs 0).state) :: (lfB, ptrTab m cf) ::
    (lcB, ptrTab m cc) :: Lc

/-- The values of an iteration of `aggregate_claims_loop0` its placement names: row `c`'s pointer and the
pointer it loads, the claims' pointers and the pointer tables' cells, the public input's two pointers,
the run's address, the guard and the next counter, the last block's two words times `y` and their top
limbs (hinted, read by no `KECCAK` of the iteration, so pinned). -/
def l0PinVs : List V :=
  [.n (val% «aggregate_claims_loop0» "s0#4"),
    .n (val% «aggregate_claims_loop0» "s1.i0:fs_perm_pending.s0#0"),
    .n (val% «aggregate_claims_loop0» "s4#5"),
    .n (val% «aggregate_claims_loop0» "s5#0"),
    .n (val% «aggregate_claims_loop0» "s6#5"),
    .n (val% «aggregate_claims_loop0» "s7#0"),
    .n (val% «aggregate_claims_loop0» "s8.u0.s1.t.s0#0"),
    .n (val% «aggregate_claims_loop0» "s8.u1.s1.t.s0#0"),
    .n (val% «aggregate_claims_loop0» "s10.i0:fs_store.s1#0"),
    .n (val% «aggregate_claims_loop0» "s13#2"),
    .n (val% «aggregate_claims_loop0» "s13#4"),
    .n (val% «aggregate_claims_loop0» "s8.u48.s2.t.s1.t.s0.t.s0.i1:fs_pack.s0.i0:top_limb.s1#1"),
    .n (val% «aggregate_claims_loop0» "s8.u48.s2.t.s1.t.s0.t.s0.i1:fs_pack.s0.i0:top_limb.s0#0"),
    .n (val% «aggregate_claims_loop0» "s8.u49.s2.t.s1.t.s0.t.s0.i1:fs_pack.s0.i0:top_limb.s1#1"),
    .n (val% «aggregate_claims_loop0» "s8.u49.s2.t.s1.t.s0.t.s0.i1:fs_pack.s0.i0:top_limb.s0#0")]

/-- `aggregate_claims_loop0` with its pinned values (`l0PinVs`) as more parameters. -/
noncomputable def l0FnW : Fn :=
  { fn% «aggregate_claims_loop0» with params := (fn% «aggregate_claims_loop0»).params ++ l0PinVs }

/-! ## The pinned body -/

/-- The words of `aggregate_claims_loop0`'s pinned values, in the order of `l0PinVs`: row `c`'s
pointer and the pointer it loads, the fresh claim's pointer and its cell in `lf`, the carried
claim's and its cell in `lc`, the public input's two pointers, the run's address, the guard, the
next counter, the last block's words times `y` and their hinted top limbs. -/
structure L0Pins where
  row : E
  q : E
  fr : E
  lfx : E
  cr : E
  lcx : E
  pi0 : E
  pi1 : E
  run : E
  grd : E
  nxt : E
  ma : E
  la : E
  mb : E
  lb : E

/-- The pins as `l0FnW`'s last arguments. -/
def L0Pins.vals (p : L0Pins) : List E :=
  [p.row, p.q, p.fr, p.lfx, p.cr, p.lcx, p.pi0, p.pi1, p.run, p.grd, p.nxt, p.ma, p.la, p.mb, p.lb]

/-- The first block, its pointers pinned: the public input's two cells (`fs_pack_cell`), the
fresh claim's first two words with their hinted top limbs (`fs_pack`), permuted over the cells
`8..11` of `S`, then `K`. -/
def L0Head (rd : Reader) (cpi x : E) (p : L0Pins) (K : KeccakState → Prop) (S : KeccakState) : Prop :=
  p.pi0 = cpi * (x * x) ∧ ∃ a, LoadHolds rd p.pi0 0 a ∧ p.pi1 = cpi * (x * x) ∧ ∃ b, LoadHolds rd p.pi1 1 b ∧
  ∃ c, LoadHolds rd p.fr 0 c ∧ ∃ lc, IsInK lc ∧ IsInK lc ∧ ∃ e, LoadHolds rd p.fr 1 e ∧ ∃ le, IsInK le ∧ IsInK le ∧
    PermFrom rd 0 ([a, word 0 1, b, word 0 1] ++ scalarRate [c, e] [lc, le] 1) (some S) K

/-- The last block's two words with their hinted top limbs, the last state's run at the pinned
address, the next row (the run's address, then the four waiting scalars' cells), the loop's next
call. -/
def L0Tail (C : CallRel) (x N ab cf lf cc lc cpi : E) (p : L0Pins) (rd : Reader) (rets : List E)
    (S : KeccakState) : Prop :=
  ∃ a, LoadHolds rd p.cr 22 a ∧ p.ma = a * word 0 1 ∧ IsInK p.la ∧ IsInK p.la ∧
  ∃ b, LoadHolds rd p.cr 23 b ∧ p.mb = b * word 0 1 ∧ IsInK p.lb ∧ IsInK p.lb ∧ IsInK p.run ∧
    (∀ k < 13, ∀ w : E, rd (p.run.limb 0 * addressOfIndex k) = some w → w = (cellsList S).getD k 0) ∧
    LoadHolds rd p.row 9 p.run ∧ LoadHolds rd p.row 10 (a + y * y * p.la) ∧
    LoadHolds rd p.row 11 (p.la + word 0 1) ∧ LoadHolds rd p.row 12 (b + y * y * p.lb) ∧
    LoadHolds rd p.row 13 (p.lb + word 0 1) ∧ LoadHolds rd p.row 14 0 ∧
    LoadHolds rd p.row 15 (word 0 1) ∧ LoadHolds rd p.row 16 0 ∧ LoadHolds rd p.row 17 (word 0 1) ∧
    p.grd = x * gen + N ∧ p.nxt = x * gen ∧ IsInK p.grd ∧
    (p.grd ≠ 0 → C fn_idx% «aggregate_claims_loop0» [p.nxt, N, ab, cf, lf, cc, lc, cpi] []) ∧ [] = rets

/-- **`aggregate_claims_loop0`'s condition, its values pinned**, its calls in `C`: row `c`'s
pointer and cells, their permutation over the capacity loaded through the pointer, the pointers
stored, the first block, eleven packed blocks (`L25Blocks`), the tail. -/
def L0W (C : CallRel) (rd : Reader) (x N ab cf lf cc lc cpi : E) (p : L0Pins) (rets : List E) : Prop :=
  p.row = ab * p9 x ∧ LoadHolds rd p.row 0 p.q ∧
  ∃ r0, LoadHolds rd p.row 1 r0 ∧ ∃ r1, LoadHolds rd p.row 2 r1 ∧ ∃ r2, LoadHolds rd p.row 3 r2 ∧
  ∃ r3, LoadHolds rd p.row 4 r3 ∧ ∃ r4, LoadHolds rd p.row 5 r4 ∧ ∃ r5, LoadHolds rd p.row 6 r5 ∧
  ∃ r6, LoadHolds rd p.row 7 r6 ∧ ∃ r7, LoadHolds rd p.row 8 r7 ∧
  PermFrom rd p.q [r0, r1, r2, r3, r4, r5, r6, r7] none fun S ↦
  p.fr = cf * p24 x ∧ p.lfx = lf * x ∧ LoadHolds rd p.lfx 0 p.fr ∧
  p.cr = cc * p24 x ∧ p.lcx = lc * x ∧ LoadHolds rd p.lcx 0 p.cr ∧
  L0Head rd cpi x p (L25Blocks rd (srcOf p.pi0 p.fr p.cr) (L0Tail C x N ab cf lf cc lc cpi p rd rets) 1 11) S

/-- **`aggregate_claims_loop0`'s body, its values pinned, is its condition.** -/
theorem l0W_iff (C : CallRel) (rd : Reader) (x N ab cf lf cc lc cpi : E) (p : L0Pins) (rets : List E) :
    l0FnW.Sem C rd ([x, N, ab, cf, lf, cc, lc, cpi] ++ p.vals) rets ↔ L0W C rd x N ab cf lf cc lc cpi p rets := by
  simp only [L0Pins.vals, List.cons_append, List.nil_append]
  unfold l0FnW l0PinVs
  vc [B1.word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

/-- **A valuation of the pinned body**: the parameters, the body, the pins. -/
theorem l0W_val {C : CallRel} {rd : Reader} {args : List E} {p : L0Pins} {rets : List E}
    (h : l0FnW.Sem C rd (args ++ p.vals) rets) :
    ∃ σ : Val, (fn% «aggregate_claims_loop0»).params.map σ = args ∧ l0PinVs.map σ = p.vals ∧
      Stmt.HoldsList C rd σ (fn% «aggregate_claims_loop0»).body False (· = rets) := by
  obtain ⟨σ, hp, hh⟩ := h
  have hl : ((fn% «aggregate_claims_loop0»).params.map σ).length = args.length := by
    have := congrArg List.length hp
    simp only [l0FnW, List.map_append, List.length_append, L0Pins.vals, l0PinVs, List.length_map,
      List.length_cons, List.length_nil] at this
    simpa using by omega
  simp only [l0FnW, List.map_append] at hp
  obtain ⟨h1, h2⟩ := List.append_inj hp hl
  exact ⟨σ, h1, h2, hh⟩

/-! ## The honest words -/

/-- The honest pins of iteration `c` of `m`: the absorbing table at `ab`, the pointer tables at
`lfB`, `lcB`, row `c`'s run at `qc`, this iteration's at `qn`, the last block's words `a`, `b`. -/
def l0PinsAt (cpi cf cc : E) (m ab lfB lcB qc qn c : ℕ) (a b : E) : L0Pins where
  row := gen ^ (ab + 9 * c)
  q := gen ^ qc
  fr := cf * gen ^ (24 * c)
  lfx := gen ^ (lfB + c)
  cr := cc * gen ^ (24 * c)
  lcx := gen ^ (lcB + c)
  pi0 := cpi * gen ^ (2 * c)
  pi1 := cpi * gen ^ (2 * c)
  run := gen ^ qn
  grd := gen ^ (c + 1) + gen ^ m
  nxt := gen ^ (c + 1)
  ma := a * word 0 1
  la := ofK (a.limb 2)
  mb := b * word 0 1
  lb := ofK (b.limb 2)

/-- **The pinned first block from the unpinned one**, on pins equal to the pointers. -/
theorem l0Head_of {rd : Reader} {cpi cf cc x : E} {p : L0Pins} {K : KeccakState → Prop} {S : KeccakState}
    (h0 : p.pi0 = cpi * (x * x)) (h1 : p.pi1 = cpi * (x * x)) (hf : p.fr = cf * p24 x)
    (hc : p.cr = cc * p24 x) (h : L25Head rd cpi cf x (L25Blocks rd (l25Src cpi cf cc x) K 1 11) S) :
    L0Head rd cpi x p (L25Blocks rd (srcOf p.pi0 p.fr p.cr) K 1 11) S := by
  unfold L0Head
  rw [h0, h1, hf, hc]
  obtain ⟨a, ha, b, hb, rest⟩ := h
  exact ⟨rfl, a, ha, rfl, b, hb, rest⟩

/-- **An iteration's honest words satisfy its pinned condition**: on a memory holding row `c` and
row `c + 1` of the absorbing table (their runs at `qc`, `qn`), the runs' cells, the pointer tables'
cells and child `c`'s words, its calls unconstrained. -/
theorem l0W_complete {rd : Reader} {cs : List ChildClaims} {c m : ℕ} (hc : c < cs.length)
    {cpi cf cc : E} {ab lfB lcB qc qn : ℕ}
    (hw : ChildWordsAt rd cpi cf cc c cs[c]) (hp4 : (aggRow cs c).pend.length = 4)
    (hr0 : ReadsAt rd (gen ^ (ab + 9 * c)) (rowWords qc (aggRow cs c)))
    (hr1 : ReadsAt rd (gen ^ (ab + 9 * c) * gen ^ 9) (rowWords qn (aggRow cs (c + 1))))
    (hqc : ReadsAt rd (gen ^ qc) (cellsList (aggRow cs c).state))
    (hqn : ReadsAt rd (gen ^ qn) (cellsList (aggRow cs (c + 1)).state))
    (hlf : LoadHolds rd (gen ^ (lfB + c)) 0 (cf * gen ^ (24 * c)))
    (hlc : LoadHolds rd (gen ^ (lcB + c)) 0 (cc * gen ^ (24 * c))) {a b : E}
    (ha : LoadHolds rd (cc * gen ^ (24 * c)) 22 a) (hb : LoadHolds rd (cc * gen ^ (24 * c)) 23 b) :
    L0W (fun _ _ _ ↦ True) rd (gen ^ c) (gen ^ m) (gen ^ ab) cf (gen ^ lfB) cc (gen ^ lcB) cpi
      (l0PinsAt cpi cf cc m ab lfB lcB qc qn c a b) [] := by
  obtain ⟨h1, h2, hp0, hp1, hf, hcr⟩ := hw
  have b23 : bytecodeVars = 23 := rfl
  rw [b23] at h1 h2
  have hfl : (BytecodeClaim.toWords cs[c].freshClaim).length = 24 := by simp [BytecodeClaim.toWords, h1]
  have hcl : cs[c].carriedClaim.toWords.length = 24 := by simp [BytecodeClaim.toWords, h2]
  have hx24 : p24 (gen ^ c) = gen ^ (24 * c) := by rw [p24_eq, ← pow_mul, Nat.mul_comm]
  have hx2 : gen ^ c * gen ^ c = gen ^ (2 * c) := by rw [← pow_add, ← two_mul]
  have hx9 : gen ^ (ab + 9 * c) = gen ^ ab * p9 (gen ^ c) := by
    rw [p9_eq, ← pow_mul, ← pow_add, Nat.mul_comm c 9]
  -- the child's words at their sources
  have hs : ∀ w, w < 48 → ∃ v, LoadHolds rd (l25Src cpi cf cc (gen ^ c) w).1
      (l25Src cpi cf cc (gen ^ c) w).2 v := by
    intro w hw48
    unfold l25Src srcOf
    split_ifs with ha hb
    · rw [hx2]
      rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
      · exact ⟨_, (loadHolds_mul_gen_pow rd cpi (2 * c) 0 _).mpr hp0⟩
      · exact ⟨_, (loadHolds_mul_gen_pow rd cpi (2 * c) 1 _).mpr hp1⟩
    · rw [hx24]; exact ⟨_, hf (w - 2) (by rw [hfl]; omega)⟩
    · rw [hx24]; exact ⟨_, hcr (w - 26) (by rw [hcl]; omega)⟩
  have hpi : ∀ w < 2, ∀ v, LoadHolds rd (cpi * (gen ^ c * gen ^ c)) w v → v.limb 2 = 0 := by
    intro w hw2 v hv
    rw [hx2, loadHolds_mul_gen_pow] at hv
    rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
    · rw [loadHolds_unique hv hp0]; rfl
    · rw [loadHolds_unique hv hp1]; rfl
  rw [← hx24] at ha hb
  -- row `c` and its permutation
  set st := aggRow cs c with hst
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hr⟩ : ∃ r0 r1 r2 r3 r4 r5 r6 r7,
      rateOf st.pend = [r0, r1, r2, r3, r4, r5, r6, r7] := by
    have hrl : (rateOf st.pend).length = 8 := by simp [rateOf]
    match rateOf st.pend, hrl with
    | [r0, r1, r2, r3, r4, r5, r6, r7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  have hz := rateOf_limb2 st.pend
  rw [hr] at hz
  have R0 : ReadsAt rd (gen ^ (ab + 9 * c)) (ofK (addressOfIndex qc) :: [r0, r1, r2, r3, r4, r5, r6, r7]) := by
    rw [← hr]; exact hr0
  have hperm : keccakF1600 (stateOfCells (cellsOf ([r0, r1, r2, r3, r4, r5, r6, r7] ++ capOf st.state)) false) =
      st.perm := by
    rw [← hr]; exact permOf_carried st.state st.pend
  -- row `c + 1`: the chain of the child's blocks, its last two words and two zeros waiting
  have hnext : aggRow cs (c + 1) = ⟨blkChain dsObserve ((List.range' 0 12).map
      (l25Blk rd cpi cf cc (gen ^ c))) st.perm, [a, b, 0, 0].map (·, dsObserve)⟩ := by
    have hlast : [l25Word rd cpi cf cc (gen ^ c) 48, l25Word rd cpi cf cc (gen ^ c) 49, 0, 0] = [a, b, 0, 0] := by
      rw [show l25Word rd cpi cf cc (gen ^ c) 48 = memAt rd (cc * p24 (gen ^ c)) 22 from rfl,
        show l25Word rd cpi cf cc (gen ^ c) 49 = memAt rd (cc * p24 (gen ^ c)) 23 from rfl,
        memAt_of_load ha, memAt_of_load hb]
    rw [aggRow_succ hc ⟨h1, h2, hp0, hp1, hf, hcr⟩, l25Words_eq, hlast,
      absorb_blocks rfl dsObserve hp4 (fun bl hbl ↦ by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hbl
        simp [l25Blk])]
  have hrr : rateOf ([a, b, 0, 0].map (·, dsObserve)) =
      [a + y * y * ofK (a.limb 2), ofK (a.limb 2) + word 0 1, b + y * y * ofK (b.limb 2),
        ofK (b.limb 2) + word 0 1, 0, word 0 1, 0, word 0 1] := by
    obtain ⟨-, za, za'⟩ := fsPack_honest a 1
    obtain ⟨-, zb, zb'⟩ := fsPack_honest b 1
    refine (tail_cells (ofK_isInK _) (ofK_isInK _) ?_).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [za, za', zb, zb', limb_zero 2, rfl, limb_zero 2, rfl]
  have R1 : ReadsAt rd (gen ^ (ab + 9 * c) * gen ^ 9) (ofK (addressOfIndex qn) ::
      [a + y * y * ofK (a.limb 2), ofK (a.limb 2) + word 0 1, b + y * y * ofK (b.limb 2),
        ofK (b.limb 2) + word 0 1, 0, word 0 1, 0, word 0 1]) := by
    rw [← hrr]
    have e : (aggRow cs (c + 1)).pend = [a, b, 0, 0].map (·, dsObserve) := by rw [hnext]
    rw [← e]; exact hr1
  have L1 : ∀ k (hk : k < 9), LoadHolds rd (gen ^ (ab + 9 * c)) (9 + k)
      ((ofK (addressOfIndex qn) :: [a + y * y * ofK (a.limb 2), ofK (a.limb 2) + word 0 1,
        b + y * y * ofK (b.limb 2), ofK (b.limb 2) + word 0 1, 0, word 0 1, 0, word 0 1])[k]'(by simpa using hk)) :=
    fun k hk => (loadHolds_mul_gen_pow rd _ 9 k _).mp (R1 k (by simpa using hk))
  have hS : (aggRow cs (c + 1)).state =
      blkChain dsObserve ((List.range' 0 12).map (l25Blk rd cpi cf cc (gen ^ c))) st.perm := by rw [hnext]
  rw [hS] at hqn
  -- the tail
  have hK : L0Tail (fun _ _ _ ↦ True) (gen ^ c) (gen ^ m) (gen ^ ab) cf (gen ^ lfB) cc (gen ^ lcB) cpi
      (l0PinsAt cpi cf cc m ab lfB lcB qc qn c a b) rd []
      (blkChain dsObserve ((List.range' 0 12).map (l25Blk rd cpi cf cc (gen ^ c))) st.perm) := by
    dsimp only [L0Tail, l0PinsAt]
    rw [hx24] at ha hb
    refine ⟨a, ha, rfl, ofK_isInK _, ofK_isInK _, b, hb, rfl, ofK_isInK _,
      ofK_isInK _, gen_pow_isInK _, cells_of_reads hqn, ?_, L1 1 (by omega), L1 2 (by omega),
      L1 3 (by omega), L1 4 (by omega), L1 5 (by omega), L1 6 (by omega), L1 7 (by omega),
      L1 8 (by omega), by rw [pow_succ], by rw [pow_succ], by rw [pow_succ]; exact isInK_step c m,
      fun _ => trivial, rfl⟩
    rw [gen_pow_eq_ofK qn]
    exact L1 0 (by omega)
  have hH := l25Head_complete (cc := cc) hs hpi hK
  dsimp only [L0W, l0PinsAt]
  refine ⟨hx9, by rw [gen_pow_eq_ofK qc]; exact R0 0 (by simp), r0, R0 1 (by simp), r1, R0 2 (by simp),
    r2, R0 3 (by simp), r3, R0 4 (by simp), r4, R0 5 (by simp), r5, R0 6 (by simp), r6, R0 7 (by simp),
    r7, R0 8 (by simp), permFrom_of_reads hqc hz ?_⟩
  rw [hperm]
  refine ⟨by rw [hx24], pow_add _ _ _, hlf, by rw [hx24], pow_add _ _ _, hlc, ?_⟩
  exact l0Head_of (by rw [hx2]) (by rw [hx2]) (by rw [hx24]) (by rw [hx24]) hH

/-! ## The body's shape -/

theorem find_l0 : coreProgram.find? fn_idx% «aggregate_claims_loop0» = some fn% «aggregate_claims_loop0» :=
  find% «aggregate_claims_loop0»

theorem l0_loop : coreProgram.loop fn_idx% «aggregate_claims_loop0» = true := by
  rw [Program.loop_of_find? find_l0]; decide +kernel

/-- A pinned value of `aggregate_claims_loop0`, by its place in `l0PinVs`. -/
def l0V (i : ℕ) : V := l0PinVs.getD i default

/-- `aggregate_claims_loop0`'s body before its tail call. -/
noncomputable def l0P : List Stmt := (fn% «aggregate_claims_loop0»).body.dropLast.dropLast

/-- The thirteen values of the last permutation's run. -/
def l0Cells : List V :=
  .n (val% «aggregate_claims_loop0» "s8.u48.s0.t.s0.t.s0.i0:fs_perm.s0#0") ::
    (List.range 12).map fun k ↦
      .n ((val% «aggregate_claims_loop0» "s8.u48.s0.t.s0.t.s0.i0:fs_perm.s0#0") + 1 + k)

theorem l0_last : (fn% «aggregate_claims_loop0»).body.getLast? = some (.ret []) := by kernel_rfl

theorem l0_call : (fn% «aggregate_claims_loop0»).body.dropLast.getLast? =
    some (.callIf (l0V 9) fn_idx% «aggregate_claims_loop0»
      (l0V 10 :: (fn% «aggregate_claims_loop0»).params.tail)) := by
  kernel_rfl

theorem l0_shape : (fn% «aggregate_claims_loop0»).body =
    l0P ++ [.callIf (l0V 9) fn_idx% «aggregate_claims_loop0» (l0V 10 :: (fn% «aggregate_claims_loop0»).params.tail),
      .ret []] := by
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp l0_last
  have h2 := l0_call
  rw [hl, List.dropLast_concat] at h2
  obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp h2
  rw [l0P, hl, List.dropLast_concat, hl', List.dropLast_concat, List.append_assoc]
  rfl

theorem l0P_straight : l0P.all Stmt.straight = true := by decide +kernel

theorem l0P_flat : l0P.all Core.Stmt.flat = true := by decide +kernel

theorem l0P_noLoadIte : l0P.all B1.noLoadIte = true := by decide +kernel

theorem l0P_allocs : l0P.filterMap Stmt.allocSz = [] := by decide +kernel

theorem l0P_addrs : l0P.filterMap Stmt.addrS =
    [(l0V 8, .n (val% «aggregate_claims_loop0» "s8.u48.s0.t.s0.t.s0.i0:fs_perm.s0#0"))] := by
  decide +kernel

theorem l0P_calls : l0P.filterMap Stmt.callS = [] := by decide +kernel

theorem l0_run :
    Atom.frameAddr (l0V 8) l0Cells ∈ blockAtoms (fn% «aggregate_claims_loop0»).body := by
  decide +kernel

theorem l0P_run : l0P[541]? = some (.atom (.frameAddr (l0V 8) l0Cells)) := by kernel_rfl

/-- The loads `aggregate_claims_loop0` may make (pointer, first offset, bound): rows `c` and `c + 1`,
row `c`'s run's capacity, the child's fresh claim and its pointer's cell, its carried claim and its
pointer's cell, its public input's two cells. -/
def l0LoadPtrs : List (V × ℕ × ℕ) :=
  [(l0V 0, 0, 18), (l0V 1, 8, 13), (l0V 2, 0, 24), (l0V 3, 0, 1), (l0V 4, 0, 24), (l0V 5, 0, 1), (l0V 6, 0, 1),
    (l0V 7, 1, 2)]

/-- A load's pointer and offset are among `l0LoadPtrs`'. -/
def l0LoadOk (q : V × ℕ) : Bool :=
  l0LoadPtrs.any fun e ↦ q.1 == e.1 && decide (e.2.1 ≤ q.2) && decide (q.2 < e.2.2)

theorem l0P_loads : (l0P.filterMap Stmt.loadS).all l0LoadOk = true := by decide +kernel

theorem callSF_straight (σ : Val) : ∀ {pre : List Stmt}, pre.all Stmt.straight = true →
    pre.filterMap (Stmt.callSF σ) = pre.filterMap Stmt.callS
  | [], _ => rfl
  | s :: pre, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.filterMap_cons, List.filterMap_cons, callSF_straight σ h.2]
    have h1 := h.1
    cases s <;> first | rfl | simp [Stmt.straight] at h1

theorem dispOk_straight (σ : Val) {s : Stmt} (h : Stmt.straight s = true) : DispOk σ s := by
  cases s <;> trivial

/-! ## The loop, placed -/

/-- The words iteration `c` of `aggregate_claims_loop0` reads, row `j`'s run at `r j`: the absorbing
table at `ab`, row `c`'s run, the pointer tables at `lfB`, `lcB`, the caller's `Lc`. -/
def l0LinR (m ab lfB lcB : ℕ) (cf cc : E) (cs : List ChildClaims) (Lc : Layout) (r : ℕ → ℕ) (c : ℕ) :
    Layout :=
  (ab, (List.range (m + 1)).flatMap fun j ↦ rowWords (r j) (aggRow cs j)) :: (r c, cellsList (aggRow cs c).state) ::
    (lfB, ptrTab m cf) :: (lcB, ptrTab m cc) :: Lc

/-- Iteration `c`'s arguments. -/
def l0Args (m ab lfB lcB : ℕ) (cf cc cpi : E) (c : ℕ) : List E :=
  [gen ^ c, gen ^ m, gen ^ ab, cf, gen ^ lfB, cc, gen ^ lcB, cpi]

/-- The iterations from `c` framed from `fp` return nothing, demand nothing and return the run of
the last, `m - c - 1` frames after `fp`. -/
def l0Out (fs : FnId → ℕ) (cert : FnId → V → ℕ) (m : ℕ) (cs : List ChildClaims) (c fp : ℕ) (rets : List E)
    (Lout Ldem : Layout) : Prop :=
  rets = [] ∧ Ldem = [] ∧
    Lout = [(l0Run cert (fp + (m - c - 1) * fs fn_idx% «aggregate_claims_loop0»), cellsList (aggRow cs m).state)]

/-- The iterations from `c`'s frames and the tail of the call not entered. -/
def l0B (fs : FnId → ℕ) (m c : ℕ) : ℕ :=
  (m - c) * fs fn_idx% «aggregate_claims_loop0» + fs (tailKey fn_idx% «aggregate_claims_loop0»)

/-- Row `j`'s run, from the rows `r` of iteration `c` framed at `fp`, for the iterations after it
framed from `fp'`. -/
def l0RN (fs : FnId → ℕ) (cert : FnId → V → ℕ) (r : ℕ → ℕ) (c fp fp' j : ℕ) : ℕ :=
  if j ≤ c + 1 then (if j = c + 1 then l0Run cert fp else r j)
  else l0Run cert (fp' + (j - (c + 1) - 1) * fs fn_idx% «aggregate_claims_loop0»)

/-- **The iterations of `aggregate_claims_loop0` from `c` on, complete, placed**: framed from any
`fp`, row `j > c`'s run that of the iteration `j - c - 1` frames after `fp`. -/
def L0From (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ m : ℕ) (cs : List ChildClaims) (cpi cf cc : E)
    (Lc : Layout) (ab lfB lcB c : ℕ) : Prop :=
  ∀ r : ℕ → ℕ → ℕ,
    (∀ fp j, c < j → r fp j = l0Run cert (fp + (j - c - 1) * fs fn_idx% «aggregate_claims_loop0»)) →
    CompleteAtLRDem fs cert κ fn_idx% «aggregate_claims_loop0» (fun fp ↦ l0LinR m ab lfB lcB cf cc cs Lc (r fp) c)
      (l0Args m ab lfB lcB cf cc cpi c) (l0Out fs cert m cs c) (fun rd t ↦ t.Every (ExactAt coreProgram rd))
      (l0B fs m c) (· ≤ l0B fs m c)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The last block's two `fs_pack` top-limb hints: their cells are stored in the next row, read by no
`KECCAK` of the iteration, so `pinsAll` does not pin them. -/
def l0Sites : List Atom := [.hint (.limbs (l0V 11) [l0V 12]), .hint (.limbs (l0V 13) [l0V 14])]

/-- `aggregate_claims_loop0`'s computed hints pass `pinsAll`, but `l0Sites`. -/
theorem l0_pinned : Stmt.blockPinOk (fun a => isComputed a && !decide (a ∈ l0Sites)) pinsAll []
    (fn% «aggregate_claims_loop0»).body = true := by
  decide +kernel

/-- The valuation holds `l0Sites` exact: each top limb the low limb of its word times `y`. -/
def l0Q (σ : Val) : Prop :=
  σ (l0V 12) = ofK ((σ (l0V 11)).limb 0) ∧ σ (l0V 14) = ofK ((σ (l0V 13)).limb 0)

/-- **A valid node of `aggregate_claims_loop0` is exact at every node** at a valuation holding `l0Sites`
exact (`l0Q`), its tail call's tree exact at every node. -/
theorem l0_every {rd : Reader} {σ : Val} {ks : List Memory.Tree} {args rets : List E}
    {Ts : List (Memory.Tree → Prop)}
    (hv : (Memory.Tree.node fn_idx% «aggregate_claims_loop0» σ [] ks).Valid coreProgram rd args rets) (hQ : l0Q σ)
    (hT : ∀ T ∈ Ts, ∀ t, T t → t.Every (ExactAt coreProgram rd))
    (hk : ∀ es vs', walk σ (fn% «aggregate_claims_loop0»).body = .ret es vs' → KidsT (calls es) Ts ks ∧
      (calls es).length ≤ Ts.length) :
    (Memory.Tree.node fn_idx% «aggregate_claims_loop0» σ [] ks).Every (ExactAt coreProgram rd) := by
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, hkv⟩ := hv
  rw [find_l0, Option.some.injEq] at hf
  subst hf
  obtain ⟨hkt, hl⟩ := hk es vs hw
  refine Tree.every_node.mpr ⟨exactAt_of_walk find_l0 hw (exact_of_pins_sites l0_pinned hw hes fun a ha _ => ?_),
    everyKids_of_kidsT hkv hl hkt fun c T hc _ t _ _ hTt => hT T (List.of_mem_zip hc).2 t hTt⟩
  simp only [l0Sites, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · show [σ (l0V 12)] = [ofK ((σ (l0V 11)).limb 0)]
    rw [hQ.1]
  · show [σ (l0V 14)] = [ofK ((σ (l0V 13)).limb 0)]
    rw [hQ.2]

theorem lrDem_B {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Layout → Prop} {T : Reader → Tree → Prop} {B B' : ℕ}
    {Bd : ℕ → Prop}
    (h : CompleteAtLRDem fs cert κ f Lin args Out T B Bd) (hB : B = B') :
    CompleteAtLRDem fs cert κ f Lin args Out T B' Bd := by
  subst hB
  exact h

theorem limb0_gen (b k : ℕ) : (gen ^ b).limb 0 * addressOfIndex k = addressOfIndex (b + k) := by
  rw [gen_pow_eq_ofK, addr_ofK]

theorem rowWords_length (q : ℕ) (s : Fs) : (rowWords q s).length = 9 := by simp [rowWords, rateOf]

theorem l0Table_length (m : ℕ) (r : ℕ → ℕ) (cs : List ChildClaims) :
    ((List.range (m + 1)).flatMap fun j ↦ rowWords (r j) (aggRow cs j)).length = 9 * (m + 1) := by
  simp [rowWords, List.length_flatMap, rateOf, Nat.mul_comm]

/-- **One iteration on the rest**: iteration `c`'s frame at `fp`, its run's address stored into row
`c + 1`, the rest (`htail`) framed after it (`loop_stepDem`). -/
theorem l0_step (hrf : LeanVM.Guest.Lift.RunsFit fs cert) (κ : ℕ) {m : ℕ} (hm : m < 2 ^ 64 - 1)
    {cs : List ChildClaims} (hcl : cs.length = m) {cpi cf cc : E} {Lc : Layout}
    (hcw : ∀ rd, MemL rd Lc → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c])
    (ab lfB lcB : ℕ) {c : ℕ} (hc : c < m)
    (htail : c + 1 < m → L0From fs cert κ m cs cpi cf cc Lc ab lfB lcB (c + 1)) :
    L0From fs cert κ m cs cpi cf cc Lc ab lfB lcB c := by
  intro r hr
  have hfit := hrf _ _ find_l0 (l0V 8) _ _ l0_run
  simp only [List.length_map, List.length_range] at hfit
  have hl13 : ∀ S : KeccakState, (cellsList S).length = 13 := fun _ ↦ rfl
  -- the frame: the run of iteration `c`, returned on the last iteration
  have hRL : ∀ fp, (if c + 1 < m then [] else [(l0Run cert fp, cellsList (aggRow cs (c + 1)).state)]) ++
      (if c + 1 < m then [(l0Run cert fp, cellsList (aggRow cs (c + 1)).state)] else []) =
      [(l0Run cert fp, cellsList (aggRow cs (c + 1)).state)] := fun fp ↦ by
    split_ifs <;> simp
  have hr1 : ∀ fp, r fp (c + 1) = l0Run cert fp := fun fp ↦ by
    rw [hr fp (c + 1) (by omega), show c + 1 - c - 1 = 0 by omega, Nat.zero_mul, Nat.add_zero]
  have hRN : ∀ fp, l0RN fs cert (r fp) c fp (fp + fs fn_idx% «aggregate_claims_loop0») = r fp :=
      fun fp ↦ funext fun j ↦ by
    unfold l0RN
    split_ifs with h1 h2
    · subst h2; rw [hr1]
    · rfl
    · rw [hr fp j (by omega)]
      congr 1
      obtain ⟨d, hd1, hd2⟩ : ∃ d, j - c - 1 = d + 1 ∧ j - (c + 1) - 1 = d := ⟨j - c - 2, by omega, by omega⟩
      rw [hd1, hd2, Nat.succ_mul]
      omega
  have hB : fs fn_idx% «aggregate_claims_loop0» +
      (if decide (c + 1 < m) = true then l0B fs m (c + 1) else fs (tailKey fn_idx% «aggregate_claims_loop0»)) =
      l0B fs m c := by
    unfold l0B
    by_cases h : c + 1 < m
    · rw [ite_eq_left (decide_eq_true h)]
      obtain ⟨d, hd1, hd2⟩ : ∃ d, m - c = d + 1 ∧ m - (c + 1) = d := ⟨m - (c + 1), by omega, rfl⟩
      rw [hd1, hd2, Nat.succ_mul]
      omega
    · rw [ite_eq_right (by simpa using h), show m - c = 1 by omega, Nat.one_mul]
  refine lrDem_B ((loop_stepDemK (fs := fs) (cert := cert) find_l0 l0_loop κ
    (fun fp ↦ l0LinR m ab lfB lcB cf cc cs Lc (r fp) c) (l0Args m ab lfB lcB cf cc cpi c) l0_shape l0P_flat
    l0P_noLoadIte (fun fp _ ↦ if c + 1 < m then [] else [(l0Run cert fp, cellsList (aggRow cs (c + 1)).state)])
    (fun fp _ ↦ if c + 1 < m then [(l0Run cert fp, cellsList (aggRow cs (c + 1)).state)] else []) ?_ ?_
    (fun _ ↦ []) [] 0 (fun rd t ↦ t.Every (ExactAt coreProgram rd)) (fun _ ↦ trivial) (fun _ ↦ le_rfl)
    (decide (c + 1 < m))
    (fun _ _ _ _ ↦ l0Args m ab lfB lcB cf cc cpi (c + 1))
    (fun fp _ _ _ fp' ↦ l0LinR m ab lfB lcB cf cc cs Lc (l0RN fs cert (r fp) c fp fp') (c + 1))
    (l0Out fs cert m cs (c + 1)) (fun _ _ _ _ h ↦ h.1) (l0B fs m (c + 1)) (· ≤ l0B fs m (c + 1))
    (fun h fp _ _ _ ↦ htail (of_decide_eq_true h) _ fun fp' j hj ↦ by
      simp only [l0RN, show ¬ j ≤ c + 1 by omega, ↓reduceIte])
    (· ≤ l0B fs m c) ?_ (fun _ _ _ _ _ ↦ []) (fun _ _ _ _ _ ↦ []) (l0Out fs cert m cs c)
    (fun _ _ _ σ ↦ l0Q σ) ?_).monoV fun rd _ _ hv ⟨_, _, _, _, hQ, ht, hk⟩ ↦ by
      subst ht
      exact l0_every (rd := rd) hv hQ (fun T hT t h ↦ by simp at hT; subst hT; exact h) hk) hB
  · -- the frame
    intro fp _ q hq
    rw [hRL fp, List.mem_singleton] at hq
    subst hq
    refine ⟨by unfold l0Run; omega, ?_⟩
    rw [hl13]; unfold l0Run; omega
  · intro fp _
    rw [hRL fp]
    exact List.pairwise_singleton _ _
  · -- the bound
    intro x h1 h2 y hy
    obtain rfl : y = 0 := by omega
    unfold l0B at h1 ⊢
    by_cases h : c + 1 < m
    · have := h1 (decide_eq_true h)
      obtain ⟨d, hd1, hd2⟩ : ∃ d, m - c = d + 1 ∧ m - (c + 1) = d := ⟨m - (c + 1), by omega, rfl⟩
      rw [hd2] at this
      rw [hd1, Nat.succ_mul]
      omega
    · rw [h2 (by simpa using h), show m - c = 1 by omega, Nat.one_mul]
      omega
  · -- the iteration
    intro fp fps outs dems rest hfl hdl ho hrest
    obtain rfl : fps = [] := List.eq_nil_of_length_eq_zero hfl
    obtain rfl : dems = [] := List.eq_nil_of_length_eq_zero hdl
    obtain rfl : outs = [] := by
      rcases outs with _ | ⟨o, os⟩
      · rfl
      · exact absurd ho (by simp [atAllD, OutsOk])
    refine ⟨⟨rfl, rfl, ?_⟩, fun rd hlow hFr hLin _ _ _ ↦ ?_⟩
    · -- the returned run
      by_cases h : c + 1 < m
      · obtain ⟨r', -, -, hL⟩ := hrest (decide_eq_true h)
        rw [ite_eq_left h, ite_eq_left (decide_eq_true h), List.nil_append, hL]
        obtain ⟨d, hd1, hd2⟩ : ∃ d, m - c - 1 = d + 1 ∧ m - (c + 1) - 1 = d :=
          ⟨m - c - 2, by omega, by omega⟩
        rw [hd1, hd2, Nat.succ_mul, Nat.add_assoc, Nat.add_comm (fs _) (d * _)]
      · rw [ite_eq_right h, ite_eq_right (by simpa using h), List.append_nil, show m - c - 1 = 0 by omega,
          Nat.zero_mul,
          show c + 1 = m by omega]
        rfl
    -- the memory
    beta_reduce at hFr hLin
    rw [hRL fp] at hFr
    have hqn : ReadsAt rd (gen ^ l0Run cert fp) (cellsList (aggRow cs (c + 1)).state) := by
      rw [gen_pow_eq_ofK]; exact hFr _ (List.mem_singleton_self _)
    have m0 := @List.mem_cons_self
    have mc := @List.mem_cons_of_mem
    have hT : ReadsAt rd (gen ^ ab) ((List.range (m + 1)).flatMap fun j ↦ rowWords (r fp j) (aggRow cs j)) := by
      rw [gen_pow_eq_ofK]; exact hLin _ (m0 ..)
    have hQc : ReadsAt rd (gen ^ r fp c) (cellsList (aggRow cs c).state) := by
      rw [gen_pow_eq_ofK]; exact hLin _ (mc _ (m0 ..))
    have hF : ReadsAt rd (gen ^ lfB) (ptrTab m cf) := by
      rw [gen_pow_eq_ofK]; exact hLin _ (mc _ (mc _ (m0 ..)))
    have hC : ReadsAt rd (gen ^ lcB) (ptrTab m cc) := by
      rw [gen_pow_eq_ofK]; exact hLin _ (mc _ (mc _ (mc _ (m0 ..))))
    have hLc : MemL rd Lc := fun q hq ↦ hLin q (mc _ (mc _ (mc _ (mc _ hq))))
    have hrow : ∀ j ≤ m, ReadsAt rd (gen ^ (ab + 9 * j)) (rowWords (r fp j) (aggRow cs j)) := fun j hj ↦ by
      have := readsAt_flatMap_of (List.range (m + 1)) (w := 9) (fun j _ ↦ rowWords_length _ _) hT j (by simp; omega)
      simp only [List.getElem_range] at this
      rwa [pow_add]
    have hr0 := hrow c hc.le
    have hr1' : ReadsAt rd (gen ^ (ab + 9 * c) * gen ^ 9) (rowWords (l0Run cert fp) (aggRow cs (c + 1))) := by
      rw [← pow_add, show ab + 9 * c + 9 = ab + 9 * (c + 1) by ring, ← hr1]
      exact hrow (c + 1) hc
    have hptr : ∀ {base : E} {b : ℕ}, ReadsAt rd (gen ^ b) (ptrTab m base) →
        LoadHolds rd (gen ^ (b + c)) 0 (base * gen ^ (24 * c)) := fun h ↦ by
      have := h c (by simp [ptrTab]; omega)
      simp only [ptrTab, List.getElem_map, List.getElem_range] at this
      rw [pow_add, loadHolds_mul_gen_pow]
      exact this
    have hw := hcw rd hLc c (by omega)
    have hp4 := aggRow_pend (hcw rd hLc) c (by omega)
    have hcw24 : (cs[c]'(by omega)).carriedClaim.toWords.length = 24 := by
      simp [BytecodeClaim.toWords, hw.2.1]
    have ha := hw.2.2.2.2.2 22 (by rw [hcw24]; omega)
    have hb := hw.2.2.2.2.2 23 (by rw [hcw24]; omega)
    have hW := l0W_complete (m := m) (by omega : c < cs.length) hw hp4 hr0 hr1' hQc hqn (hptr hF) (hptr hC) ha hb
    obtain ⟨σ, hp, hpins, hh⟩ := l0W_val ((l0W_iff _ rd _ _ _ _ _ _ _ _ _ _).mpr hW)
    have v : ∀ i (hi : i < 15), σ (l0V i) =
        (l0PinsAt cpi cf cc m ab lfB lcB (r fp c) (l0Run cert fp) c _ _).vals.getD i 0 := fun i hi ↦ by
      have hl : i < l0PinVs.length := by simpa [l0PinVs] using hi
      rw [← hpins, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, l0V,
        List.getD_eq_getElem _ _ hl]
    -- the child's words, read from `Lc`'s cells
    set R := restrict rd (RegionL Lc)
    have hRm : MemL R Lc := fun q hq k hk ↦
      loadHolds_restrict (hLc q hq k hk) ⟨q.1 + k, addr_ofK _ _, q, hq, by omega, by omega⟩
    have hwR := hcw R hRm c (by omega)
    have sup : ∀ {p : E} {k : ℕ} {x : E}, LoadHolds R p k x →
        ∃ i, p.limb 0 * addressOfIndex k = addressOfIndex i ∧
        RegionL (l0LinR m ab lfB lcB cf cc cs Lc (r fp) c) i := fun h ↦ by
      obtain ⟨i, hi, q, hq, h1, h2⟩ := restrict_supp h.2
      exact ⟨i, hi, q, mc _ (mc _ (mc _ (mc _ hq))), h1, h2⟩
    have b23 : bytecodeVars = 23 := rfl
    have hfl : (BytecodeClaim.toWords cs[c].freshClaim).length = 24 := by
      simp [BytecodeClaim.toWords, hwR.1, b23]
    have hcl' : (BytecodeClaim.toWords cs[c].carriedClaim).length = 24 := by
      simp [BytecodeClaim.toWords, hwR.2.1, b23]
    have hTl := l0Table_length m (r fp) cs
    refine ⟨fun q hq ↦ by simp [Kid.lins, atAllD] at hq, ?_, trivial, ?_, σ, hp,
      fun s hs ↦ dispOk_straight σ (List.all_eq_true.mp l0P_straight s hs), hh, l0P_allocs, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · -- the rest's words
      intro h
      obtain ⟨_, -, hd, -⟩ := hrest h
      rw [hd, List.append_nil, hRN fp]
      intro q hq
      simp only [l0LinR, List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | hq
      · exact hLin _ (m0 ..)
      · rw [hr1]; exact hFr _ (List.mem_singleton_self _)
      · exact hLin _ (mc _ (mc _ (m0 ..)))
      · exact hLin _ (mc _ (mc _ (mc _ (m0 ..))))
      · exact hLc q hq
    · -- the rest's words' regions
      intro h i hi
      obtain ⟨_, -, hd, -⟩ := hrest h
      rw [hd, List.append_nil, hRN fp] at hi
      obtain ⟨q, hq, h1, h2⟩ := hi
      simp only [l0LinR, List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | hq
      · exact Or.inl ⟨_, m0 .., h1, h2⟩
      · rw [hr1] at h1 h2
        exact Or.inr (Or.inr (Or.inl ⟨_, by rw [hRL fp]; exact List.mem_singleton_self _, h1, h2⟩))
      · exact Or.inl ⟨_, mc _ (mc _ (m0 ..)), h1, h2⟩
      · exact Or.inl ⟨_, mc _ (mc _ (mc _ (m0 ..))), h1, h2⟩
      · exact Or.inl ⟨_, mc _ (mc _ (mc _ (mc _ hq))), h1, h2⟩
    · -- the run's address
      intro q hq
      rw [l0P_addrs, List.mem_singleton] at hq
      subst hq
      rw [v 8 (by omega)]
      show gen ^ l0Run cert fp = _
      rw [gen_pow_eq_ofK]
      rfl
    · -- the frame's run is the body's
      intro i hi
      obtain ⟨e, he, h1, h2⟩ := hi
      rw [hRL fp, List.mem_singleton] at he
      subst he
      refine ⟨(.n (val% «aggregate_claims_loop0» "s8.u48.s0.t.s0.t.s0.i0:fs_perm.s0#0"), 13),
        List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? l0P_run,
        List.mem_singleton_self _⟩, rfl⟩, h1, ?_⟩
      rw [hl13] at h2
      exact h2
    · -- no calls
      rw [flatCalls, callSF_straight σ l0P_straight, l0P_calls]
      trivial
    · -- the guard
      rw [v 9 (by omega)]
      show gen ^ (c + 1) + gen ^ m ≠ 0 ↔ _
      rw [Ne, e_add_eq_zero_iff, decide_eq_true_iff]
      constructor
      · intro h
        by_contra h'
        exact h (by rw [show c + 1 = m by omega])
      · intro h he
        have := gen_pow_inj (by omega) hm he
        omega
    · -- the next call's arguments
      rw [List.map_cons, List.map_tail, hp, v 10 (by omega)]
      rfl
    · -- the loads
      intro q hq
      have hok := List.all_eq_true.mp l0P_loads _ hq
      obtain ⟨pq, off⟩ := q
      simp only [l0LoadOk, l0LoadPtrs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, ho1⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ |
        ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, ho1⟩, ho⟩
      · rw [v 0 (by omega)]
        exact ⟨_, limb0_gen _ _, Or.inl ⟨_, m0 .., by dsimp only; omega, by dsimp only; rw [hTl]; omega⟩⟩
      · rw [v 1 (by omega)]
        exact ⟨_, limb0_gen _ _, Or.inl ⟨_, mc _ (m0 ..), by dsimp only; omega,
          by dsimp only; rw [hl13]; omega⟩⟩
      · rw [v 2 (by omega)]
        obtain ⟨i, hi, hR⟩ := sup (hwR.2.2.2.2.1 off (by rw [hfl]; omega))
        exact ⟨i, hi, Or.inl hR⟩
      · obtain rfl : off = 0 := by omega
        rw [v 3 (by omega)]
        exact ⟨_, limb0_gen _ _, Or.inl ⟨_, mc _ (mc _ (m0 ..)), by dsimp only; omega,
          by simp [ptrTab]; omega⟩⟩
      · rw [v 4 (by omega)]
        obtain ⟨i, hi, hR⟩ := sup (hwR.2.2.2.2.2 off (by rw [hcl']; omega))
        exact ⟨i, hi, Or.inl hR⟩
      · obtain rfl : off = 0 := by omega
        rw [v 5 (by omega)]
        exact ⟨_, limb0_gen _ _, Or.inl ⟨_, mc _ (mc _ (mc _ (m0 ..))), by dsimp only; omega,
          by simp [ptrTab]; omega⟩⟩
      · obtain rfl : off = 0 := by omega
        rw [v 6 (by omega)]
        obtain ⟨i, hi, hR⟩ := sup ((loadHolds_mul_gen_pow R cpi (2 * c) 0 _).mpr hwR.2.2.1)
        exact ⟨i, hi, Or.inl hR⟩
      · obtain rfl : off = 1 := by omega
        rw [v 7 (by omega)]
        obtain ⟨i, hi, hR⟩ := sup ((loadHolds_mul_gen_pow R cpi (2 * c) 1 _).mpr hwR.2.2.2.1)
        exact ⟨i, hi, Or.inl hR⟩
    · -- the last block's top limbs
      refine ⟨?_, ?_⟩
      · rw [v 12 (by omega), v 11 (by omega)]
        show ofK ((_ : E).limb 2) = ofK ((_ * word 0 1).limb 0)
        rw [LeanVM.Guest.B1.mul_y_limb0]
      · rw [v 14 (by omega), v 13 (by omega)]
        show ofK ((_ : E).limb 2) = ofK ((_ * word 0 1).limb 0)
        rw [LeanVM.Guest.B1.mul_y_limb0]

/-- The iterations from `c` on, `d + 1` of them. -/
theorem l0_from (hrf : LeanVM.Guest.Lift.RunsFit fs cert) (κ : ℕ) {m : ℕ} (hm : m < 2 ^ 64 - 1)
    {cs : List ChildClaims} (hcl : cs.length = m) {cpi cf cc : E} {Lc : Layout}
    (hcw : ∀ rd, MemL rd Lc → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c])
    (ab lfB lcB : ℕ) : ∀ d c, c + d + 1 = m → L0From fs cert κ m cs cpi cf cc Lc ab lfB lcB c
  | 0, _, h => l0_step hrf κ hm hcl hcw ab lfB lcB (by omega) fun h' ↦ absurd h' (by omega)
  | d + 1, _, h => l0_step hrf κ hm hcl hcw ab lfB lcB (by omega) fun _ ↦
      l0_from hrf κ hm hcl hcw ab lfB lcB d _ (by omega)

/-- **`aggregate_claims_loop0` is complete, placed**, framed from any `p`: on `m` children whose words `Lc`
holds, the absorbing table `absWords … q0 p`, row `0`'s run at `q0` and the pointer tables, returning
the last iteration's run, within its `m` frames and the tail of the call not entered. -/
theorem l25_completeAt (hrf : LeanVM.Guest.Lift.RunsFit fs cert) (κ : ℕ) {m : ℕ} (hm0 : 0 < m)
    (hm : m < 2 ^ 64 - 1) {cs : List ChildClaims} (hcl : cs.length = m) {cpi cf cc : E} {Lc : Layout}
    (hcw : ∀ rd, MemL rd Lc → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c])
    (ab lfB lcB q0 : ℕ) :
    CompleteAtDem fs cert κ fn_idx% «aggregate_claims_loop0» (l0Lin fs cert m ab lfB lcB q0 cf cc cs Lc)
      [1, gen ^ m, gen ^ ab, cf, gen ^ lfB, cc, gen ^ lcB, cpi]
      (fun p rets Lout Ldem ↦ rets = [] ∧ Ldem = [] ∧
        Lout = [(rowRun fs cert q0 p m, cellsList (aggRow cs m).state)])
      (fun rd t ↦ t.Every (ExactAt coreProgram rd))
      (m * fs fn_idx% «aggregate_claims_loop0» + fs (tailKey fn_idx% «aggregate_claims_loop0»)) := by
  have H := l0_from hrf κ hm hcl hcw ab lfB lcB (m - 1) 0 (by omega) (fun fp j ↦ rowRun fs cert q0 fp j)
    fun fp j hj ↦ by simp [rowRun, show j ≠ 0 by omega]
  have hOut : (fun p rets Lout Ldem ↦ rets = [] ∧ Ldem = [] ∧
      Lout = [(rowRun fs cert q0 p m, cellsList (aggRow cs m).state)]) = l0Out fs cert m cs 0 := by
    funext p rets Lout Ldem
    simp [l0Out, rowRun, show m ≠ 0 by omega]
  rw [show (1 : E) = gen ^ 0 from (pow_zero gen).symm, hOut]
  exact completeAt_ofLRDem H fun x hx ↦ by simpa [l0B] using hx

end
end LeanVM.Guest.B1.Main
