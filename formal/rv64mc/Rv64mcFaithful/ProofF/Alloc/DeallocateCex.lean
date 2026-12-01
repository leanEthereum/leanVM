/-
  Rv64mcFaithful.ProofF.Alloc.DeallocateCex

  **`Hyps.DeallocSpecT` is false** of the faithful image (`deallocSpecT_false`): a free at `bottom + 8`, in front of
  the first hole, returns with the hole list in memory other than `HoleList.deallocate`'s.

  linked_list_allocator 0.10.6's `Cursor::try_insert_back` merges the freed node down to `bottom`
  (`check_merge_bottom`) in an inner `unsafe` block whose `let mut node` shadows the outer `node`, then returns
  `Cursor { hole: node, .. }` with the outer one: the cursor stays at the freed address, not at `bottom`, and
  `try_merge_next_n(1)` reads that address's two words as a hole's header. The image does the same (labels 24 to 33
  keep `x14`, the cursor, at the freed address). The model (`HoleList.deallocate`, `Heap/Llff.lean`) merges from
  `checkMergeBottom node bottom`. The two agree where `check_merge_bottom` leaves the node where it is
  (`bottom + 16 ≤ ptr`) or moves it nowhere (`ptr = bottom`), which is `DeallocateDefs.lean`'s added conjunct; under
  `Canon` every block in use is one of these (`deallocPreC_of_allocAt`).

  The witness: the heap `0x20000000..0x78000000` with one hole of 16 bytes at `0x57fffff0`, and a free of 16 bytes at
  `0x20000008`. The model gives the holes `[(0x20000000, 24), (0x57fffff0, 16)]`. The code writes the merged header
  at `0x20000000` and links it in front of the hole, then reads the cursor `0x20000008`: its size word is the merged
  node's `next` (`0x57fffff0`), its `next` word the freed block's second word (0); with no next it runs
  `check_merge_top` on a node ending at `0x77fffff8`, and stores the merged node's `next` word `0x57fffff8`. The run
  is evaluated by the kernel (`Isa.lrunReturns`) from a state meeting `DeallocPre` and the rest of `HoldsTH`'s
  precondition at an environment `envC` with the image's allocator (`AllocEnv.image`).

  ## Main results

  * `Lprog.Isa.total_of_lrun`, `Lprog.Isa.TContract.not_of_lrun`: a total contract refuted by a returning run
  * `deallocSpecT_false`
-/

import Rv64mcFaithful.ProofF.Alloc.Hyps
import Rv64mc.Core.LocalRun
import Rv64mc.GenF.Link.Misc

namespace Lprog.Isa

variable {I : Isa}

/-- **A total judgement carries to the end of a returning run**, for a `Q` that holds only at an empty stack. -/
theorem total_of_lrun {p : Lprog I.Op I.Reg} {E : Type} {c : Context I E} {fn : Nat} {fd : Lfundef I.Op I.Reg}
    (hp : p[fn]? = some fd) {G Q : State I → Prop} {ret top : BitVec 64} (hQ : ∀ s : State I, s.stack ≠ [] → ¬ Q s) :
    ∀ (k pc : Nat) (regs r' : I.Reg → BitVec 64) (m m' : I.M),
      lrun fd.body ret top k (some pc, regs, m) = some (none, r', m') →
      I.Total p c G Q ⟨[⟨fn, pc, ret, top⟩], regs, m⟩ → Q ⟨[], r', m'⟩
  | 0, _, _, _, _, _, h, _ => by cases h
  | k + 1, pc, regs, r', m, m', h, ht => by
    simp only [lrun] at h
    cases hx : lstep fd.body ret top pc regs m with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx, Option.bind_some] at h
      have ht' := (ht.of_not_end fun ⟨_, hq⟩ => hQ _ (by simp) hq).2.2 _ ⟨[], lstep_sound (rest := []) hp hx⟩
      obtain ⟨_ | pc', r, m1⟩ := x
      · rw [lrun_none] at h
        cases h
        cases ht' with
        | done _ _ hq => exact hq
        | next _ _ _ hex _ => obtain ⟨_, _, hs⟩ := hex; exact hs.elim
      · exact total_of_lrun hp hQ k pc' r r' m1 m' h ht'

/-- **A total contract is refuted by a run** from its entry, in a state satisfying its precondition where it cannot
stop, that returns in registers and memory outside its postcondition. -/
theorem TContract.not_of_lrun {p : Lprog I.Op I.Reg} {E : Type} {c : Context I E} {G : State I → Prop} {f : Nat}
    {fd : Lfundef I.Op I.Reg} (hp : p[f]? = some fd)
    {Pre : BitVec 64 → BitVec 64 → (I.Reg → BitVec 64) → I.M → Prop}
    {Post Stop : BitVec 64 → BitVec 64 → (I.Reg → BitVec 64) → I.M → (I.Reg → BitVec 64) → I.M → Prop}
    {ret top : BitVec 64} {regs r' : I.Reg → BitVec 64} {m m' : I.M} (hpre : Pre ret top regs m)
    (hstop : ∀ r'' m'', ¬ Stop ret top regs m r'' m'') (hG : ∀ r'' m'', G ⟨[], r'', m''⟩) {k : Nat}
    (hrun : lrun fd.body ret top k (some 0, regs, m) = some (none, r', m'))
    (hpost : ¬ Post ret top regs m r' m') : ¬ I.TContract p c G f Pre Post Stop := fun hc => by
  have ht := hc (fun s => s.stack = [] ∧ Post ret top regs m s.regs s.m) ret top [] regs m hpre
    (fun _ _ r'' m'' hs _ => absurd hs (hstop r'' m'')) fun _ _ hq => Total.returned (hG _ _) ⟨rfl, hq⟩
  exact hpost (total_of_lrun hp (fun _ hs hq => hs hq.1) k 0 regs r' m m' hrun ht).2

end Lprog.Isa

namespace Rv64mc.ProofF.Alloc.DeallocateCex

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.Deallocate (tmpl link tmpl_eq)

/-- An environment with the image's allocator, no static data, the stack from `0xb0000000`. -/
def envC : EnvH where
  Static := fun _ => True
  staticLo := 0x78000000#64
  staticHi := 0x78000000#64
  static_frame := fun _ _ _ h => h
  data := []
  static_data := fun _ _ _ hq => nomatch hq
  stackLimit := 0xb0000000#64
  alloc := AllocEnv.image
  alloc_ok := by unfold AllocEnv.Ok AllocEnv.image; decide
  alloc_fields := AllocEnv.image_fields
  layout := by unfold AllocEnv.image; decide

/-- `self`: the image's `HoleList`, at `ALLOCATOR + 8`. -/
def selfC : Word := 0xa0002010#64

/-- The entry's memory: `first.next` the one hole `(0x57fffff0, 16)`, `bottom`, `top`, every other word 0. -/
def memC : MachineState where
  regs := fun _ => 0
  mem := fun a => if a = selfC + 8#64 then 0x57fffff0#64 else if a = selfC + 16#64 then 0x20000000#64
    else if a = selfC + 24#64 then 0x78000000#64 else if a = 0x57fffff0#64 then 16#64 else 0
  code := fun _ => none
  pc := 0

/-- The entry's registers: `deallocate(self, 0x20000008, align 8, size 16)`, from the stack top `0xbffff000`. -/
def regsC : Reg → Word := fun r =>
  if r = .x1 then 0x1000#64 else if r = .x2 then 0xbffff000#64 else if r = .x10 then selfC
  else if r = .x11 then 0x20000008#64 else if r = .x12 then 8#64 else if r = .x13 then 16#64 else 0

/-- The hole list at the entry. -/
def lC : HoleList := ⟨[⟨0x57fffff0, 16⟩], 0x20000000, 0x78000000⟩

/-- The entry meets `HoldsTH`'s precondition with `DeallocPre`. -/
theorem pre_C (need : Nat) (hn : 0xb0000000 + need ≤ 0xbffff000) :
    HoldsTH.pre envC need (DeallocPre envC lC) 0x1000#64 0xbffff000#64 regsC memC := by
  refine ⟨⟨⟨rfl, rfl⟩, by simpa [envC] using hn, trivial, ?_, by decide⟩, ?_⟩
  · refine ⟨?_, by decide, by decide, rfl, rfl, ⟨by decide, List.pairwise_singleton _ _⟩, by decide, by decide,
      by decide, by decide, by decide, by decide, ?_, by decide⟩
    · simp only [HolesAt, lC]; decide
    · intro g hg
      simp only [lC, List.mem_singleton] at hg
      subst hg
      simp only [Disj, freed, Hole.stop, alignSize, alignUp, minSize]
      decide
  · exact ⟨by decide, by decide, by decide, by decide, nofun, fun _ h => nomatch h⟩

-- The kernel evaluates a concrete run of about 100 instructions (`lrunReturns ... 100`) by `decide`; the default
-- depth 512 is far too low for that recursion.
set_option maxRecDepth 100000 in
/-- **The run**: it returns, the merged node's `next` word `0x57fffff8`. -/
theorem run_C : Isa.lrunReturns (I := rvIsa) (tmpl link).body 0x1000#64 0xbffff000#64 100 (some 0, regsC, memC)
    (fun _ m' => m'.getMem (0x20000000#64 + 8#64) == 0x57fffff8#64) = true := by
  decide

/-- The model's result: the freed block merged down to `bottom`, in front of the hole. -/
theorem model_C : lC.deallocate 0x20000008 (alignSize 16) =
    some ⟨[⟨0x20000000, 24⟩, ⟨0x57fffff0, 16⟩], 0x20000000, 0x78000000⟩ := rfl

/-- **`DeallocSpecT` is false** of the faithful image, for any stack it may ask that fits below `0xbffff000`. -/
theorem deallocSpecT_false (need : Nat) (hn : 0xb0000000 + need ≤ 0xbffff000) :
    ¬ DeallocSpecT envC (liftProg GenF.fns) GenF.Idx.LinkedListAllocator.Hole.HoleList.Deallocate need := by
  intro h
  obtain ⟨r', m', hrun, hb⟩ := Isa.lrunReturns_spec run_C
  refine Isa.TContract.not_of_lrun tmpl_eq (pre_C need hn) ?_ (fun _ _ => WinOk.nil) hrun ?_ (h lC)
  · rintro _ _ ⟨_, hs⟩
    rw [show (regsC .x11).toNat = 0x20000008 from rfl, show (regsC .x13).toNat = 16 from rfl, model_C] at hs
    cases hs
  · rintro ⟨⟨_, _, _, hpost⟩, _⟩
    unfold DeallocPost at hpost
    rw [show (regsC .x11).toNat = 0x20000008 from rfl, show (regsC .x13).toNat = 16 from rfl, model_C] at hpost
    obtain ⟨⟨-, -, h8, -⟩, -⟩ := hpost
    have hv : m'.getMem (0x20000000#64 + 8#64) = 0x57fffff8#64 := by simpa using hb
    simp only [memNat] at h8
    rw [show BitVec.ofNat 64 (0x20000000 + 8) = 0x20000000#64 + 8#64 from rfl, hv] at h8
    exact absurd h8 (by decide)

end Rv64mc.ProofF.Alloc.DeallocateCex

/-- info: 'Rv64mc.ProofF.Alloc.DeallocateCex.deallocSpecT_false' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.DeallocateCex.deallocSpecT_false
