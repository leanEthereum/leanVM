module

public import ProverAsm.Bus.X64.LayoutTables.SD.Entry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.SD.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesStateDerived

/-!
# `state_derived`: the allocations

After each `malloc`, a null block ends at `handle_alloc_error` and a block is the next one (`post_i_step`);
from each cut with a block, the walk to the next `malloc` (`blk_i_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.SD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Verifier.FlushesStateDerived

set_option Elab.async false

@[expose] public section

sym_walk wPost1 := run code (jumpTable code) cuts post1.i post1.S
sym_walk wPost2 := run code (jumpTable code) cuts post2.i post2.S
sym_walk wPost3 := run code (jumpTable code) cuts post3.i post3.S
sym_walk wPost4 := run code (jumpTable code) cuts post4.i post4.S
sym_walk wPost5 := run code (jumpTable code) cuts post5.i post5.S
sym_walk wPost6 := run code (jumpTable code) cuts post6.i post6.S
sym_walk wPost7 := run code (jumpTable code) cuts post7.i post7.S
sym_walk wPost8 := run code (jumpTable code) cuts post8.i post8.S
sym_walk wBlk1 := run code (jumpTable code) cuts blk1.i blk1.S
sym_walk wBlk2 := run code (jumpTable code) cuts blk2.i blk2.S
sym_walk wBlk3 := run code (jumpTable code) cuts blk3.i blk3.S
sym_walk wBlk4 := run code (jumpTable code) cuts blk4.i blk4.S
sym_walk wBlk5 := run code (jumpTable code) cuts blk5.i blk5.S
sym_walk wBlk6 := run code (jumpTable code) cuts blk6.i blk6.S
sym_walk wBlk7 := run code (jumpTable code) cuts blk7.i blk7.S

set_option hygiene false in
/-- After a `malloc` (result ghost `j`), the walk to the null test: null ends at `handle_alloc_error`, a
block is region `p` of the next cut, whose bounds `hbd` proves. -/
local macro "post_step " w:term:max j:num p:num hbd:term:max : tactic => `(tactic| (
  have hstd := std_cut h hC hA (by decide +kernel)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) $w ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · exact .done _ (.inr ⟨_, post_blk hC hA hstd (by decide +kernel) hm hpc
      (fun h0 => by have := (zero_test (.var $j) hc.1).mpr h0; cases this) (by decide) (p := $p)
      (by decide +kernel) (by decide +kernel) rfl rfl (by decide) rfl rfl $hbd (by decide +kernel)⟩)))

/-- From a cut with blocks, the walk to `malloc`: result ghost `j`, the next cut's region count `p`, the
leaf's writes `lim`, the ghosts it sets `σs`; the pinned ghosts kept, or as `using` proves. -/
local syntax "blk_step " term:max term:max num num term:max (" using " term:max)? : tactic

set_option hygiene false in
local macro_rules
  | `(tactic| blk_step $w $σs $j $p $lim $[using $fx]?) => do
  let hfx ← match fx with
    | some t => pure t
    | none => `(fix_gC (by first | decide | (rw [mvFix_ids]; decide)) hA.p.2.2.1)
  `(tactic| (
  have hstd := std_cut h hC hA (by decide +kernel)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) $w ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact Eventually.mono (malloc_call_rt hC hSr hmal hA hstd (by decide +kernel) (by decide) hm hpc rfl rfl rfl
    (σs := $σs) (j := $j) (p := $p) (lim := $lim) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) $hfx (by decide)
    (by decide))
    fun st2 h => ⟨_, h⟩))

/-- `blk2`'s leaf reads the moved forms' words into the ghosts 29 to 34. -/
def mvLoads : List (Nat × Sym) :=
  [(29, .load 2 0 8), (30, .load 2 8 8), (31, .load 2 16 8), (32, .load 3 0 8), (33, .load 3 8 8),
    (34, .load 3 16 8)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {fP fF : FormRs} {tP tF : Option Node} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **After `malloc(72)`**: null ends at `handle_alloc_error`; a block is the push row's buffer. -/
theorem post1_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post1
      (AllocdPost rt σ0 m0 (old bP bL) (bsI 0) [] 21 72) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk1
        (Allocd rt σ0 m0 (old bP bL) (bsI 1) []) g' st' (rtRel σ0.own)) st := by
  post_step wPost1 21 7 (fun q hq => by cases hq)

/-- **From `blk1` to `post2`**: `malloc(544)`, the push row's constant's leaf. -/
theorem blk1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk1
      (Allocd rt σ0 m0 (old bP bL) (bsI 1) []) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0)
      post2 (AllocdPost rt σ0 m0 (old bP bL) (bsI 1) [] 22 544) g' st' (rtRel σ0.own)) st := by
  blk_step wBlk1 [] 22 8 [(0, 0, 128)]

/-- **After `malloc(544)`**: null ends at `handle_alloc_error`; a block is the push row's constant's leaf. -/
theorem post2_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post2
      (AllocdPost rt σ0 m0 (old bP bL) (bsI 1) [] 22 544) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk2
        (Allocd rt σ0 m0 (old bP bL) (bsI 2) []) g' st' (rtRel σ0.own)) st := by
  post_step wPost2 22 8 (lcpi_bound h hA (by decide +kernel) (by decide +kernel))

/-- **The moved forms' words**, which `blk2`'s leaf reads: as at the entry. -/
theorem blk2_fix (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk2
      (Allocd rt σ0 m0 (old bP bL) (bsI 2) []) g st (rtRel σ0.own)) :
    ∀ p ∈ mvFix m0, ∀ d : MachineData, gC mvLoads [(.rax, 23)] [] (blk2.envAt k g st.data) d p.1 = p.2 := by
  have hc : Std blk2 = true := by decide +kernel
  have hd : DirtyOk 128 blk2 = true := by decide +kernel
  obtain ⟨-, -, h2, h8, -⟩ := base0 hA hc
  have hb2 : (blk2.envAt k g st.data).regions[2]? = some (reg m0 .rcx, 24) := by
    rw [← h2]; exact (region_get (g := g) hc (i := 2) (by decide)).trans rfl
  have hb3 : (blk2.envAt k g st.data).regions[3]? = some (reg m0 .r8, 24) := by
    rw [← h8]; exact (region_get (g := g) hc (i := 3) (by decide)).trans rfl
  have m2 : (reg m0 .rcx, 24) ∈ rsA m0 := by simp [rsA]
  have m3 : (reg m0 .r8, 24) ∈ rsA m0 := by simp [rsA]
  intro p hp _
  simp only [mvFix, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mv_load h hC hA hd hb2 m2 (by decide)
  · exact mv_load h hC hA hd hb2 m2 (by decide)
  · exact mv_load h hC hA hd hb2 m2 (by decide)
  · exact mv_load h hC hA hd hb3 m3 (by decide)
  · exact mv_load h hC hA hd hb3 m3 (by decide)
  · exact mv_load h hC hA hd hb3 m3 (by decide)

/-- **From `blk2` to `post3`**: `malloc(72)`, the pull row's buffer. -/
theorem blk2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk2
      (Allocd rt σ0 m0 (old bP bL) (bsI 2) []) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0)
      post3 (AllocdPost rt σ0 m0 (old bP bL) (bsI 2) (mvFix m0) 23 72) g' st' (rtRel σ0.own)) st := by
  blk_step wBlk2 mvLoads 23 9 [(0, 0, 128), (7, 0, 72), (8, 0, 544)] using (blk2_fix h hC hA)

/-- **After `malloc(72)`**: null ends at `handle_alloc_error`; a block is the pull row's buffer. -/
theorem post3_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post3
      (AllocdPost rt σ0 m0 (old bP bL) (bsI 2) (mvFix m0) 23 72) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk3
        (Allocd rt σ0 m0 (old bP bL) (bsI 3) (mvFix m0)) g' st' (rtRel σ0.own)) st := by
  post_step wPost3 23 9 (fun q hq => by cases hq)

/-- **From `blk3` to `post4`**: `malloc(544)`, the pull row's constant's leaf. -/
theorem blk3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk3
      (Allocd rt σ0 m0 (old bP bL) (bsI 3) (mvFix m0)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0)
      post4 (AllocdPost rt σ0 m0 (old bP bL) (bsI 3) (mvFix m0) 24 544) g' st' (rtRel σ0.own)) st := by
  blk_step wBlk3 [] 24 10 [(0, 0, 128)]

/-- **After `malloc(544)`**: null ends at `handle_alloc_error`; a block is the pull row's constant's leaf. -/
theorem post4_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post4
      (AllocdPost rt σ0 m0 (old bP bL) (bsI 3) (mvFix m0) 24 544) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk4
        (Allocd rt σ0 m0 (old bP bL) (bsI 4) (mvFix m0)) g' st' (rtRel σ0.own)) st := by
  post_step wPost4 24 10 (lcpi_bound h hA (by decide +kernel) (by decide +kernel))

/-- **From `blk4` to `post5`**: `malloc(8)`, `pc`'s key. -/
theorem blk4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk4
      (Allocd rt σ0 m0 (old bP bL) (bsI 4) (mvFix m0)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0)
      post5 (AllocdPost rt σ0 m0 (old bP bL) (bsI 4) (mvFix m0) 25 8) g' st' (rtRel σ0.own)) st := by
  blk_step wBlk4 [] 25 11 [(0, 0, 128), (10, 0, 544)]

/-- **After `malloc(8)`**: null ends at `handle_alloc_error`; a block is `pc`'s key. -/
theorem post5_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post5
      (AllocdPost rt σ0 m0 (old bP bL) (bsI 4) (mvFix m0) 25 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk5
        (Allocd rt σ0 m0 (old bP bL) (bsI 5) (mvFix m0)) g' st' (rtRel σ0.own)) st := by
  post_step wPost5 25 11 (fun q hq => by cases hq)

/-- **From `blk5` to `post6`**: `malloc(544)`, `col(pc, 0)`'s leaf. -/
theorem blk5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk5
      (Allocd rt σ0 m0 (old bP bL) (bsI 5) (mvFix m0)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0)
      post6 (AllocdPost rt σ0 m0 (old bP bL) (bsI 5) (mvFix m0) 26 544) g' st' (rtRel σ0.own)) st := by
  blk_step wBlk5 [] 26 12 [(0, 0, 128), (11, 0, 8)]

/-- **After `malloc(544)`**: null ends at `handle_alloc_error`; a block is `col(pc, 0)`'s leaf. -/
theorem post6_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post6
      (AllocdPost rt σ0 m0 (old bP bL) (bsI 5) (mvFix m0) 26 544) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk6
        (Allocd rt σ0 m0 (old bP bL) (bsI 6) (mvFix m0)) g' st' (rtRel σ0.own)) st := by
  post_step wPost6 26 12 (fun q hq => by cases hq)

/-- **From `blk6` to `post7`**: `malloc(8)`, `fp`'s key. -/
theorem blk6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk6
      (Allocd rt σ0 m0 (old bP bL) (bsI 6) (mvFix m0)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0)
      post7 (AllocdPost rt σ0 m0 (old bP bL) (bsI 6) (mvFix m0) 27 8) g' st' (rtRel σ0.own)) st := by
  blk_step wBlk6 [] 27 13 [(0, 0, 128), (12, 0, 544)]

/-- **After `malloc(8)`**: null ends at `handle_alloc_error`; a block is `fp`'s key. -/
theorem post7_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post7
      (AllocdPost rt σ0 m0 (old bP bL) (bsI 6) (mvFix m0) 27 8) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk7
        (Allocd rt σ0 m0 (old bP bL) (bsI 7) (mvFix m0)) g' st' (rtRel σ0.own)) st := by
  post_step wPost7 27 13 (fun q hq => by cases hq)

/-- **From `blk7` to `post8`**: `malloc(544)`, `col(fp, 0)`'s leaf. -/
theorem blk7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk7
      (Allocd rt σ0 m0 (old bP bL) (bsI 7) (mvFix m0)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0)
      post8 (AllocdPost rt σ0 m0 (old bP bL) (bsI 7) (mvFix m0) 28 544) g' st' (rtRel σ0.own)) st := by
  blk_step wBlk7 [] 28 14 [(0, 0, 128), (13, 0, 8)]

/-- **After `malloc(544)`**: null ends at `handle_alloc_error`; a block is `col(fp, 0)`'s leaf. -/
theorem post8_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post8
      (AllocdPost rt σ0 m0 (old bP bL) (bsI 7) (mvFix m0) 28 544) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk8
        (Allocd rt σ0 m0 (old bP bL) (bsI 8) (mvFix m0)) g' st' (rtRel σ0.own)) st := by
  post_step wPost8 28 14 (fun q hq => by cases hq)

end

end

end ProverAsm.Bus.X64.LayoutTables.SD
