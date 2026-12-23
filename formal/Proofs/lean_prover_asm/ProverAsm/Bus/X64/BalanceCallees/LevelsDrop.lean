module

public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Contract.Bus.BalanceCallees
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Callees.Frame
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Enumerate
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Enumerate

/-!
# `drop_glue` of `build_leaves`' `levels`

`levelsDrop_spec`: the drop of the `Enumerate<Zip<Zip<array::IntoIter<Vec<_>, 3>, …>>>` that `build_leaves` takes
its three level triples from meets `LevelsDropSpec`. Its frame is its five pushes (40 bytes); the iterator at RDI is
region 1, read only. The walk from the entry (`wEntry`) tests each array iterator's live range, end less start, and
returns when all three are empty, else reaches the loop that drops the range's `Vec`s (`.LBB381_1`, `_6`, `_11`,
directives 28, 45 and 62, the cuts). The contract's iterator has no element left (`LevelsDoneAt`): only the return is
reached.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.LevelsDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Shim.Callees
open ProverX64V3Clmul.Field.Gf264x3F192Enumerate (code)

set_option Elab.async false

@[expose] public section

/-- The object: the iterator at RDI. -/
def objs : List (Reg64 × Nat) := [(.rdi, 288)]

/-- The entry: the five pushes, the iterator read only. -/
def entry : Cut2 := entryC 40 objs 0 [1]

/-- The loops' heads, the walk's cuts. -/
def cuts : List Nat := [28, 45, 62]

/-- The jump table, `jumpTable code` written out. -/
def jt : List (Nat × Nat) :=
  [(10, 28), (15, 45), (20, 62), (33, 39), (38, 11), (41, 35), (44, 35), (50, 56), (55, 16), (58, 52), (61, 52),
    (67, 72), (71, 21), (74, 68), (77, 68)]

end

sym_walk wEntry := run code jt cuts entry.i entry.S

/-- The return writes only the pushes, in the frame. -/
theorem exit_ok : exitOk 40 entry.toCut wEntry.S3 (.var 16) [(0, 0, 40)] = true := by decide +kernel

/-- The return's ranges are the frame's. -/
theorem exit_lim : (entry.dirty ++ [(0, 0, 40)]).all (okq 40 objs []) = true := by decide +kernel

theorem exit_lim' : (entry.dirty ++ [(0, 0, 40)]).all (fun q => q.1 != 0 || decide (q.2.2 ≤ 40)) = true := by
  decide +kernel

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- `LevelsDropPre` is the frame library's precondition on the iterator. -/
theorem fpre_of {σ : RtState} {m0 : MachineData} (h : LevelsDropPre rt S σ m0) : FPre rt S σ objs m0 := by
  obtain ⟨hrt, hdf, hmap, -, ⟨hr, -⟩⟩ := h
  obtain ⟨⟨hnw, hap⟩, hown, hgot⟩ := hr _ List.mem_cons_self
  refine ⟨hdf, hrt, fun o ho => ?_, List.pairwise_singleton _ _⟩
  simp only [objAddrs, objs, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  exact ⟨hmap, hnw, hap, hown, hgot⟩

/-- At the entry, an iterator's start and end words (offsets `o`, `o + 8`) load equal. -/
theorem load_eq {σ : RtState} {m0 : MachineData} (h : LevelsDropPre rt S σ m0) {o : Nat}
    (ho : o ∈ [0, 88, 192]) :
    ((entryC 40 objs 0 [1]).envAt k (g0 40 m0) m0).load 1 (o + 8) 8 =
      ((entryC 40 objs 0 [1]).envAt k (g0 40 m0) m0).load 1 o 8 := by
  obtain ⟨-, -, hmap, hdone, -⟩ := h
  obtain ⟨n, h0, h8⟩ := hdone o ho
  have hb : ((entryC 40 objs 0 [1]).envAt k (g0 40 m0) m0).base 1 = reg m0 .rdi := by
    show (((entryC 40 objs 0 [1]).regions (g0 40 m0))[1]?.map (·.1)).getD 0 = _
    rw [entry_regions]
    rfl
  have hlt : o + 16 ≤ 288 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  rw [LayoutTables.load_word (by rw [hb]; exact hmap.shift (by omega)),
    LayoutTables.load_word (by rw [hb]; exact hmap.shift (by omega)), hb]
  exact (LayoutTables.word_of_usizeAt h8).trans (LayoutTables.word_of_usizeAt h0).symm

/-- **`drop_glue::<levels>` meets `LevelsDropSpec`** with `S ≥ 40` bytes of stack. -/
theorem levelsDrop_spec (hp : Placed code k) (hS : 40 ≤ S) : LevelsDropSpec rt S := by
  intro σ m0 hpre
  have hl : Kraken.label! levelsDropLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hf := fpre_of hpre
  have hA := entry_at (k := k) (old := []) 0 [1] hf (oldOk_nil S objs m0) hS
  let env := (entryC 40 objs 0 [1]).envAt k (g0 40 m0) m0
  have e0 : env.load 1 8 8 = env.load 1 0 8 := load_eq hpre (o := 0) (by simp)
  have e88 : env.load 1 96 8 = env.load 1 88 8 := load_eq hpre (o := 88) (by simp)
  have e192 : env.load 1 200 8 = env.load 1 192 8 := load_eq hpre (o := 192) (by simp)
  refine At2.walk hp hA wEntry (by simp [AllOf, Stop.RetOk]) ⟨?_, ?_, ?_, ?_, trivial⟩
  all_goals intro st' ⟨hm, hc, hpc⟩
  rotate_left 3
  · -- every range empty: the return
    have hrt : RtAt rt σ m0 [] σ m0 := by
      obtain ⟨-, hinv, hla, -, hg, -⟩ := hpre.1
      exact ⟨hinv, hla, hg, fun _ h => .inl h⟩
    obtain ⟨h1, h2, h3, -, hpost, -⟩ :=
      exit_rt hf (oldOk_nil S objs m0) hS hA (entry_regions 40 objs 0 [1] m0) hm hpc exit_ok exit_lim
        exit_lim' hpre.2.1 hrt
    refine .done _ (.inl ⟨h1, h2, ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1.mono fun a h => ?_,
      fun a ha => ?_, hpost.2.2.2.2.2⟩, h3⟩)
    · rcases h with h | h | (⟨j, hj, -⟩ | ⟨r, hr, -⟩) | h
      · exact .inl h
      · exact .inr (.inl h)
      · cases hj
      · cases hr
      · exact .inr (.inr (.inr h))
    · rcases hpost.2.2.2.2.1 a ha with h | h | (⟨j, hj, -⟩ | ⟨r, hr, -⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · cases hj
      · cases hr
  -- a range not empty: unreachable
  all_goals
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply] at hc
    simp at hc
  · exact absurd e0 hc
  · exact absurd e88 hc.1
  · exact absurd e192 hc.1

end

end

#guard_axioms levelsDrop_spec

end ProverAsm.Bus.X64.BalanceCallees.LevelsDrop
