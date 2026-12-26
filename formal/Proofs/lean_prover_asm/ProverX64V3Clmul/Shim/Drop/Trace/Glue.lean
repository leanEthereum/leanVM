module

public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
public import ProverX64V3Clmul.DropGlue.Contract

/-!
# `drop_glue::<Trace>` meets `TraceDropSpec` (x86-64)

The glue form of the trace's drop (`DropGlue.TraceDropSpec`): the caller names the blocks `bl` the
drop frees, at `traceFree`'s addresses, and says only that each `Rows` holds no more chunks than
its capacity (`RowSetOk`) and that the chunks' headers lie in a block of `bl` (`rowSetReads`). The
walk of `Trace.Spec` (`walk_spec`) takes the blocks' sizes from `bl` (`szOf bl`): its blocks are
then `bl` (`runAll_szOf`), and what it reads of the trace (`RowsOk`) follows from `RowSetOk` and
the reads (`rowsOk_glue`).
-/

namespace ProverX64V3Clmul.Shim.Drop.Trace

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.DropGlue ProverAsm.Statement.Commit
open ProverX64V3Clmul.KeccakGkr.SlotDrop (upTo upTo_succ upTo_zero upTo_prefix)

public section

/-! ## The addresses -/

theorem fieldOf_eq (d : DataMem) (a : BitVec 64) (k : Nat) : fieldOf d a k = wordOf d (off a (8 * k)) 8 := rfl

theorem fieldOf_zero (d : DataMem) (a : BitVec 64) : fieldOf d a 0 = wordOf d a 8 := by
  rw [fieldOf_eq, Nat.mul_zero, off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem ptrOf_one (d : DataMem) (a : BitVec 64) : ptrOf d a 1 = cpOf d a := rfl

theorem fieldOf_two (d : DataMem) (a : BitVec 64) : fieldOf d a 2 = ncOf d a := rfl

theorem ownedS_map (B : BitVec 64 → Nat) (d : DataMem) (a : BitVec 64) :
    (ownedS B d a).map (·.1) = vecFree d a := by
  by_cases h : wordOf d a 8 = 0
  · rw [ownedS_zero h]
    simp only [vecFree, fieldOf_zero, h, ↓reduceIte, List.map_nil]
  · rw [ownedS_ne h]
    simp only [vecFree, fieldOf_zero, h, ↓reduceIte, List.map_cons, List.map_nil]
    rfl

theorem upTo_map {f : Nat → List Blk} (g : Blk → BitVec 64) (n : Nat) :
    (upTo f n).map g = (List.range n).flatMap fun i ↦ (f i).map g := by
  rw [SlotDrop.upTo, List.map_flatMap]

/-- **The drop's addresses are `traceFree`'s**, whatever the sizes. -/
theorem runAll_map (B : BitVec 64 → Nat) (d : DataMem) (T : BitVec 64) :
    (runAll B d T).map (·.1) = traceFree d T := by
  have hc : ∀ a : BitVec 64, (fun i ↦ (chunk B d a i).map (·.1)) = fun i ↦ vecFree d (cpOf d a + BitVec.ofNat 64 (24 * i)) :=
    fun a ↦ funext fun i ↦ ownedS_map _ _ _
  have hr : (fun j ↦ (rowRun B d (ra T j)).map (·.1)) = fun j ↦ rowsFree d (T + BitVec.ofNat 64 (32 * j)) :=
    funext fun j ↦ by
      rw [rowRun, List.map_append, upTo_map, hc, ownedS_map]
      rfl
  unfold runAll runRows
  rw [List.map_append, upTo_map, hr, ownedS_map]
  rfl

theorem ownedS_snd {B : BitVec 64 → Nat} {d : DataMem} {a : BitVec 64} {b : Blk} (h : b ∈ ownedS B d a) :
    b.2 = B b.1 := by
  by_cases h0 : wordOf d a 8 = 0
  · rw [ownedS_zero h0] at h
    exact absurd h List.not_mem_nil
  · rw [ownedS_ne h0, List.mem_singleton] at h
    rw [h]

/-- Each of the drop's blocks is of `B`'s size at its address. -/
theorem runAll_snd {B : BitVec 64 → Nat} {d : DataMem} {T : BitVec 64} {b : Blk} (h : b ∈ runAll B d T) :
    b.2 = B b.1 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
      exact ownedS_snd h
    · exact ownedS_snd h
  · exact ownedS_snd h

/-- Two lists of blocks at the same addresses, each block of `f`'s size at its address, are equal. -/
theorem eq_of_keys {f : BitVec 64 → Nat} : ∀ {L bl : List Blk}, L.map (·.1) = bl.map (·.1) →
    (∀ b ∈ L, b.2 = f b.1) → (∀ b ∈ bl, b.2 = f b.1) → L = bl
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | c :: L, c' :: bl, h, hL, hb => by
    simp only [List.map_cons, List.cons.injEq] at h
    have e1 : c.2 = c'.2 := by rw [hL c List.mem_cons_self, hb c' List.mem_cons_self, h.1]
    rw [Prod.ext h.1 e1, eq_of_keys h.2 (fun b hb' ↦ hL b (List.mem_cons_of_mem _ hb'))
      fun b hb' ↦ hb b (List.mem_cons_of_mem _ hb')]

/-- **With `bl`'s sizes, the drop's blocks are `bl`**, if `bl` is at `traceFree`'s addresses, each
once. -/
theorem runAll_szOf {bl : List Blk} {d : DataMem} {T : BitVec 64} (hA : bl.map (·.1) = traceFree d T)
    (hk : bl.Pairwise fun b b' ↦ b.1 ≠ b'.1) : runAll (szOf bl) d T = bl := by
  refine eq_of_keys (f := szOf bl) ((runAll_map _ _ _).trans hA.symm) (fun b hb ↦ runAll_snd hb)
    fun b hb ↦ (szOf_mem hk hb).symm

/-! ## What the walk reads -/

theorem rowSetOk_cap {d : DataMem} {T : BitVec 64} (h : RowSetOk d T) : CapOk d T := fun j hj ↦ by
  have := h j hj
  unfold DropGlue.VecOk at this
  rw [fieldOf_two, fieldOf_zero] at this
  exact ⟨this, LibcWitness.wordOf_lt _ _⟩

/-- **The chunks' headers lie in the block at their buffer**: a read inside a block of `bl` that
meets the block at its start is inside that block, two live blocks being apart. -/
theorem rowsOk_glue [Kraken.Labels] {σ : RtState} {d : DataMem} {T : BitVec 64} {bl : List Blk}
    (hA : bl.map (·.1) = traceFree d T) (hlive : ∀ b ∈ bl, b ∈ σ.live ∧ 0 < b.2) (hdis : LiveDisjoint σ)
    (hk : bl.Pairwise fun b b' ↦ b.1 ≠ b'.1) (hok : RowSetOk d T)
    (hr : ∀ r ∈ rowSetReads d T, ∃ b ∈ bl, Within r.1 r.2 b.1 b.2) : RowsOk (szOf bl) d T := by
  have hcap := rowSetOk_cap hok
  refine ⟨hcap, fun j hj hpos ↦ ?_⟩
  have hle := (hcap j hj).1
  have h0 : wordOf d (ra T j) 8 ≠ 0 := by unfold ncOf at hpos hle; omega
  -- The read: the chunks' headers.
  have hrd : (cpOf d (ra T j), 24 * ncOf d (ra T j)) ∈ rowSetReads d T := by
    refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
    show _ ∈ vecVecReads d (ra T j)
    simp only [vecVecReads, fieldOf_two, Nat.pos_iff_ne_zero.mp hpos, ↓reduceIte, ptrOf_one, List.mem_singleton]
  obtain ⟨b, hb, hw⟩ := hr _ hrd
  -- The block at the buffer.
  have hcp : cpOf d (ra T j) ∈ bl.map (·.1) := by
    rw [hA, ← runAll_map (fun _ ↦ 0)]
    refine List.mem_map.mpr ⟨(cpOf d (ra T j), 0), ?_, rfl⟩
    exact List.mem_append_left _ (mem_upTo hj (List.mem_append_right _ (by rw [ownedS_ne h0]; exact List.mem_singleton_self _)))
  obtain ⟨b', hb', e'⟩ := List.mem_map.mp hcp
  have hbb : b = b' := by
    by_contra hne
    have hap := apart_of_pairwise hdis (hlive b hb).1 (hlive b' hb').1 hne
    have := (hlive b' hb').2
    unfold Within at hw
    dsimp only at hw
    unfold Apart at hap
    rw [e'] at hap
    omega
  subst hbb
  rw [← e', szOf_mem hk hb]
  obtain ⟨-, hw2⟩ := hw
  dsimp only at hw2
  rw [← e'] at hw2
  omega

/-! ## The contract -/

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 : MachineData} {bl : List Blk}

omit [Host] in
/-- `bl`'s blocks at distinct addresses: distinct live blocks of some bytes, so apart. -/
theorem keys_bl (hn : bl.Nodup) (hlive : ∀ b ∈ bl, b ∈ σ.live ∧ 0 < b.2) (hdis : LiveDisjoint σ) :
    bl.Pairwise fun b b' ↦ b.1 ≠ b'.1 :=
  hn.imp_of_mem fun {b b'} hb hb' hne e ↦ by
    have hap := apart_of_pairwise hdis (hlive b hb).1 (hlive b' hb').1 hne
    have := (hlive b hb).2
    have := (hlive b' hb').2
    unfold Apart at hap
    rw [e] at hap
    omega

/-- The walk's precondition from `GluePre`, its stack `S - 48` for `free`. -/
theorem pre_glue (hS : 48 ≤ S)
    (h : GluePre rt S σ [(reg m0 .rdi, 208)] (traceFree m0.dmem (reg m0 .rdi)) (rowSetReads m0.dmem (reg m0 .rdi))
      bl m0) :
    Pre tF rt (S - 48) σ (tObj m0) bl m0 := by
  obtain ⟨hrt, hdf, hobj, hgot, -, hnd, hlive, hblk, -⟩ := h
  have eS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  exact
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ by
        obtain ⟨hm, hnw, hown⟩ := hobj o ho
        exact ⟨hm, hnw, fun i hi ↦ ⟨(hown i hi).1, by rw [eS]; exact (hown i hi).2⟩, hgot o ho⟩
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS]; exact (hblk b hb i hi).2, (hblk b hb i hi).1⟩ }

/-- **`drop_glue::<Trace>`'s second copy meets the glue form of its contract** (`TraceDropSpec`),
placed at `k` as `Execute.TraceTraceTrace2`, using `free`'s contract with `Sf ≤ S - 48` bytes of
stack. -/
theorem traceDrop_spec (hp : Placed ProverX64V3Clmul.Execute.TraceTraceTrace2.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : TraceDropSpec rt S := by
  intro σ bl m0 ⟨hok, hpre⟩
  have hA := hpre.2.2.2.2.1
  have hlive := hpre.2.2.2.2.2.2.1
  have hdis := hpre.1.2.2.1.2.1
  have hk := keys_bl hpre.2.2.2.2.2.1 hlive hdis
  have hrun := runAll_szOf hA hk
  have V : Pre tF rt (S - 48) σ (tObj m0) (runAll (szOf bl) m0.dmem (reg m0 .rdi)) m0 := by
    rw [hrun]
    exact pre_glue (by omega) hpre
  have hrows := rowsOk_glue hA hlive hdis hk hok hpre.2.2.2.2.2.2.2.2
  rw [show ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel = code2.entry from rfl, hp.label facts2.2.2.1]
  exact Eventually.bind (walk_spec facts2 hp hdk hfree (by omega) V hrows) fun st h ↦ by
    obtain ⟨hpc, hrsp, σ', hpost, hl, hdf⟩ := h.spec
    have eS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
    rw [hrun, eS] at hpost
    rw [hrun] at hl
    exact .done _ ⟨hpc, hrsp, σ', hpost, hl, hdf⟩

end

#guard_axioms traceDrop_spec

end ProverX64V3Clmul.Shim.Drop.Trace
