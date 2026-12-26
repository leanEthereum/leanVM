module

public import ProverX64V3Clmul.KeccakGkr.Prove.Facts
public import ProverX64V3Clmul.BitFold.Inv

/-!
# `Witness::prove`'s entry cut (x86-64)

`entry_at`: the entry's cut `entryC` holds at the entry, its facts the direction flag clear (`Pe`).
Its regions are clean (`ProvePre.regions_clean`), and the writable ones (the frame's region, the
opening, the transcript) are apart from every other (`ProvePre.regions_apart`): the frame's region
is on the call's stack, which `ProvePre` keeps apart from the opening, the transcript, the read bytes
and the GOT slots.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (psSize)

@[expose] public section

/-- No heap part before the first allocation. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- At the entry: the direction flag clear. -/
def Pe : (Nat → BitVec 64) → MachineData → Prop := fun _ d ↦ d.df = false

end

public section

variable [Kraken.Labels]

/-- The entry cut's regions. -/
theorem entry_regions (c : Call) :
    entryC.regions (gE c) = [(c.base, 2016), (reg c.m0 .rdi, 48), (reg c.m0 .rsi, 88),
      (reg c.m0 .rdx, 288), (reg c.m0 .r9, 96), (gotAddr "malloc", 8), (gotAddr "memcpy", 8),
      (gotAddr "free", 8)] := rfl

omit [Kraken.Labels] in
theorem gotS_sub {l : Label} (hl : l ∈ gotS) : l ∈ runtimeSyms := by
  simp only [gotS, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> simp [runtimeSyms]

namespace ProvePre

variable {c : Call} (he : Entry c)
include he

/-- A byte of the frame's region, by its address, is on the call's stack. -/
theorem stack_of_frame {p : BitVec 64} (h : InRange c.base 2016 p) : scratchRet c.m0 c.n p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  rw [inRange_iff (by omega)] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
  exact he.frame_stack hi

theorem regions_clean {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entryC.regions (gE c))[r]? = some (b, n)) : Clean c b n := by
  rw [entry_regions] at hr
  match r, hr with
  | 0, hr => cases hr; exact he.frame_clean
  | 1, hr => cases hr; exact he.opening_clean
  | 2, hr => cases hr; exact he.obj_clean (q := (reg c.m0 .rsi, 88)) (by simp)
  | 3, hr => cases hr; exact he.ps_clean
  | 4, hr => cases hr; exact he.obj_clean (q := (reg c.m0 .r9, 96)) (by simp)
  | 5, hr => cases hr; exact he.got_clean (gotS_sub (by simp [gotS]))
  | 6, hr => cases hr; exact he.got_clean (gotS_sub (by simp [gotS]))
  | 7, hr => cases hr; exact he.got_clean (gotS_sub (by simp [gotS]))

/-- The frame's region is apart from a read object and a GOT slot. -/
theorem frame_apart_rd {q : BitVec 64 × Nat} (hq : q ∈ [(reg c.m0 .rsi, 88), (reg c.m0 .r9, 96)])
    (hn : 0 < q.2) : Apart c.base 2016 q.1 q.2 :=
  apart_of_bytes (by decide) hn fun i hi h ↦
    (he.rd _ ((he.objs q hq).2 i hi).1).2.1 (he.stack_of_frame h)

theorem frame_apart_got {l : Label} (hl : l ∈ gotS) : Apart c.base 2016 (gotAddr l) 8 :=
  apart_of_bytes (by decide) (by decide) fun i hi h ↦
    he.rt.2.2.2.2.2 l (gotS_sub hl) i hi (he.stack_of_frame h)

/-- The opening and the transcript are apart from a read object and a GOT slot. -/
theorem out_apart_rd {q : BitVec 64 × Nat} (hq : q ∈ [(reg c.m0 .rsi, 88), (reg c.m0 .r9, 96)])
    (hn : 0 < q.2) :
    Apart (reg c.m0 .rdi) 48 q.1 q.2 ∧ Apart (reg c.m0 .rdx) psSize q.1 q.2 :=
  ⟨apart_of_bytes (by decide) hn fun i hi h ↦
    (he.rd _ ((he.objs q hq).2 i hi).1).2.2.1 h,
   apart_of_bytes (by decide) hn fun i hi h ↦
    (he.rd _ ((he.objs q hq).2 i hi).1).2.2.2.1 h⟩

theorem out_apart_got {l : Label} (hl : l ∈ gotS) :
    Apart (reg c.m0 .rdi) 48 (gotAddr l) 8 ∧ Apart (reg c.m0 .rdx) psSize (gotAddr l) 8 :=
  ⟨apart_of_bytes (by decide) (by decide) fun i hi h ↦ he.gotApart.1 l (gotS_sub hl) i hi h,
   apart_of_bytes (by decide) (by decide) fun i hi h ↦ he.gotApart.2 l (gotS_sub hl) i hi h⟩

/-- **The writable regions are apart from every other.** -/
theorem regions_apart {r r' : Nat} {b b' : BitVec 64} {n n' : Nat} (hro : r ∉ entryC.ro)
    (hne : r ≠ r') (hr : (entryC.regions (gE c))[r]? = some (b, n))
    (hr' : (entryC.regions (gE c))[r']? = some (b', n')) : Apart b n b' n' := by
  rw [entry_regions] at hr hr'
  have hro' : r ∉ ([2, 4, 5, 6, 7] : List Nat) := hro
  have fa := he.frame_apart
  have a13 := he.apart3.2.2.2.2
  have rs : (reg c.m0 .rsi, 88) ∈ [(reg c.m0 .rsi, 88), (reg c.m0 .r9, 96)] := by simp
  have r9 : (reg c.m0 .r9, 96) ∈ [(reg c.m0 .rsi, 88), (reg c.m0 .r9, 96)] := by simp
  have g5 : "malloc" ∈ gotS := by simp [gotS]
  have g6 : "memcpy" ∈ gotS := by simp [gotS]
  have g7 : "free" ∈ gotS := by simp [gotS]
  match r, r', hr, hr' with
  | 0, 1, hr, hr' => cases hr; cases hr'; exact fa.1
  | 0, 2, hr, hr' => cases hr; cases hr'; exact he.frame_apart_rd rs (by simp)
  | 0, 3, hr, hr' => cases hr; cases hr'; exact fa.2
  | 0, 4, hr, hr' => cases hr; cases hr'; exact he.frame_apart_rd r9 (by simp)
  | 0, 5, hr, hr' => cases hr; cases hr'; exact he.frame_apart_got g5
  | 0, 6, hr, hr' => cases hr; cases hr'; exact he.frame_apart_got g6
  | 0, 7, hr, hr' => cases hr; cases hr'; exact he.frame_apart_got g7
  | 1, 0, hr, hr' => cases hr; cases hr'; exact Apart.symm' fa.1
  | 1, 2, hr, hr' => cases hr; cases hr'; exact (he.out_apart_rd rs (by simp)).1
  | 1, 3, hr, hr' => cases hr; cases hr'; exact a13
  | 1, 4, hr, hr' => cases hr; cases hr'; exact (he.out_apart_rd r9 (by simp)).1
  | 1, 5, hr, hr' => cases hr; cases hr'; exact (he.out_apart_got g5).1
  | 1, 6, hr, hr' => cases hr; cases hr'; exact (he.out_apart_got g6).1
  | 1, 7, hr, hr' => cases hr; cases hr'; exact (he.out_apart_got g7).1
  | 3, 0, hr, hr' => cases hr; cases hr'; exact Apart.symm' fa.2
  | 3, 1, hr, hr' => cases hr; cases hr'; exact Apart.symm' a13
  | 3, 2, hr, hr' => cases hr; cases hr'; exact (he.out_apart_rd rs (by simp)).2
  | 3, 4, hr, hr' => cases hr; cases hr'; exact (he.out_apart_rd r9 (by simp)).2
  | 3, 5, hr, hr' => cases hr; cases hr'; exact (he.out_apart_got g5).2
  | 3, 6, hr, hr' => cases hr; cases hr'; exact (he.out_apart_got g6).2
  | 3, 7, hr, hr' => cases hr; cases hr'; exact (he.out_apart_got g7).2
  | 0, 0, _, _ => exact absurd rfl hne
  | 1, 1, _, _ => exact absurd rfl hne
  | 3, 3, _, _ => exact absurd rfl hne
  | 2, _, _, _ => exact absurd (by decide) hro'
  | 4, _, _, _ => exact absurd (by decide) hro'
  | 5, _, _, _ => exact absurd (by decide) hro'
  | 6, _, _, _ => exact absurd (by decide) hro'
  | 7, _, _, _ => exact absurd (by decide) hro'

end ProvePre

end

public section
variable [Host] {k : Nat} {c : Call}

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : Entry c) :
    At2 k c.m0 2008 (Out c) NoH entryC Pe (gE c) ⟨c.m0, Host.addrOf k⟩ (rtRel (RelC c)) := by
  refine At2.toRel <| At2.entry2 (k := k) (m0 := c.m0) (fsz := 2008) (rest := entryRest)
    (labs := gotLabs gotS) (lw := gotWords 4 gotS) (ret := 64) (ro := [2, 4] ++ gotRo 4 3)
    ⟨fun r b n hr ↦ (he.regions_clean (by exact hr)).1,
      fun r b n hr ↦ (he.regions_clean (by exact hr)).2.1,
      fun r r' b b' n n' hro hne hr hr' ↦
        he.regions_apart hro hne (by exact hr) (by exact hr')⟩
    (fun w hw i hi ↦ ?_)
    (fun r b n hr i hi ↦ (he.regions_clean hr).2.2 i hi) he.df
  simp only [gotWords, List.mem_mapIdx] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  have hj' : j < (gotLabs gotS).length := by simpa [gotLabs] using hj
  rw [show 0 + i = i from Nat.zero_add i]
  show c.m0.dmem.get? (((Cut2.entry 2008 entryRest (gotLabs gotS) (gotWords 4 gotS) 64
    ([2, 4] ++ gotRo 4 3)).envAt k (entryG c.m0 2008 (gotLabs gotS)) c.m0).base
      (1 + entryRest.length + j) + BitVec.ofNat 64 i) = _
  rw [entry_label_base (ro := [2, 4] ++ gotRo 4 3) hj']
  simp only [gotLabs, List.getElem_map]
  exact ProverX64V3Clmul.BitFold.bytes_of_wordAt
    (he.rt.2.2.2.2.1.1 _ (gotS_sub (List.getElem_mem hj))).1 i (by simpa using hi)

end

end ProverX64V3Clmul.KeccakGkr.Prove
