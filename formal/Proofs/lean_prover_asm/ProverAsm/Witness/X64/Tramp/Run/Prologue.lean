module

public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Witness.X64.Tramp.Run.Walks
public import ProverAsm.Heavy
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: from the entry to the task loop's head

`entry_at`: the entry is at the cut `entry`. `entry_step`: the prologue's walk reaches `c10`, the
frame aligned. `c10_step`: the claim is not empty, so the walk from `c10` reaches the head of the
task loop at the claim's first task, with the closure's pointers ghosts (`head`, through `head0`).
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (x : Ctx) : Nat → BitVec 64 := entryG x.m0 48 (gotLabs ["calloc", "free"])

/-- At `c10`: the frame's ghosts, the runtime as at the entry. -/
def P10 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FrameG x g ∧ RtNow x [] d.dmem ∧ d.df = false

/-- At the head: the ghosts, the runtime as at the entry, the column's blocks of the claim's tasks
before the current one. -/
def Ph [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ RtNow x [] d.dmem ∧ ColDone x x.start (g 25).toNat d.dmem ∧
    d.df = false

/-- The heap part at the head: the column's blocks of the claim's tasks before the current one. -/
def Hh (x : Ctx) (g : Nat → BitVec 64) : BitVec 64 → Prop := x.Cols x.start (g 25).toNat

theorem entry_rs : entry.rs = [(17, 56), (5, 8), (18, 8), (19, 8)] := rfl

theorem entry_ro : entry.ro = [2, 3] := rfl

theorem calloc_mem : "calloc" ∈ runtimeSyms := by decide
theorem free_mem : "free" ∈ runtimeSyms := by decide

theorem data_mem {x : Ctx} : (x.data, x.c.toNat) ∈ x.ws := by simp [Ctx.ws, runWords]

section
variable [Host] {k : Nat} {x : Ctx}

/-- The entry's regions. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 8) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 8) := by
  have h' : (entry.rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [← Cut.regions_get]; exact h
  rw [entry_rs] at h'
  match r, h' with
  | 0, h' => simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h'; exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  | 1, h' => simp at h'; exact .inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | 2, h' => simp at h'; exact .inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | 3, h' => simp at h'; exact .inr (.inr (.inr ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | r + 4, h' => simp at h'

theorem g0_17 : g0 x 17 = x.rsp0 - 48#64 := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_5 (hx : Ok x) : g0 x 5 = x.data := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide), ← hx.rdi]; exact fixedG_reg x.m0 48 .rdi

theorem g0_18 : g0 x 18 = gotAddr "calloc" := by
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_19 : g0 x 19 = gotAddr "free" := by
  show entryG _ _ _ 19 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

/-- The claim's stack: the `S` bytes below the entry's RSP and its return address. -/
theorem Ok.stackByte (hx : Ok x) {i : Nat} (hi : i < x.S + 8) :
    scratchRet x.m0 x.S (x.lo + BitVec.ofNat 64 i) := by
  have := hx.stack
  unfold StackOk at this
  simp only [scratchRet, InRange, Ctx.lo, Ctx.rsp0] at hi ⊢
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- Byte `i` of the pushes' 48 bytes and the return address, a byte of the claim's stack. -/
theorem Ok.pushByte (hx : Ok x) {i : Nat} (hi : i < 56) :
    x.rsp0 - 48#64 + BitVec.ofNat 64 i = x.lo + BitVec.ofNat 64 (x.S - 48 + i) ∧
      scratchRet x.m0 x.S (x.rsp0 - 48#64 + BitVec.ofNat 64 i) := by
  have hs := hx.stack
  have hb := hx.big
  unfold StackOk at hs
  have e : x.rsp0 - 48#64 + BitVec.ofNat 64 i = x.lo + BitVec.ofNat 64 (x.S - 48 + i) := by
    simp only [Ctx.lo, Ctx.rsp0] at *
    bv_omega
  exact ⟨e, e ▸ hx.stackByte (by omega)⟩

/-- A GOT slot's byte is no byte of the claim's stack. -/
theorem Ok.gotOffStack (hx : Ok x) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8)
    {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : p ≠ gotAddr l + BitVec.ofNat 64 i :=
  fun h ↦ (hx.offStack p hp).2.1 l hl i hi (inRange_one.mpr h.symm)

/-- A GOT slot's byte is no byte of a word of the environment. -/
theorem Ok.gotOffWord (hx : Ok x) {q : BitVec 64 × Nat} (hq : q ∈ x.ws) {j : Nat} (hj : j < 8)
    {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    q.1 + BitVec.ofNat 64 j ≠ gotAddr l + BitVec.ofNat 64 i :=
  fun h ↦ (hx.offWords q hq j hj).2.1 l hl i hi (inRange_one.mpr h.symm)

theorem entry_wf (hx : Ok x) : (entry.envAt k (g0 x) x.m0).WFRo := by
  have hs := hx.stack
  have hb := hx.big
  unfold StackOk at hs
  have hgot := hx.rtAt.2.2.1
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]; simp only [Ctx.rsp0] at *; bv_omega
    · rw [g0_5 hx]; exact hx.noWrap _ data_mem
    · rw [g0_18]; exact (hgot _ calloc_mem).2.1
    · rw [g0_19]; exact (hgot _ free_mem).2.1
  · show (x.m0.dmem.get? _).isSome
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17, (hx.pushByte hi).1]; exact hs.2.2 _ (by omega)
    · rw [g0_5 hx]; exact (hx.words _ data_mem).1 i hi
    · rw [g0_18]; exact (hgot _ calloc_mem).1.1 i hi
    · rw [g0_19]; exact (hgot _ free_mem).1.1 i hi
  · have push : ∀ i < 56, scratchRet x.m0 x.S (g0 x 17 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [g0_17]; exact (hx.pushByte hi).2
    have dataOff : ∀ j < 8, ¬ scratchRet x.m0 x.S (g0 x 5 + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [g0_5 hx]; exact hx.wordsOff _ data_mem j hj
    have ro : (entry.envAt k (g0 x) x.m0).roRegions = [2, 3] := rfl
    rw [ro] at hr
    rcases entry_regions h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      rcases entry_regions h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      first
      | exact absurd rfl hne
      | exact absurd (by decide) hr
      | refine apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ ?_
    · exact dataOff j hj (e ▸ push i hi)
    · exact hx.gotOffStack calloc_mem hj (push i hi) (by rw [← g0_18]; exact e)
    · exact hx.gotOffStack free_mem hj (push i hi) (by rw [← g0_19]; exact e)
    · exact dataOff i hi (e.symm ▸ push j hj)
    · exact hx.gotOffWord data_mem hi calloc_mem hj (by rw [← g0_5 hx, ← g0_18]; exact e)
    · exact hx.gotOffWord data_mem hi free_mem hj (by rw [← g0_5 hx, ← g0_19]; exact e)

/-- The outer stack lies in the claim's stack. -/
theorem Ok.outLow (hx : Ok x) {p : BitVec 64} (h : InRange x.lo (x.fr - 8#64 - x.lo).toNat p) :
    scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  simp only [scratchRet, InRange, Ctx.rsp0, Ctx.lo] at *
  omega

/-- **The entry's regions are apart from the outer memory.** -/
theorem entry_out (hx : Ok x) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k (g0 x) x.m0).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ x.Out (b + BitVec.ofNat 64 i) := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have lowOff : ∀ j, x.S - 48 ≤ j → j < x.S + 8 → ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat
      (x.lo + BitVec.ofNat 64 j) := fun j h1 h2 h ↦ by
    simp only [InRange] at h
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at h
    have : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
      simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
    simp only [Ctx.rsp0] at *
    omega
  intro ho
  rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [g0_17] at ho
    rcases ho with ho | ho | ⟨t, -, ht, ho⟩
    · rw [(hx.pushByte hi).1] at ho
      exact lowOff _ (by omega) (by omega) ho
    · exact (hx.offStack _ (hx.pushByte hi).2).1 ho
    · exact (hx.colOff _ (hx.colBlock_in (by have := hx.stopLe; omega) ho)).1 (hx.pushByte hi).2
  · rw [g0_5 hx] at ho
    rcases ho with ho | ho | ⟨t, -, ht, ho⟩
    · exact hx.wordsOff _ data_mem i hi (hx.outLow ho)
    · exact (hx.offWords _ data_mem i hi).1 ho
    · exact hx.wordsCol _ data_mem i hi (hx.colBlock_in (by have := hx.stopLe; omega) ho)
  · rw [g0_18] at ho
    rcases ho with ho | ho | ⟨t, -, ht, ho⟩
    · exact hx.gotOffStack calloc_mem hi (hx.outLow ho) rfl
    · exact (hx.rtAt.2.2.1 _ calloc_mem).2.2 i hi ho
    · exact (hx.colOff _ (hx.colBlock_in (by have := hx.stopLe; omega) ho)).2.2.1 _ calloc_mem i hi (inRange_one.mpr rfl)
  · rw [g0_19] at ho
    rcases ho with ho | ho | ⟨t, -, ht, ho⟩
    · exact hx.gotOffStack free_mem hi (hx.outLow ho) rfl
    · exact (hx.rtAt.2.2.1 _ free_mem).2.2 i hi ho
    · exact (hx.colOff _ (hx.colBlock_in (by have := hx.stopLe; omega) ho)).2.2.1 _ free_mem i hi (inRange_one.mpr rfl)

theorem entry_at (hx : Ok x) :
    At2 k x.m0 48 x.Out NoH entry (fun _ _ ↦ True) (g0 x) ⟨x.m0, Host.addrOf k⟩ (rtRel x.σ0.own) :=
  At2.toRel <| At2.entry2 (entry_wf hx) (entryGot_words fun l hl i hi ↦ by
      have hl' : l ∈ runtimeSyms := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> decide
      rw [byteOf_eq]
      exact WordAt.byte (hx.rtAt.2.2.1 l hl').1 hi)
    (fun _ _ _ h _ hi ↦ entry_out (k := k) hx h hi) trivial

/-- The frame's ghosts at the edge to `c10`. -/
theorem g10_20 {d : MachineData} :
    gOf σ10 (entry.envAt k (g0 x) d) 20 = x.fr - 8#64 := by
  show (Sym.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1320)).eval
    (entry.envAt k (g0 x) d) = _
  simp only [Sym.eval, BinOp.apply]
  rw [Env.base_eq (env := entry.envAt k (g0 x) d) (b := g0 x 17) (n := 56) rfl, g0_17]
  simp only [Ctx.fr, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.sub_sub]
  rfl

theorem g10_21 (hx : Ok x) :
    gOf σ10 (entry.envAt k (g0 x) x.m0) 21 = x.c := by
  show Env.load _ 1 0 8 = _
  rw [ProverAsm.Runtime.LibcWitness.load_of_wordAt (v := x.c.toNat), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [Env.base_eq (env := entry.envAt k (g0 x) x.m0) (b := g0 x 5) (n := 8) rfl, g0_5 hx,
    BitVec.add_zero]
  exact hx.words _ data_mem

/-- The claim's stack is data memory at the entry. -/
theorem Ok.stackMapped (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) :
    (x.m0.dmem.get? p).isSome := by
  have := (hx.stackOff hp).2.1
  unfold Unm at this
  cases h : x.m0.dmem.get? p
  · rw [h] at this; exact absurd rfl this
  · rfl

/-- A byte of the entry's region `0`, the pushes and the return address. -/
theorem Ok.pushIn (hx : Ok x) {a : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 56)
    (h1 : (x.rsp0 - 48#64).toNat + lo ≤ a.toNat) (h2 : a.toNat < (x.rsp0 - 48#64).toNat + hi) :
    scratchRet x.m0 x.S a := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 56) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (by omega)
  exact (hx.pushByte hi).2

/-- **The prologue**: from the entry, the machine reaches `c10`, the frame aligned. -/
theorem to_c10 (hp : Placed code k) (hx : Ok x) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out NoH c10 (P10 x) g' st' (rtRel x.σ0.own)) ⟨x.m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hk : KeptOff x.σ0.own x.m0.dmem st'.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hW := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) chk_entry.1
  have e20 := g10_20 (k := k) (x := x) (d := x.m0)
  have e21 := g10_21 (k := k) hx
  have e17 : gOf σ10 (entry.envAt k (g0 x) x.m0) 17 = x.rsp0 - 48#64 := g0_17 (x := x)
  have e5 : gOf σ10 (entry.envAt k (g0 x) x.m0) 5 = x.data := g0_5 hx
  have e18 : gOf σ10 (entry.envAt k (g0 x) x.m0) 18 = gotAddr "calloc" := g0_18 (x := x)
  have e19 : gOf σ10 (entry.envAt k (g0 x) x.m0) 19 = gotAddr "free" := g0_19 (x := x)
  have frameIn : ∀ i < 1320, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hx.frameByte hi).2.1
  have clos : ∀ j < 56, ¬ scratchRet x.m0 x.S (x.c + BitVec.ofNat 64 j) ∧
      (x.m0.dmem.get? (x.c + BitVec.ofNat 64 j)).isSome ∧ ¬ x.Out (x.c + BitVec.ofNat 64 j) :=
    fun j hj ↦ by
      obtain ⟨q, hq, i, hi, e⟩ := closureByte (x := x) hj
      rw [e]
      exact ⟨(hx.wordByte hq hi).2.1, (hx.wordByte hq hi).1, (hx.wordByte hq hi).2.2.2⟩
  refine .done _ ⟨_, hA.next hm hpc (B := c10) (σ := σ10) (p := 4) (lim := [(0, 0, 48)])
    chk_entry.2 ?_ (fun q hq ↦ by cases hq) ?_
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h)) ?_⟩
  · intro r hr b n hb
    rcases regions_rs6 rfl hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    iterate 4 exact absurd hr (by decide)
    · rw [e20]
      refine ⟨fun i hi ↦ hk _ (hx.stackOff (frameIn i hi)).1 (hx.stackMapped (frameIn i hi)), hx.frameNoWrap,
        fun r2 b2 n2 hne hb2 _ ↦ ?_, fun _ i hi ho ↦ ?_, fun h ↦ by cases h⟩
      · rcases regions_rs6 rfl hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩
        · rw [e17]; exact hx.frameApartPush
        · rw [e5]
          exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
            (hx.wordByte data_mem hj).2.1 (e ▸ frameIn i hi)
        · rw [e18]
          exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
            hx.gotOffStack calloc_mem hj (frameIn i hi) e
        · rw [e19]
          exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
            hx.gotOffStack free_mem hj (frameIn i hi) e
        · exact absurd rfl hne
        · rw [e21]
          exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
            (clos j hj).1 (e ▸ frameIn i hi)
      · rcases ho with ho | ho | ⟨t, -, ht, ho⟩
        · exact (hx.frameByte hi).2.2 ho
        · exact (hx.stackOff (frameIn i hi)).1 ho
        · exact (hx.colOff _ (hx.colBlock_in (by have := hx.stopLe; omega) ho)).1 (frameIn i hi)
    · rw [e21]
      refine ⟨fun i hi ↦ hk _ (fun h ↦ (clos i hi).2.2 (.inr (.inl h))) (clos i hi).2.1, hx.closure, fun r2 b2 n2 hne hb2 hro ↦ ?_,
        fun _ i hi ↦ (clos i hi).2.2, fun h ↦ by cases h⟩
      rcases regions_rs6 rfl hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩
      · rw [e17]
        exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
          (clos i hi).1 (e ▸ (hx.pushByte hj).2)
      · exact absurd hro (by decide)
      · exact absurd hro (by decide)
      · exact absurd hro (by decide)
      · rw [e20]
        exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
          (clos i hi).1 (e ▸ frameIn j hj)
      · exact absurd rfl hne
  · intro q hq
    simp only [c10, frameAlign, List.mem_singleton] at hq
    subst hq
    show ((gOf σ10 (entry.envAt k (g0 x) x.m0) 20 + BitVec.ofInt 64 8) &&&
      BitVec.ofNat 64 31).toNat < 1
    rw [e20, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel, BitVec.toNat_and,
      show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := hx.fr_toNat.1
    omega
  · refine ⟨⟨e20, e21⟩, ?_, hm.df.trans hx.df⟩
    have h0 : RtNow x [] x.m0.dmem := ⟨x.σ0, hx.rtAt, hx.tls, by simp, fun p h ↦ .inl h,
      fun _ hb ↦ (by cases hb), fun _ _ hu ↦ hu, rfl, rfl⟩
    refine h0.frame (hm.kept_ro hA.wf) hW fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hx.stackOff ?_
    simp only [List.mem_singleton] at hq
    subst hq
    have hb' : b = x.rsp0 - 48#64 := by
      have : (some (g0 x 17, 56) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      rw [← this.1, g0_17]
    subst hb'
    exact hx.pushIn (lo := 0) (hi := 48) (by decide) h1 h2

/-- **The environment's words stay** under a change of memory in the claim's stack, the outer
memory and what was not data memory. -/
theorem Ok.wordsStable (hx : Ok x) {d : DataMem} {R : BitVec 64 → Prop}
    (hs : SameOutside x.m0.dmem d R)
    (hR : ∀ a, R a → scratchRet x.m0 x.S a ∨ x.Out a ∨ Unm x.m0 a) :
    ∀ q ∈ x.ws, WordAt d q.1 8 q.2 := fun q hq ↦
  WordAt.of_sameOutside (hx.words q hq) hs fun i hi hmap hr ↦ by
    rcases hR _ hr with h | h | h
    · exact (hx.wordByte hq hi).2.1 h
    · exact (hx.wordByte hq hi).2.2.2 h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hmap
      cases hmap

/-- A byte of the frame's region, as the cuts give it, is on the claim's stack. -/
theorem Ok.frameIn (hx : Ok x) {a b : BitVec 64} (hb : b = x.fr - 8#64) {lo hi : Nat}
    (hhi : hi ≤ 1320) (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    scratchRet x.m0 x.S a := by
  subst hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 1320) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (by omega)
  exact (hx.frameByte hi).2.1

omit [Host] in
theorem w_mem : (x.w, x.written) ∈ x.ws := by simp [Ctx.ws, runWords]
omit [Host] in
theorem dp_mem : (x.dp, x.depth) ∈ x.ws := by simp [Ctx.ws, runWords]
omit [Host] in
theorem sl_mem : (x.sl, 2 ^ 64 - 1) ∈ x.ws := by simp [Ctx.ws, runWords, slotsWords]
omit [Host] in
theorem cw_mem : (x.c, x.w.toNat) ∈ x.ws := by simp [Ctx.ws, runWords]
omit [Host] in
theorem cdp_mem : (x.c + 24#64, x.dp.toNat) ∈ x.ws := by simp [Ctx.ws, runWords]
omit [Host] in
theorem csl_mem : (x.c + 32#64, x.sl.toNat) ∈ x.ws := by simp [Ctx.ws, runWords]

theorem load_word {env : Env} {r off : Nat} {a : BitVec 64} {v : Nat}
    (hb : env.base r + BitVec.ofNat 64 off = a) (h : WordAt env.mem0 a 8 v) :
    env.load r off 8 = BitVec.ofNat 64 v :=
  ProverAsm.Runtime.LibcWitness.load_of_wordAt (hb ▸ h)

theorem c10_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c10 (P10 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hh x) head (Ph x) g' st' (rtRel x.σ0.own)) st := by
  obtain ⟨⟨f20, f21⟩, hrt, hdf⟩ := hA.p
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  have g4 : g 4 = reg x.m0 .rsi := hA.fixed.regs .rsi
  have g3 : g 3 = reg x.m0 .rdx := hA.fixed.regs .rdx
  -- the words at the cut
  have hws : ∀ q ∈ x.ws, WordAt st.data.dmem q.1 8 q.2 :=
    hx.wordsStable hA.frame fun a h ↦ by
      rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
      · simp only [c10, List.mem_singleton] at hq
        subst hq
        have hb' : b = x.rsp0 - 48#64 := by
          have : (some (g 17, 56) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          rw [← this.1, g17]
        subst hb'
        exact .inl (hx.pushIn (lo := 0) (hi := 48) (by decide) h1 h2)
      · exact h.elim
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w10 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply] at hc
    exfalso
    have h := hc.1
    simp only [low, Width.bits, BitVec.setWidth_eq, Bool.not_eq_true'] at h
    change BitVec.ult (g 4) (g 3) = false at h
    rw [g4, g3] at h
    have h1 := hx.rsi
    have h2 := hx.rdx
    have h3 := hx.claim
    simp only [BitVec.ult, decide_eq_false_iff_not] at h
    omega
  · intro st' ⟨hm, hc, hpc⟩
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply] at hc
    have hk : KeptOff x.σ0.own x.m0.dmem st'.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_c10.1
    have hWs : ∀ a, (∃ p ∈ [((4 : Nat), (0 : Nat), (1320 : Nat))], ∃ b sz,
        (c10.envAt k g st.data).regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
          a.toNat < b.toNat + p.2.2) → scratchRet x.m0 x.S a := fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      have : (some (g 20, 1320) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact hx.frameIn (b := b) (by rw [← this.1, f20]) (lo := 0) (hi := 1320) (by decide) h1 h2
    have hws' : ∀ q ∈ x.ws, WordAt st'.data.dmem q.1 8 q.2 := fun q hq ↦
      WordAt.of_sameOutside (hws q hq) hW fun i hi _ h ↦ (hx.wordByte hq hi).2.1 (hWs _ h)
    let env := c10.envAt k g st.data
    have e21 : gOf σH env 21 = x.c := f21
    have e20 : gOf σH env 20 = x.fr - 8#64 := f20
    have e17 : gOf σH env 17 = x.rsp0 - 48#64 := g17
    have g5 : g 5 = x.data := (hA.fixed.regs .rdi).trans hx.rdi
    have e26 : gOf σH env 26 = x.c := by
      show env.load 1 0 8 = _
      rw [load_word (a := x.data) (by show g 5 + _ = _; rw [g5, BitVec.add_zero])
        (hws _ data_mem)]
      simp
    have e25 : gOf σH env 25 = g 4 := rfl
    have e28 : gOf σH env 28 = g 3 := rfl
    have e29 : gOf σH env 29 = BitVec.ofNat 64 (4096 * (g 4).toNat + 63) := by
      show Sym.eval env (.bin .add .W64 (.bin .shl .W64 (.var 4) (.lit 12)) (.lit 63)) = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      exact shl12_add _
    have e30 : gOf σH env 30 = 0#64 - BitVec.ofNat 64 (4096 * (g 4).toNat) := by
      show Sym.eval env (.un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 12))) = _
      simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      exact neg_shl12 _
    have e31 : gOf σH env 31 = BitVec.ofNat 64 (102400 * (g 4).toNat) := by
      show Sym.eval env (.bin .mul .W64 (.var 4) (.lit 102400)) = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      exact mul_102400 _
    have e22 : gOf σH env 22 = x.w := by
      show env.load 5 0 8 = _
      rw [load_word (a := x.c) (by show g 21 + _ = _; rw [f21, BitVec.add_zero]) (hws _ cw_mem)]
      simp
    have e23 : gOf σH env 23 = x.dp := by
      show env.load 5 24 8 = _
      rw [load_word (a := x.c + 24#64) (by show g 21 + _ = _; rw [f21]) (hws _ cdp_mem)]
      simp
    have e24 : gOf σH env 24 = x.sl := by
      show env.load 5 32 8 = _
      rw [load_word (a := x.c + 32#64) (by show g 21 + _ = _; rw [f21]) (hws _ csl_mem)]
      simp
    have e18 : gOf σH env 18 = g 18 := rfl
    have e19 : gOf σH env 19 = g 19 := rfl
    have e5 : gOf σH env 5 = x.data := g5
    have push : ∀ i < 56, scratchRet x.m0 x.S (x.rsp0 - 48#64 + BitVec.ofNat 64 i) :=
      fun i hi ↦ (hx.pushByte hi).2
    have frameIn : ∀ i < 1320, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
      fun i hi ↦ (hx.frameByte hi).2.1
    -- the words `written`, `depth` and the capacity word: new regions
    have wordFresh : ∀ q ∈ x.ws, ∀ r ∈ head0.ro, (head0.regions (gOf σH env))[r]? = some (q.1, 8) →
        ∀ r2 b2 n2, r2 ≠ r → (head0.regions (gOf σH env))[r2]? = some (b2, n2) →
          (r ∉ head0.ro ∨ r2 ∉ head0.ro) → Apart q.1 8 b2 n2 := by
      intro q hq r hr _ r2 b2 n2 _ hb2 hro
      have hro' : r2 ∉ head0.ro := hro.resolve_left fun h ↦ h hr
      rcases regions_rs9 rfl hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [e17]
        exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
          (hx.wordByte hq hi).2.1 (e ▸ push j hj)
      iterate 3 exact absurd (by decide) hro'
      · rw [e20]
        exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
          (hx.wordByte hq hi).2.1 (e ▸ frameIn j hj)
      iterate 4 exact absurd (by decide) hro'
    have hfr : Fresh2 x.m0 st'.data x.Out head0 (gOf σH env) 6 := by
      intro r hr b n hb
      have one : ∀ q ∈ x.ws, b = q.1 → n = 8 → r ∈ head0.ro →
          Mapped st'.data.dmem b n ∧ NoWrap b n ∧
          (∀ r2 b2 n2, r2 ≠ r → (head0.regions (gOf σH env))[r2]? = some (b2, n2) →
            (r ∉ head0.ro ∨ r2 ∉ head0.ro) → Apart b n b2 n2) ∧
          (r ∉ head0.born → ∀ i < n, ¬x.Out (b + BitVec.ofNat 64 i)) ∧
          (r ∈ head0.born → ∀ i < n, x.Out (b + BitVec.ofNat 64 i) ∨
            x.m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
        rintro q hq rfl rfl hr
        exact ⟨fun i hi ↦ hk _ (hx.wordByte hq hi).2.2.1.1 (hx.wordByte hq hi).1, hx.noWrap q hq,
          wordFresh q hq r hr hb, fun _ i hi ↦ (hx.wordByte hq hi).2.2.2, fun h ↦ by cases h⟩
      rcases regions_rs9 rfl hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
          ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      iterate 6 exact absurd hr (by decide)
      · exact one _ w_mem e22 rfl (by decide)
      · exact one _ dp_mem e23 rfl (by decide)
      · exact one _ sl_mem e24 rfl (by decide)
    have wc : ∀ o v, (x.c + BitVec.ofNat 64 o, v) ∈ x.ws →
        (head0.envAt k (gOf σH env) st'.data).load 5 o 8 = BitVec.ofNat 64 v := fun o v hq ↦
      load_word (by show gOf σH env 21 + _ = _; rw [e21]) (hws' _ hq)
    have hnext := hA.next hm hpc (B := head0) (σ := σH) (p := 6) (lim := [(4, 0, 1320)])
      chk_c10.2 hfr ?_ ?_
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (H' := Hh x (gOf σH env))
        (fun _ h ↦ h.elim)) (P' := fun _ _ ↦ True) trivial
    · refine .done _ ⟨_, hnext.reshape (ws := head.words) (al := head.aliases) ?_ ?_ ?_⟩
      · intro w hw i hi
        simp only [head, base, List.append_nil, List.mem_append] at hw
        rcases hw with ((hw | hw) | hw) | hw
        · exact hnext.m.known w (by show w ∈ savedWords ++ gotWords2 ++ loopWords; simp [hw]) i hi
        · exact hnext.m.known w (by show w ∈ savedWords ++ gotWords2 ++ loopWords; simp [hw]) i hi
        · simp only [envWords, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact wordAt_known (a := gOf σH env 21) (o := 0) (v := gOf σH env 22) (by
              rw [e21, e22, BitVec.add_zero]; exact hws' _ cw_mem) i hi
          · exact wordAt_known (a := gOf σH env 21) (o := 24) (v := gOf σH env 23) (by
              rw [e21, e23]; exact hws' _ cdp_mem) i hi
          · exact wordAt_known (a := gOf σH env 21) (o := 32) (v := gOf σH env 24) (by
              rw [e21, e24]; exact hws' _ csl_mem) i hi
          · exact wordAt_known (a := gOf σH env 24) (o := 0) (v := BitVec.ofNat 64 noCap) (by
              rw [e24, BitVec.add_zero]; exact hws' _ sl_mem) i hi
        · exact hnext.m.known w (by show w ∈ savedWords ++ gotWords2 ++ loopWords; simp [hw]) i hi
      · intro q hq
        simp only [head, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;>
          simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · show gOf σH env 26 = gOf σH env 21
          rw [e26, e21]
        all_goals rfl
      · have t0 : (gOf σH env 25).toNat = x.start := by rw [e25, g4]; exact hx.rsi
        refine ⟨⟨⟨e20, e21⟩, e26, e22, e23, e24, ?_⟩, ⟨Nat.le_of_eq t0.symm, by rw [t0]; exact hx.claim,
          by rw [e29, e25], by rw [e30, e25], by rw [e31, e25]⟩, hrt.frame (hm.kept_ro hA.wf) hW
          fun a h ↦ hx.stackOff (hWs a h), fun t h1 h2 ↦ by rw [t0] at h2; omega,
          hm.df.trans hdf⟩
        rw [e28, g3, ← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · intro q hq
      simp only [head0, head, base, headAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · show gOf σH env 26 = gOf σH env 21
        rw [e26, e21]
      · rw [show Sym.eval _ (.load 5 0 8) = _ from wc 0 _ (by rw [BitVec.add_zero]; exact cw_mem)]
        show _ = gOf σH env 22
        rw [e22]; simp
      · rw [show Sym.eval _ (.load 5 24 8) = _ from wc 24 _ cdp_mem]
        show _ = gOf σH env 23
        rw [e23]; simp
      · rw [show Sym.eval _ (.load 5 32 8) = _ from wc 32 _ csl_mem]
        show _ = gOf σH env 24
        rw [e24]; simp
    · intro q hq
      simp only [head0, head, base, frameAlign, List.mem_singleton] at hq
      subst hq
      show ((gOf σH env 20 + BitVec.ofInt 64 8) &&& BitVec.ofNat 64 31).toNat < 1
      rw [e20, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel, BitVec.toNat_and,
        show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := hx.fr_toNat.1
      omega
end

end

end ProverAsm.Witness.X64.Tramp.Run
