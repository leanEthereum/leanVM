module

public import ProverX64V3Clmul.Ntt.Deep.Facts
public import ProverX64V3Clmul.Ntt.Deep.Acc
public import ProverX64V3Clmul.Ntt.Scratch.Ctx
public import ProverAsm.Runtime.FirstDispatch
public import Elf.X64.Sym.Cfg.Call2

/-!
# `DeepPass::in_place`'s closure: the claim between its steps

`RunAt t G σ l d`: the claim before task `t` in the machine `d`: the sink's calls' accumulator `Acc` (the bytes
`G` unstated, the runtime at `σ`, worker `0`'s line `l`), worker `0`'s scratch holding `l`, the window's words
those of the effects before `t`, memory changed since the entry only on the bytes a claim may change (`Wr`), the
direction flag clear. `Run t d` hides `G`, `σ` and `l`.

- `run_start`: the entry;
- `run_stack`: a step that writes only the claim's stack;
- `run_rt0`: a call into the runtime that takes no gift and keeps the live blocks (`__tls_get_addr`), on a stack
  below the claim's;
- `run_rs`, `run_E`: the job's regions hold their entry bytes, so `E` holds.

`callEff_rt`: `CallEff.of_rtpost` for a call whose scratch stack overlaps the caller's frame (the closure calls
the runtime with RSP `48` bytes above the frame's base): the overlap is in the callee's ranges `clim`.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.HandOver (Acc Safe acc_stack acc_start some_none live_not_rtMem isNone_of_kept
  inRange_add' inRange_one)

@[expose] public section

namespace DCtx

variable (x : DCtx)

section
variable [Kraken.Labels]

/-- **The bytes a claim may change** from its start: `Stk`, the window, the sink's bytes, its heap's blocks at the
start, and the memory the runtime could change then (`RtMem`). -/
def Wr (p : BitVec 64) : Prop :=
  x.Stk p ∨ InRange x.w (8 * x.len) p ∨ x.Jx p ∨ HeapAt x.H x.m0.dmem p ∨ RtMem x.σ0 x.T x.lines x.m0.dmem p

/-- **The claim with the effects `Em` so far**, the bytes `G` unstated, the runtime at `σ`, worker `0`'s line
`l`. -/
structure RunE (Em : DataMem) (G : BitVec 64 → Prop) (σ : RtState) (l : BitVec 64 × Nat) (d : MachineData) :
    Prop where
  acc : Acc x.rt x.Stk x.σ0 x.T x.lines (Function.update x.lines 0 l) x.m0 x.j x.Jx x.H G σ d.dmem Em
  scr : ScratchAt d.dmem x.cell0 l
  win : x.WinEq d.dmem Em
  wr : SameOutside x.m0.dmem d.dmem x.Wr
  df : d.df = false
  /-- A block the claim's heap gained since the start is apart from worker `0`'s line. -/
  lineHeap : ∀ b ∈ x.H d.dmem, b ∉ x.σ0.live → ∀ p, InRange b.1 b.2 p →
    ¬ InRange (lineBlock l).1 (lineBlock l).2 p
  /-- Worker `0`'s line at the start, if live, is its line now or a block of the claim's heap. -/
  lineOld : lineBlock (x.lines 0) ∈ σ.live →
    lineBlock (x.lines 0) = lineBlock l ∨ lineBlock (x.lines 0) ∈ x.H d.dmem

/-- **The claim before task `t`**: the effects of the tasks before it. -/
abbrev RunAt (t : Nat) (G : BitVec 64 → Prop) (σ : RtState) (l : BitVec 64 × Nat) (d : MachineData) : Prop :=
  x.RunE (x.E t) G σ l d

/-- The claim before task `t`. -/
def Run (t : Nat) (d : MachineData) : Prop := ∃ G σ l, x.RunAt t G σ l d

end

end DCtx

end

public section

/-- **A call into the runtime whose scratch stack overlaps the caller's frame** is a `CallEff`: as
`CallEff.of_rtpost` with the scratch bytes in the callee's ranges `clim` of the caller's regions left to
`clim`; the other scratch bytes are outer memory (`hscr`), and each byte of a region on the scratch stack is in
`clim` (`hin`). -/
theorem callEff_rt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {d1 d2 m0 : MachineData} {E : Env} {Out : BitVec 64 → Prop} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Out a ∨ Unm m0 a)
    (hscr : ∀ a, scratch d1 S a → ¬ InLim E clim a → Out a ∨ Unm m0 a)
    (hG : ∀ a, G a → Out a ∨ Unm m0 a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ G (b + BitVec.ofNat 64 i)))
    (hin : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, scratch d1 S (b + BitVec.ofNat 64 i) → InLim E clim (b + BitVec.ofNat 64 i)) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ (scratch d1 S a ∧ ¬ InLim E clim a) ∨ G a ∨ (d1.dmem.get? a).isNone) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => by
    by_cases hl : InLim E clim a
    · exact .inl hl
    · refine .inr (.inl ?_)
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨h, hl⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  rc a h := by
    rcases h with h | ⟨h, hl⟩ | h | h
    · exact hown a h
    · exact hscr a h hl
    · exact hG a h
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk0 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  apart r b n hr i hi h := by
    rcases h with h | ⟨h, hl⟩ | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact hl (hin r b n hr i hi h)
    · exact happ r b n hr i hi (.inr h)
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2
  saved := hpost.1.1

/-- **The runtime's precondition for a smaller stack.** -/
theorem rtPre_mono [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ : RtState} {m : MachineData}
    (h : RtPre rt S σ m) (hle : S' ≤ S) : RtPre rt S' σ m :=
  ⟨ProverX64V3Clmul.Runtime.StackOk.mono h.1 hle, h.2.1, h.2.2.1,
    fun p hp ↦ h.2.2.2.1 p (scratchRet_mono h.1.1 hle hp), h.2.2.2.2.1,
    fun l hl i hi hp ↦ h.2.2.2.2.2 l hl i hi (scratchRet_mono h.1.1 hle hp)⟩

namespace DCtx

variable [Host] {x : DCtx}

/-- **A `Safe` byte off a runtime call's scratch stack is kept by the call**, which takes no gift. -/
theorem rt_keep {L : Nat → BitVec 64 × Nat} {G : BitVec 64 → Prop} {σ σ' : RtState} {d1 d2 : MachineData}
    {E : DataMem} {Sc : Nat}
    (acc : Acc x.rt x.Stk x.σ0 x.T x.lines L x.m0 x.j x.Jx x.H G σ d1.dmem E)
    (hpost : RtPost x.rt Sc σ σ' (fun _ ↦ False) d1 d2) {p : BitVec 64}
    (hs : Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p) (hns : ¬ scratch d1 Sc p) : d2.dmem.get? p = d1.dmem.get? p :=
  hpost.2.2.2.1 p fun hw ↦ by
    rcases hw with h1 | h1 | h1 | h1
    · exact acc.safe_not_own hs h1
    · exact hns h1
    · exact h1
    · exact some_none (acc.kept p hs.2.2.1) h1

section
variable (hx : x.Ok)
include hx

/-- The runtime's precondition at the claim's entry. -/
theorem Ok.rtPre : RtPre x.rt x.S x.σ0 x.m0 :=
  ⟨hx.stackOk, hx.rtAt.1, hx.rtAt.2.1, fun p hp ↦ (hx.offRt p (.inr hp)).1, hx.rtAt.2.2,
    fun l hl i hi hp ↦ (hx.offRt _ (.inr hp)).2.1 l hl i hi (inRange_one.mpr rfl)⟩

/-- **The sink's bytes are none of the memory the runtime could change** at the claim's start. -/
theorem Ok.jx_rtMem {p : BitVec 64} (hp : x.Jx p) : ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := by
  have hor := hx.offRt p (.inl (jx_jb hp))
  obtain ⟨hs, hj⟩ := hp
  obtain ⟨s, hss⟩ := Option.isSome_iff_exists.mp hs
  have hmap : (x.m0.dmem.get? p).isSome :=
    (hx.ctx hss).1.seq.mapped _ p ((DArgs.inv_iff.mp hx.inv).2.1 s (by rw [hss]; rfl)) hj
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact hor.1 h1
  · exact some_none hmap h1
  · exact hor.2.2 i hi (.inr h1)

/-- **The claim at its entry.** -/
theorem Ok.run_start : x.RunAt x.c.start (fun _ ↦ False) x.σ0 (x.lines 0) x.m0 := by
  have hacc := acc_start (Stk := x.Stk) (J := x.Jx) hx.jrefl hx.rtAt (fun b hb ↦ (hx.heap.1 b hb).1)
    fun i hi hpos ↦ (hx.tls i hi).2.1 hpos
  refine ⟨?_, (hx.tls 0 hx.T_pos).1, fun i _ ↦ by rw [E_start], SameOutside.refl _ _, hx.df,
    fun b hb hn ↦ absurd (hx.heap.1 b hb).1 hn, fun _ ↦ .inl rfl⟩
  rw [Function.update_eq_self, E_start]
  exact hacc

/-- **A step that writes only the claim's stack** keeps the claim, the stack now unstated. -/
theorem Ok.run_stack {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat}
    {d d' : MachineData} (h : x.RunE Em G σ l d) {W : BitVec 64 → Prop} (hW : ∀ p, W p → scratch x.m0 x.S p)
    (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) :
    x.RunE Em (fun p ↦ G p ∨ x.Stk p) σ l d' := by
  obtain ⟨acc, hH⟩ := acc_stack h.acc hx.heapReads (fun p hp ↦ hx.stk_safe hp) (fun p hp ↦ hx.stk_got hp)
    (hs.mono fun p hp ↦ .inl (hW p hp)) hk
  refine ⟨acc, h.scr.of_sameOutside hk hs fun i hi _ hw ↦ ?_, fun i hi ↦ ?_,
    (h.wr.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ .inl (.inl (hW p hw)), hdf,
    fun b hb ↦ h.lineHeap b (hH ▸ hb), fun hl ↦ (h.lineOld hl).imp_right fun hb ↦ hH ▸ hb⟩
  · exact (hx.offRt _ (.inr (hx.scratch_ret (hW _ hw)))).2.2 0 hx.T_pos (.inl (inRange_add' hi))
  · rw [hs _ fun hw ↦ hx.stackJ _ (hx.scratch_ret (hW _ hw)) (.inl (win_mem (inRange_add' hi)))]
    exact h.win i hi

/-- **A call into the runtime** that takes no gift and keeps the live blocks, its scratch stack inside the claim's:
the claim continues, the call's writes now unstated. -/
theorem Ok.run_rt0 {Em : DataMem} {G : BitVec 64 → Prop} {σ σ' : RtState} {l : BitVec 64 × Nat}
    {d1 d2 : MachineData} {Sc : Nat} (h : x.RunE Em G σ l d1) (hpost : RtPost x.rt Sc σ σ' (fun _ ↦ False) d1 d2)
    (hlive : σ'.live = σ.live) (hhole : HoleKept d1 d2) (hstk : ∀ p, scratch d1 Sc p → scratch x.m0 x.S p)
    (hdf : d2.df = false) :
    x.RunE Em (fun p ↦ G p ∨ (σ.own p ∨ scratch d1 Sc p ∨ False ∨ (d1.dmem.get? p).isNone)) σ' l d2 := by
  have acc := h.acc
  have hs : SameOutside d1.dmem d2.dmem fun p ↦ σ.own p ∨ scratch d1 Sc p ∨ False ∨ (d1.dmem.get? p).isNone :=
    hpost.2.2.2.1
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hWJ : ∀ p, (σ.own p ∨ scratch d1 Sc p ∨ False ∨ (d1.dmem.get? p).isNone) → ¬ x.Jx p := by
    rintro p (h1 | h1 | h1 | h1) hj
    · exact hx.jx_rtMem hj (acc.own p h1)
    · exact hx.stackJ p (hx.scratch_ret (hstk p h1)) (jx_jb hj)
    · exact h1
    · exact hx.jx_rtMem hj (.inr (.inl (isNone_of_kept acc.kept h1)))
  have hWH : ∀ p, (σ.own p ∨ scratch d1 Sc p ∨ False ∨ (d1.dmem.get? p).isNone) →
      ∀ b ∈ x.H d1.dmem, ¬ InRange b.1 b.2 p := by
    rintro p (h1 | h1 | h1 | h1) b hb hin
    · exact (live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).1 h1
    · exact acc.safe_not_heap (hx.stack_safe (hx.scratch_ret (hstk p h1))) b hb hin
    · exact h1
    · exact some_none (live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).2 h1
  have hH : x.H d2.dmem = x.H d1.dmem :=
    (hx.heapReads d1.dmem d2.dmem fun p hp ↦ (hs p fun hw ↦ hp.elim (hWJ p hw)
      fun ⟨b, hb, hin⟩ ↦ hWH p hw b hb hin).symm).symm
  refine ⟨acc_rt0 acc ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩ hlive (fun p ho ↦ ?_) hk hs hH (fun p hw ↦ ?_)
      hWJ hWH hhole,
    h.scr.of_sameOutside hk hs fun i hi _ hw ↦ ?_, fun i hi ↦ ?_, (h.wr.trans hs).mono fun p hp ↦ ?_, hdf,
    fun b hb ↦ h.lineHeap b (hH ▸ hb), fun hl ↦ (h.lineOld (hlive ▸ hl)).imp_right fun hb ↦ hH ▸ hb⟩
  · rcases hpost.2.2.2.2.1 p ho with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · exact h1.elim
  · rcases hw with h1 | h1 | h1 | h1
    · exact .inr ⟨acc.own p h1, fun ⟨b, hb, _, _, hin⟩ ↦ (live_not_rtMem acc.rtAt hb hin).1 h1⟩
    · exact .inl (.inl (hstk p h1))
    · exact h1.elim
    · exact .inr ⟨.inr (.inl (isNone_of_kept acc.kept h1)),
        fun ⟨b, hb, _, _, hin⟩ ↦ some_none (live_not_rtMem acc.rtAt hb hin).2 h1⟩
  · have hc : InRange x.cell0 scratchCellBytes (x.cell0 + BitVec.ofNat 64 i) := inRange_add' hi
    rcases hw with h1 | h1 | h1 | h1
    · exact acc.safe_not_own (hx.cell_safe hx.T_pos hc) h1
    · exact (hx.offRt _ (.inr (hx.scratch_ret (hstk _ h1)))).2.2 0 hx.T_pos (.inl hc)
    · exact h1
    · exact some_none (acc.kept _ (hx.cell_safe hx.T_pos hc).2.2.1) h1
  · have hwin := win_mem (x := x) (inRange_add' hi)
    rw [rt_keep acc hpost (hx.jb_safe hwin) fun h1 ↦ hx.stackJ _ (hx.scratch_ret (hstk _ h1)) (.inl hwin)]
    exact h.win i hi
  · rcases hp with h1 | h1 | h1 | h1 | h1
    · exact h1
    · exact .inr (.inr (.inr (.inr (acc.own p h1))))
    · exact .inl (.inl (hstk p h1))
    · exact h1.elim
    · exact .inr (.inr (.inr (.inr (.inr (.inl (isNone_of_kept acc.kept h1))))))

/-- **The job's regions hold their entry bytes** along the claim. -/
theorem Ok.run_rs {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat} {d : MachineData}
    (h : x.RunE Em G σ l d) {p : BitVec 64} (hp : InRegions x.rs p) : d.dmem.get? p = x.m0.dmem.get? p := by
  have hj : InRegions (x.rs ++ [x.win]) p := let ⟨r, hr, hin⟩ := hp; ⟨r, List.mem_append_left _ hr, hin⟩
  have hsf := hx.jb_safe hj
  refine h.wr p fun hw ↦ ?_
  rcases hw with (h1 | h1) | h1 | h1 | h1 | h1
  · exact hx.stackJ p (hx.scratch_ret h1) (.inl hj)
  · exact (hx.offRt p (.inl (.inl hj))).2.2 0 hx.T_pos (.inl h1)
  · exact hx.winApart p hp h1
  · exact hsf.1 h1
  · obtain ⟨b, hb, hin⟩ := h1
    exact hsf.2.2.2.1 b hb hin
  · exact hsf.not_rtMem h1

/-- **The invariant's clauses on the job's regions** along the claim. -/
theorem Ok.run_E {Em : DataMem} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat} {d : MachineData}
    (h : x.RunE Em G σ l d) : x.toDArgs.E d.dmem :=
  (DArgs.inv_iff.mp hx.inv).1.of_agree (fun _ hp ↦ hx.run_rs h hp)
    fun i hi ↦ h.acc.kept _ ((DArgs.inv_iff.mp hx.inv).1.2.2.2.2.2.1 i hi)

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
