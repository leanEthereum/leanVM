module

public import ProverAsm.Runtime.X64.Reserve
public import Elf.X64.Sym.Cfg.RtKeep
import Elf.X64.Sym.Cfg.RtPost
public meta import ProverAsm.Runtime.X64.Reserve

/-!
# `RawVec<T>::grow_one`, every copy (x86-64)

`RawVec<T>::grow_one(&mut vec.buf)` (RDI) is compiled into each crate for each element type `T`,
27 instructions (26 in a copy whose `finish_grow` takes no alignment) that differ only in their
labels, the `finish_grow` they call, and the element's layout they pass it: the new capacity is twice the old one, at least 4 (`ncapS`); `finish_grow`
regrows the block; on success the `RawVecInner` takes the new capacity and block, on an error the
run reaches `handle_error`, a stop. One proof serves every copy (`grow_one_gen`), from two walks
of the copy that a copy's module checks:

- the entry's walk reaches the call of `finish_grow`, returning to directive `n`, with the one leaf
  `callLeaf fgL a8 r9 n`: R8 the immediate `a8`, R9 the immediate `b` (`r9 = some b`) or the
  caller's R9 (`r9 = none`, a copy whose `finish_grow` takes only the size, in R8, and `n = 15`);
- the walk after the call has the leaves `postLeaves n`.

`finish_grow`'s contract is a hypothesis in any shape `Pre` that the state at the call meets
(`hbr`, from `FgCore`, the facts that do not depend on the layout's registers);
`grow_one_fg` instantiates it with lane A's `FgSpec` (`FinishGrow.lean`), for the copies that pass
the alignment in R8 and the size in R9.

The proof is ExecOnce2's (`ProverX64V3Clmul/Execute/GrowOneCore.lean`, `prover-fv/b-execonce`)
for `RawVec<Box<[Cell; PAGE]>>`, over the element's size and alignment: the same cuts (`entry`,
`post`), the same frame (two pushes, 24 bytes, the callee's return slot: 48 bytes), and lane A's
`Reserve.lean` lemmas that do not mention `ReservePreFor`.
-/

namespace ProverAsm.Runtime.X64.GrowOne

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Runtime.X64.Reserve (OutR EntR frameR cut_regionsR not_entR RtAtR
  bytesAt_prefix apart_of wordAt_at g0R inLim_frame inLim_outR load_wordAt wordAt_of_bytes)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

set_option Elab.async false

public section

@[expose] public section

/-- The entry: the frame (48 bytes), region 1 the `RawVecInner` (RDI, 16 bytes); the call of
`finish_grow` returns to directive `n` (16, or 15 in a copy that passes no alignment). -/
def entry (n : Nat) : Cut2 := Cut2.entry 48 [(5, 16)] [] [] n

/-- After `finish_grow`: R14 the new capacity (ghost 20), the result's tag (ghost 21) and pointer
(ghost 22); the call of `handle_error` returns to `n + 13`. -/
def post (n : Nat) : Cut2 where
  i := n
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 20), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r15, .var 15)]
  words := ProverAsm.Runtime.X64.Reserve.frameWords ++ [⟨0, 8, 8, .var 21⟩, ⟨0, 16, 8, .var 22⟩]
  dirty := [(0, 0, 48)]
  ret := n + 13

/-- Twice the capacity. -/
def dblS : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 0 8)

/-- The new capacity (R14, RCX at the call of `finish_grow`): twice the old one, at least 4. -/
def ncapS : Sym := .ite (.not (.cmp .ult .W64 dblS (.lit 5))) dblS (.lit 4)

/-- R9 at the call: the immediate `b`, or the caller's R9 (ghost 9). -/
def r9Sym : Option Nat → Sym
  | some b => .lit b
  | none => .var 9

/-- **The entry walk's leaf**: the call of `fgL`, R8 the immediate `a8`, R9 `r9Sym r9`; RCX and
R14 the new capacity, RSI and RDX the old capacity and pointer, RDI `out` (the frame at 8), RBX the
`RawVecInner`; the frame holds the return address and the pushed RBX and R14. -/
def callLeaf (fgL : Label) (a8 : Nat) (r9 : Option Nat) (n : Nat) : Leaf where
  conds := []
  S :=
    { regs := [some dblS, some (.ptr 1 0), some ncapS, some (.load 1 8 8), some (.load 1 0 8),
        some (.ptr 0 8), some (.ptr 0 0), some (.var 7), some (.lit a8),
        some (r9Sym r9), some (.var 10), some (.var 11), some (.var 12), some (.var 13),
        some ncapS, some (.var 15)]
      flags :=
        { cf := some (.cmp .ult .W64 dblS (.lit 5)), zf := some (.cmp .eq .W64 dblS (.lit 5)),
          sf := some (.msb .W64 (.bin .sub .W64 dblS (.lit 5))),
          of := some (.cmp .subV .W64 dblS (.lit 5)) }
      mem := [⟨0, 0, 8, .retAddr⟩, ⟨0, 32, 8, .var 1⟩, ⟨0, 40, 8, .var 14⟩]
      regions := [56, 16]
      known := [⟨0, 48, 8, .var 16⟩] }
  stop := .call fgL n

/-- The tag's test after `finish_grow`: its low 4 bytes are `1`. -/
def tagS : Sym := .un (.bytes 0 4) .W64 (.var 21)

/-- The frame's words the walk after the call knows: the pushed R14, RBX and the return address,
and `finish_grow`'s result. -/
def knownP : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 1⟩, ⟨0, 8, 8, .var 21⟩,
    ⟨0, 16, 8, .var 22⟩]

/-- **The walk after `finish_grow`'s leaves**, from directive `n`: the error, the call of
`handle_error` (RDI and RSI the error's two words); else the `RawVecInner` takes the new capacity
and pointer, and the function returns. -/
def postLeaves (n : Nat) : List Leaf :=
  [{ conds := [(.cmp .eq .W32 tagS (.lit 1), true)]
     S :=
      { regs := [some (.reg .rax), some (.ptr 1 0), some (.reg .rcx), some (.reg .rdx),
          some (.load 0 24 8), some (.var 22), some (.ptr 0 0), some (.var 7), some (.reg .r8),
          some (.reg .r9), some (.reg .r10), some (.reg .r11), some (.var 12), some (.var 13),
          some (.var 20), some (.var 15)]
        flags :=
          { cf := some (.cmp .ult .W32 tagS (.lit 1)), zf := some (.cmp .eq .W32 tagS (.lit 1)),
            sf := some (.msb .W32 (.bin .sub .W32 tagS (.lit 1))),
            of := some (.cmp .subV .W32 tagS (.lit 1)) }
        mem := [⟨0, 0, 8, .retAddr⟩]
        regions := [56, 16]
        known := knownP }
     stop := .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" (n + 13) },
   { conds := [(.cmp .eq .W32 tagS (.lit 1), false)]
     S :=
      { regs := [some (.var 22), some (.var 1), some (.reg .rcx), some (.reg .rdx), some (.reg .rsi),
          some (.reg .rdi), some (.ptr 0 56), some (.var 7), some (.reg .r8), some (.reg .r9),
          some (.reg .r10), some (.reg .r11), some (.var 12), some (.var 13), some (.var 14),
          some (.var 15)]
        flags :=
          { cf := some (.cmp .addC .W64 (.lit 24) (.ptr 0 8)),
            zf := some (.cmp .eq .W64 (.ptr 0 32) (.lit 0)), sf := some (.msb .W64 (.ptr 0 32)),
            of := some (.cmp .addV .W64 (.lit 24) (.ptr 0 8)) }
        mem := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 22⟩]
        regions := [56, 16]
        known := knownP }
     stop := .ret (.var 16) }]

/-- **What the state at the call of `finish_grow` shows**, for elements of `size` bytes, the
runtime at `σ`, `S` bytes of the callee's stack and the `RawVecInner` `h`: `FinishGrow.FgPre` but
its layout registers (R8, R9), with RCX the new capacity. -/
def FgCore [Kraken.Labels] (rt : Runtime) (S size : Nat) (σ : RtState) (h : VecHdr)
    (m : MachineData) : Prop :=
  let out := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ (reg m .rcx).toNat = max (2 * h.cap.toNat) 4 ∧
    8 ≤ nbOf size m ∧ BlocksLive σ m.dmem (old size m) ∧ Mapped m.dmem out 24 ∧ NoWrap out 24 ∧
    Apart out 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ i < 24, ¬σ.own (out + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ old size m, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ Apart r.1 r.2 out 24) ∧
    GotApart out 24

/-- After `finish_grow`: the new capacity (ghost 20); the tag (ghost 21) is `1`, with the error's
alignment word (ghost 22) not `0` when the layout is valid (`AllocError`), or `0` and the pointer
(ghost 22) the new block. -/
def PostG [Host] (rt : Runtime) (σ0 : RtState) (S size : Nat) (h : VecHdr) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = max (2 * h.cap.toNat) 4 ∧
    ((g 21 = 1#64 ∧ (size * (g 20).toNat + 8 ≤ 2 ^ 63 → g 22 ≠ 0)) ∨
      (g 21 = 0#64 ∧ ∃ σ1, RtAtR rt σ0 size h m0 σ1 d ∧ HoleKept m0 d ∧
      size * (g 20).toNat < 2 ^ 63 ∧ g 22 ≠ 0 ∧ (g 22).toNat % 8 = 0 ∧
      Handed S σ0 σ1 (InRegions (h.block size)) m0 d (g 22) (size * (g 20).toNat) ∧
      BytesAt d.dmem (g 22) (NativeRustcX64.bytesOf m0.dmem h.ptr (size * h.cap.toNat)) ∧
      σ1.live = (g 22, size * (g 20).toNat) :: (h.block size).foldl List.erase σ0.live))

end

/-- **The new capacity**: `max (2 · cap) 4`, for a capacity below `2^63`. -/
theorem ncap_spec [Kraken.Labels] {env : Env} {c : Nat} (hc : (env.load 1 0 8).toNat = c)
    (hc63 : c < 2 ^ 63) : (ncapS.eval env).toNat = max (2 * c) 4 := by
  have hd : (dblS.eval env).toNat = 2 * c := by
    simp only [dblS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add, hc]
    omega
  have e : ncapS.eval env = if (!(dblS.eval env).ult (BitVec.ofNat 64 5)) = true then dblS.eval env
      else BitVec.ofNat 64 4 := by
    simp only [ncapS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [e, ProverAsm.Runtime.X64.Reserve.ult_eq]
  have h5 : (BitVec.ofNat 64 5).toNat = 5 := rfl
  rw [hd, h5]
  split
  · rename_i hh
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hh
    rw [hd]
    omega
  · rename_i hh
    have h2 : 2 * c < 5 := Classical.byContradiction fun hn ↦ hh (by simp [hn])
    show (BitVec.ofNat 64 4).toNat = _
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## The contract's parts -/

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf size align : Nat} {σ0 : RtState}
  {h : VecHdr} {m0 : MachineData} {code : List Directive} {jt : List (Nat × Nat)} {fgL : Label}
  {a8 : Nat} {r9 : Option Nat} {Pre : RtState → MachineData → Prop} {n : Nat}

/-- The precondition's parts. -/
theorem pre_partsG (hpre : GrowOnePreFor size rt S σ0 h m0) :
    (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ S ≤ (rspOf m0).toNat ∧ NoWrap (reg m0 .rdi) 16 ∧
      Apart (reg m0 .rdi) 16 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ r ∈ h.block size, NoWrap r.1 r.2 ∧ Apart (reg m0 .rdi) 16 r.1 r.2 ∧
        Apart (rspOf m0 - BitVec.ofNat 64 S) (S + 8) r.1 r.2) := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, hlive, ⟨hnw, hpw⟩, -⟩ := hpre
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
  obtain ⟨⟨hst, hold⟩, hold2, -⟩ := hpw
  refine ⟨hS1, hS0, hnw (reg m0 .rdi, 16) (by simp), hst, fun r hr => ⟨(hlive r hr).2.2, hold r hr, hold2 r hr⟩⟩

/-- An address of the stack, the return address included, is data memory, not the runtime's and
not the old block. -/
theorem stack_okG (hpre : GrowOnePreFor size rt S σ0 h m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InRegions (h.block size) a := by
  obtain ⟨-, ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨-, -, -, -, hold⟩ := pre_partsG hpre
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_, fun ⟨r, hr, hin⟩ => ?_⟩
  · unfold scratchRet InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · obtain ⟨hnw, -, hap⟩ := hold r hr
    rw [inRange_nat hnw] at hin
    unfold Apart at hap
    rw [hlo] at hap
    omega

/-- **The regions of the cuts are the function's**, do not wrap and are apart. -/
theorem frame_factsG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) :
    (∀ x ∈ frameR m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, EntR σ0 S size h m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameR m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hS1, hS0, hnwa, hapa, hold⟩ := pre_partsG hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hraw := hpre.2.2.1
  have hno := hpre.2.2.2.2.2.2.1
  unfold Apart at hapa
  unfold NoWrap at hnwa
  rw [hlo] at hapa
  have hent : ∀ a : BitVec 64, (m0.dmem.get? a).isSome → ¬σ0.own a →
      ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48) →
      ¬InRegions (h.block size) a → EntR σ0 S size h m0 a := by
    intro a hm ho hb hr
    refine ⟨hm, fun hc => hc.elim ho fun hc => hc.elim (fun hc => hb ?_) hr⟩
    rw [inRange_iff (by rw [hlo]; omega), hlo] at hc
    omega
  refine ⟨?_, ?_⟩
  · simp only [frameR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [h48]; omega, fun i hi => ?_⟩, ⟨hnwa, fun i hi => ?_⟩⟩
    · have ht : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 48 + i := by rw [toNat_add_ofNat _ _ (by omega), h48]
      obtain ⟨hm, ho, hr⟩ := stack_okG hpre (a := rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
        (by omega) (by omega)
      exact hent _ hm ho (by omega) hr
    · have ht : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      have hm : (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := by
        by_cases hi8 : i < 8
        · exact hraw.1.1 i hi8
        · have := hraw.2.1 (i - 8) (by omega)
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
      have hin0 : InRange (reg m0 .rdi) 16 (reg m0 .rdi + BitVec.ofNat 64 i) := by
        rw [inRange_nat (by unfold NoWrap; omega)]; omega
      refine hent _ hm (hno _ ⟨_, List.mem_singleton_self _, hin0⟩) (by omega) fun ⟨r, hr, hin⟩ => ?_
      obtain ⟨hnw, hap, -⟩ := hold r hr
      rw [inRange_nat hnw] at hin
      unfold Apart at hap
      omega
  · simp only [frameR, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Apart, List.Pairwise.nil, and_true, false_implies, implies_true]
    rw [h48]
    have := Nat.sub_add_cancel hS0
    have := Nat.sub_add_cancel (show 48 ≤ (rspOf m0).toNat by omega)
    omega

/-- The regions are the function's bytes. -/
theorem regions_entG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S)
    {rs : List Region} (he : rs = frameR m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, EntR σ0 S size h m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at hr
  exact (frame_factsG hpre hS).1 _ (List.mem_of_getElem? hr)

/-- A byte a walk wrote is the function's. -/
theorem inLim_entG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameR m0) {L : List (Nat × Nat × Nat)} (hL : L.all ProverAsm.Runtime.X64.Reserve.okq = true)
    {a : BitVec 64} (hin : InLim env L a) : EntR σ0 S size h m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [ProverAsm.Runtime.X64.Reserve.okq] at hq' <;>
      simp [frameR] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_entG hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- **The entry.** -/
theorem entry_atG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {ret : Nat} :
    At2 k m0 48 (OutR σ0 S size h m0) NoH (Cut2.entry 48 [(5, 16)] [] [] ret)
      (fun _ d => d.df = false) (g0R m0) ⟨m0, Host.addrOf k⟩ := by
  have hreg : (Cut2.entry 48 [(5, 16)] [] [] ret).regions (g0R m0) = frameR m0 := by
    show [(g0R m0 17, 56), (g0R m0 5, 16)] = _
    rw [g0R, entryG_low (by decide), entryG_low (by decide)]
    show [(fixedG m0 48 17, 56), (fixedG m0 48 Reg64.rdi.idx, 16)] = _
    rw [fixedG_reg]
    rfl
  obtain ⟨h1, h2⟩ := frame_factsG hpre hS
  have he : ((Cut2.entry 48 [(5, 16)] [] [] ret).envAt k (entryG m0 48 []) m0).regions =
      frameR m0 := hreg
  exact At2.entry2 (rest := [(5, 16)]) (labs := []) (lw := []) (ret := ret) (ro := [])
    (wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2))
    (fun w hw => by cases hw)
    (fun _ _ _ hr i hi => (regions_entG hpre hS hreg hr).2 i hi |>.2) hpre.1

/-- A byte of the stack, the return address included, is no byte of the runtime's GOT slots. -/
theorem not_got_stackG (hpre : GrowOnePreFor size rt S σ0 h m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  intro l hl i hi ha
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩, -⟩ := id hpre
  refine hoff l hl i hi ?_
  rw [← ha]
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A write to the frame's first 48 bytes is no byte of the runtime's GOT slots. -/
theorem frame_not_gotG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameR m0) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env [(0, 0, 48)] (gotAddr l + BitVec.ofNat 64 i) :=
  fun l hl i hi hin => by
    have hS0 := (pre_partsG hpre).2.1
    have := inLim_frame (by omega) he hin
    exact not_got_stackG hpre (by omega) (by omega) l hl i hi rfl

/-- A write to the `RawVecInner` (region 1) is no byte of the runtime's GOT slots. -/
theorem raw_not_gotG (hpre : GrowOnePreFor size rt S σ0 h m0) {env : Env}
    (hb1 : env.regions[1]? = some (reg m0 .rdi, 16)) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env [(1, 0, 16)] (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi hin
  obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := hin
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb1, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  refine hpre.2.2.2.2.2.2.2 l hl i hi ?_
  rw [inRange_nat (pre_partsG hpre).2.2.1]
  simp only at hq1 hq2
  omega

/-- **A callee's stack**: entered with RSP 48 bytes below the entry's. -/
theorem rtpre_calleeG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : Sf + 48 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sf σ0 d := by
  obtain ⟨-, ⟨⟨hS0, hS1, hmap⟩, -, hla, -⟩, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hin : ∀ a, scratchRet d Sf a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := fun a ha => by
    unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    omega
  refine ⟨⟨by rw [hd, h48]; omega, by rw [hd, h48]; omega, fun i hi => ?_⟩, hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs,
    fun l hl i hi ha => not_got_stackG hpre (hin _ ha).1 (hin _ ha).2 l hl i hi rfl⟩
  · have := hk _ (hmap (S - 48 - Sf + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 - Sf + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h48]; omega), rsp_sub (by omega), h48,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    exact (stack_okG hpre (a := a) (by omega) (by omega)).2.1 ho


/-- **The entry's walk**: the call of `finish_grow`, to the cut after it. -/
theorem entry_step {al : Nat} (hp : NativeRustcX64.Placed code k)
    (hE : run code jt [] (entry n).i (entry n).S = some [callLeaf fgL a8 r9 n])
    (hfg : ∀ σ, Spec (Kraken.label! fgL) (Pre σ) (FgPostAl al rt Sf size σ)) (hfa : 0 < al ∧ al ≤ 8)
    (hbr : ∀ σ m, FgCore rt Sf size σ h m → reg m .r8 = BitVec.ofNat 64 a8 →
      (∀ b, r9 = some b → reg m .r9 = BitVec.ofNat 64 b) → Pre σ m)
    (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hpre : GrowOnePreFor size rt S σ0 h m0) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 48 (OutR σ0 S size h m0) NoH (post n) (PostG rt σ0 S size h m0) g' st' (rtRel (Reserve.RlsR σ0 size h)))
      ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA : At2 k m0 48 (OutR σ0 S size h m0) NoH (entry n) (fun _ d => d.df = false) (g0R m0)
      ⟨m0, Host.addrOf k⟩ := entry_atG (k := k) hpre hS48
  obtain ⟨hS1, hS0, hnwa, hapa, holdp⟩ := pre_partsG hpre
  have hreg : ((entry n).envAt k (g0R m0) m0).regions = frameR m0 :=
    cut_regionsR (c := entry n) rfl hA.fixed
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine At2.walk hp hA (cuts := []) (jt := jt) hE ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show ((entry n).envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := (entry n).envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hb1 : ((entry n).envAt k (g0R m0) m0).base 1 = reg m0 .rdi :=
    Env.base_eq (env := (entry n).envAt k (g0R m0) m0) (n := 16) (by rw [hreg]; rfl)
  have hraw := hpre.2.2.1
  have hrsi1 : reg st1.data .rsi = h.cap := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi (.load 1 0 8) rfl]
    show ((entry n).envAt k (g0R m0) m0).load 1 0 8 = _
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hrdx1 : reg st1.data .rdx = h.ptr := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx (.load 1 8 8) rfl]
    show ((entry n).envAt k (g0R m0) m0).load 1 8 8 = _
    rw [load_wordAt (by rw [hb1]; exact hraw.2), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdi1 : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 0 8) rfl]
    show ((entry n).envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (env := (entry n).envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    rfl
  have hout : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 40 := by
    rw [hrdi1, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
    omega
  have hrcx1 : reg st1.data .rcx = ncapS.eval ((entry n).envAt k (g0R m0) m0) := hm.regs .rcx ncapS rfl
  have hncap : (ncapS.eval ((entry n).envAt k (g0R m0) m0)).toNat = max (2 * h.cap.toNat) 4 :=
    ncap_spec (by
      rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1)]
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.cap.isLt)
      (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < size)) hpre.2.2.2.1)
  have hr8 : reg st1.data .r8 = BitVec.ofNat 64 a8 := hm.regs .r8 (.lit a8) rfl
  have hr9 : ∀ b, r9 = some b → reg st1.data .r9 = BitVec.ofNat 64 b := by
    rintro b rfl
    exact hm.regs .r9 (.lit b) rfl
  have hhdr : ProverAsm.Runtime.X64.FinishGrow.hdr st1.data = h := by
    cases h; simp only [ProverAsm.Runtime.X64.FinishGrow.hdr, hrsi1, hrdx1]
  have hold1 : ProverAsm.Runtime.X64.FinishGrow.old size st1.data = h.block size := by
    unfold ProverAsm.Runtime.X64.FinishGrow.old; rw [hhdr]
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) rfl
  have hfr : ∀ a, InLim ((entry n).envAt k (g0R m0) m0) [(0, 0, 48)] a →
      (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat :=
    fun a hin => inLim_frame (by omega) hreg hin
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
    hso1 a fun hin => (stack_okG hpre (by have := (hfr a hin).1; omega)
      (by have := (hfr a hin).2; omega)).2.1 ha
  have hPc := rtpre_calleeG hpre hS hrsp hk1 hinv
    (ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.2.1.2.2.2.2.1 hso1
      (frame_not_gotG hpre hS48 hreg))
  -- the 8 bytes of the new block
  have hnb : 8 ≤ ProverAsm.Runtime.X64.FinishGrow.nbOf size st1.data := by
    unfold ProverAsm.Runtime.X64.FinishGrow.nbOf
    rw [hrcx1, hncap]
    exact Nat.le_trans (by decide) (Nat.mul_le_mul hsz (Nat.le_max_right (2 * h.cap.toNat) 4))
  have hFg : Pre σ0 st1.data := by
    refine hbr σ0 st1.data ?_ hr8 hr9
    have hrsf : (rspOf st1.data - BitVec.ofNat 64 Sf).toNat = (rspOf m0).toNat - 48 - Sf := by
      rw [hrsp, rsp_sub (by rw [h48]; omega), h48]
    refine ⟨hm.df.trans hA.p, hPc, by rw [hrcx1]; exact hncap, hnb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hold1]
      exact fun b hb => ⟨(hpre.2.2.2.2.1 b hb).1, fun i hi => hk1 _ ((hpre.2.2.2.2.1 b hb).2.1 i hi),
        (hpre.2.2.2.2.1 b hb).2.2⟩
    · intro i hi
      exact hk1 _ (stack_okG hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).1
    · unfold NoWrap; omega
    · unfold Apart; rw [hrsf, hout]; omega
    · intro i hi
      exact (stack_okG hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).2.1
    · rw [hold1]
      intro r hr
      obtain ⟨hnw, -, hap⟩ := holdp r hr
      unfold Apart at hap ⊢
      rw [hlo] at hap
      rw [hrsf, hout]
      omega
    · intro l hl i hi hin
      rw [inRange_nat (by unfold NoWrap; omega), hout] at hin
      exact not_got_stackG hpre (by omega) (by omega) l hl i hi rfl
  have hb0 : ((entry n).envAt k (g0R m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hbase0 : ((entry n).envAt k (g0R m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq hb0
  have hnwo : NoWrap (reg st1.data .rdi) 24 := by unfold NoWrap; omega
  have hscr : ∀ a, scratch st1.data Sf a → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a := by
    intro a ha
    unfold scratch at ha
    rw [hrsp] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  refine Eventually.mono (At2.call hA.toRel hm hpc (hfg σ0) hFg rfl (σ := [(20, ncapS)]) (res := [])
    (resM := [(0, 8, 21), (0, 16, 22)]) (p := 2) (lim := [(0, 0, 48)]) (clim := [(0, 8, 32)])
    (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block size) a ∨
      (st1.data.dmem.get? a).isNone)
    rfl ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨hdf2, σ1, hpost, hown1, hres⟩
  have hg20 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] ((entry n).envAt k (g0R m0) m0) st2.data 20 =
      ncapS.eval ((entry n).envAt k (g0R m0) m0) := rfl
  have hg21 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] ((entry n).envAt k (g0R m0) m0) st2.data 21 =
      word st2.data.dmem (reg st1.data .rdi) := by
    show word _ (((entry n).envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 8) = _
    rw [hbase0, hrdi1]
  have hg22 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] ((entry n).envAt k (g0R m0) m0) st2.data 22 =
      word st2.data.dmem (reg st1.data .rdi + 8#64) := by
    show word _ (((entry n).envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 16) = _
    rw [hbase0, hrdi1, addr_add]
  have hentR : ∀ r b n, ((entry n).envAt k (g0R m0) m0).regions[r]? = some (b, n) →
      ∀ i < n, EntR σ0 S size h m0 (b + BitVec.ofNat 64 i) :=
    fun r b n hr i hi => (regions_entG hpre hS48 hreg hr).2 i hi
  refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
      hpost.keepGive.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block size) a ∨
        (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun a ha => ha.elim (fun ho => ⟨.inl ho, .inl (.inl ho)⟩)
        fun ho => ⟨.inr (.inr (.inl (hold1 ▸ ho))), .inl (.inr (hold1 ▸ ho))⟩, hpost.regs⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_refl 2),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a hh => .inl (covered_all (ex := exOf [] [(0, 8, 21), (0, 16, 22)]) (gC_gok _ _ _ _ _)
      rfl (hh.elim id False.elim)), ?_⟩
  · -- the callee's footprint
    rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inl (.inr (.inl ha)))
    · rcases ha with ha | ha
      · refine .inl ⟨(0, 8, 32), List.mem_singleton_self _, _, 56, hb0, ?_, ?_⟩ <;>
        · rw [inRange_nat hnwo, hout] at ha
          simp only
          rw [h48]
          omega
      · exact .inr (.inl (.inr (.inr (.inl (hold1 ▸ ha)))))
    · exact .inr (.inl (.inr (.inr (.inr ha))))
  · rcases ha with ha | ha | ha | ha
    · exact .inl (.inl ha)
    · exact .inl (.inr (.inl (hscr a ha)))
    · exact .inl (.inr (.inr ha))
    · exact .inr (unm_of_kept hk1 ha)
  · have he := hentR r b n hr i hi
    rcases ha with ha | ha | ha | ha
    · exact he.2 (.inl ha)
    · exact he.2 (.inr (.inl (hscr _ ha)))
    · exact he.2 (.inr (.inr ha))
    · have := hk1 _ he.1
      rw [Option.isNone_iff_eq_none.mp ha] at this
      cases this
  · -- `PostG`
    refine ⟨hdf2, by rw [hg20]; exact hncap, ?_⟩
    rw [hg21, hg22, hg20]
    have hnb' : ProverAsm.Runtime.X64.FinishGrow.nbOf size st1.data = size * (ncapS.eval ((entry n).envAt k (g0R m0) m0)).toNat := by
      unfold ProverAsm.Runtime.X64.FinishGrow.nbOf; rw [hrcx1]
    rcases hres with ⟨hw, -, he, -⟩ | ⟨hw0, hb, hq, hal, hH, hby, hlv, hhk⟩
    · exact .inl ⟨hw, fun hb => he (by rw [hnb']; have := hfa.2; omega)⟩
    have hhk2 : HoleKept m0 st2.data :=
      (HoleKept.of_sameOutside hso1 fun a hin => (stack_okG hpre (by have := (hfr a hin).1; omega)
        (by have := (hfr a hin).2; omega)).1).trans hhk
    rw [hnb'] at hb hH hby hlv
    rw [hold1] at hH hlv
    rw [hhdr] at hby
    refine .inr ⟨hw0, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, hhk2,
      by have := hfa.1; omega, hq, hal 3 (by decide) hnb,
      ⟨hH.1, hH.2.1, fun i hi => ?_⟩, ?_, hlv⟩
    · rcases hown1 a ha with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (unm_of_kept hk1 h1))
      · exact .inr (.inr (hold1 ▸ h1))
    · obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
      have h1' : σ0.own (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
          Unm m0 (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
          InRegions (h.block size) (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) :=
        h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr h)
      refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h), h2,
        fun hs => ?_⟩
      unfold scratchRet at hs
      rw [inRange_iff (by rw [hlo]; omega), hlo] at hs
      obtain ⟨hm0, ho0, hr0⟩ := stack_okG hpre
        (a := word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) (by omega) (by omega)
      rcases h1' with h1' | h1' | h1'
      · exact ho0 h1'
      · unfold Unm at h1'; rw [Option.isNone_iff_eq_none.mp h1'] at hm0; cases hm0
      · exact hr0 h1'
    · -- the old block's first bytes
      refine bytesAt_prefix (K := min (size * h.cap.toNat)
        (size * (ncapS.eval ((entry n).envAt k (g0R m0) m0)).toNat))
        (Nat.le_min.mpr ⟨Nat.le_refl _, Nat.mul_le_mul_left _ (by omega)⟩) ?_
      rw [ProverAsm.Runtime.X64.FinishGrow.bytesOf_congr (d := m0.dmem) (d' := st1.data.dmem) fun i hi => ?_] at hby
      · exact hby
      · have hcap : h.cap ≠ 0 := by
          intro h0; rw [h0] at hi; simp at hi
        refine hso1 _ fun hin => ?_
        have hfr' := hfr _ hin
        have hmem : (h.ptr, size * h.cap.toNat) ∈ h.block size := by
          unfold VecHdr.block
          split
          · exact absurd ‹_› hcap
          · exact List.mem_singleton_self _
        exact (stack_okG hpre (a := h.ptr + BitVec.ofNat 64 i) (by omega) (by omega)).2.2
          ⟨_, hmem, by unfold InRange; rw [add_ofNat_sub]; omega⟩

/-- **After `finish_grow`**: its error stops at `handle_error`, which every `Stp` below holds; else the `RawVecInner`
takes the new capacity and block, and the function returns. -/
theorem post_step (hp : NativeRustcX64.Placed code k)
    (hP : run code jt [] (post n).i (post n).S = some (postLeaves n))
    (hpre : GrowOnePreFor size rt S σ0 h m0) (hS48 : 48 ≤ S) (hsz : 2 ≤ size) (hdvd : align ∣ 8)
    {Stp : MachineState → Prop}
    (hstp : ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → Stp st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH (post n) (PostG rt σ0 S size h m0) g st (rtRel (Reserve.RlsR σ0 size h))) :
    Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ GrowOnePostFor size align rt S σ0 h m0 st'.data) ∨
      Stp st') st := by
  obtain ⟨hS1, hS0, hnwa, hapa, holdp⟩ := pre_partsG hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hreg : ((post n).envAt k g st.data).regions = frameR m0 := cut_regionsR (c := post n) rfl hA.fixed
  have hb1 : ((post n).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jt) hP ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (hpc.call_stop hstp))
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hdf, hn, htag⟩ := hA.p
  have hn4 : 4 ≤ (g 20).toNat := by rw [hn]; omega
  have h21 : g 21 ≠ 1#64 := fun h1 => by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        ((post n).envAt k g st.data) = false := hc.1
    have hv : ((post n).envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, σ1, hrt, hhk, hb, hq, hal, hH, hby, hlv⟩ := htag.resolve_left fun h => h21 h.1
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) rfl
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) rfl
  have hW : ∀ a, InLim ((post n).envAt k g st.data) [(1, 0, 16)] a → EntR σ0 S size h m0 a :=
    fun a hin => inLim_entG hpre hS48 hreg (by decide) hin
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtAtR rt σ0 size h m0 σ1 st'.data :=
    ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hin => not_entR (hrt.2.2.2 a ha) (hW a hin),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      RtTail.frame hrt.2.2.1 hso (raw_not_gotG hpre hb1),
      hrt.2.2.2⟩
  have hw0 := wordAt_at hm hb1 (off := 0) (v := .var 20) (by decide) (by decide +kernel)
  have hw8 := wordAt_at hm hb1 (off := 8) (v := .var 22) (by decide) (by decide +kernel)
  rw [BitVec.add_zero] at hw0
  have h20 : g 20 ≠ 0 := fun h0 => by rw [h0] at hn4; simp at hn4
  have hblk : (⟨g 20, g 22⟩ : VecHdr).block size = [(g 22, size * (g 20).toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h20
    · rfl
  have hN : 0 < size * (g 20).toNat := Nat.mul_pos (by omega) (by omega)
  have hbad : ∀ j < size * (g 20).toNat, σ0.own (g 22 + BitVec.ofNat 64 j) ∨
      Unm m0 (g 22 + BitVec.ofNat 64 j) ∨ InRegions (h.block size) (g 22 + BitVec.ofNat 64 j) :=
    fun j hj => (hH.2.2 j hj).1
  have hraw : ∀ i < 16, EntR σ0 S size h m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
    (frame_factsG hpre hS48).1 (reg m0 .rdi, 16) (by simp [frameR]) |>.2
  refine .done _ (.inl ⟨h1, h2, σ1, ⟨g 20, g 22⟩, ⟨saved_rt _ h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, ⟨hw0, hw8⟩, hn,
    by show size * (g 20).toNat < 2 ^ 63; omega,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hal)), ?_, ?_, ?_, ?_, ?_, ?_,
    hhk.trans (HoleKept.of_sameOutside hso fun a hin =>
      hA.kept.getRt (fun hr => (hW a hin).2 (Or.elim hr .inl fun h => .inr (.inr h))) (hW a hin).1), hm.df.trans hdf⟩)
  · rcases ha with ha | ha | ha | ha
    · rcases inLim_outR hS0 hS48 hnwa hreg rfl ha with ha | ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl (.inl ha)))
    · exact ha.elim
    · rcases ha with ha | ha | ha
      · exact .inl ha
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [hlo]; omega), hlo] at ha ⊢
        omega
      · exact .inr (.inr (.inl (.inr ha)))
    · exact .inr (.inr (.inr ha))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rw [hblk]
    intro b hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    exact ⟨by rw [hlv]; exact List.mem_cons_self .., fun j hj => hk _ (hH.1 j hj), hH.2.1⟩
  · intro j hj
    have hj' : j < size * (g 20).toNat := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj
      exact Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left size (by omega))
    rw [hso _ fun hin => not_entR (hbad j hj') (hW _ hin)]
    exact hby j hj
  · rw [hblk]; exact hlv
  · refine .inr fun b hb' => ?_
    rw [hblk, List.mem_singleton] at hb'
    subst hb'
    exact ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩
  · rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 16)
      ((inRange_nat hnwa).mp hin).1 ((inRange_nat hnwa).mp hin).2
    exact not_entR (hrt'.2.2.2 _ ho) (hraw i hi)
  · rw [hblk]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        stackRegion]
      exact ⟨hnwa, by unfold NoWrap; rw [hlo]; omega, hH.2.1⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true,
        stackRegion]
      refine ⟨⟨hapa, apart_of (by omega) hN hraw hbad fun x he hb' => not_entR hb' he⟩,
        apart_of (by omega) hN (P := fun x => (m0.dmem.get? x).isSome ∧ ¬σ0.own x ∧
          ¬InRegions (h.block size) x)
          (Q := fun x => σ0.own x ∨ Unm m0 x ∨ InRegions (h.block size) x)
          (fun i hi => ?_) hbad fun x hx hb' => ?_⟩
      · have ht : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - S + i := by rw [toNat_add_ofNat _ _ (by omega), hlo]
        exact stack_okG hpre (by omega) (by omega)
      · rcases hb' with hb' | hb' | hb'
        · exact hx.2.1 hb'
        · have := hx.1; unfold Unm at hb'; rw [Option.isNone_iff_eq_none.mp hb'] at this; cases this
        · exact hx.2.2 hb'


/-- **Every copy of `RawVec<T>::grow_one` meets `GrowOneSpecFor`**, for elements of `size ≥ 2`
bytes aligned to a divisor of `8`: given its two walks (`hE`, `hP`), the contract `Pre` of the
`finish_grow` it calls (`fgL`) with 48 bytes less of stack, for an alignment `al` from `1` to `8`
(`hfa`), and that the state at the call meets `Pre` (`hbr`). -/
theorem grow_one_gen {sym : Label} {al : Nat} (hp : NativeRustcX64.Placed code k)
    (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (entry n).i (entry n).S = some [callLeaf fgL a8 r9 n])
    (hP : run code jt [] (post n).i (post n).S = some (postLeaves n))
    (hfg : ∀ σ, Spec (Kraken.label! fgL) (Pre σ) (FgPostAl al rt Sf size σ))
    (hbr : ∀ σ h m, FgCore rt Sf size σ h m → reg m .r8 = BitVec.ofNat 64 a8 →
      (∀ b, r9 = some b → reg m .r9 = BitVec.ofNat 64 b) → Pre σ m)
    (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hdvd : align ∣ 8) (hfa : 0 < al ∧ al ≤ 8 := by decide) :
    GrowOneSpecFor sym size align rt S := by
  intro σ0 h m0 hpre
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) hsym]
  exact Eventually.bind (entry_step hp hE hfg hfa (hbr · h) hS hsz hpre) fun st ⟨g, hA⟩ =>
    post_step (Stp := AtStop) hp hP hpre (by omega) hsz hdvd (fun _ h => ⟨_, by simp [stopEntries], h⟩) hA

/-- **A copy that passes the alignment in R8 and the size in R9 meets `GrowOneSpecFor`**, given
lane A's contract of the `finish_grow` it calls, for an alignment that divides `8`. -/
theorem grow_one_fg {sym : Label} (hp : NativeRustcX64.Placed code k) (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (entry n).i (entry n).S = some [callLeaf fgL align (some size) n])
    (hP : run code jt [] (post n).i (post n).S = some (postLeaves n))
    (hfg : FgSpec fgL rt Sf size) (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hsz64 : size < 2 ^ 64)
    (hdvd : align ∣ 8) (h0 : 0 < align) :
    GrowOneSpecFor sym size align rt S := by
  have ha8 : align ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  refine grow_one_gen (Pre := fun σ m => FgPre rt Sf size σ m ∧ (reg m .r8).toNat = align) hp hsym
    hE hP (fun σ m ⟨hm, hr⟩ => (hfg σ m hm).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hr ▸ h3⟩) ?_ hS
    hsz hdvd ⟨h0, ha8⟩
  intro σ h m hc h8 h9
  have hr8 : (reg m .r8).toNat = align := by
    rw [h8, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr9 : (reg m .r9).toNat = size := by
    rw [h9 size rfl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsz64
  exact ⟨⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, hr9, hc.2.2.2⟩, hr8⟩

end

end

end ProverAsm.Runtime.X64.GrowOne
