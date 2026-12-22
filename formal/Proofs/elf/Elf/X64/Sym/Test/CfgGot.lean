module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.NativeRustcX64.Wrapper.Code.Bool
public meta import Bridge.NativeRustcX64.Wrapper.Code.Bool

/-!
# A cut proof of a GOT-indirect call: the wrapper `sphincs_verify_bool`

`sphincs_verify_bool` of the pinned x86-64 assembly (`wrapper-x86_64.s`): `push %rax` (alignment),
`call *sphincs_verify@GOTPCREL(%rip)`, `cmpq $1, %rax; sete %al`, `pop %rcx`, `ret`. The call goes
through the GOT slot of `sphincs_verify`, as the prover's calls of `malloc`, `memcpy` and `memset`
do.

The entry cut is `Cut2.entryGot`: the frame (region 0: the call's return slot, the pushed `rax`,
the return address) and the GOT slot (region 1, a read-only label region at `sphincs_verify@GOTPCREL`
holding the word `.label sphincs_verify`). The walk needs nothing else: its call leaf is
`Stop.call "sphincs_verify"`, and `At2.call` takes the callee's `Spec (label! "sphincs_verify")`
as for a direct call. The loader's hypothesis is `GotAt` of `Bridge.Elf.X64.Spec.Got`; the callee's
footprint, the 64 bytes below the frame, is apart from the slot because `GotAt` puts the slot apart
from the stack.

- `wEntry`, `wPost`: the walks, their leaves checked by the kernel;
- `wf_entry`, `entry_words`: the entry cut's regions and the slot's word, from `GotAt` and `StackOk`;
- `entry_call`: the call through the slot (`At2.call` with the callee's `Spec` at its label);
- `post_exit`: after the call, the exit;
- `entry_callS`, `wrapper_bool_stop_spec`: the same when the callee's contract is a `SpecOrStop`
  (`At2.callS`: the callee may reach a stop entry; the result is then `AtStop`);
- `wrapper_bool_spec`: given the callee's contract (RAX an abstract function `sq` of RDI), the
  loader's `GotAt`, and a stack, the wrapper returns with the low byte of RAX 1 iff `sq rdi = 1`.
  This is the template of a complete proof of a function that calls through the GOT.
-/

namespace NativeRustcX64.Sym.Cfg.Test.Got

open NativeRustcX64.Wrapper.Bool

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The callee. -/
abbrev callee : Label := "sphincs_verify"

/-- The entry: the 16-byte frame below the return address and the GOT slot of `callee`; the call
returns to directive 3. -/
def entry : Cut2 := Cut2.entryGot 16 [] [callee] 3

/-- The callee-saved registers besides the ones the wrapper does not touch, as at the entry. -/
def keep : List (Reg64 × Sym) := [.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r => (r, .var r.idx)

/-- After the call: RAX the callee's result (ghost 20); the slot still holds the callee. -/
def post : Cut2 where
  i := 3
  rs := [(17, 24), (18, 8)]
  regs := ([(.rsp, .ptr 0 8), (.rax, .var 20)] : List (Reg64 × Sym)) ++ keep
  words := [⟨0, 16, 8, .var 16⟩, ⟨0, 8, 8, .var 0⟩, ⟨1, 0, 8, .label callee⟩]
  dirty := [(0, 0, 16)]
  labels := [(gotLabel callee, 1)]
  ro := [1]

sym_walk wEntry := run code (jumpTable code) [] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

/-! ## The facts -/

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

section
variable [Host] {k : Nat} {m0 : MachineData} {sq : BitVec 64 → BitVec 64}

/-- The callee's footprint, outer memory: the 64 bytes below the frame. -/
def Out (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 16 - BitVec.ofNat 64 64) 64 a

/-- The callee's contract: RAX `sq` of RDI, the callee-saved registers and mapped bytes kept, memory
outside the 64 bytes below RSP as it was. -/
def KPost (sq : BitVec 64 → BitVec 64) (m m' : MachineData) : Prop :=
  Saved m m' ∧ SameOutside m.dmem m'.dmem (InRange (rspOf m - BitVec.ofNat 64 64) 64) ∧
    m'.regs.get64 .rax = sq (m.regs.get64 .rdi)

/-- After the call: ghost 20 is the callee's result. -/
def Pc (sq : BitVec 64 → BitVec 64) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => g 20 = sq (m0.regs.get64 .rdi)

/-- The exit: the return address, RSP past it, the callee-saved registers and mapped bytes kept,
memory as it was but the frame's 16 bytes, the window below and what was not data memory; the low
byte of RAX is 1 iff `sq` of RDI is 1. -/
def Done (sq : BitVec 64 → BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    SameOutside m0.dmem st.data.dmem
      (fun a => InRange (rspOf m0 - BitVec.ofNat 64 16) 16 a ∨ Out m0 a ∨ Unm m0 a) ∧
    BitVec.setWidth 8 (st.data.regs.get64 .rax) =
      if sq (m0.regs.get64 .rdi) = 1#64 then 1#8 else 0#8

/-- The loader's slot and the stack, as `toNat` facts. -/
theorem layout (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80) :
    80 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ NoWrap (gotAddr callee) 8 ∧
      ((gotAddr callee).toNat + 8 ≤ (rspOf m0).toNat - 80 ∨
        (rspOf m0).toNat + 8 ≤ (gotAddr callee).toNat) := by
  obtain ⟨h1, h2, -⟩ := hstack
  obtain ⟨-, hnw, hap, -⟩ := hgot.1 callee (by simp)
  have hlo : (rspOf m0 - BitVec.ofNat 64 80).toNat = (rspOf m0).toNat - 80 := by bv_omega
  unfold Apart at hap
  rw [hlo] at hap
  exact ⟨h1, h2, hnw, by omega⟩

/-- The regions of the entry cut. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 24) ∨ (r = 1 ∧ b = g 18 ∧ n = 8) := by
  match r, h with
  | 0, h =>
    have : (some (g 17, 24) : Option (BitVec 64 × Nat)) = some (b, n) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact .inl ⟨rfl, this.1.symm, this.2.symm⟩
  | 1, h =>
    have : (some (g 18, 8) : Option (BitVec 64 × Nat)) = some (b, n) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact .inr ⟨rfl, this.1.symm, this.2.symm⟩
  | r + 2, h => exact absurd h (by simp [Cut.envAt, Cut.env, Cut.regions, entry, Cut2.entryGot,
      Cut2.entry, Cut.entry, gotLabs])

/-- The entry's ghosts for the frame's base and the slot's. -/
theorem entry_ghosts (m0 : MachineData) :
    entryG m0 16 (gotLabs [callee]) 17 = rspOf m0 - BitVec.ofNat 64 16 ∧
      entryG m0 16 (gotLabs [callee]) 18 = gotAddr callee := by
  refine ⟨?_, ?_⟩
  · rw [entryG_low (by decide)]
    rfl
  · unfold entryG
    rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
    rfl

/-- **The entry's regions are well formed**: the frame and the slot, from the stack and `GotAt`. -/
theorem wf_entry (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80) :
    (entry.envAt k (entryG m0 16 (gotLabs [callee])) m0).WFRo := by
  obtain ⟨hr1, hr2, hnw, hap⟩ := layout hgot hstack
  obtain ⟨g17, g18⟩ := entry_ghosts (m0 := m0)
  have hb : (rspOf m0 - BitVec.ofNat 64 16).toNat = (rspOf m0).toNat - 16 := by bv_omega
  have hlo : (rspOf m0 - BitVec.ofNat 64 80).toNat = (rspOf m0).toNat - 80 := by bv_omega
  refine ⟨fun r b n h => ?_, fun r b n h i hi => ?_, fun r r' b b' n n' hr hne h h' => ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g17]; omega
    · rw [g18]; exact hnw
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g17]
      have := (hstack.2.2.shift (o := 64) (n' := 24) (by omega)) i hi
      rwa [show rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 64 = rspOf m0 - BitVec.ofNat 64 16
        by bv_omega] at this
    · rw [g18]
      exact GotAt.mapped hgot (by simp) i hi
  · have hr0 : r = 0 := by
      rcases entry_regions h with ⟨h0, -⟩ | ⟨h1, -⟩
      · exact h0
      · exact absurd (by simp [entry, Cut2.entryGot, Cut2.entry, Cut.env, Cut.envAt, gotRo] : 1 ∈
          (entry.envAt k (entryG m0 16 (gotLabs [callee])) m0).roRegions) (by rw [h1] at hr; exact hr)
    subst hr0
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩
    · rcases entry_regions h' with ⟨h0, -⟩ | ⟨-, rfl, rfl⟩
      · exact absurd h0.symm hne
      · rw [g17, g18]
        omega
    · exact absurd h1 (by omega)

/-- The slot's word at the entry, from `GotAt` alone: what `At2.entry2` asks of the cut's words. -/
theorem entry_words (hgot : GotAt m0 80 [] [callee]) :
    ∀ w ∈ entry.words.drop 1, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (entryG m0 16 (gotLabs [callee])) m0).base w.r +
        BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entry.envAt k (entryG m0 16 (gotLabs [callee])) m0)) i) :=
  entryGot_words (rest := []) (syms := [callee]) (ret := 3)
    (fun _ hl _ hi => hgot.byte hl hi)

/-- At the entry: ghost 5 is RDI, ghost 18 the slot's address. -/
def Pe (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => g 5 = m0.regs.get64 .rdi ∧ g 18 = gotAddr callee

/-- After the call: ghost 20 is the callee's result. -/
def Pc' (sq : BitVec 64 → BitVec 64) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => g 20 = sq (m0.regs.get64 .rdi)

/-- The callee's window below the frame does not meet the slot, nor the frame. -/
theorem slot_apart (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80) {g17 : BitVec 64}
    (h17 : g17 = rspOf m0 - BitVec.ofNat 64 16) {i : Nat} (hi : i < 8) :
    ¬InRange (g17 - BitVec.ofNat 64 64) 64 (gotAddr callee + BitVec.ofNat 64 i) := by
  obtain ⟨hr1, hr2, hnw, hap⟩ := layout hgot hstack
  unfold NoWrap at hnw
  unfold InRange
  subst h17
  bv_omega

omit [Host] in
theorem frame_apart {g17 : BitVec 64}
    (h17 : g17 = rspOf m0 - BitVec.ofNat 64 16) {i : Nat} (hi : i < 24) :
    ¬InRange (g17 - BitVec.ofNat 64 64) 64 (g17 + BitVec.ofNat 64 i) := by
  unfold InRange
  subst h17
  bv_omega

/-- **The call**: from the entry, through the GOT slot, the callee's contract reaches the cut after
the call. -/
theorem entry_call (hp : Placed code k)
    (hspec : Spec (Kraken.Labels.label! callee) (fun _ => True) (KPost sq))
    (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out m0) NoH entry (Pe m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 16 (Out m0) NoH post (Pc' sq m0) g' st') st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hb17 : g 17 + BitVec.ofNat 64 16 = rspOf m0 := hA.fixed.base
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 16 := by rw [← hb17]; bv_omega
  have hrsp : rspOf st1.data = g 17 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := entry.envAt k g st.data) (b := g 17) (n := 24) rfl]
    show g 17 + 0#64 = _
    rw [BitVec.add_zero]
  have hrdi : st1.data.regs.get64 .rdi = g 5 := hm.regs .rdi (.var 5) rfl
  refine Eventually.mono (At2.call hA hm hpc hspec trivial rfl (σ := []) (res := [(.rax, 20)])
    (resM := []) (p := 2) (lim := [(0, 0, 16)]) (clim := []) (cp := [])
    (Rc := InRange (rspOf st1.data - BitVec.ofNat 64 64) 64) (by decide +kernel) ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨hsv, hso, hrax⟩
  refine ⟨⟨hso.mono fun a h => .inr (.inl h), fun a h => ?_, fun r b n hr i hi h => ?_, hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 2),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ?_⟩
  · refine .inl ?_
    unfold Out
    rw [hrsp] at h
    rw [h17] at h
    exact h
  · rw [hrsp] at h
    rcases entry_regions hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact frame_apart h17 (by omega) h
    · rw [hA.p.2] at h
      exact slot_apart hgot hstack h17 hi h
  · show st2.data.regs.get64 .rax = _
    rw [hrax, hrdi, hA.p.1]

/-- **The call, the callee may stop**: from the entry, through the GOT slot, the callee's contract
reaches the cut after the call or `Stp`. -/
theorem entry_callS {Stp : MachineState → Prop} (hp : Placed code k)
    (hspec : ∀ m, True → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ KPost sq m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! callee⟩)
    (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out m0) NoH entry (Pe m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => (∃ g', At2 k m0 16 (Out m0) NoH post (Pc' sq m0) g' st') ∨ Stp st') st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hb17 : g 17 + BitVec.ofNat 64 16 = rspOf m0 := hA.fixed.base
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 16 := by rw [← hb17]; bv_omega
  have hrsp : rspOf st1.data = g 17 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := entry.envAt k g st.data) (b := g 17) (n := 24) rfl]
    show g 17 + 0#64 = _
    rw [BitVec.add_zero]
  have hrdi : st1.data.regs.get64 .rdi = g 5 := hm.regs .rdi (.var 5) rfl
  refine Eventually.mono (At2.callS hA hm hpc (Pc := fun _ => True) hspec trivial rfl (σ := []) (res := [(.rax, 20)])
    (resM := []) (p := 2) (lim := [(0, 0, 16)]) (clim := []) (cp := [])
    (Rc := InRange (rspOf st1.data - BitVec.ofNat 64 64) 64) (by decide +kernel) ?_)
    fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨hsv, hso, hrax⟩
  refine ⟨⟨hso.mono fun a h => .inr (.inl h), fun a h => ?_, fun r b n hr i hi h => ?_, hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 2),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ?_⟩
  · refine .inl ?_
    unfold Out
    rw [hrsp] at h
    rw [h17] at h
    exact h
  · rw [hrsp] at h
    rcases entry_regions hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact frame_apart h17 (by omega) h
    · rw [hA.p.2] at h
      exact slot_apart hgot hstack h17 hi h
  · show st2.data.regs.get64 .rax = _
    rw [hrax, hrdi, hA.p.1]

omit [Host] in
theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) :
    BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

/-- The dirty range is the frame's 16 bytes. -/
theorem dirty_inrange {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out m0) NoH post (Pc' sq m0) g st) {a : BitVec 64}
    (h : InLim (post.envAt k g st.data) (post.dirty ++ []) a) :
    InRange (rspOf m0 - BitVec.ofNat 64 16) 16 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' : q = (0, 0, 16) := by simpa [post] using hq
  subst hq'
  have hb' : b = g 17 := by
    have : (some (g 17, 24) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.1.symm
  subst hb'
  have hb17 : g 17 + BitVec.ofNat 64 16 = rspOf m0 := hA.fixed.base
  have hnw := hA.wf.noWrap 0 (g 17) 24 rfl
  have hg : rspOf m0 - BitVec.ofNat 64 16 = g 17 := by rw [← hb17]; bv_omega
  rw [hg, inRange_iff (by omega)]
  simp only at h1 h2
  omega

/-- **After the call**: the exit, the low byte of RAX the test of the callee's result. -/
theorem post_exit (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (Out m0) NoH post (Pc' sq m0) g st) :
    Eventually (step1 Host.exe) (Done sq m0) st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost ⟨trivial, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
  refine .done _ ⟨h1, h2, h3, h4.mono fun q h => ?_, ?_⟩
  · exact h.elim (fun h => .inl (dirty_inrange hA h)) fun h => h.elim False.elim .inr
  · have hr := hm.regs .rax _ rfl
    have h20 : g 20 = sq (m0.regs.get64 .rdi) := hA.p
    rw [hr]
    simp only [Sym.eval, BinOp.apply, SBool.eval, CmpOp.apply]
    have hv : (post.envAt k g st.data).vars 20 = g 20 := rfl
    simp only [hv, h20]
    rw [setWidth_replaceLow]
    by_cases hq : sq (m0.regs.get64 .rdi) = 1#64 <;> simp [low, hq]

/-- **`sphincs_verify_bool`**: given the callee's contract at its label (the GOT slot holds it),
`GotAt` and a stack, the wrapper returns, the low byte of RAX 1 iff the callee returned 1. -/
theorem wrapper_bool_spec (hp : Placed code k)
    (hspec : Spec (Kraken.Labels.label! callee) (fun _ => True) (KPost sq))
    (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80) :
    Eventually (step1 Host.exe) (Done sq m0) ⟨m0, Host.addrOf k⟩ := by
  have hwf := wf_entry (k := k) hgot hstack
  have hP : Pe m0 (entryG m0 16 (gotLabs [callee])) m0 :=
    ⟨by rw [entryG_low (by decide)]; exact fixedG_reg m0 16 .rdi, (entry_ghosts m0).2⟩
  have hA := At2.entry2 (Out := Out m0) (H := NoH) (P := Pe m0) (rest := [])
    (labs := gotLabs [callee]) (lw := gotWords 0 [callee]) (ret := 3) (ro := gotRo 0 1) hwf
    (entryGot_words (rest := []) (syms := [callee]) (ret := 3) (k := k)
      (fun _ hl _ hi => hgot.byte hl hi)) (fun r b n hr i hi h => by
      obtain ⟨g17, g18⟩ := entry_ghosts m0
      rcases entry_regions (k := k) (d := m0) hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [g17] at h
        exact frame_apart rfl (by omega) h
      · rw [g18] at h
        exact slot_apart hgot hstack g17 hi h) hP
  exact Eventually.bind (entry_call hp hspec hgot hstack hA) fun st' ⟨_, h⟩ => post_exit hp h

/-- **`sphincs_verify_bool`, the callee may stop**: as `wrapper_bool_spec` with the callee's contract a
`SpecOrStop` (a run that returns as `KPost` says or reaches a stop entry, a panic or an abort): the
wrapper returns as before or the machine reaches a stop entry. -/
theorem wrapper_bool_stop_spec (hp : Placed code k)
    (hspec : ProverAsm.Runtime.SpecOrStop (Kraken.Labels.label! callee) (fun _ => True) (KPost sq))
    (hgot : GotAt m0 80 [] [callee]) (hstack : StackOk m0 80) :
    Eventually (step1 Host.exe) (fun st => Done sq m0 st ∨ ProverAsm.Runtime.AtStop st)
      ⟨m0, Host.addrOf k⟩ := by
  have hwf := wf_entry (k := k) hgot hstack
  have hP : Pe m0 (entryG m0 16 (gotLabs [callee])) m0 :=
    ⟨by rw [entryG_low (by decide)]; exact fixedG_reg m0 16 .rdi, (entry_ghosts m0).2⟩
  have hA := At2.entry2 (Out := Out m0) (H := NoH) (P := Pe m0) (rest := [])
    (labs := gotLabs [callee]) (lw := gotWords 0 [callee]) (ret := 3) (ro := gotRo 0 1) hwf
    (entryGot_words (rest := []) (syms := [callee]) (ret := 3) (k := k)
      (fun _ hl _ hi => hgot.byte hl hi)) (fun r b n hr i hi h => by
      obtain ⟨g17, g18⟩ := entry_ghosts m0
      rcases entry_regions (k := k) (d := m0) hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [g17] at h
        exact frame_apart rfl (by omega) h
      · rw [g18] at h
        exact slot_apart hgot hstack g17 hi h) hP
  exact Eventually.bind (entry_callS hp hspec hgot hstack hA) fun st' h =>
    h.elim (fun ⟨_, h⟩ => Eventually.mono (post_exit hp h) fun _ h => .inl h) fun h => .done _ (.inr h)

end

/-- info: 'NativeRustcX64.Sym.Cfg.Test.Got.wrapper_bool_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapper_bool_spec

/-- info: 'NativeRustcX64.Sym.Cfg.Test.Got.wrapper_bool_stop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrapper_bool_stop_spec

end

end NativeRustcX64.Sym.Cfg.Test.Got
