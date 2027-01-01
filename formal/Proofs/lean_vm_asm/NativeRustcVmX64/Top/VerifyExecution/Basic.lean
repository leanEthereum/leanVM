module

public import NativeRustcVmX64.Top.VerifyExecution.Exec
public import NativeRustcVmX64.Top.Basic
public import NativeRustcVmX64.Got
public import NativeRustcVmX64.Rodata.Keccak
public import NativeRustcVm.Top.Work
public import NativeRustcVm.Tables.Same
public import NativeRustcVm.Arrays.ReadLemmas

/-!
# `verify_execution`: where things are (x86-64)

`VerifyExecutionPre`'s addresses as numbers, relative to the stack's bottom `vsb m0` (`Geo`,
`geo_of`): the `TState` (RDI), the proof area `a`, the public input (RCX), the working area (R8),
the program (RSI, RDX words). The addresses it may change (`Writable`). A change described by
numbers (`Chg L lo hi`: the stack up to the frame's offset `L`, the working area's bytes `lo` to
`hi`, the `TState`; `ChgS` without the `TState`) keeps the working area's other bytes
(`Geo.keep`), the frame's words above `L` (`Geo.keepFrame`), a `TState` it misses
(`Geo.keepT`). Between the calls (`At`: the frame, normally RSP at offset `40`, the changes
`Writable`, RBX the working area, R12 the `TState`, R15 the program); at a call (`AtCall`,
usually RSP at offset `32`) the facts a callee's precondition asks and the frame after it
(`AtCall.ret`), before the caller releases any outgoing stack arguments.
-/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Top (workAreaBytes workAreaBytes_eq workLayoutOff workOodOff workBusOff workEvalsOff workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff workScratchOff)
open NativeRustcVm (Region)

/-- The stack's bottom: the `17664` bytes below the entry's RSP start here. -/
@[expose] public def vsb (m0 : MachineData) : Nat := (stackBelow m0 17664).toNat

/-- The frame's base: RSP at the call to `verify_stacked_opening`. -/
public abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 128

public section

theorem vsb_eq (m0 : MachineData) : (stackBelow m0 17664).toNat = vsb m0 := rfl

theorem verifyExecutionStack_eq : verifyExecutionStack = 17664 := rfl
theorem tstateBytes_eq : tstateBytes = 728 := rfl

/-- A change: the stack up to the frame's offset `L`, the working area's bytes `lo` to `hi`. -/
@[expose] def ChgS (m0 : MachineData) (L lo hi : Nat) (q : BitVec 64) : Prop :=
  (vsb m0 ≤ q.toNat ∧ q.toNat < vsb m0 + 17536 + L) ∨
    ((reg m0 .r8).toNat + lo ≤ q.toNat ∧ q.toNat < (reg m0 .r8).toNat + hi)

/-- A change: `ChgS` or the `TState`. -/
@[expose] def Chg (m0 : MachineData) (L lo hi : Nat) (q : BitVec 64) : Prop :=
  ChgS m0 L lo hi q ∨ ((reg m0 .rdi).toNat ≤ q.toNat ∧ q.toNat < (reg m0 .rdi).toNat + 728)

theorem ChgS.chg {m0 : MachineData} {L lo hi : Nat} {q : BitVec 64} (h : ChgS m0 L lo hi q) :
    Chg m0 L lo hi q := Or.inl h

/-- A block's change below the frame's offset `L` and a call's: one change. -/
theorem chg_join {m0 : MachineData} {L₁ L₂ L lo hi : Nat} {q : BitVec 64} (h₁ : L₁ ≤ L)
    (h₂ : L₂ ≤ L) (h : ChgS m0 L₁ 0 0 q ∨ Chg m0 L₂ lo hi q) : Chg m0 L lo hi q := by
  unfold Chg ChgS at *
  omega

theorem chg_mono {m0 : MachineData} {L lo hi L' lo' hi' : Nat} {q : BitVec 64} (hL : L ≤ L')
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : Chg m0 L lo hi q) : Chg m0 L' lo' hi' q := by
  unfold Chg ChgS at *
  omega

theorem chgS_join {m0 : MachineData} {L₁ L₂ L lo hi : Nat} {q : BitVec 64} (h₁ : L₁ ≤ L)
    (h₂ : L₂ ≤ L) (h : ChgS m0 L₁ 0 0 q ∨ ChgS m0 L₂ lo hi q) : ChgS m0 L lo hi q := by
  unfold ChgS at *
  omega

section
variable [Labels]

/-- The addresses `verify_execution` may change: the `TState`, the working area, its stack. -/
@[expose] def Writable (m0 : MachineData) : BitVec 64 → Prop :=
  NativeRustcVm.InAny [⟨reg m0 .rdi, tstateBytes⟩, ⟨reg m0 .r8, workAreaBytes⟩,
    frameR m0 verifyExecutionStack]

/-- What `verify_execution` ends in, its walk's result `r`: returned, AL `r`'s success, the
`TState` its last state, the changes `Writable`, the callee-saved registers kept. -/
@[expose] def Done (a : Region) (m0 : MachineData) (r : Option (Unit × TState))
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ OkAl st.data r.isSome ∧
    NextAt st.data.dmem (reg m0 .rdi) a r ∧
    NativeRustcVm.SameOutside m0.dmem st.data.dmem (Writable m0) ∧ Saved m0 st.data

end

end

/-- `VerifyExecutionPre`'s addresses as numbers, relative to the stack's bottom; its areas mapped
and apart from the read-only data. -/
public structure Geo [Labels] (a : Region) (m0 : MachineData) : Prop where
  R : (rspOf m0).toNat = vsb m0 + 17664
  e8 : vsb m0 + 17672 ≤ 2 ^ 64
  tN : (reg m0 .rdi).toNat + 728 ≤ 2 ^ 64
  aN : a.addr.toNat + a.size < 2 ^ 64
  pN : (reg m0 .rcx).toNat + 32 ≤ 2 ^ 64
  wN : (reg m0 .r8).toNat + lit% workAreaBytes ≤ 2 ^ 64
  bN : (reg m0 .rsi).toNat + 8 * (reg m0 .rdx).toNat ≤ 2 ^ 64
  hdr : 5 ≤ (reg m0 .rdx).toNat
  n32 : (reg m0 .rdx).toNat < 2 ^ 32
  tS : (reg m0 .rdi).toNat + 728 ≤ vsb m0 ∨ vsb m0 + 17672 ≤ (reg m0 .rdi).toNat
  aS : a.addr.toNat + a.size ≤ vsb m0 ∨ vsb m0 + 17672 ≤ a.addr.toNat
  pS : (reg m0 .rcx).toNat + 32 ≤ vsb m0 ∨ vsb m0 + 17672 ≤ (reg m0 .rcx).toNat
  wS : (reg m0 .r8).toNat + lit% workAreaBytes ≤ vsb m0 ∨ vsb m0 + 17672 ≤ (reg m0 .r8).toNat
  bS : (reg m0 .rsi).toNat + 8 * (reg m0 .rdx).toNat ≤ vsb m0 ∨
    vsb m0 + 17672 ≤ (reg m0 .rsi).toNat
  ta : (reg m0 .rdi).toNat + 728 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (reg m0 .rdi).toNat
  tp : (reg m0 .rdi).toNat + 728 ≤ (reg m0 .rcx).toNat ∨
    (reg m0 .rcx).toNat + 32 ≤ (reg m0 .rdi).toNat
  tw : (reg m0 .rdi).toNat + 728 ≤ (reg m0 .r8).toNat ∨
    (reg m0 .r8).toNat + lit% workAreaBytes ≤ (reg m0 .rdi).toNat
  tb : (reg m0 .rdi).toNat + 728 ≤ (reg m0 .rsi).toNat ∨
    (reg m0 .rsi).toNat + 8 * (reg m0 .rdx).toNat ≤ (reg m0 .rdi).toNat
  ap : a.addr.toNat + a.size ≤ (reg m0 .rcx).toNat ∨ (reg m0 .rcx).toNat + 32 ≤ a.addr.toNat
  aw : a.addr.toNat + a.size ≤ (reg m0 .r8).toNat ∨ (reg m0 .r8).toNat + lit% workAreaBytes ≤ a.addr.toNat
  pw : (reg m0 .rcx).toNat + 32 ≤ (reg m0 .r8).toNat ∨
    (reg m0 .r8).toNat + lit% workAreaBytes ≤ (reg m0 .rcx).toNat
  wb : (reg m0 .r8).toNat + lit% workAreaBytes ≤ (reg m0 .rsi).toNat ∨
    (reg m0 .rsi).toNat + 8 * (reg m0 .rdx).toNat ≤ (reg m0 .r8).toNat
  mS : NativeRustcVm.Mapped m0.dmem (stackBelow m0 17664) (17664 + 8)
  mP : NativeRustcVm.Mapped m0.dmem (reg m0 .rcx) 32
  mW : NativeRustcVm.Mapped m0.dmem (reg m0 .r8) lit% workAreaBytes
  mB : NativeRustcVm.Mapped m0.dmem (reg m0 .rsi) (8 * (reg m0 .rdx).toNat)
  rod : RodataAt m0 17664
  rt : RodataApart (reg m0 .rdi) 728
  ra : RodataApart a.addr a.size
  rp : RodataApart (reg m0 .rcx) 32
  rw : RodataApart (reg m0 .r8) lit% workAreaBytes
  rb : RodataApart (reg m0 .rsi) (8 * (reg m0 .rdx).toNat)
  got : GotAt m0 17664
    ([(reg m0 .rdi, tstateBytes), (a.addr, a.size), (reg m0 .rcx, 32),
      (reg m0 .r8, workAreaBytes), (reg m0 .rsi, 8 * (reg m0 .rdx).toNat)] ++ rodataAreas)
    ["memcpy", "memset"]

public section

theorem geo_of [Labels] {a : Region} {s : TState} {m0 : MachineData}
    (hpre : VerifyExecutionPre a s m0) : Geo a m0 := by
  obtain ⟨hst, hrod, hhdr, hn32, hts, -, ⟨hbM, hbN⟩, ⟨hpM, hpN⟩, ⟨hwM, hwN⟩, hdis, hdis', hapR,
    hgot⟩ := hpre
  have hs : 17664 ≤ (rspOf m0).toNat := hst.1
  have h8 := hst.2.1
  have hR : (rspOf m0).toNat = vsb m0 + 17664 := by rw [vsb, stackBelow_toNat hs]; omega
  have hw : workAreaBytes = lit% workAreaBytes := workAreaBytes_eq
  have hTN : (reg m0 .rdi).toNat + 728 ≤ 2 ^ 64 := hts.footprint.1.2
  simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart, stackR,
    verifyExecutionStack_eq, tstateBytes_eq, hw, vsb_eq] at hdis hdis'
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hdis
  obtain ⟨⟨-, -, h05⟩, ⟨-, h15⟩, h45⟩ := hdis'
  simp only [ApartRodata, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at hapR
  obtain ⟨hrt, hra, hrp, hrw, hrb⟩ := hapR
  rw [hw] at hwN hwM hrw
  exact ⟨hR, by omega, hTN, hts.proof_end, hpN, hwN, hbN, hhdr, hn32, by omega, by omega,
    by omega, by omega, by omega, h12, h13, h14, h15, h23, h24, h34, h45, hst.2.2, hpM, hwM, hbM,
    hrod, hrt, hra, hrp, hrw, hrb, hgot⟩

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 128 := by decide
theorem slots_ge : ∀ p ∈ slots, 80 ≤ p.1 := by decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

end

/-- In the body, RSP normally at offset `40`; `Writable` changes only; RBX the working area,
R12 the `TState`, R15 the program. -/
public structure At [Labels] (m0 d : MachineData) (o : Nat := 40) : Prop where
  frame : Frame m0 128 slots o d
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (Writable m0)
  rbx : reg d .rbx = reg m0 .r8
  r12 : reg d .r12 = reg m0 .rdi
  r15 : reg d .r15 = reg m0 .rsi

/-- At a call: RSP at offset `c`, the callee's return address there. -/
public structure AtCall [Labels] (m0 d : MachineData) (c : Nat := 32) : Prop where
  frame : Frame m0 128 slots c d
  le : c ≤ 32
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (Writable m0)
  rbx : reg d .rbx = reg m0 .r8
  r12 : reg d .r12 = reg m0 .rdi
  r15 : reg d .r15 = reg m0 .rsi

public section

variable [Labels] {a : Region} {m0 d : MachineData} {c : Nat}

/-! ## Numbers -/

/-- The frame's base as a number. -/
theorem Geo.F (g : Geo a m0) : (fb m0).toNat = vsb m0 + 17536 := by
  rw [stackBelow_toNat (by have := g.R; omega)]; have := g.R; omega

theorem Geo.fo (g : Geo a m0) {o : Nat} (ho : o < 136) :
    (off (fb m0) o).toNat = vsb m0 + 17536 + o := by
  rw [toNat_off (by rw [g.F]; have := g.e8; omega), g.F]

/-- A working-area address as a number. -/
theorem Geo.wo (g : Geo a m0) {o : Nat} (ho : o < lit% workAreaBytes) :
    (off (reg m0 .r8) o).toNat = (reg m0 .r8).toNat + o :=
  toNat_off (by have := g.wN; omega)

theorem Geo.fnw (g : Geo a m0) : NativeRustcVm.NoWrap (fb m0) (128 + 8) := by
  unfold NativeRustcVm.NoWrap; rw [g.F]; have := g.e8; omega

theorem Geo.fmapped (g : Geo a m0) : NativeRustcVm.Mapped m0.dmem (fb m0) (128 + 8) :=
  frame_mapped ⟨by have := g.R; omega, by have := g.R; have := g.e8; omega, g.mS⟩ (by omega)

theorem Geo.stackOk (g : Geo a m0) : StackOk m0 verifyExecutionStack :=
  ⟨by rw [verifyExecutionStack_eq]; have := g.R; omega, by have := g.R; have := g.e8; omega, g.mS⟩

/-- A working-area range: its addresses as numbers. -/
theorem Geo.inW (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (reg m0 .r8) o) n q) :
    (reg m0 .r8).toNat + o ≤ q.toNat ∧ q.toNat < (reg m0 .r8).toNat + o + n := by
  rw [inR (by unfold NativeRustcVm.NoWrap; rw [g.wo (by omega)]; have := g.wN; omega),
    g.wo (by omega)] at hq
  exact hq

/-- The `TState`: its addresses as numbers. -/
theorem Geo.inT (g : Geo a m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q) :
    (reg m0 .rdi).toNat ≤ q.toNat ∧ q.toNat < (reg m0 .rdi).toNat + 728 :=
  (inR g.tN).mp hq

/-- A frame range: its addresses as numbers. -/
theorem Geo.inF (g : Geo a m0) {o n : Nat} (ho : o < 136) (hn : o + n ≤ 136) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (fb m0) o) n q) :
    vsb m0 + 17536 + o ≤ q.toNat ∧ q.toNat < vsb m0 + 17536 + o + n := by
  rw [inR (by unfold NativeRustcVm.NoWrap; rw [g.fo (by omega)]; have := g.e8; omega),
    g.fo (by omega)] at hq
  exact hq

/-- The frame's first bytes: its addresses as numbers. -/
theorem Geo.inF0 (g : Geo a m0) {n : Nat} (hn : n ≤ 136) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fb m0) n q) :
    vsb m0 + 17536 ≤ q.toNat ∧ q.toNat < vsb m0 + 17536 + n := by
  rw [inR (by unfold NativeRustcVm.NoWrap; rw [g.F]; have := g.e8; omega), g.F] at hq
  exact hq

/-- A change below the frame's offset `L ≤ 128` is writable. -/
theorem Geo.writable_of (g : Geo a m0) {L lo hi : Nat} (hL : L ≤ 128) (hhi : hi ≤ lit% workAreaBytes)
    {q : BitVec 64} (h : Chg m0 L lo hi q) : Writable m0 q := by
  rcases h with (h | h) | h
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
    show NativeRustcVm.InRange (stackBelow m0 verifyExecutionStack) verifyExecutionStack q
    have hnw : NativeRustcVm.NoWrap (stackBelow m0 17664) 17664 := by
      unfold NativeRustcVm.NoWrap; rw [vsb_eq]; have := g.e8; omega
    rw [verifyExecutionStack_eq, inR hnw, vsb_eq]
    omega
  · have hnw : NativeRustcVm.NoWrap (reg m0 .r8) workAreaBytes := by
      rw [workAreaBytes_eq]; exact g.wN
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      (inR hnw).mpr (by rw [workAreaBytes_eq]; omega)⟩
  · exact ⟨_, List.mem_cons_self, (inR g.tN).mpr h⟩

/-- A writable address as numbers. -/
theorem Geo.writable (g : Geo a m0) {p : BitVec 64} (hp : Writable m0 p) :
    Chg m0 128 0 lit% workAreaBytes p := by
  rcases inAny3 hp with hp | hp | hp
  · exact Or.inr ((inR g.tN).mp hp)
  · have hnw : NativeRustcVm.NoWrap (reg m0 .r8) workAreaBytes := by
      rw [workAreaBytes_eq]; exact g.wN
    have := (inR hnw).mp hp
    rw [workAreaBytes_eq] at this
    exact Or.inl (Or.inr (by omega))
  · refine Or.inl (Or.inl ?_)
    have hnw : NativeRustcVm.NoWrap (stackBelow m0 verifyExecutionStack) verifyExecutionStack := by
      unfold NativeRustcVm.NoWrap; rw [verifyExecutionStack_eq, vsb_eq]; have := g.e8; omega
    have := (inR hnw).mp hp
    rw [verifyExecutionStack_eq, vsb_eq] at this
    omega

/-! ## What a change keeps -/

/-- **The working area's bytes a change misses** stay the same. -/
theorem Geo.keep (g : Geo a m0) {d d' : DataMem} {L lo hi : Nat}
    (hs : NativeRustcVm.SameOutside d d' (Chg m0 L lo hi)) (hL : L ≤ 128) {o n : Nat}
    (hn : o + n ≤ lit% workAreaBytes) (hd : o + n ≤ lo ∨ hi ≤ o) :
    NativeRustcVm.Layout.Same d d' (off (reg m0 .r8) o) n :=
  NativeRustcVm.Layout.Same.of_sameOutside hs fun j hj hq ↦ by
    unfold Chg ChgS at hq
    rw [off_add, g.wo (by omega)] at hq
    have := g.wS
    have := g.tw
    omega

/-- **The frame's words above a change** stay the same. -/
theorem Geo.keepFrame (g : Geo a m0) {d d' : DataMem} {L lo hi : Nat}
    (hs : NativeRustcVm.SameOutside d d' (Chg m0 L lo hi)) (hhi : hi ≤ lit% workAreaBytes) {o : Nat}
    (hL : L ≤ o) (ho : o + 8 ≤ 136) {v : UInt64} (h : NativeRustcVm.WordAt d (off (fb m0) o) v) :
    NativeRustcVm.WordAt d' (off (fb m0) o) v :=
  keep_off h hs fun j h1 h2 hq ↦ by
    rw [NativeRustcVm.length_wordBytes] at h2
    unfold Chg ChgS at hq
    rw [g.fo (by omega)] at hq
    have := g.wS
    have := g.tS
    omega

/-- **A `TState` a change misses** stays. -/
theorem Geo.keepT (g : Geo a m0) {d d' : DataMem} {s : TState}
    (hts : TStateAt d (reg m0 .rdi) a s) (hk : Keeps d d') {L lo hi : Nat}
    (hs : NativeRustcVm.SameOutside d d' (ChgS m0 L lo hi)) (hL : L ≤ 128)
    (hhi : hi ≤ lit% workAreaBytes) : TStateAt d' (reg m0 .rdi) a s :=
  hts.frame hk (fun q hq ↦ by
    have := g.aS
    have := g.tS
    have := g.tw
    have := g.aw
    unfold ChgS at hq
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · have := (inR g.tN).mp hi; omega
    · have hnw : NativeRustcVm.NoWrap a.addr a.size := by
        unfold NativeRustcVm.NoWrap; have := g.aN; omega
      have := (inR hnw).mp hi
      omega) hs

/-- Words of an area apart from the writable addresses stay. -/
theorem Geo.keepRO (g : Geo a m0) {d : DataMem} (hs : NativeRustcVm.SameOutside m0.dmem d (Writable m0))
    {x : BitVec 64} {ws : List UInt64}
    (hap : x.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      (x.toNat + 8 * ws.length ≤ vsb m0 ∨ vsb m0 + 17672 ≤ x.toNat) ∧
      (x.toNat + 8 * ws.length ≤ (reg m0 .rdi).toNat ∨ (reg m0 .rdi).toNat + 728 ≤ x.toNat) ∧
      (x.toNat + 8 * ws.length ≤ (reg m0 .r8).toNat ∨ (reg m0 .r8).toNat + lit% workAreaBytes ≤ x.toNat))
    (h : NativeRustcVm.WordsAt m0.dmem x ws) : NativeRustcVm.WordsAt d x ws :=
  h.of_sameOutside hs fun i hi hq ↦ by
    rw [NativeRustcVm.length_wordsBytes] at hi
    have e : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := NativeRustcVm.toNat_add_ofNat (by omega)
    have := g.writable hq
    unfold Chg ChgS at this
    omega

/-! ## A callee's facts -/

/-- The callee's RSP. -/
theorem AtCall.sp (h : AtCall m0 d c) : rspOf d = off (fb m0) c := h.frame.sp

theorem AtCall.sp_nat (h : AtCall m0 d c) (g : Geo a m0) :
    (rspOf d).toNat = vsb m0 + 17536 + c := by
  rw [h.sp, g.fo (by have := h.le; omega)]

theorem AtCall.sb (h : AtCall m0 d c) (g : Geo a m0) {N : Nat} (hN : N ≤ 17536 + c) :
    (stackBelow d N).toNat = vsb m0 + 17536 + c - N := by
  have hr := h.sp_nat g
  rw [stackBelow_toNat (by omega), hr]

theorem AtCall.stackOk (h : AtCall m0 d c) (g : Geo a m0) {N : Nat} (hN : N ≤ 17536 + c) :
    StackOk d N := by
  have hc := h.le
  have hr := h.sp_nat g
  have he : rspOf d = stackBelow m0 (128 - c) := by
    apply BitVec.eq_of_toNat_eq
    rw [hr, stackBelow_toNat (by have := g.R; omega), g.R]
    omega
  exact stackOk_callee g.stackOk h.frame.kept he (by rw [verifyExecutionStack_eq]; omega)

/-- A callee's stack: its addresses as numbers. -/
theorem AtCall.inS (h : AtCall m0 d c) (g : Geo a m0) {N : Nat} (hN : N ≤ 17536 + c)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d N) N q) :
    vsb m0 + 17536 + c - N ≤ q.toNat ∧ q.toNat < vsb m0 + 17536 + c := by
  have hc := h.le
  rw [inR (by unfold NativeRustcVm.NoWrap; rw [h.sb g hN]; have := g.e8; omega), h.sb g hN] at hq
  omega

/-- A callee's stack is a change. -/
theorem AtCall.chgS (h : AtCall m0 d c) (g : Geo a m0) {N : Nat} (hN : N ≤ 17536 + c)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d N) N q) (L lo hi : Nat)
    (hL : c ≤ L := by decide) : Chg m0 L lo hi q :=
  Or.inl (Or.inl (by have := h.inS g hN hq; omega))

/-- **The read-only data** for a callee. -/
theorem AtCall.rodataAt (h : AtCall m0 d c) (g : Geo a m0) {N : Nat} (hN : N ≤ 17536 + c) :
    RodataAt d N := by
  have hc := h.le
  refine rodataAt_keep g.rod h.same (fun p hp t hi ↦ ?_) ?_ ?_
  · have hn := g.rod.noWrap t
    have hap := g.rod.apart t
    have ht := g.rt t
    have hw := g.rw t
    unfold NativeRustcVm.Apart at hap ht hw
    rw [vsb_eq] at hap
    rw [inR hn] at hi
    have := g.writable hp
    unfold Chg ChgS at this
    omega
  · rw [vsb_eq, h.sb g hN]; omega
  · rw [vsb_eq, h.sb g hN]; omega

theorem AtCall.rcAt (h : AtCall m0 d c) (g : Geo a m0) {N : Nat} (hN : N ≤ 17536 + c) : RcAt d N :=
  (h.rodataAt g hN).rcAt

omit [Labels] in
theorem rc_len : (NativeRustcVm.Data.Item.bytes .keccakRC).length = 192 := by
  rw [NativeRustcVm.Data.Item.bytes, NativeRustcVm.length_wordsBytes, keccakRC_eq]; rfl

/-- The `TState` apart from the round constants. -/
theorem Geo.tRc (g : Geo a m0) : NativeRustcVm.Apart (reg m0 .rdi) tstateBytes rcAddr 192 := by
  have h := g.rt .keccakRC
  rw [rc_len, ← rcAddr_eq] at h
  exact h

/-- A working-area range apart from the read-only data. -/
theorem Geo.wRod (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega) :
    RodataApart (off (reg m0 .r8) o) n := fun t ↦ by
  have h := g.rw t
  unfold NativeRustcVm.Apart at h ⊢
  rw [g.wo (by omega)]
  omega

/-- A working-area range apart from the round constants. -/
theorem Geo.wRc (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega) :
    NativeRustcVm.Apart (off (reg m0 .r8) o) n rcAddr 192 := by
  have h := g.wRod ho hn .keccakRC
  rwa [rc_len, ← rcAddr_eq] at h

/-- **The `TState`** apart from a callee's stack and the round constants. -/
theorem AtCall.tstateOk (h : AtCall m0 d c) (g : Geo a m0) {N : Nat} (hN : N ≤ 17536 + c) :
    TStateOk d (reg m0 .rdi) a N := by
  have hsb := h.sb g hN
  have hc := h.le
  have := g.tS
  have := g.aS
  refine ⟨?_, ?_, g.tRc⟩ <;> show _ ∨ _ <;> rw [hsb] <;> (try unfold tstateBytes) <;> omega

theorem AtCall.readable (h : AtCall m0 d c) (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega) :
    Readable d (off (reg m0 .r8) o) n :=
  ⟨Mapped.keeps (mapped_off g.mW hn) h.frame.kept, by
    show _ ≤ _; rw [g.wo (by omega)]; have := g.wN; omega⟩

theorem AtCall.offStack (h : AtCall m0 d c) (g : Geo a m0) {o n N : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega)
    (hN : N ≤ 17536 + c) : OffStack d (off (reg m0 .r8) o) n N := by
  have hc := h.le
  show _ ∨ _
  rw [h.sb g hN, g.wo (by omega)]
  have := g.wS
  omega

/-- A working-area range as a callee's output beside the `TState`. -/
theorem AtCall.outOk (h : AtCall m0 d c) (g : Geo a m0) {o n N : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega)
    (hN : N ≤ 17536 + c) : OutOk d (reg m0 .rdi) a (off (reg m0 .r8) o) n N := by
  have hsb := h.sb g hN
  have hc := h.le
  have hw := g.wo (o := o) (by omega)
  have := g.wS
  have := g.tw
  have := g.aw
  have := g.wN
  refine ⟨Mapped.keeps (mapped_off g.mW hn) h.frame.kept, ?_, ?_, ?_, ?_, g.wRc ho hn⟩
  · show _ ≤ _; omega
  all_goals show _ ∨ _; (try rw [hsb]); (try unfold tstateBytes); omega

/-- Two working-area ranges that do not overlap are apart. -/
theorem Geo.apartW (g : Geo a m0) {o n o' n' : Nat} (ho : o < lit% workAreaBytes := by omega)
    (ho' : o' < lit% workAreaBytes := by omega) (hle : o + n ≤ o' ∨ o' + n' ≤ o := by omega) :
    NativeRustcVm.Apart (off (reg m0 .r8) o) n (off (reg m0 .r8) o') n' := by
  unfold NativeRustcVm.Apart; rw [g.wo ho, g.wo ho']; omega

/-- A working-area range apart from the `TState`. -/
theorem Geo.apartWT (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega) :
    NativeRustcVm.Apart (off (reg m0 .r8) o) n (reg m0 .rdi) tstateBytes := by
  have := g.tw
  unfold NativeRustcVm.Apart tstateBytes; rw [g.wo (by omega)]; omega

/-- A working-area range apart from the proof area. -/
theorem Geo.apartWA (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega) :
    NativeRustcVm.Apart (off (reg m0 .r8) o) n a.addr a.size := by
  have := g.aw
  unfold NativeRustcVm.Apart; rw [g.wo (by omega)]; omega

/-- A working-area range apart from the public input. -/
theorem Geo.apartWP (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega) :
    NativeRustcVm.Apart (off (reg m0 .r8) o) n (reg m0 .rcx) 32 := by
  have := g.pw
  unfold NativeRustcVm.Apart; rw [g.wo (by omega)]; omega

/-! ## The loader's slots -/

/-- The loader's slots stay the entry's. -/
theorem AtCall.gotBytes (h : AtCall m0 d c) (g : Geo a m0) :
    ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
      d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi
  apply h.same
  intro hw
  obtain ⟨_, hn, hs, ha⟩ := g.got.1 l hl
  have ht : NativeRustcVm.Apart (gotAddr l) 8 (reg m0 .rdi) tstateBytes :=
    ha (reg m0 .rdi, tstateBytes) (by simp)
  have hwork : NativeRustcVm.Apart (gotAddr l) 8 (reg m0 .r8) workAreaBytes :=
    ha (reg m0 .r8, workAreaBytes) (by simp)
  have hq := NativeRustcVm.toNat_add_ofNat
    (a := gotAddr l) (i := i) (by change (gotAddr l).toNat + 8 ≤ 2 ^ 64 at hn; omega)
  change NativeRustcVm.Apart (gotAddr l) 8 (stackBelow m0 17664) 17672 at hs
  rw [workAreaBytes_eq] at hwork
  unfold NativeRustcVm.Apart at hs ht hwork
  rw [vsb_eq] at hs
  change _ + 8 ≤ _ ∨ _ + 728 ≤ _ at ht
  have := g.writable hw
  unfold Chg ChgS at this
  omega

/-- An area the entry's loader slots are apart from: inside the stack or an area of the entry. -/
@[expose] def Covered (m0 : MachineData) (a : Region) (x : BitVec 64 × Nat) : Prop :=
  ∃ b ∈ (stackBelow m0 17664, 17664 + 8) ::
    ([(reg m0 .rdi, tstateBytes), (a.addr, a.size), (reg m0 .rcx, 32),
      (reg m0 .r8, workAreaBytes), (reg m0 .rsi, 8 * (reg m0 .rdx).toNat)] ++ rodataAreas),
    b.1.toNat ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ b.1.toNat + b.2

/-- **The loader slots** for a callee: its areas covered. -/
theorem AtCall.got (h : AtCall m0 d c) (g : Geo a m0) {N : Nat} (hN : N ≤ 17536 + c)
    {areas : List (BitVec 64 × Nat)} (hc : ∀ x ∈ areas, Covered m0 a x) :
    GotAt d N areas ["memcpy", "memset"] := by
  have hsb := h.sb g hN
  have hle := h.le
  apply GotAt.callee g.got (h.gotBytes g) (by rw [hsb, vsb_eq]; omega)
    (by rw [hsb, vsb_eq]; omega)
  intro x hx
  exact hc x hx

theorem Geo.covW (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes := by omega)
    (hn : o + n ≤ lit% workAreaBytes := by omega) :
    Covered m0 a (off (reg m0 .r8) o, n) :=
  ⟨(reg m0 .r8, workAreaBytes), by simp, by dsimp only; rw [g.wo (by omega)]; omega,
    by dsimp only; rw [g.wo (by omega), workAreaBytes_eq]; omega⟩

theorem covT : Covered m0 a (reg m0 .rdi, tstateBytes) :=
  ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩

theorem covA : Covered m0 a (a.addr, a.size) :=
  ⟨(a.addr, a.size), by simp, Nat.le_refl _, Nat.le_refl _⟩

theorem covP : Covered m0 a (reg m0 .rcx, 32) :=
  ⟨(reg m0 .rcx, 32), by simp, Nat.le_refl _, Nat.le_refl _⟩

theorem covB : Covered m0 a (reg m0 .rsi, 8 * (reg m0 .rdx).toNat) :=
  ⟨(reg m0 .rsi, 8 * (reg m0 .rdx).toNat), by simp, Nat.le_refl _, Nat.le_refl _⟩

theorem covRod {x : BitVec 64 × Nat} (hx : x ∈ rodataAreas) : Covered m0 a x :=
  ⟨x, by simp [hx], Nat.le_refl _, Nat.le_refl _⟩

theorem covRc : Covered m0 a (rcAddr, 192) := covRod rc_mem_rodataAreas

theorem Geo.covF (g : Geo a m0) {o n : Nat} (ho : o < 136) (hn : o + n ≤ 136) :
    Covered m0 a (off (fb m0) o, n) :=
  ⟨(stackBelow m0 17664, 17664 + 8), List.mem_cons_self, by
    dsimp only; rw [vsb_eq, g.fo (by omega)]; omega, by
    dsimp only; rw [vsb_eq, g.fo (by omega)]; omega⟩

/-! ## Into and out of a call -/

/-- **After a call** whose changes are a `Chg` below the saved registers, RSP is eight bytes
above the callee's RSP. -/
theorem AtCall.ret (h : AtCall m0 d c) (g : Geo a m0) {d' : MachineData} (hs : Saved d d')
    (hrsp : rspOf d' = rspOf d + 8#64) {R : BitVec 64 → Prop}
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem R) {L lo hi : Nat} (hL : L ≤ 80)
    (hhi : hi ≤ lit% workAreaBytes) (hR : ∀ q, R q → Chg m0 L lo hi q) : At m0 d' (c + 8) := by
  have hf := Frame.call_low_at (L := L) h.frame hs hrsp hso (fun q hq ↦ by
    rw [g.F]
    have := g.tS
    have := g.wS
    have := hR q hq
    unfold Chg ChgS at this
    omega) (fun p hp ↦ by have := slots_ge p hp; omega) (by omega) g.fnw slots_le
  refine ⟨hf, fun q hq ↦ ?_, (hs.1 .rbx rfl).trans h.rbx, (hs.1 .r12 rfl).trans h.r12,
    (hs.1 .r15 rfl).trans h.r15⟩
  rw [hso q fun hr ↦ hq (g.writable_of (by omega) hhi (hR q hr))]
  exact h.same q hq

end

end NativeRustcVmX64.Top.VerifyExecution
