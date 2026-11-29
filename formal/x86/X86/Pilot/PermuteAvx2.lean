module

public import X86.Pilot.PermuteAvx2Turns
public import X86.Sym.Facts
public meta import X86.Code.F.Lanes_permute_2
public meta import X86.Sym
public meta import X86.Pilot.PermuteAvx2Walks

/-!
# Pilot: `keccak256::lanes::permute::<Avx2>`, four Keccak-f[1600] at once

`permute(state)` (`crates/keccak256/src/lanes.rs`, AVX2 lanes): the 24 rounds on four states at RDI, lane `j` of state
`s` at byte `32 j + 8 s` (`X86.Pilot.PermuteAvx2Walks`: the layouts and the 24 half turns, decided against the spec's
rounds). Here the contract: the entry loads the lanes into the head's layout, each half turn takes a layout over the
states `L` to the next over their rounds (`layout_of_ok`, the one place a leaf's check becomes machine facts, from the
lanes' values `vals_of_lanesOk` gives), the exit stores them back.
-/

namespace X86.Pilot.PermuteAvx2

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_permute_2
open X86.Pilot.KeccakF (rcL rcBytes rc_word rcBytes_length tbl a leBytes rounds rounds_succ rounds_24)

@[expose] public section

/-- The layouts' lanes are below 25, their parities' columns below 5, their slots in the frame. -/
theorem layouts_ok : (regLanes0 ++ regLanes1).all (·.2 < 25) && (regPar0 ++ regPar1).all (·.2 < 5) &&
    (slots0 ++ slots1).all (fun p => p.2 < 25 && p.1 + 32 ≤ 840) = true := by decide

theorem allOf_of_forall {α : Type} {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) : AllOf P l := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- The index vectors' bytes. -/
def maskBytes (k : Nat) : List UInt8 := (List.range 4).flatMap fun i => leBytes 8 (rotMask k i)

theorem mask3_ok : knownOk 3 (maskBytes 1) (maskWrites 3 1) = true := by decide
theorem mask4_ok : knownOk 4 (maskBytes 7) (maskWrites 4 7) = true := by decide

/-- The entry: the states at RDI, region 0; the stack below the return address, region 1; the tables. -/
def SE : SState :=
  (init [800, 848, 192, 32, 32] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 840)] [(rcL, 2), (m0L, 3), (m1L, 4)]).withAlign 0 5

sym_walk mEntry := run code jumps cutsP 0 SE

/-- Lane `j` of state `s` at RDI, as the entry loads it. -/
def ld (j s : Nat) : Sym := .load 0 (32 * j + 8 * s) 8

/-- The entry leaves the head's layout over the input, the counter at turn 0. -/
theorem entry_ok : (lanesOkAll regLanes0 regPar0 slots0 ld mEntry.S0 && restOk 0 mEntry.S0) = true := by
  decide +kernel

/-- The exit: the head's layout over the last lanes. -/
def SX : SState := layoutState regLanes0 regPar0 slots0 vl 12

sym_walk mExit := run code jumps cutsP 513 SX

/-- The exit stores the lanes, restores RSP and returns, the callee-saved registers untouched. -/
theorem exit_ok : ((List.range 25).all fun j => (List.range 4).all fun s =>
      Gf2.norm (loadSym mExit.S0.mem 0 (32 * j + 8 * s) 8) == Gf2.norm (vl j s)) &&
    ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all (fun q => mExit.S0.reg q == some (.reg q)) &&
    mExit.S0.reg .rsp == some (.ptr 1 848) && writesBelow mExit.S0 [(0, 800), (1, 840)] = true := by decide +kernel

/-! ## The contract -/

section
variable [Host]

/-- The frame: 840 bytes below the return address, which the function reads. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 840

/-- State `s` at the states' address. -/
def At (m : MachineData) (s : Nat) : KeccakState :=
  Vector.ofFn fun j => UInt64.ofBitVec (word m.dmem (a m + BitVec.ofNat 64 (32 * j.val + 8 * s)))

/-- The precondition: the states (32-byte aligned), the stack from `G` to the return address, the round constants and
the two index vectors (32-byte aligned) data memory, apart, none wrapping around; the tables' bytes. -/
structure Pre (m : MachineData) : Prop where
  aMap : Mapped m.dmem (a m) 800
  aNw : NoWrap (a m) 800
  aAl : (a m).toNat % 2 ^ 5 = 0
  sp : 840 ≤ (rspOf m).toNat
  gMap : Mapped m.dmem (G m) 848
  gNw : NoWrap (G m) 848
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  aG : Apart (a m) 800 (G m) 848
  aRc : Apart (a m) 800 (tbl rcL) 192
  aM0 : Apart (a m) 800 (tbl m0L) 32
  aM1 : Apart (a m) 800 (tbl m1L) 32
  gRc : Apart (G m) 848 (tbl rcL) 192
  gM0 : Apart (G m) 848 (tbl m0L) 32
  gM1 : Apart (G m) 848 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- The postcondition: each state is Keccak-f[1600] of its input; every other byte as it was but the stack below the
return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ s < 4, ∀ j < 25, word m'.dmem (a m + BitVec.ofNat 64 (32 * j + 8 * s)) =
    (lane (keccakF1600 (At m s)) j).toBitVec) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (a m) 800 p ∨ InRange (G m) 840 p) ∧ Saved m m'

/-- Four lanes, as a YMM register holds them. -/
def vec4 (f : Nat → BitVec 64) : BitVec 512 := ((f 3 ++ f 2) ++ (f 1 ++ f 0)).zeroExtend 512

/-- A layout holds of the states `L`: registers and slots from `g`. -/
structure Holds (rl rp : List (RegMm × Nat)) (sl : List (Nat × Nat)) (L : Nat → KeccakState) (g : BitVec 64)
    (d : MachineData) : Prop where
  lanes : ∀ p ∈ rl, d.zmms.get512 p.1 = vec4 fun s => (lane (L s) p.2).toBitVec
  pars : ∀ p ∈ rp, d.zmms.get512 p.1 = vec4 fun s => (cL (L s) p.2).toBitVec
  slots : ∀ p ∈ sl, ∀ s < 4, word d.dmem (g + BitVec.ofNat 64 (p.1 + 8 * s)) = (lane (L s) p.2).toBitVec

/-- What every point of the loop keeps: the counter, the states' address, RSP, the callee-saved registers, the
frame. -/
structure Keep (m : MachineData) (r : Nat) (d : MachineData) : Prop where
  ctr : d.regs.get64 .rax = BitVec.ofNat 64 (ctr r)
  ptr : d.regs.get64 .rdi = a m
  rsp : rspOf d = G m + BitVec.ofNat 64 128
  saved : ∀ q, calleeSaved q = true → d.regs.get64 q = m.regs.get64 q
  frame : SameOutside m.dmem d.dmem (InRange (G m) 840)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- The environment's variables for states `L`: variable `4 j + s` is lane `j` of state `s`. -/
def lvars (L : Nat → KeccakState) : Nat → BitVec 64 := fun i => (lane (L (i % 4)) (i / 4)).toBitVec

/-- The regions: the states, the frame, the tables. -/
abbrev RR (m : MachineData) : List (BitVec 64 × Nat) :=
  [(a m, 800), (G m, 848), (tbl rcL, 192), (tbl m0L, 32), (tbl m1L, 32)]

theorem eval_vl {L : Nat → KeccakState} {d : MachineData} {R : List (BitVec 64 × Nat)} {j s : Nat} (hs : s < 4) :
    (vl j s).eval (Env.ofMachine d R (lvars L)) = (lane (L s) j).toBitVec := by
  simp only [vl, Sym.eval, Env.ofMachine, lvars, show (4 * j + s) % 4 = s by omega, show (4 * j + s) / 4 = j by omega]

theorem wf_RR {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (vars : Nat → BitVec 64) : (Env.ofMachine d (RR m) vars).WF :=
  Env.wf_of ⟨⟨hpre.aMap.of_kept hk, hpre.aNw⟩, ⟨hpre.gMap.of_kept hk, hpre.gNw⟩,
    ⟨rcBytes_length ▸ (Mapped.of_bytesAt hpre.rcAt).of_kept hk, hpre.rcNw⟩,
    ⟨(Mapped.of_bytesAt hpre.m0At).of_kept hk, hpre.m0Nw⟩, ⟨(Mapped.of_bytesAt hpre.m1At).of_kept hk, hpre.m1Nw⟩, trivial⟩
    (by simp [RR, List.pairwise_cons, hpre.aG, hpre.aRc, hpre.aM0, hpre.aM1, hpre.gRc, hpre.gM0, hpre.gM1, hpre.rcM0,
      hpre.rcM1, hpre.m0M1])

omit [Host] in
theorem mem_saved {q : Reg64} (hq : calleeSaved q = true) :
    q ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64) := by
  cases q <;> simp_all [calleeSaved]

/-- A vector `l4OkAll` accepts is the four lanes' values. -/
theorem l4OkAll_eval (E : Env) {v : Option VSym} {f : Nat → Sym} (h : l4OkAll v f = true) :
    ∃ u, v = some u ∧ u.eval E = vec4 fun s => (f s).eval E := by
  unfold l4OkAll at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    exact ⟨_, rfl, by simp only [VSym.eval, vec4, Gf2.eval_eq_of_norm h0, Gf2.eval_eq_of_norm h1,
      Gf2.eval_eq_of_norm h2, Gf2.eval_eq_of_norm h3]⟩
  · cases h

/-- A vector `l4Ok` accepts is lane 0's value over each state's variables. -/
theorem l4Ok_eval (E : Env) {v : Option VSym} {f0 : Sym} (h : l4Ok v f0 = true) :
    ∃ u, v = some u ∧ u.eval E = vec4 fun s => f0.eval (E.shift s) := by
  unfold l4Ok at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    exact ⟨_, rfl, by simp only [VSym.eval, vec4, eval_of_isShift h1, eval_of_isShift h2, eval_of_isShift h3,
      Gf2.eval_eq_of_norm h0, Env.shift_zero]⟩
  · cases h

/-- A slot `slotOk` accepts holds lane 0's value over each state's variables. -/
theorem slotOk_eval {E : Env} {ws : List Write} {o : Nat} {f0 : Sym} (h : slotOk ws o f0 = true) {s : Nat}
    (hs : s < 4) : (loadSym ws 1 (o + 8 * s) 8).eval E = f0.eval (E.shift s) := by
  simp only [slotOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  match s, hs with
  | 0, _ => rw [Nat.mul_zero, Nat.add_zero, Env.shift_zero]; exact Gf2.eval_eq_of_norm h0
  | 1, _ => rw [eval_of_isShift h1]; exact Gf2.eval_eq_of_norm h0
  | 2, _ => rw [eval_of_isShift h2]; exact Gf2.eval_eq_of_norm h0
  | 3, _ => rw [eval_of_isShift h3]; exact Gf2.eval_eq_of_norm h0

/-- A state's locations hold the lanes of the states `L` in `E`: its registers' values and its slots' words. -/
def LayoutVals (rl rp : List (RegMm × Nat)) (sl : List (Nat × Nat)) (L : Nat → KeccakState) (E : Env) (S : SState) :
    Prop :=
  (∀ p ∈ rl, ∃ u, S.vreg p.1 = some u ∧ u.eval E = vec4 fun s => (lane (L s) p.2).toBitVec) ∧
  (∀ p ∈ rp, ∃ u, S.vreg p.1 = some u ∧ u.eval E = vec4 fun s => (cL (L s) p.2).toBitVec) ∧
  (∀ p ∈ sl, ∀ s < 4, (loadSym (S.mem ++ S.known) 1 (p.1 + 8 * s) 8).eval E = (lane (L s) p.2).toBitVec)

/-- **The locations, each lane by its normal form.** -/
theorem vals_of_lanesOkAll {E : Env} {S : SState} {rl rp : List (RegMm × Nat)} {sl : List (Nat × Nat)}
    (hrl : rl.all (·.2 < 25) = true) (hrp : rp.all (·.2 < 5) = true)
    (hsl : sl.all (fun p => p.2 < 25 && p.1 + 32 ≤ 840) = true) {Ls : Nat → Nat → Sym} {L : Nat → KeccakState}
    (hL : ∀ j < 25, ∀ s < 4, (Ls j s).eval E = (lane (L s) j).toBitVec) (h : lanesOkAll rl rp sl Ls S = true) :
    LayoutVals rl rp sl L E S := by
  simp only [lanesOkAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hLs, hP⟩, hS⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp s hs => ?_⟩
  · obtain ⟨u, hu, he⟩ := l4OkAll_eval E (hLs p hp)
    have hj := List.all_eq_true.mp hrl p hp
    simp only [decide_eq_true_eq] at hj
    exact ⟨u, hu, by rw [he]; simp only [vec4, hL p.2 hj 0 (by decide), hL p.2 hj 1 (by decide),
      hL p.2 hj 2 (by decide), hL p.2 hj 3 (by decide)]⟩
  · obtain ⟨u, hu, he⟩ := l4OkAll_eval E (hP p hp)
    have hx := List.all_eq_true.mp hrp p hp
    simp only [decide_eq_true_eq] at hx
    exact ⟨u, hu, by rw [he]; simp only [vec4, eval_cS (fun j hj => hL j hj 0 (by decide)) hx,
      eval_cS (fun j hj => hL j hj 1 (by decide)) hx, eval_cS (fun j hj => hL j hj 2 (by decide)) hx,
      eval_cS (fun j hj => hL j hj 3 (by decide)) hx]⟩
  · have := List.all_eq_true.mp hsl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact (Gf2.eval_eq_of_norm (hS p hp s (List.mem_range.mpr hs))).trans (hL _ this.1 s hs)

/-- **The locations, lane 0 by its normal form and the others as its shifts**: `hL` gives state `s`'s lanes as lane
0's values over its variables. -/
theorem vals_of_lanesOk {E : Env} {S : SState} {rl rp : List (RegMm × Nat)} {sl : List (Nat × Nat)}
    (hrl : rl.all (·.2 < 25) = true) (hrp : rp.all (·.2 < 5) = true)
    (hsl : sl.all (fun p => p.2 < 25 && p.1 + 32 ≤ 840) = true) {L0 : Nat → Sym} {L : Nat → KeccakState}
    (hL : ∀ j < 25, ∀ s < 4, (L0 j).eval (E.shift s) = (lane (L s) j).toBitVec) (h : lanesOk rl rp sl L0 S = true) :
    LayoutVals rl rp sl L E S := by
  simp only [lanesOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hLs, hP⟩, hS⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp s hs => ?_⟩
  · obtain ⟨u, hu, he⟩ := l4Ok_eval E (hLs p hp)
    have hj := List.all_eq_true.mp hrl p hp
    simp only [decide_eq_true_eq] at hj
    exact ⟨u, hu, by rw [he]; simp only [vec4, hL p.2 hj 0 (by decide), hL p.2 hj 1 (by decide),
      hL p.2 hj 2 (by decide), hL p.2 hj 3 (by decide)]⟩
  · obtain ⟨u, hu, he⟩ := l4Ok_eval E (hP p hp)
    have hx := List.all_eq_true.mp hrp p hp
    simp only [decide_eq_true_eq] at hx
    exact ⟨u, hu, by rw [he]; simp only [vec4, eval_cS (fun j hj => hL j hj 0 (by decide)) hx,
      eval_cS (fun j hj => hL j hj 1 (by decide)) hx, eval_cS (fun j hj => hL j hj 2 (by decide)) hx,
      eval_cS (fun j hj => hL j hj 3 (by decide)) hx]⟩
  · have := List.all_eq_true.mp hsl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact (slotOk_eval (hS p hp) hs).trans (hL _ this.1 s hs)

/-- **A leaf's layout is the machine's**: where a leaf's state, matching the machine, holds the lanes of the states
`L` and passes `restOk`, the layout holds of `L`, and what the loop keeps. -/
theorem layout_of_ok {m : MachineData} {d d' : MachineData} (hpre : Pre m) {vars : Nat → BitVec 64}
    (hwf : (Env.ofMachine d (RR m) vars).WF) (hframe : SameOutside m.dmem d.dmem (InRange (G m) 840))
    (hkept : Kept m.dmem d.dmem) (hsaved : ∀ q, calleeSaved q = true → d.regs.get64 q = m.regs.get64 q)
    (hdf : d.df = m.df) {S' : SState} (hm' : Match (Env.ofMachine d (RR m) vars) S' d') {rl rp : List (RegMm × Nat)}
    {sl : List (Nat × Nat)} (hsl : sl.all (fun p => p.2 < 25 && p.1 + 32 ≤ 840) = true) {L : Nat → KeccakState}
    (hv : LayoutVals rl rp sl L (Env.ofMachine d (RR m) vars) S') {r : Nat} (hrest : restOk r S' = true) :
    Holds rl rp sl L (G m) d' ∧ Keep m r d' := by
  have g0 := hpre.gNw
  unfold NoWrap at g0
  simp only [restOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hrest
  obtain ⟨⟨⟨⟨⟨hc, hpt⟩, hsp⟩, hcs⟩, hwr⟩, hreg⟩ := hrest
  obtain ⟨hL, hP, hS⟩ := hv
  have hmk := hm'.withKnownMemory
  have hr1 : S'.regions[1]? = some 848 := by rw [hreg]; rfl
  have hfr : SameOutside d.dmem d'.dmem (InRange (G m) 840) :=
    (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [RR, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by omega)).mpr ⟨h1, h2⟩
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, fun p hp s hs => ?_⟩, ⟨?_, ?_, ?_, fun q hq => ?_, ?_, ?_, hm'.df.trans hdf⟩⟩
  · obtain ⟨u, hu, he⟩ := hL p hp
    exact (hm'.vregs p.1 u hu).trans he
  · obtain ⟨u, hu, he⟩ := hP p hp
    exact (hm'.vregs p.1 u hu).trans he
  · have := List.all_eq_true.mp hsl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact (hmk.word hwf (r := 1) hr1 rfl (by omega)).trans (hS p hp s hs)
  · exact (hm'.regs .rax _ hc).trans rfl
  · exact (hm'.regs .rdi _ hpt).trans (BitVec.add_zero _)
  · exact (hm'.regs .rsp _ hsp).trans rfl
  · exact (hm'.regs q _ (hcs q (mem_saved hq))).trans (hsaved q hq)
  · exact fun q hq => (hfr q hq).trans (hframe q hq)
  · exact hkept.trans (hm'.kept hwf)

/-- **A layout's state describes the machine** where the layout holds. -/
theorem match_layout {m : MachineData} (hpre : Pre m) {rl rp : List (RegMm × Nat)} {sl : List (Nat × Nat)}
    (hrp : rp.all (·.2 < 5) = true)
    (hsl : sl.all (fun p => p.2 < 25 && p.1 + 32 ≤ 840) = true) {L : Nat → KeccakState} {r : Nat} {d : MachineData}
    (hH : Holds rl rp sl L (G m) d) (hK : Keep m r d) :
    Match (Env.ofMachine d (RR m) (lvars L)) (layoutState rl rp sl vl r) d := by
  have g0 := hpre.gNw
  have r0 := hpre.rcNw
  have h0n := hpre.m0Nw
  have h1n := hpre.m1Nw
  unfold NoWrap at g0 r0 h0n h1n
  have hcs := hpre.gRc
  have hc0 := hpre.gM0
  have hc1 := hpre.gM1
  unfold Apart at hcs hc0 hc1
  have hb0 : BytesAt d.dmem (tbl m0L) (maskBytes 1) :=
    hpre.m0At.of_sameOutside hK.frame fun i hi => by
      rw [show (maskBytes 1).length = 32 by decide] at hi; range_omega
  have hb1 : BytesAt d.dmem (tbl m1L) (maskBytes 7) :=
    hpre.m1At.of_sameOutside hK.frame fun i hi => by
      rw [show (maskBytes 7).length = 32 by decide] at hi; range_omega
  have hv : ∀ q ∈ vregsOf rl rp vl, d.zmms.get512 q.1 = q.2.eval (Env.ofMachine d (RR m) (lvars L)) := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      rw [hH.lanes p hp]
      simp only [l4, VSym.eval, vec4, eval_vl (by decide : 0 < 4), eval_vl (by decide : 1 < 4),
        eval_vl (by decide : 2 < 4), eval_vl (by decide : 3 < 4)]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have hx := List.all_eq_true.mp hrp p hp
      simp only [decide_eq_true_eq] at hx
      rw [hH.pars p hp]
      simp only [l4, VSym.eval, vec4, eval_cS (fun j _ => eval_vl (j := j) (by decide : 0 < 4)) hx,
        eval_cS (fun j _ => eval_vl (j := j) (by decide : 1 < 4)) hx,
        eval_cS (fun j _ => eval_vl (j := j) (by decide : 2 < 4)) hx,
        eval_cS (fun j _ => eval_vl (j := j) (by decide : 3 < 4)) hx]
  have h0 : Match (Env.ofMachine d (RR m) (lvars L)) (init [800, 848, 192, 32, 32]
      [(.rdi, .ptr 0 0), (.rsp, .ptr 1 128), (.rax, .lit (ctr r))] [(rcL, 2), (m0L, 3), (m1L, 4)]) d :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨hK.ptr.trans (BitVec.add_zero _).symm, hK.rsp, hK.ctr, trivial⟩ ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
  have h1 : ∀ (l : List (RegMm × VSym)) (S : SState), (∀ q ∈ l, d.zmms.get512 q.1 =
      q.2.eval (Env.ofMachine d (RR m) (lvars L))) → Match (Env.ofMachine d (RR m) (lvars L)) S d →
      Match (Env.ofMachine d (RR m) (lvars L)) (l.foldl (fun S p => S.setVReg p.1 (some p.2)) S) d := by
    intro l
    induction l with
    | nil => exact fun S _ hS => hS
    | cons q l ih =>
      intro S hl hS
      exact ih _ (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) (hS.withVReg q.1 (hl q List.mem_cons_self))
  have h2 := ((((h1 _ _ hv h0).withAlign (r := 0) (k := 5) hpre.aAl).withAlign (r := 3) (k := 5) hpre.m0Al).withAlign
    (r := 4) (k := 5) hpre.m1Al)
  have h3 := (h2.withKnownTable (r := 3) hb0 mask3_ok).withKnownTable (r := 4) hb1 mask4_ok
  refine h3.withKnownWords fun w hw => ?_
  obtain ⟨p, hp, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
  have := List.all_eq_true.mp hsl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have hs4 := List.mem_range.mp hs
  exact ⟨rfl, G m, 848, rfl, (hpre.gMap.shift (show p.1 + 8 * s + 8 ≤ 848 by omega)).of_kept hK.kept,
    (hH.slots p hp s hs4).trans (eval_vl hs4).symm⟩

/-- The states after `r` turns. -/
def Ar (m : MachineData) (r : Nat) (s : Nat) : KeccakState := rounds (2 * r) (At m s)

omit [Host] in
theorem Ar_succ (m : MachineData) {r : Nat} (hr : r < 12) (s : Nat) :
    Ar m (r + 1) s = round (round (Ar m r s) (keccakRC.getD (2 * r) 0)) (keccakRC.getD (2 * r + 1) 0) := by
  unfold Ar
  rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, rounds_succ _ (by omega), rounds_succ _ (by omega)]

theorem rc_eval {m : MachineData} {d : MachineData} {L : Nat → KeccakState} (hrc : BytesAt d.dmem (tbl rcL) rcBytes)
    {i : Nat} (hi : i < 24) :
    (rcS i).eval (Env.ofMachine d (RR m) (lvars L)) = (keccakRC.getD i 0).toBitVec := by
  rw [show (rcS i).eval (Env.ofMachine d (RR m) (lvars L)) =
    (Env.ofMachine d (RR m) (lvars L)).load 2 (8 * i) 8 from rfl,
    Env.load_of_bytesAt (bs := (rcBytes.drop (8 * i)).take 8) (by simp [rcBytes_length]; omega)]
  · exact rc_word i hi
  · exact (hrc.drop (8 * i)).take 8

theorem eval_vl_shift {L : Nat → KeccakState} {d : MachineData} {R : List (BitVec 64 × Nat)} {j s : Nat} (hs : s < 4) :
    (vl j 0).eval ((Env.ofMachine d R (lvars L)).shift s) = (lane (L s) j).toBitVec := by
  simp only [vl, Sym.eval, Env.shift, Env.ofMachine, lvars, Nat.add_zero, show (4 * j + s) % 4 = s by omega,
    show (4 * j + s) / 4 = j by omega]

/-- **After a half turn**: the layout over the states' round holds, and what the loop keeps. -/
theorem layout_after {m : MachineData} (hpre : Pre m) {L : Nat → KeccakState} {r r' : Nat} {d d' : MachineData}
    (hK : Keep m r d) {rl rp : List (RegMm × Nat)} {sl : List (Nat × Nat)}
    (hrl : rl.all (·.2 < 25) = true) (hrp : rp.all (·.2 < 5) = true)
    (hsl : sl.all (fun p => p.2 < 25 && p.1 + 32 ≤ 840) = true) {i : Nat} (hi : i < 24) {S' : SState}
    (hm' : Match (Env.ofMachine d (RR m) (lvars L)) S' d') (hok : lanesOk rl rp sl (round0 i) S' = true)
    (hrest : restOk r' S' = true) :
    Holds rl rp sl (fun s => round (L s) (keccakRC.getD i 0)) (G m) d' ∧ Keep m r' d' := by
  have g0 := hpre.gNw
  have r0 := hpre.rcNw
  unfold NoWrap at g0 r0
  have rG := hpre.gRc
  unfold Apart at rG
  have hrc : BytesAt d.dmem (tbl rcL) rcBytes :=
    hpre.rcAt.of_sameOutside hK.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
  refine layout_of_ok hpre (wf_RR hpre hK.kept _) hK.frame hK.kept hK.saved hK.df hm' hsl
    (vals_of_lanesOk hrl hrp hsl (fun j hj s hs => ?_) hok) hrest
  have hrcs : (rcS i).eval ((Env.ofMachine d (RR m) (lvars L)).shift s) = (keccakRC.getD i 0).toBitVec :=
    rc_eval (L := L) hrc hi
  show (roundS (vl · 0) (rcS i) j).eval _ = (lane (round (L s) (keccakRC.getD i 0)) j).toBitVec
  exact eval_roundS (fun j' _ => eval_vl_shift (L := L) hs) hrcs hj

/-- The loop's head, `r` turns done. -/
structure Head (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 73)
  lt : r < 12
  holds : Holds regLanes0 regPar0 slots0 (Ar m r) (G m) st.data
  keep : Keep m r st.data

/-- Between turn `r`'s two rounds. -/
structure Mid (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 287)
  lt : r < 12
  holds : Holds regLanes1 regPar1 slots1 (fun s => round (Ar m r s) (keccakRC.getD (2 * r) 0)) (G m) st.data
  keep : Keep m r st.data

/-- The exit, the 12 turns done. -/
structure AtExit (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 513)
  holds : Holds regLanes0 regPar0 slots0 (Ar m 12) (G m) st.data
  keep : Keep m 12 st.data

/-- **A turn's first round.** -/
theorem half1_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hH : Head k m r st) : Eventually (step1 Host.exe) (Mid k m r) st := by
  have h := half1_ok r hH.lt
  unfold half1 at h
  split at h
  · rename_i lf hlv
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hstop, -⟩, hok⟩, hrest⟩ := h
    have hm := match_layout hpre (by decide) (by decide) hH.holds hH.keep
    obtain ⟨d, pc⟩ := st
    have hpc : pc = Host.addrOf (k + 73) := hH.pc
    subst hpc
    refine Eventually.mono (run_reaches hp hlv (wf_RR hpre hH.keep.kept _) (fun lf' hlf' => by
      simp only [List.mem_singleton] at hlf'; subst hlf'; rw [hstop]; trivial) hm)
      fun st' ⟨lf', hlf', hm', _, hpc'⟩ => ?_
    simp only [List.mem_singleton] at hlf'
    subst hlf'
    rw [hstop] at hpc'
    obtain ⟨hH', hK'⟩ := layout_after hpre hH.keep (by decide) (by decide) (by decide) (by have := hH.lt; omega) hm' hok
      hrest
    exact ⟨hpc', hH.lt, hH', hK'⟩
  · cases h

/-- **A turn's second round**: the head with one more turn done, or past the last the exit. -/
theorem half2_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hM : Mid k m r st) :
    Eventually (step1 Host.exe) (fun st' => (r < 11 ∧ Head k m (r + 1) st') ∨ (r = 11 ∧ AtExit k m st')) st := by
  have h := half2_ok r hM.lt
  unfold half2 at h
  split at h
  · rename_i lf hlv
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hstop, -⟩, hok⟩, hrest⟩ := h
    have hm := match_layout hpre (by decide) (by decide) hM.holds hM.keep
    obtain ⟨d, pc⟩ := st
    have hpc : pc = Host.addrOf (k + 287) := hM.pc
    subst hpc
    refine Eventually.mono (run_reaches hp hlv (wf_RR hpre hM.keep.kept _) (fun lf' hlf' => by
      simp only [List.mem_singleton] at hlf'; subst hlf'; rw [hstop]; split <;> trivial) hm)
      fun st' ⟨lf', hlf', hm', _, hpc'⟩ => ?_
    simp only [List.mem_singleton] at hlf'
    subst hlf'
    rw [hstop] at hpc'
    obtain ⟨hH', hK'⟩ := layout_after hpre hM.keep (by decide) (by decide) (by decide) (by have := hM.lt; omega) hm'
      hok hrest
    have hA : (fun s => round (round (Ar m r s) (keccakRC.getD (2 * r) 0)) (keccakRC.getD (2 * r + 1) 0)) =
        Ar m (r + 1) := funext fun s => (Ar_succ m hM.lt s).symm
    rw [hA] at hH'
    by_cases h11 : r = 11
    · subst h11
      exact .inr ⟨rfl, hpc', hH', hK'⟩
    · simp only [h11, ↓reduceIte] at hpc'
      exact .inl ⟨by have := hM.lt; omega, hpc', by have := hM.lt; omega, hH', hK'⟩
  · cases h

omit [Host] in
theorem G_add (m : MachineData) : G m + BitVec.ofNat 64 840 = rspOf m := BitVec.sub_add_cancel _ _

omit [Host] in
theorem lane_At {m : MachineData} {j s : Nat} (hj : j < 25) :
    (lane (At m s) j).toBitVec = word m.dmem (a m + BitVec.ofNat 64 (32 * j + 8 * s)) := by
  rw [At, lane_ofFn hj, UInt64.toBitVec_ofBitVec]

/-- **The entry**: the lanes loaded into the head's layout, no turn done. -/
theorem entry_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (Head k m 0) ⟨m, Host.addrOf k⟩ := by
  have a0 := hpre.aNw
  unfold NoWrap at a0
  have hwf := wf_RR hpre (m := m) (d := m) (fun _ h => h) (fun _ => 0)
  have h0 : Match (Env.ofMachine m (RR m)) (init [800, 848, 192, 32, 32] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 840)]
      [(rcL, 2), (m0L, 3), (m1L, 4)]) m := by
    refine match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, ?_, trivial⟩
      ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    show rspOf m = G m + BitVec.ofInt 64 840
    rw [← G_add]; rfl
  have hm : Match (Env.ofMachine m (RR m)) SE m := h0.withAlign (r := 0) (k := 5) hpre.aAl
  have hld : ∀ j < 25, ∀ s < 4, (ld j s).eval (Env.ofMachine m (RR m)) = (lane (At m s) j).toBitVec := fun j hj s hs => by
    rw [lane_At hj]
    exact load_eq (r := 0) rfl hpre.aMap (by omega)
  refine walk_then hp mEntry hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', _, hpc⟩ => .done _ ?_, trivial⟩
  have hok := entry_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hH, hK⟩ := layout_of_ok hpre hwf (fun _ _ => rfl) (fun _ h => h) (fun _ _ => rfl) rfl hm' (by decide)
    (vals_of_lanesOkAll (by decide) (by decide) (by decide) hld hok.1) hok.2
  exact ⟨hpc, by decide, hH, hK⟩

/-- **The exit**: the lanes stored back, RSP restored, the machine returns. -/
theorem exit_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : AtExit k m st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data)
      st := by
  have g0 := hpre.gNw
  have a0 := hpre.aNw
  have aG := hpre.aG
  unfold NoWrap at g0 a0
  unfold Apart at aG
  have hK := hX.keep
  let EX := Env.ofMachine st.data (RR m) (lvars (Ar m 12))
  have hwf : EX.WF := wf_RR hpre hK.kept _
  have hm : Match EX SX st.data := match_layout hpre (by decide) (by decide) hX.holds hK
  have hok := exit_ok
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at hok
  obtain ⟨⟨⟨hL, hcs⟩, hsp⟩, hwr⟩ := hok
  have hload : ∀ o, o + 8 ≤ 848 → EX.load 1 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl (hpre.gMap.of_kept hK.kept) ho
  refine walk_then hp mExit hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_, ?_, ?_⟩, trivial⟩
  · simp only [Stop.Ok, Sym.eval] at hpc'
    rw [hpc', hload 840 (by decide), G_add, hK.frame.word fun t ht => by rw [← G_add]; range_omega]
    rfl
  · refine (hm'.regs .rsp _ hsp).trans ?_
    show G m + BitVec.ofInt 64 848 = rspOf m + 8#64
    rw [← G_add, BitVec.add_assoc]; rfl
  · have hfr : SameOutside st.data.dmem st'.data.dmem fun q => InRange (a m) 800 q ∨ InRange (G m) 840 q :=
      (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [EX, RR, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
        · simp only [EX, RR, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inr ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
    refine ⟨fun s hs j hj => ?_, fun q hq => (hfr q hq).trans (hK.frame q fun h => hq (.inr h)), fun q hq => ?_,
      hK.kept.trans (hm'.kept hwf), hm'.df.trans hK.df⟩
    · rw [hm'.word hwf (r := 0) rfl rfl (by omega), Gf2.eval_eq_of_norm (hL j hj s hs), eval_vl hs, ← rounds_24]
      rfl
    · exact (hm'.regs q _ (hcs q (mem_saved hq))).trans (hK.saved q hq)

/-- **The contract**: placed anywhere, `lanes::permute::<Avx2>` returns with each of the four states Keccak-f[1600] of
its input, as `formal/` defines it, the rest of memory as it was but its stack, the callee-saved registers kept. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry_step hp hpre) fun st hH => ?_
  exact Eventually.bind (Sym.loop (Q := AtExit k m) (fun j st => ∃ r, j = 12 - r ∧ Head k m r st)
    (fun j st ⟨r, hj, hH⟩ => Eventually.bind (half1_step hp hpre st hH) fun st' hM =>
      Eventually.mono (half2_step hp hpre st' hM) fun st'' h =>
        h.elim (fun ⟨hr, hH'⟩ => .inr ⟨12 - (r + 1), by omega, r + 1, rfl, hH'⟩) fun ⟨_, hX⟩ => .inl hX)
    (n := 12 - 0) ⟨0, rfl, hH⟩) (exit_step hp hpre)

end

end

end X86.Pilot.PermuteAvx2
