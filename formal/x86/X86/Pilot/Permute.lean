module

public import X86.Pilot.PermuteWalks
public import X86.Sym.Facts
public meta import X86.Code.F.Lanes_permute
public meta import X86.Sym
public meta import X86.Pilot.PermuteWalks

/-!
# Pilot: `keccak256::lanes::permute::<u64>`, the prover's Keccak-f[1600]

`permute(state)` (`crates/keccak256/src/lanes.rs`, scalar lanes): the 24 rounds on the 25 lanes at RDI, two a turn of
its loop, the state in registers and stack slots (`X86.Pilot.PermuteWalks`: the layouts and the 24 half turns, decided
against the spec's rounds). Here the contract: the entry loads the lanes into the head's layout, each half turn takes a
layout over lanes `L` to the next over the round of `L` (`match_layout`, `layout_after`), the exit stores them back.
-/

namespace X86.Pilot.Permute

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_permute
open X86.Pilot.KeccakF (rcL rcBytes rc_word rcBytes_length tbl a A lanesAt rounds rounds_succ rounds_24 lane_A)

@[expose] public section

/-- The layouts' lanes are below 25 and their parities' columns below 5. -/
theorem layouts_ok : (regLanes0 ++ regLanes1).all (·.2 < 25) && (regPar0 ++ regPar1).all (·.2 < 5) &&
    (slots0 ++ slots1).all (fun p => p.2 < 25 && p.1 + 8 ≤ 240) = true := by decide

theorem allOf_of_forall {α : Type} {P : α → Prop} {l : List α} (h : ∀ x ∈ l, P x) : AllOf P l := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-! ## The entry and the exit -/

/-- The entry: the lanes at RDI, region 0; the stack below the return address, region 1. -/
def SE : SState := init [200, 296] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 288)]

sym_walk mEntry := run code jumps cutsP 0 SE

/-- The lanes at RDI as the entry loads them. -/
def ld (j : Nat) : Sym := .load 0 (8 * j) 8

/-- The entry leaves the head's layout over the input, the counter at turn 0, RDI and the saves in their slots. -/
theorem entry_ok : (regLanes0.all fun p => (mEntry.S0.reg p.1).any fun v => Gf2.norm v == Gf2.norm (ld p.2)) &&
    (regPar0.all fun p => (mEntry.S0.reg p.1).any fun v => Gf2.norm v == Gf2.norm (cS ld p.2)) &&
    (slots0.all fun p => Gf2.norm (loadSym mEntry.S0.mem 1 p.1 8) == Gf2.norm (ld p.2)) &&
    loadSym mEntry.S0.mem 1 152 8 == .lit (ctr 0) && loadSym mEntry.S0.mem 1 192 8 == .ptr 0 0 &&
    (saveSlots.all fun p => loadSym mEntry.S0.mem 1 p.2 8 == .reg p.1) && mEntry.S0.reg .rsp == some (.ptr 1 128) &&
    writesBelow mEntry.S0 [(1, 288)] = true := by decide +kernel

/-- The exit: the head's layout over the last lanes, the state's address in its slot as region 0's base. -/
def SX : SState :=
  (init [200, 296] ((regLanes0.map fun p => (p.1, vl p.2)) ++ [(.rsp, .ptr 1 128)])).withKnownList
    ((slots0.map fun p => (⟨1, p.1, 8, vl p.2⟩ : Write)) ++ [⟨1, 192, 8, .ptr 0 0⟩])

sym_walk mExit := run code jumps cutsP 438 SX

/-- The exit stores the lanes, restores the saves and returns. -/
theorem exit_ok : ((List.range 25).all fun j => Gf2.norm (loadSym mExit.S0.mem 0 (8 * j) 8) == Gf2.norm (vl j)) &&
    (saveSlots.all fun p => mExit.S0.reg p.1 == some (.load 1 p.2 8)) && mExit.S0.reg .rsp == some (.ptr 1 296) &&
    writesBelow mExit.S0 [(0, 200), (1, 288)] = true := by decide +kernel

/-! ## The contract -/

section
variable [Host]

/-- The stack the function uses: 288 bytes below the return address, which it reads. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 288

/-- The environment's variables for lanes `L`: the lanes, then the state's address. -/
def lvars (L : KeccakState) (p : BitVec 64) : Nat → BitVec 64 := fun j => if j < 25 then (lane L j).toBitVec else p

/-- The precondition: the lanes, the stack from `G` to the return address and the round constants' table data memory,
apart, none wrapping around; the table's bytes. -/
structure Pre (m : MachineData) : Prop where
  aMap : Mapped m.dmem (a m) 200
  aNw : NoWrap (a m) 200
  sp : 288 ≤ (rspOf m).toNat
  gMap : Mapped m.dmem (G m) 296
  gNw : NoWrap (G m) 296
  aG : Apart (a m) 200 (G m) 296
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcA : Apart (tbl rcL) 192 (a m) 200
  rcG : Apart (tbl rcL) 192 (G m) 296

/-- The postcondition: the lanes are Keccak-f[1600] of the input; every other byte as it was but the stack below the
return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 25, word m'.dmem (a m + BitVec.ofNat 64 (8 * j)) = (lane (keccakF1600 (A m)) j).toBitVec) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (a m) 200 p ∨ InRange (G m) 288 p) ∧ Saved m m'

/-- A layout holds of the lanes `L`: registers and stack slots from `g`. -/
structure Holds (rl rp : List (Reg64 × Nat)) (sl : List (Nat × Nat)) (L : KeccakState) (g : BitVec 64)
    (d : MachineData) : Prop where
  lanes : ∀ p ∈ rl, reg d p.1 = (lane L p.2).toBitVec
  pars : ∀ p ∈ rp, reg d p.1 = (cL L p.2).toBitVec
  slots : ∀ p ∈ sl, word d.dmem (g + BitVec.ofNat 64 p.1) = (lane L p.2).toBitVec

/-- What every point of the loop keeps: the counter, the state's address, the saves, RSP, the frame. -/
structure Keep (m : MachineData) (r : Nat) (d : MachineData) : Prop where
  ctr : word d.dmem (G m + BitVec.ofNat 64 152) = BitVec.ofNat 64 (ctr r)
  ptr : word d.dmem (G m + BitVec.ofNat 64 192) = a m
  saves : ∀ p ∈ saveSlots, word d.dmem (G m + BitVec.ofNat 64 p.2) = reg m p.1
  rsp : rspOf d = G m + BitVec.ofNat 64 128
  frame : SameOutside m.dmem d.dmem (InRange (G m) 288)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

theorem eval_vl {L : KeccakState} {p : BitVec 64} {m : MachineData} {R : List (BitVec 64 × Nat)} {j : Nat}
    (hj : j < 25) : (vl j).eval (Env.ofMachine m R (lvars L p)) = (lane L j).toBitVec := by
  simp [vl, Sym.eval, Env.ofMachine, lvars, hj]

/-- The environment of a half turn: the lanes, the stack, the table. -/
abbrev RR (m : MachineData) : List (BitVec 64 × Nat) := [(a m, 200), (G m, 296), (tbl rcL, 192)]

theorem rc_eval {m : MachineData} {d : MachineData} {L : KeccakState} (hrc : BytesAt d.dmem (tbl rcL) rcBytes)
    {i : Nat} (hi : i < 24) :
    (rcS i).eval (Env.ofMachine d (RR m) (lvars L (a m))) = (keccakRC.getD i 0).toBitVec := by
  rw [show (rcS i).eval (Env.ofMachine d (RR m) (lvars L (a m))) =
    (Env.ofMachine d (RR m) (lvars L (a m))).load 2 (8 * i) 8 from rfl,
    Env.load_of_bytesAt (bs := (rcBytes.drop (8 * i)).take 8) (by simp [rcBytes_length]; omega)]
  · exact rc_word i hi
  · exact (hrc.drop (8 * i)).take 8

/-- **A layout's state describes the machine** where the layout holds. -/
theorem match_layout {m : MachineData} (hpre : Pre m) {rl rp : List (Reg64 × Nat)} {sl : List (Nat × Nat)}
    (hrl : rl.all (·.2 < 25) = true) (hrp : rp.all (·.2 < 5) = true)
    (hsl : sl.all (fun p => p.2 < 25 && p.1 + 8 ≤ 240) = true) {L : KeccakState} {r : Nat} {d : MachineData}
    (hH : Holds rl rp sl L (G m) d) (hK : Keep m r d) :
    (Env.ofMachine d (RR m) (lvars L (a m))).WF ∧
      Match (Env.ofMachine d (RR m) (lvars L (a m))) (layoutState rl rp sl vl r) d := by
  have g0 := hpre.gNw
  have r0 := hpre.rcNw
  have rG := hpre.rcG
  unfold NoWrap at g0 r0
  unfold Apart at rG
  have hrc : BytesAt d.dmem (tbl rcL) rcBytes :=
    hpre.rcAt.of_sameOutside hK.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
  have ha : ∀ j < 25, (vl j).eval (Env.ofMachine d (RR m) (lvars L (a m))) = (lane L j).toBitVec :=
    fun j hj => eval_vl hj
  refine ⟨Env.wf_of ⟨⟨hpre.aMap.of_kept hK.kept, hpre.aNw⟩, ⟨hpre.gMap.of_kept hK.kept, hpre.gNw⟩,
    ⟨rcBytes_length ▸ Mapped.of_bytesAt hrc, hpre.rcNw⟩, trivial⟩
    (by simp [RR, List.pairwise_cons, hpre.aG, hpre.rcA.symm, hpre.rcG.symm]), ?_⟩
  have h0 : Match (Env.ofMachine d (RR m) (lvars L (a m))) (init [200, 296, 192]
      ((rp.map fun p => (p.1, cS vl p.2)) ++ (rl.map fun p => (p.1, vl p.2)) ++ [(.rsp, .ptr 1 128)]) [(rcL, 2)]) d := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ (allOf_of_forall fun q hq => ?_) ⟨rfl, trivial⟩ trivial trivial
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        show d.regs.get64 p.1 = (cS vl p.2).eval _
        rw [eval_cS ha (by simpa using List.all_eq_true.mp hrp p hp)]
        exact hH.pars p hp
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        show d.regs.get64 p.1 = (vl p.2).eval _
        rw [ha _ (by simpa using List.all_eq_true.mp hrl p hp)]
        exact hH.lanes p hp
    · simp only [List.mem_singleton] at hq
      subst hq
      exact hK.rsp
  refine h0.withKnownWords fun w hw => ?_
  have hmapS : ∀ o, o + 8 ≤ 296 → Mapped (Env.ofMachine d (RR m) (lvars L (a m))).mem0 (G m + BitVec.ofNat 64 o) 8 :=
    fun o ho => (hpre.gMap.shift ho).of_kept hK.kept
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    have := List.all_eq_true.mp hsl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨rfl, G m, 296, rfl, hmapS p.1 (by omega), (hH.slots p hp).trans (ha _ this.1).symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, G m, 296, rfl, hmapS 152 (by decide), hK.ctr⟩
    · exact ⟨rfl, G m, 296, rfl, hmapS 192 (by decide), hK.ptr.trans (by simp [Sym.eval, Env.ofMachine, lvars])⟩

/-- **After a half turn**: the layout over the round of the lanes holds, and what the loop keeps. -/
theorem layout_after {m : MachineData} (hpre : Pre m) {L : KeccakState} {r r' : Nat} {d d' : MachineData}
    (hK : Keep m r d) {rl rp : List (Reg64 × Nat)} {sl : List (Nat × Nat)}
    (hrl : rl.all (·.2 < 25) = true) (hrp : rp.all (·.2 < 5) = true)
    (hsl : sl.all (fun p => p.2 < 25 && p.1 + 8 ≤ 240) = true) {i : Nat} (hi : i < 24) {S' : SState}
    (hwf : (Env.ofMachine d (RR m) (lvars L (a m))).WF) (hm' : Match (Env.ofMachine d (RR m) (lvars L (a m))) S' d')
    (hok : layoutOk rl rp sl (roundS vl (rcS i)) r' S' = true) :
    Holds rl rp sl (round L (keccakRC.getD i 0)) (G m) d' ∧ Keep m r' d' := by
  have g0 := hpre.gNw
  have r0 := hpre.rcNw
  have rG := hpre.rcG
  unfold NoWrap at g0 r0
  unfold Apart at rG
  have hrc : BytesAt d.dmem (tbl rcL) rcBytes :=
    hpre.rcAt.of_sameOutside hK.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
  have ha : ∀ j < 25, (vl j).eval (Env.ofMachine d (RR m) (lvars L (a m))) = (lane L j).toBitVec :=
    fun j hj => eval_vl hj
  have hrcv := rc_eval (m := m) (L := L) hrc hi
  have hb : ∀ j < 25, (roundS vl (rcS i) j).eval (Env.ofMachine d (RR m) (lvars L (a m))) =
      (lane (round L (keccakRC.getD i 0)) j).toBitVec := fun j hj => eval_roundS ha hrcv hj
  simp only [layoutOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Option.any_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hL, hP⟩, hS⟩, hc⟩, hpt⟩, hsp⟩, hwr⟩, hreg⟩ := hok
  have hmk := hm'.withKnownMemory
  have hr1 : S'.regions[1]? = some 296 := by rw [hreg]; rfl
  have hfr : SameOutside d.dmem d'.dmem (InRange (G m) 240) :=
    (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [RR, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by omega)).mpr ⟨h1, h2⟩
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨?_, ?_, fun p hp => ?_, ?_, ?_, ?_, hm'.df.trans hK.df⟩⟩
  · obtain ⟨v, hv, hn⟩ := hL p hp
    exact (hm'.regs p.1 v hv).trans ((Gf2.eval_eq_of_norm hn).trans (hb _ (by simpa using List.all_eq_true.mp hrl p hp)))
  · obtain ⟨v, hv, hn⟩ := hP p hp
    exact (hm'.regs p.1 v hv).trans ((Gf2.eval_eq_of_norm hn).trans
      (eval_cS hb (by simpa using List.all_eq_true.mp hrp p hp)))
  · have := List.all_eq_true.mp hsl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact (hmk.word hwf (r := 1) hr1 rfl (by omega)).trans ((Gf2.eval_eq_of_norm (hS p hp)).trans (hb _ this.1))
  · exact (hmk.word hwf (r := 1) hr1 rfl (by decide)).trans (by rw [hc]; rfl)
  · exact (hmk.word hwf (r := 1) hr1 rfl (by decide)).trans (by rw [hpt]; simp [Sym.eval, Env.ofMachine, lvars])
  · have h240 : 240 ≤ p.2 ∧ p.2 ≤ 280 := by
      simp only [saveSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hfr.word fun t ht => by range_omega]
    exact hK.saves p hp
  · exact (hm'.regs .rsp _ hsp).trans rfl
  · exact fun q hq => (hfr q fun h => hq (h.mono (by omega))).trans (hK.frame q hq)
  · exact hK.kept.trans (hm'.kept hwf)

/-- The lanes after `r` turns. -/
def Ar (m : MachineData) (r : Nat) : KeccakState := rounds (2 * r) (A m)

omit [Host] in
theorem Ar_succ (m : MachineData) {r : Nat} (hr : r < 12) :
    Ar m (r + 1) = round (round (Ar m r) (keccakRC.getD (2 * r) 0)) (keccakRC.getD (2 * r + 1) 0) := by
  unfold Ar
  rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, rounds_succ _ (by omega), rounds_succ _ (by omega)]

/-- The loop's head, `r` turns done. -/
structure Head (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 76)
  lt : r < 12
  holds : Holds regLanes0 regPar0 slots0 (Ar m r) (G m) st.data
  keep : Keep m r st.data

/-- Between turn `r`'s two rounds. -/
structure Mid (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 262)
  lt : r < 12
  holds : Holds regLanes1 regPar1 slots1 (round (Ar m r) (keccakRC.getD (2 * r) 0)) (G m) st.data
  keep : Keep m r st.data

/-- The exit, the 12 turns done. -/
structure AtExit (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 438)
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
    obtain ⟨⟨hstop, -⟩, hok⟩ := h
    obtain ⟨hwf, hm⟩ := match_layout hpre (by decide) (by decide) (by decide) hH.holds hH.keep
    obtain ⟨d, pc⟩ := st
    have hpc : pc = Host.addrOf (k + 76) := hH.pc
    subst hpc
    refine Eventually.mono (run_reaches hp hlv hwf (fun lf' hlf' => by
      simp only [List.mem_singleton] at hlf'; subst hlf'; rw [hstop]; trivial) hm)
      fun st' ⟨lf', hlf', hm', _, hpc'⟩ => ?_
    simp only [List.mem_singleton] at hlf'
    subst hlf'
    rw [hstop] at hpc'
    obtain ⟨hH', hK'⟩ := layout_after hpre hH.keep (by decide) (by decide) (by decide) (by have := hH.lt; omega) hwf hm' hok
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
    obtain ⟨⟨hstop, -⟩, hok⟩ := h
    obtain ⟨hwf, hm⟩ := match_layout hpre (by decide) (by decide) (by decide) hM.holds hM.keep
    obtain ⟨d, pc⟩ := st
    have hpc : pc = Host.addrOf (k + 262) := hM.pc
    subst hpc
    refine Eventually.mono (run_reaches hp hlv hwf (fun lf' hlf' => by
      simp only [List.mem_singleton] at hlf'; subst hlf'; rw [hstop]; split <;> trivial) hm)
      fun st' ⟨lf', hlf', hm', _, hpc'⟩ => ?_
    simp only [List.mem_singleton] at hlf'
    subst hlf'
    rw [hstop] at hpc'
    obtain ⟨hH', hK'⟩ := layout_after hpre hM.keep (by decide) (by decide) (by decide) (by have := hM.lt; omega) hwf
      hm' hok
    rw [← Ar_succ m hM.lt] at hH'
    by_cases h11 : r = 11
    · subst h11
      exact .inr ⟨rfl, hpc', hH', hK'⟩
    · simp only [h11, ↓reduceIte] at hpc'
      exact .inl ⟨by have := hM.lt; omega, hpc', by have := hM.lt; omega, hH', hK'⟩
  · cases h

omit [Host] in
theorem G_add (m : MachineData) : G m + BitVec.ofNat 64 288 = rspOf m := BitVec.sub_add_cancel _ _

/-- **The entry**: the lanes loaded into the head's layout, no turn done. -/
theorem entry_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (Head k m 0) ⟨m, Host.addrOf k⟩ := by
  have g0 := hpre.gNw
  unfold NoWrap at g0
  let RE : List (BitVec 64 × Nat) := [(a m, 200), (G m, 296)]
  have hwf : (Env.ofMachine m RE).WF := Env.wf_of ⟨⟨hpre.aMap, hpre.aNw⟩, ⟨hpre.gMap, hpre.gNw⟩, trivial⟩
    (by simp [RE, List.pairwise_cons, hpre.aG])
  have hm : Match (Env.ofMachine m RE) SE m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, ?_, trivial⟩ trivial trivial trivial
    show rspOf m = G m + BitVec.ofInt 64 288
    rw [← G_add]; rfl
  have hld : ∀ j < 25, (ld j).eval (Env.ofMachine m RE) = (lane (A m) j).toBitVec := fun j hj => by
    rw [lane_A hj]
    exact load_eq (r := 0) rfl hpre.aMap (by omega)
  have hok := entry_ok
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hL, hP⟩, hS⟩, hc⟩, hpt⟩, hsv⟩, hsp⟩, hwr⟩ := hok
  refine walk_then hp mEntry hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', _, hpc⟩ => .done _ ⟨hpc, by decide,
    ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨?_, ?_, fun p hp => ?_, ?_, ?_, hm'.kept hwf, hm'.df⟩⟩, trivial⟩
  · obtain ⟨v, hv, hn⟩ := hL p hp
    exact (hm'.regs p.1 v hv).trans ((Gf2.eval_eq_of_norm hn).trans (hld _ (by
      simp only [regLanes0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))
  · obtain ⟨v, hv, hn⟩ := hP p hp
    exact (hm'.regs p.1 v hv).trans ((Gf2.eval_eq_of_norm hn).trans (eval_cS hld (by
      simp only [regPar0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)))
  · have h25 : p.2 < 25 ∧ p.1 + 8 ≤ 240 := by
      have := List.all_eq_true.mp (show slots0.all (fun p => p.2 < 25 && p.1 + 8 ≤ 240) = true by decide) p hp
      simpa using this
    exact (hm'.word hwf (r := 1) rfl rfl (by omega)).trans ((Gf2.eval_eq_of_norm (hS p hp)).trans (hld _ h25.1))
  · exact (hm'.word hwf (r := 1) rfl rfl (by decide)).trans (by rw [hc]; rfl)
  · exact (hm'.word hwf (r := 1) rfl rfl (by decide)).trans (by rw [hpt]; exact BitVec.add_zero _)
  · have h288 : p.2 + 8 ≤ 296 := by
      simp only [saveSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hm'.word hwf (r := 1) rfl rfl h288).trans (by rw [hsv p hp]; rfl)
  · exact (hm'.regs .rsp _ hsp).trans rfl
  · exact (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [RE, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by omega)).mpr ⟨h1, h2⟩

/-- **The exit**: the lanes stored back, the saves restored, the machine returns. -/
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
  let RX : List (BitVec 64 × Nat) := [(a m, 200), (G m, 296)]
  let EX := Env.ofMachine st.data RX (lvars (Ar m 12) (a m))
  have hwf : EX.WF := Env.wf_of ⟨⟨hpre.aMap.of_kept hK.kept, hpre.aNw⟩, ⟨hpre.gMap.of_kept hK.kept, hpre.gNw⟩, trivial⟩
    (by simp [EX, RX, List.pairwise_cons, hpre.aG])
  have ha : ∀ j < 25, (vl j).eval EX = (lane (Ar m 12) j).toBitVec := fun j hj => eval_vl hj
  have h0 : Match EX (init [200, 296] ((regLanes0.map fun p => (p.1, vl p.2)) ++ [(.rsp, .ptr 1 128)])) st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ (allOf_of_forall fun q hq => ?_) trivial trivial trivial
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      show st.data.regs.get64 p.1 = (vl p.2).eval _
      rw [ha _ (by simpa using List.all_eq_true.mp (show regLanes0.all (·.2 < 25) = true by decide) p hp)]
      exact hX.holds.lanes p hp
    · simp only [List.mem_singleton] at hq
      subst hq
      exact hK.rsp
  have hm : Match EX SX st.data := by
    refine h0.withKnownWords fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      have := List.all_eq_true.mp (show slots0.all (fun p => p.2 < 25 && p.1 + 8 ≤ 240) = true by decide) p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨rfl, G m, 296, rfl, (hpre.gMap.shift (show p.1 + 8 ≤ 296 by omega)).of_kept hK.kept,
        (hX.holds.slots p hp).trans (ha _ this.1).symm⟩
    · simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨rfl, G m, 296, rfl, (hpre.gMap.shift (show 192 + 8 ≤ 296 by decide)).of_kept hK.kept,
        hK.ptr.trans (BitVec.add_zero _).symm⟩
  have hok := exit_ok
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at hok
  obtain ⟨⟨⟨hL, hsv⟩, hsp⟩, hwr⟩ := hok
  have hload : ∀ o, o + 8 ≤ 296 → EX.load 1 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl (hpre.gMap.of_kept hK.kept) ho
  refine walk_then hp mExit hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_, ?_, ?_⟩, trivial⟩
  · simp only [Stop.Ok, Sym.eval] at hpc'
    rw [hpc', hload 288 (by decide), G_add, hK.frame.word fun t ht => by rw [← G_add]; range_omega]
    rfl
  · refine (hm'.regs .rsp _ hsp).trans ?_
    show G m + BitVec.ofInt 64 296 = rspOf m + 8#64
    rw [← G_add, BitVec.add_assoc]; rfl
  · have hfr : SameOutside st.data.dmem st'.data.dmem fun q => InRange (a m) 200 q ∨ InRange (G m) 288 q :=
      (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [EX, RX, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
        · simp only [EX, RX, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inr ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
    refine ⟨fun j hj => ?_, fun q hq => (hfr q hq).trans (hK.frame q fun h => hq (.inr h)), fun r hr => ?_,
      hK.kept.trans (hm'.kept hwf), hm'.df.trans hK.df⟩
    · rw [hm'.word hwf (r := 0) rfl rfl (by omega), Gf2.eval_eq_of_norm (hL j hj), ha j hj, ← rounds_24]
      rfl
    · have hs : ∀ p ∈ saveSlots, st'.data.regs.get64 p.1 = m.regs.get64 p.1 := fun p hp => by
        have h288 : p.2 + 8 ≤ 296 := by
          simp only [saveSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hm'.regs p.1 _ (hsv p hp)]
        exact (hload _ h288).trans (hK.saves p hp)
      cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hs (.rbx, 240) (by simp [saveSlots])
      · exact hs (.rbp, 280) (by simp [saveSlots])
      · exact hs (.r12, 248) (by simp [saveSlots])
      · exact hs (.r13, 256) (by simp [saveSlots])
      · exact hs (.r14, 264) (by simp [saveSlots])
      · exact hs (.r15, 272) (by simp [saveSlots])

/-- **The contract**: placed anywhere, `lanes::permute::<u64>` returns with the lanes Keccak-f[1600] of the input, as
`formal/` defines it, the rest of memory as it was but its stack, the callee-saved registers kept. -/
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

end X86.Pilot.Permute
