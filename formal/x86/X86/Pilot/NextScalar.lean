module

public import X86.Pilot.SpongeModel
public import X86.Code.F.Next_scalar
public meta import X86.Code.F.Next_scalar
public meta import X86.Sym

/-!
# Pilot: `verifier::transcript::Transcript::next_scalar`, a stream scalar read and observed

`next_scalar(&mut self)` (`crates/verifier/src/transcript.rs`): the next stream scalar (`StreamExhausted` past the
end), absorbed with the observe tag 1 (`Sponge::absorb`), returned. The transcript at RSI: the sponge at 0, the proof
at 328, the stream offset at 336; the `Result<E, VerifierError>` at RDI (tag 0 and the limbs, or tag 1 and the error 2).
The sponge's effect is the model's (`SpongeModel.absorb_spec`).

Three walks: to the bounds check (`wA`, cut there, the element read only after it), to `absorb`, to the return.
-/

namespace X86.Pilot.NextScalar

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Next_scalar
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)

@[expose] public section

def absL : Label := "_RNvMNtCskJOmfFTGJj7_8verifier10transcriptNtB2_6Sponge6absorb"

/-- The proof record's address and the stream element's. -/
def pS : Sym := .load 0 328 8
def eS : Sym := .bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.load 0 336 8) (.lit 4))

/-- The transcript (region 0), the frame from the call's return address up (region 1), the result (region 2), the
proof record (region 3). -/
def SA : SState := (init [344, 40, 24, 24] [(.rsi, .ptr 0 0), (.rdi, .ptr 2 0), (.rsp, .ptr 1 32)]).withAlias pS 3 0
/-- Past the bounds check: the proof record (region 2), the stream element (region 3). -/
def SA2 : SState := ((init [344, 40, 24, 16] [(.rsi, .ptr 0 0), (.rcx, .ptr 2 0), (.rax, .load 0 336 8),
  (.rsp, .ptr 1 8)]).withAlias pS 2 0).withAlias eS 3 0
/-- Back from `absorb`: the result (region 0), the frame (region 1). -/
def SB : SState := init [24, 40] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [9] 0 SA
sym_walk wA2 := run code jumps [] 9 SA2
sym_walk wB := run code jumps [] 21 SB

def kept3 : List Reg64 := [.rbp, .r12, .r13]
def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 1 40) && csOk wA.S0 && loadSym wA.S0.mem 2 0 8 == .lit 1 &&
    loadSym wA.S0.mem 2 8 8 == .lit 2 && writesWithin wA.S0 [(1, 8, 32), (2, 0, 16)] &&
    wA.S0.regions == [344, 40, 24, 24] &&
    wA.S1.reg .rax == some (.load 0 336 8) && wA.S1.reg .rcx == some (.load 0 328 8) &&
    wA.S1.reg .rsi == some (.ptr 0 0) && wA.S1.reg .rbx == some (.ptr 2 0) && wA.S1.reg .rsp == some (.ptr 1 8) &&
    kept5.all (fun q => wA.S1.reg q == some (.reg q)) && loadSym wA.S1.mem 1 8 8 == .reg .rbx &&
    loadSym wA.S1.mem 1 16 8 == .reg .r14 && loadSym wA.S1.mem 1 24 8 == .reg .r15 &&
    writesWithin wA.S1 [(1, 8, 32)] && wA.S1.regions == [344, 40, 24, 24]) = true := by decide +kernel

theorem wA2_ok : (wA2.S0.reg .rdi == some (.ptr 0 0) && wA2.S0.reg .rsi == some (.load 3 0 8) &&
    wA2.S0.reg .rdx == some (.load 3 8 8) && wA2.S0.reg .rcx == some (.lit 1) && wA2.S0.reg .rsp == some (.ptr 1 0) &&
    wA2.S0.reg .rbx == some (.reg .rbx) && wA2.S0.reg .r14 == some (.load 3 0 8) &&
    wA2.S0.reg .r15 == some (.load 3 8 8) && kept3.all (fun q => wA2.S0.reg q == some (.reg q)) &&
    loadSym wA2.S0.mem 0 336 8 == .bin .add .W64 (.load 0 336 8) (.lit 1) &&
    loadSym wA2.S0.mem 1 8 8 == .load 1 8 8 && loadSym wA2.S0.mem 1 16 8 == .load 1 16 8 &&
    loadSym wA2.S0.mem 1 24 8 == .load 1 24 8 && loadSym wA2.S0.mem 1 32 8 == .load 1 32 8 &&
    writesWithin wA2.S0 [(0, 336, 344), (1, 0, 8)] && wA2.S0.regions == [344, 40, 24, 16]) = true := by
  decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 1 40) && wB.S0.reg .rbx == some (.load 1 8 8) &&
    wB.S0.reg .r14 == some (.load 1 16 8) && wB.S0.reg .r15 == some (.load 1 24 8) &&
    kept3.all (fun q => wB.S0.reg q == some (.reg q)) && loadSym wB.S0.mem 0 0 8 == .lit 0 &&
    loadSym wB.S0.mem 0 8 8 == .reg .r14 && loadSym wB.S0.mem 0 16 8 == .reg .r15 &&
    writesWithin wB.S0 [(0, 0, 24)] && wB.S0.regions == [24, 40]) = true := by decide +kernel

def tsOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def nOf (m : MachineData) : Nat := (word m.dmem (tsOf m + BitVec.ofNat 64 320)).toNat
def proofOf (m : MachineData) : BitVec 64 := word m.dmem (tsOf m + BitVec.ofNat 64 328)
def offOf (m : MachineData) : BitVec 64 := word m.dmem (tsOf m + BitVec.ofNat 64 336)
def lenOf (m : MachineData) : Nat := (word m.dmem (proofOf m + BitVec.ofNat 64 16)).toNat
def elemOf (m : MachineData) : BitVec 64 := word m.dmem (proofOf m + BitVec.ofNat 64 8) + offOf m <<< 4
/-- The stream scalar's limbs. -/
def c0Of (m : MachineData) : BitVec 64 := word m.dmem (elemOf m)
def c1Of (m : MachineData) : BitVec 64 := word m.dmem (elemOf m + BitVec.ofNat 64 8)

/-- The stack the function and its callees use: 1000 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1000
/-- The frame from the call's return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 968

theorem absorb_len {s : Sponge} (hs : s.pending.length ≤ 4) (c0 c1 t : BitVec 64) :
    (absorb s c0 c1 t).pending.length ≤ 4 := by
  unfold absorb
  split
  · simp [duplex]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

section
variable [Host]

/-- The precondition: no challenge held, at most four scalars pending; the transcript, the result, the proof record,
the stream element (when in bounds) and the stack data memory, apart, not wrapping; the stack aligned and DF clear, as
at a call; `keccak_f`'s tables, apart from the stack and the transcript. -/
structure Pre (m : MachineData) : Prop where
  ground : word m.dmem (tsOf m) = 0
  n4 : nOf m ≤ 4
  sMap : Mapped m.dmem (tsOf m) 344
  sNw : NoWrap (tsOf m) 344
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  pMap : Mapped m.dmem (proofOf m) 24
  pNw : NoWrap (proofOf m) 24
  pS : Apart (proofOf m) 24 (tsOf m) 344
  pF : Apart (proofOf m) 24 (F m) 1008
  oS : Apart (outOf m) 24 (tsOf m) 344
  oF : Apart (outOf m) 24 (F m) 1008
  oP : Apart (outOf m) 24 (proofOf m) 24
  eMap : (offOf m).toNat < lenOf m → Mapped m.dmem (elemOf m) 16
  eNw : (offOf m).toNat < lenOf m → NoWrap (elemOf m) 16
  eS : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (tsOf m) 344
  eF : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (F m) 1008
  eP : (offOf m).toNat < lenOf m → Apart (elemOf m) 16 (proofOf m) 24
  sp : 1000 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 1008
  fNw : NoWrap (F m) 1008
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sF : Apart (tsOf m) 344 (F m) 1008
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcF : Apart (tbl rcL) 192 (F m) 1008
  rcS : Apart (tbl rcL) 192 (tsOf m) 344
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoF : Apart (tbl rhoL) 100 (F m) 1008
  rhoS : Apart (tbl rhoL) 100 (tsOf m) 344
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piF : Apart (tbl piL) 200 (F m) 1008
  piS : Apart (tbl piL) 200 (tsOf m) 344
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200

/-- The postcondition: in bounds, `Ok` with the scalar, the offset one more, the sponge the model's `absorb` of it
with the observe tag; past the end, `Err(StreamExhausted)` and only the result's and the pushes' bytes written; the
ground word kept, every other byte as it was but the result, the sponge, the offset and the stack; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  ((offOf m).toNat < lenOf m → word m'.dmem (outOf m) = 0 ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 8) = c0Of m ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = c1Of m ∧
    word m'.dmem (tsOf m + BitVec.ofNat 64 336) = offOf m + 1 ∧
    spongeOf m'.dmem (tsOf m) = absorb (spongeOf m.dmem (tsOf m)) (c0Of m) (c1Of m) 1) ∧
  (lenOf m ≤ (offOf m).toNat → word m'.dmem (outOf m) = 1 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 8) = 2 ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 16 p ∨ InRange (Fr m + BitVec.ofNat 64 8) 24 p)) ∧
  word m'.dmem (tsOf m) = word m.dmem (tsOf m) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 24 p ∨ InRange (tsOf m) 328 p ∨
    InRange (tsOf m + BitVec.ofNat 64 336) 8 p ∨ InRange (F m) 1000 p) ∧
  Saved m m'

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

theorem fr_nat {m : MachineData} (hpre : Pre m) :
    (Fr m).toNat = (rspOf m).toNat - 32 ∧ (F m).toNat = (rspOf m).toNat - 1000 := by
  have f0 := hpre.fNw
  have hsp := hpre.sp
  unfold NoWrap at f0
  have hF : (F m).toNat = (rspOf m).toNat - 1000 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  refine ⟨?_, hF⟩
  unfold Fr
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
theorem fr32 (m : MachineData) : Fr m + BitVec.ofNat 64 32 = rspOf m := by
  unfold Fr F; rw [← add_ofNat_add]; exact BitVec.sub_add_cancel _ _

omit [Host] in
theorem fr40 (m : MachineData) : Fr m + BitVec.ofNat 64 40 = rspOf m + 8#64 := by
  rw [← fr32 m, BitVec.add_assoc]
  exact congrArg _ (by decide)

/-- Past the bounds check: the three pushes made, the scalar in bounds. -/
structure At9 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 9)
  lt : (offOf m).toNat < lenOf m
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  rsi : st.data.regs.get64 .rsi = tsOf m
  rbx : st.data.regs.get64 .rbx = outOf m
  rcx : st.data.regs.get64 .rcx = proofOf m
  rax : st.data.regs.get64 .rax = offOf m
  kept : ∀ q ∈ kept5, st.data.regs.get64 q = m.regs.get64 q
  rbxS : word st.data.dmem (Fr m + BitVec.ofNat 64 8) = m.regs.get64 .rbx
  r14S : word st.data.dmem (Fr m + BitVec.ofNat 64 16) = m.regs.get64 .r14
  r15S : word st.data.dmem (Fr m + BitVec.ofNat 64 24) = m.regs.get64 .r15
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (InRange (Fr m + BitVec.ofNat 64 8) 24)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- **The entry**: an exhausted stream returns at once; else the machine reaches the bounds check's far side. -/
theorem early {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Ret m st ∨ At9 k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have p0 := hpre.pNw
  have o0 := hpre.oNw
  have sF := hpre.sF
  have pS := hpre.pS
  have pF := hpre.pF
  have oS := hpre.oS
  have oF := hpre.oF
  have oP := hpre.oP
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 p0 o0
  unfold Apart at sF pS pF oS oF oP
  have hmFr : Mapped m.dmem (Fr m) 40 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (Fr m) 40 := hpre.fNw.shift (by omega) (by omega)
  have a1 : Apart (tsOf m) 344 (Fr m) 40 := by unfold Apart; omega
  have a2 : Apart (tsOf m) 344 (outOf m) 24 := by unfold Apart; omega
  have a3 : Apart (tsOf m) 344 (proofOf m) 24 := by unfold Apart; omega
  have a4 : Apart (Fr m) 40 (outOf m) 24 := by unfold Apart; omega
  have a5 : Apart (Fr m) 40 (proofOf m) 24 := by unfold Apart; omega
  have a6 : Apart (outOf m) 24 (proofOf m) 24 := hpre.oP
  let EA := Env.ofMachine m [(tsOf m, 344), (Fr m, 40), (outOf m, 24), (proofOf m, 24)] (fun _ => 0) 0
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hmFr, hnFr⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.pMap, hpre.pNw⟩,
    trivial⟩ (by simp [EA, a1, a2, a3, a4, a5, a6])
  have hm : Match EA SA m := by
    have h0 : Match EA (init [344, 40, 24, 24] [(.rsi, .ptr 0 0), (.rdi, .ptr 2 0), (.rsp, .ptr 1 32)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, (fr32 m).symm.trans (eval_ptr rfl 32).symm, trivial⟩
        trivial trivial trivial
    refine h0.withAlias ?_
    show (Sym.load 0 328 8).eval EA = EA.base 3 + BitVec.ofInt 64 0
    rw [show (Sym.load 0 328 8).eval EA = word m.dmem (tsOf m + BitVec.ofNat 64 328) from
      load_eq (r := 0) rfl hpre.sMap (by decide), Env.base_eq (b := proofOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  have hlen' : CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 3 16 8).eval EA) =
      decide ((offOf m).toNat < lenOf m) := by
    rw [show (Sym.load 0 336 8).eval EA = offOf m from load_eq (r := 0) rfl hpre.sMap (by decide),
      show (Sym.load 3 16 8).eval EA = word m.dmem (proofOf m + BitVec.ofNat 64 16) from
        load_eq (r := 3) rfl hpre.pMap (by decide)]
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    rfl
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, ho0⟩, ho8⟩, hww0⟩, hr0⟩, hax⟩, hcx⟩, hsi⟩, hbx⟩, hsp1⟩, hk5⟩, hs8⟩,
    hs16⟩, hs24⟩, hww1⟩, hr1⟩ := hok
  have hret : (Sym.load 1 32 8).eval EA = word m.dmem (rspOf m) := by
    rw [← fr32 m]; exact load_eq (r := 1) rfl hmFr (by decide)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', hc, hpc⟩ => .done _ (.inl ?_),
    fun st ⟨hm', hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · -- Past the end.
    have h0 : decide ((offOf m).toNat < lenOf m) = false := by
      have h : (!(CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 3 16 8).eval EA))) = _ := hc.1
      rw [hlen'] at h
      simpa using h
    simp only [decide_eq_false_iff_not] at h0
    have hpc' : st.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval EA) := hpc
    have hf : SameOutside m.dmem st.data.dmem
        (fun q => InRange (outOf m) 16 q ∨ InRange (Fr m + BitVec.ofNat 64 8) 24 q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
            ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
        · simp only [EA, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    have hw2 : ∀ o, o + 8 ≤ 24 → word st.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 2 o 8).eval EA := fun o ho => hm'.word hwf (r := 2) (by rw [hr0]; rfl) rfl ho
    refine ⟨by rw [hpc', hret]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 40).trans (fr40 m)),
      fun h => absurd h h0, fun _ => ⟨?_, ?_, hf⟩, hf.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega,
      hf.mono fun p h => ?_, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · rw [show outOf m = outOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw2 0 (by decide), ho0]
      rfl
    · rw [hw2 8 (by decide), ho8]
      rfl
    · rcases h with h | h
      · exact .inl (h.mono (by omega))
      · unfold Fr at h
        rw [← add_ofNat_add] at h
        exact .inr (.inr (.inr (h.widen (by omega) (hpre.fNw.mono (by omega)) (by omega))))
  · -- In bounds.
    have h0 : decide ((offOf m).toNat < lenOf m) = true := by
      have h : (!(CmpOp.apply .ult .W64 ((Sym.load 0 336 8).eval EA) ((Sym.load 3 16 8).eval EA))) = _ := hc.1
      rw [hlen'] at h
      simpa using h
    simp only [decide_eq_true_eq] at h0
    have hw : ∀ o, o + 8 ≤ 40 → word st.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 1 o 8).eval EA :=
      fun o ho => hm'.word hwf (r := 1) (by rw [hr1]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww1 (r := 1) (sz := 40) (lo := 8) (hi := 32) rfl (hnFr.mono (by omega))
      (by decide)
    refine ⟨hpc, h0, (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 8),
      (hm'.regs .rsi _ hsi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .rbx _ hbx).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .rcx _ hcx).trans (load_eq (r := 0) rfl hpre.sMap (by decide)),
      (hm'.regs .rax _ hax).trans (load_eq (r := 0) rfl hpre.sMap (by decide)),
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq)), ?_, ?_, ?_, ?_, hf, hm'.kept hwf, hm'.df⟩
    · rw [hw 8 (by decide), hs8]; rfl
    · rw [hw 16 (by decide), hs16]; rfl
    · rw [hw 24 (by decide), hs24]; rfl
    · rw [hf.word fun i hi => by range_omega, fr32]
      rfl

/-- Past the bounds check: the transcript, the frame, the proof record, the stream element. -/
abbrev E2 (k : Nat) (m d : MachineData) : Env :=
  Env.ofMachine d [(tsOf m, 344), (Fr m, 40), (proofOf m, 24), (elemOf m, 16)] (fun _ => 0)
    (Host.addrOf (k + 21)).toBitVec

theorem e2_wf {k : Nat} {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hlt : (offOf m).toNat < lenOf m) : (E2 k m d).WF := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have p0 := hpre.pNw
  have e0 := hpre.eNw hlt
  have sF := hpre.sF
  have pS := hpre.pS
  have pF := hpre.pF
  have eS := hpre.eS hlt
  have eF := hpre.eF hlt
  have eP := hpre.eP hlt
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 p0 e0
  unfold Apart at sF pS pF eS eF eP
  exact Env.wf_of ⟨⟨hpre.sMap.of_kept hk, hpre.sNw⟩, ⟨(hpre.fMap.shift (by omega)).of_kept hk,
    hpre.fNw.shift (by omega) (by omega)⟩, ⟨hpre.pMap.of_kept hk, hpre.pNw⟩, ⟨(hpre.eMap hlt).of_kept hk,
    hpre.eNw hlt⟩, trivial⟩ (by simp only [E2, Env.ofMachine_regions]; unfold Apart; simp; omega)

theorem e2_match {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : At9 k m st) :
    Match (E2 k m st.data) SA2 st.data := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have p0 := hpre.pNw
  have sF := hpre.sF
  have pF := hpre.pF
  have hsp := hpre.sp
  unfold NoWrap at s0 p0
  unfold Apart at sF pF
  have hk0 := hA.kptm
  have hst : ∀ a : BitVec 64, (∀ i < 8, ¬InRange (Fr m + BitVec.ofNat 64 8) 24 (a + BitVec.ofNat 64 i)) →
      word st.data.dmem a = word m.dmem a := fun a ha => hA.frame.word ha
  have h336 : word st.data.dmem (tsOf m + BitVec.ofNat 64 336) = offOf m := hst _ fun i hi => by range_omega
  have h8 : word st.data.dmem (proofOf m + BitVec.ofNat 64 8) = word m.dmem (proofOf m + BitVec.ofNat 64 8) :=
    hst _ fun i hi => by range_omega
  have h328 : word st.data.dmem (tsOf m + BitVec.ofNat 64 328) = proofOf m := hst _ fun i hi => by range_omega
  have l336 : (Sym.load 0 336 8).eval (E2 k m st.data) = word st.data.dmem (tsOf m + BitVec.ofNat 64 336) :=
    load_eq (r := 0) rfl (hpre.sMap.of_kept hk0) (by decide)
  have l328 : (Sym.load 0 328 8).eval (E2 k m st.data) = word st.data.dmem (tsOf m + BitVec.ofNat 64 328) :=
    load_eq (r := 0) rfl (hpre.sMap.of_kept hk0) (by decide)
  have l8 : (Sym.load 2 8 8).eval (E2 k m st.data) = word st.data.dmem (proofOf m + BitVec.ofNat 64 8) :=
    load_eq (r := 2) rfl (hpre.pMap.of_kept hk0) (by decide)
  have h0 : Match (E2 k m st.data) (init [344, 40, 24, 16] [(.rsi, .ptr 0 0), (.rcx, .ptr 2 0),
      (.rax, .load 0 336 8), (.rsp, .ptr 1 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.rsi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hA.rcx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hA.rax.trans (l336.trans h336).symm,
      hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlias ?_).withAlias ?_
  · show (Sym.load 0 328 8).eval (E2 k m st.data) = (E2 k m st.data).base 2 + BitVec.ofInt 64 0
    rw [l328, h328, Env.base_eq (b := proofOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 ((Sym.load 2 8 8).eval (E2 k m st.data)) (BinOp.apply .shl .W64
      ((Sym.load 0 336 8).eval (E2 k m st.data)) (BitVec.ofNat 64 4)) = (E2 k m st.data).base 3 + BitVec.ofInt 64 0
    rw [l8, l336, h8, h336, Env.base_eq (b := elemOf m) (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    rfl

/-- At `absorb`'s entry: the scalar in RSI:RDX and kept in R14:R15, the tag 1, the offset advanced. -/
structure AtAbs (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label absL
  ret : retOf st.data = Host.addrOf (k + 21)
  lt : (offOf m).toNat < lenOf m
  rsp : rspOf st.data = Fr m
  rdi : st.data.regs.get64 .rdi = tsOf m
  rsi : st.data.regs.get64 .rsi = c0Of m
  rdx : st.data.regs.get64 .rdx = c1Of m
  rcx : st.data.regs.get64 .rcx = 1
  rbx : st.data.regs.get64 .rbx = outOf m
  r14 : st.data.regs.get64 .r14 = c0Of m
  r15 : st.data.regs.get64 .r15 = c1Of m
  kept : ∀ q ∈ kept3, st.data.regs.get64 q = m.regs.get64 q
  sponge : ∀ o, o + 8 ≤ 336 → word st.data.dmem (tsOf m + BitVec.ofNat 64 o) = word m.dmem (tsOf m + BitVec.ofNat 64 o)
  off : word st.data.dmem (tsOf m + BitVec.ofNat 64 336) = offOf m + 1
  rbxS : word st.data.dmem (Fr m + BitVec.ofNat 64 8) = m.regs.get64 .rbx
  r14S : word st.data.dmem (Fr m + BitVec.ofNat 64 16) = m.regs.get64 .r14
  r15S : word st.data.dmem (Fr m + BitVec.ofNat 64 24) = m.regs.get64 .r15
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (tsOf m + BitVec.ofNat 64 336) 8 p ∨ InRange (Fr m) 32 p)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem toAbs {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At9 k m st)
    {R : MachineState → Prop} (cont : ∀ st1, AtAbs k m st1 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have e0 := hpre.eNw hA.lt
  have sF := hpre.sF
  have eF := hpre.eF hA.lt
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 e0
  unfold Apart at sF eF
  have hk0 := hA.kptm
  have hwf := e2_wf (k := k) hpre hk0 hA.lt
  have hm := e2_match hpre hA
  have hok := wA2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hcx⟩, hsp1⟩, hbx⟩, h14⟩, h15⟩, hk3⟩, hw336⟩, hs8⟩, hs16⟩, hs24⟩, hs32⟩,
    hww⟩, hr⟩ := hok
  have hst : ∀ a : BitVec 64, (∀ i < 8, ¬InRange (Fr m + BitVec.ofNat 64 8) 24 (a + BitVec.ofNat 64 i)) →
      word st.data.dmem a = word m.dmem a := fun a ha => hA.frame.word ha
  have hnFr32 : NoWrap (Fr m) 32 := hpre.fNw.shift (o := 968) (by omega) (by omega)
  refine walk_then hp wA2 hwf (by walk_ret) hA.pc hm ⟨fun st1 h => ?_, trivial⟩
  obtain ⟨hm1, _, hpc1⟩ := h
  have hpc1' : st1.pc = Labels.label absL ∧ retOf st1.data = Host.addrOf (k + 21) := hpc1
  apply cont
  have hw0 : ∀ o, o + 8 ≤ 344 → word st1.data.dmem (tsOf m + BitVec.ofNat 64 o) =
      (loadSym wA2.S0.mem 0 o 8).eval (E2 k m st.data) :=
    fun o ho => hm1.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (tsOf m + BitVec.ofNat 64 336) 8 q ∨ InRange (Fr m) 8 q) :=
    (hm1.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E2, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      · simp only [E2, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hL0 : ∀ o, o + 8 ≤ 344 → (Sym.load 0 o 8).eval (E2 k m st.data) =
      word st.data.dmem (tsOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept hk0) ho
  have hL3 : ∀ o, o + 8 ≤ 16 → (Sym.load 3 o 8).eval (E2 k m st.data) =
      word st.data.dmem (elemOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 3) rfl ((hpre.eMap hA.lt).of_kept hk0) ho
  have hc0 : (Sym.load 3 0 8).eval (E2 k m st.data) = c0Of m := by
    rw [hL3 0 (by decide), BitVec.add_zero, hst _ fun i hi => by range_omega]
    rfl
  have hc1 : (Sym.load 3 8 8).eval (E2 k m st.data) = c1Of m := by
    rw [hL3 8 (by decide), hst _ fun i hi => by range_omega]
    rfl
  have hslot : ∀ o, 8 ≤ o → o + 8 ≤ 40 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf1.word fun i hi => by range_omega
  refine ⟨hpc1'.1, hpc1'.2, hA.lt, (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm1.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), (hm1.regs .rsi _ hsi).trans hc0,
    (hm1.regs .rdx _ hdx).trans hc1, hm1.regs .rcx _ hcx, (hm1.regs .rbx _ hbx).trans hA.rbx,
    (hm1.regs .r14 _ h14).trans hc0, (hm1.regs .r15 _ h15).trans hc1, fun q hq => ?_, fun o ho => ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hk0.trans (hm1.kept hwf), hm1.df.trans hA.df⟩
  · exact (hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 q hq))).trans (hA.kept q (by
      simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp [kept5]))
  · rw [hf1.word fun i hi => by range_omega, hst _ fun i hi => by range_omega]
  · rw [hw0 336 (by decide), hw336]
    show BinOp.apply .add .W64 ((Sym.load 0 336 8).eval (E2 k m st.data)) (BitVec.ofNat 64 1) = _
    rw [hL0 336 (by decide), hst _ fun i hi => by range_omega]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [hslot 8 (by decide) (by decide)]; exact hA.rbxS
  · rw [hslot 16 (by decide) (by decide)]; exact hA.r14S
  · rw [hslot 24 (by decide) (by decide)]; exact hA.r15S
  · rw [hslot 32 (by decide) (by decide)]; exact hA.retS
  · intro p hp
    rw [hf1 p fun h => hp (h.elim .inl fun h => .inr (h.mono (by omega))),
      hA.frame p fun h => hp (.inr (h.widen (by omega) hnFr32 (by omega)))]

theorem absPre {k : Nat} {m : MachineData} (hpre : Pre m) {st1 : MachineState} (h : AtAbs k m st1) :
    SpongeAbsorb.Pre st1.data := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have rh0 := hpre.rhoNw
  have pi0 := hpre.piNw
  have sF := hpre.sF
  have rF := hpre.rcF
  have rhF := hpre.rhoF
  have piF := hpre.piF
  have rS := hpre.rcS
  have rhS := hpre.rhoS
  have piS := hpre.piS
  have hsp := hpre.sp
  have hal := hpre.al
  unfold NoWrap at s0 f0 r0 rh0 pi0
  unfold Apart at sF rF rhF piF rS rhS piS
  have hs1 : X86.Pilot.Duplex.selfOf st1.data = tsOf m := h.rdi
  have hn1 : X86.Pilot.Duplex.nOf st1.data = nOf m := by
    unfold X86.Pilot.Duplex.nOf nOf; rw [hs1, h.sponge 320 (by decide)]
  have hFA : SpongeAbsorb.F st1.data = F m := by
    unfold SpongeAbsorb.F
    rw [h.rsp]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hk1 := h.kptm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_, ?_, hpre.rhoNw, ?_, ?_, hpre.piNw, ?_,
    hpre.rhoPi⟩ <;> try simp only [hs1, hFA, hn1]
  · have h0 := h.sponge 0 (by decide)
    simp only [BitVec.add_zero] at h0
    rw [h0]
    exact hpre.ground
  · exact hpre.n4
  · exact (hpre.sMap.mono (by omega)).of_kept hk1
  · exact hpre.sNw.mono (by omega)
  · rw [h.rsp]; omega
  · exact (hpre.fMap.mono (by omega)).of_kept hk1
  · exact hpre.fNw.mono (by omega)
  · rw [h.rsp]; omega
  · exact h.df.trans hpre.df
  · unfold Apart; omega
  · exact hpre.rcAt.of_sameOutside h.frame fun i hi => by rw [rcBytes_length] at hi; range_omega
  · unfold Apart; omega
  · exact hpre.rhoAt.of_sameOutside h.frame fun i hi => by rw [rhoBytes_length] at hi; range_omega
  · unfold Apart; omega
  · exact hpre.piAt.of_sameOutside h.frame fun i hi => by rw [piBytes_length] at hi; range_omega
  · unfold Apart; omega

/-- Back from `absorb`: the sponge the model's step. -/
structure AtB (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 21)
  lt : (offOf m).toNat < lenOf m
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = outOf m
  r14 : st.data.regs.get64 .r14 = c0Of m
  r15 : st.data.regs.get64 .r15 = c1Of m
  kept : ∀ q ∈ kept3, st.data.regs.get64 q = m.regs.get64 q
  spg : spongeOf st.data.dmem (tsOf m) = absorb (spongeOf m.dmem (tsOf m)) (c0Of m) (c1Of m) 1
  cnt : (word st.data.dmem (tsOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  off : word st.data.dmem (tsOf m + BitVec.ofNat 64 336) = offOf m + 1
  rbxS : word st.data.dmem (Fr m + BitVec.ofNat 64 8) = m.regs.get64 .rbx
  r14S : word st.data.dmem (Fr m + BitVec.ofNat 64 16) = m.regs.get64 .r14
  r15S : word st.data.dmem (Fr m + BitVec.ofNat 64 24) = m.regs.get64 .r15
  retS : word st.data.dmem (Fr m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (tsOf m) 328 p ∨
    InRange (tsOf m + BitVec.ofNat 64 336) 8 p ∨ InRange (F m) 1000 p)
  gnd : word st.data.dmem (tsOf m) = word m.dmem (tsOf m)
  kptm : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem atB_of {k : Nat} {m : MachineData} (hpre : Pre m) {st1 st2 : MachineState} (h : AtAbs k m st1)
    (hpc : st2.pc = Host.addrOf (k + 21)) (hsp : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : SpongeAbsorb.Post st1.data st2.data) : AtB k m st2 := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp0 := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hs1 : X86.Pilot.Duplex.selfOf st1.data = tsOf m := h.rdi
  have hFA : SpongeAbsorb.F st1.data = F m := by
    unfold SpongeAbsorb.F
    rw [h.rsp]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hpA := absPre hpre h
  have hg : word st2.data.dmem (tsOf m) = word m.dmem (tsOf m) := by
    have key : word st2.data.dmem (X86.Pilot.Duplex.selfOf st1.data + BitVec.ofNat 64 0) =
        word st1.data.dmem (X86.Pilot.Duplex.selfOf st1.data + BitVec.ofNat 64 0) := by
      rcases Nat.lt_or_ge (X86.Pilot.Duplex.nOf st1.data) 4 with hn | hn
      · exact X86.Pilot.SpongeModel.keep_lt hpA hn (hQ.1 hn).2.2.2.2 (by omega)
      · exact X86.Pilot.SpongeModel.keep_eq hpA (hQ.2.1 (by have := hpA.n4; omega)).2.2.2.2.2 (by omega)
    have h0 := h.sponge 0 (by decide)
    rw [hs1] at key
    rw [BitVec.add_zero] at key h0
    exact key.trans h0
  have hspec := X86.Pilot.SpongeModel.absorb_spec hpA hQ
  obtain ⟨-, -, hf2, hsv⟩ := hQ
  simp only [hs1, hFA] at hf2
  rw [hs1, show SpongeAbsorb.c0Of st1.data = c0Of m from h.rsi, show SpongeAbsorb.c1Of st1.data = c1Of m from h.rdx,
    show SpongeAbsorb.tagOf st1.data = 1 from h.rcx] at hspec
  have hm1 : spongeOf st1.data.dmem (tsOf m) = spongeOf m.dmem (tsOf m) :=
    spongeOf_congr hpre.n4 fun i hi => h.frame _ fun hp => by revert hp; range_omega
  rw [hm1] at hspec
  have hst : ∀ a : BitVec 64, (∀ i < 8, ¬(InRange (tsOf m) 328 (a + BitVec.ofNat 64 i) ∨
      InRange (F m) 968 (a + BitVec.ofNat 64 i))) → word st2.data.dmem a = word st1.data.dmem a :=
    fun a ha => hf2.word ha
  have hlen : (spongeOf m.dmem (tsOf m)).pending.length ≤ 4 := by rw [len_pending]; exact hpre.n4
  refine ⟨hpc, h.lt, hsp.trans (by rw [h.rsp]), (hsv.1 .rbx rfl).trans h.rbx, (hsv.1 .r14 rfl).trans h.r14,
    (hsv.1 .r15 rfl).trans h.r15, fun q hq => ?_, hspec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, h.kptm.trans hsv.2.1,
    hsv.2.2.trans h.df⟩
  · have hc : calleeSaved q = true := by
      simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    exact (hsv.1 q hc).trans (h.kept q hq)
  · rw [← len_pending, hspec]
    exact absorb_len hlen _ _ _
  · rw [hst _ fun i hi => by range_omega]; exact h.off
  · rw [hst _ fun i hi => by range_omega]; exact h.rbxS
  · rw [hst _ fun i hi => by range_omega]; exact h.r14S
  · rw [hst _ fun i hi => by range_omega]; exact h.r15S
  · rw [hst _ fun i hi => by range_omega]; exact h.retS
  · refine (h.frame.trans hf2).mono fun p hp => ?_
    rcases hp with (hp | hp) | (hp | hp)
    · exact .inr (.inl hp)
    · exact .inr (.inr ((show InRange (F m + BitVec.ofNat 64 968) 32 p from hp).widen (by omega)
        (hpre.fNw.mono (by omega)) (by omega)))
    · exact .inl hp
    · exact .inr (.inr (hp.mono (by omega)))

/-- **The end**: the result written, the pushes popped. -/
theorem finish {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hB : AtB k m st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hFr, hF⟩ := fr_nat hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have o0 := hpre.oNw
  have sF := hpre.sF
  have oS := hpre.oS
  have oF := hpre.oF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0 o0
  unfold Apart at sF oS oF
  have hk := hB.kptm
  have hmFr : Mapped st.data.dmem (Fr m) 40 := (hpre.fMap.shift (by omega)).of_kept hk
  have hnFr : NoWrap (Fr m) 40 := hpre.fNw.shift (by omega) (by omega)
  have a1 : Apart (outOf m) 24 (Fr m) 40 := by unfold Apart; omega
  let EB := Env.ofMachine st.data [(outOf m, 24), (Fr m, 40)] (fun _ => 0) 0
  have hwf : EB.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hmFr, hnFr⟩, trivial⟩ (by simp [EB, a1])
  have hm : Match EB SB st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp3, hbx3⟩, h143⟩, h153⟩, hk3⟩, hw0⟩, hw8⟩, hw16⟩, hww⟩, hr⟩ := hok
  have hL1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EB = word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmFr ho
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hw : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wB.S0.mem 0 o 8).eval EB :=
    fun o ho => hm3.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  have hf3 : SameOutside st.data.dmem st3.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (24 - 0)) :=
    hm3.sameOutside_range hwf hww (r := 0) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf3
  have hts : ∀ o, o + 8 ≤ 344 → word st3.data.dmem (tsOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (tsOf m + BitVec.ofNat 64 o) := fun o ho => hf3.word fun i hi => by range_omega
  have hpc3' : st3.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval EB) := hpc3
  refine ⟨by rw [hpc3', hL1 32 (by decide), hB.retS]; rfl, (hm3.regs .rsp _ hsp3).trans ((eval_ptr rfl 40).trans
    (fr40 m)), fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => absurd hB.lt (by omega), ?_, ?_, ?_⟩
  · rw [show outOf m = outOf m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hw 0 (by decide), hw0]
    rfl
  · rw [hw 8 (by decide), hw8]; exact hB.r14
  · rw [hw 16 (by decide), hw16]; exact hB.r15
  · rw [hts 336 (by decide)]; exact hB.off
  · rw [spongeOf_congr hB.cnt fun i hi => hf3 _ fun hp => by revert hp; range_omega]; exact hB.spg
  · have h0 := hts 0 (by decide)
    rw [BitVec.add_zero] at h0
    rw [h0]
    exact hB.gnd
  · refine (hB.frame.trans hf3).mono fun p h => ?_
    rcases h with (h | h | h) | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl h
  · refine ⟨fun r hr => ?_, hk.trans (hm3.kept hwf), hm3.df.trans hB.df⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept3 := by cases r <;> simp_all [calleeSaved, kept3]
    rcases hcases with rfl | rfl | rfl | hmem
    · rw [hm3.regs .rbx _ hbx3, hL1 8 (by decide)]; exact hB.rbxS
    · rw [hm3.regs .r14 _ h143, hL1 16 (by decide)]; exact hB.r14S
    · rw [hm3.regs .r15 _ h153, hL1 24 (by decide)]; exact hB.r15S
    · exact (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hmem))).trans (hB.kept r hmem)

theorem absStep (hab : Spec (Labels.label absL) SpongeAbsorb.Pre SpongeAbsorb.Post) {k : Nat} {m : MachineData}
    (hpre : Pre m) (st1 : MachineState) (h : AtAbs k m st1) {R : MachineState → Prop}
    (cont : ∀ st2, AtB k m st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st1 :=
  call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 21) ⟨h.pc, h.ret⟩ hab (absPre hpre h)
    fun st2 hpc2 hsp2 hQ => cont st2 (atB_of hpre h hpc2 hsp2 hQ)

/-- **The contract**: placed anywhere, `next_scalar` reads and observes the next stream scalar. -/
theorem spec {k : Nat} (hp : Placed code k) (hab : Spec (Labels.label absL) SpongeAbsorb.Pre SpongeAbsorb.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (early hp hpre) fun st h => ?_
  rcases h with h | hA
  · exact .done _ h
  · exact toAbs hp hpre st hA fun st1 h1 => absStep hab hpre st1 h1 fun st2 h2 => finish hp hpre st2 h2

end

end

end X86.Pilot.NextScalar
