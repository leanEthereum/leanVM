module

public import X86.Pilot.NC7Steps23
public import X86.Pilot.NC7Spec

/-!
# `New_call_7`: the round body split in two, and the contract over `PreR`

A round reads ρ's and π's tables (ρ and π's setup) and the round constants (ι) from the binary's data, and calls
`memset` and `memcpy`, whose contracts take the ABI's stack alignment: `PreA` has neither, so `RoundOk` needs `PreR`
(`PreA`, the three tables in memory apart from what the function writes, RSP 8 mod 16). The body splits at θ, ρ
and π's end (`RoundA`: from the round head to the latch at round 0 with `keep`, to
533 at round 0 without, or to χ's head, `Q446 r 0`) and runs on (`RoundB`: from 533 (`M533`) or χ's head to the
latch).
-/

namespace X86.Pilot.NC7Round1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps22

@[expose] public section

variable [Host] [AllocModel]

/-- A table's address. -/
def tbl (l : Label) : BitVec 64 := (Labels.label l).toBitVec

/-- ρ's, π's and the round constants' tables in memory, apart from each other and from what the function writes
(the frame and windows, the slots, the registry). -/
structure Tables (m : MachineData) : Prop where
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  piF : Apart (WB m) (WIN + 41720) (tbl piL) 200
  rhoF : Apart (WB m) (WIN + 41720) (tbl rhoL) 100
  rcF : Apart (WB m) (WIN + 41720) (tbl rcL) 192
  piO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (tbl piL) 200
  rhoO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (tbl rhoL) 100
  rcO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) (tbl rcL) 192
  piR : Apart base size (tbl piL) 200
  rhoR : Apart base size (tbl rhoL) 100
  rcR : Apart base size (tbl rcL) 192

/-- The precondition the rounds need: `PreA`, the tables, and the ABI's entry alignment (`memset`'s and `memcpy`'s
contracts take it). -/
structure PreR (m : MachineData) : Prop extends PreA m, Tables m where
  al : (rspOf m).toNat % 16 = 8

/-- **Not `keep`, at 533** (round `r` done but its output, R10 `r`). -/
structure M533 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 533)
  rf : RF m g sP uP oP st.data
  rl : r ≤ lastOf m
  nk : keepOf m = false
  w80 : word st.data.dmem (G m + BitVec.ofNat 64 80) = BitVec.ofNat 64 r
  w96 : word st.data.dmem (G m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (r + 1)
  r10 : reg st.data .r10 = BitVec.ofNat 64 r
  r14 : reg st.data .r14 = BitVec.ofNat 64 (atOf m r)
  r12 : reg st.data .r12 = sP
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 21216
  sat : SAt m g sP r st.data.dmem
  out : OutAt m g oP (atOf m r) st.data.dmem

/-- θ, ρ and π: from the round head to the latch (round 0, `keep`), to 533 (round 0, not `keep`) or to χ's head. -/
def RoundA (k : Nat) (m : MachineData) : Prop :=
  ∀ g sP uP oP r st, H314 k m g sP uP oP r st → Eventually (step1 Host.exe)
    (fun st' => N306 k m g sP uP oP r st' ∨ M533 k m g sP uP oP r st' ∨ Q446 k m g sP uP oP r 0 st') st

/-- The rest of a round: from 533 or χ's head to the latch. -/
def RoundB (k : Nat) (m : MachineData) : Prop :=
  (∀ g sP uP oP r st, M533 k m g sP uP oP r st → Eventually (step1 Host.exe) (N306 k m g sP uP oP r) st) ∧
    ∀ g sP uP oP r st, Q446 k m g sP uP oP r 0 st → Eventually (step1 Host.exe) (N306 k m g sP uP oP r) st

theorem roundOk_of {k : Nat} {m : MachineData} (hA : RoundA k m) (hB : RoundB k m) : RoundOk k m :=
  fun g sP uP oP r st hH => Eventually.bind (hA g sP uP oP r st hH) fun s1 h1 => by
    rcases h1 with h | h | h
    · exact .done _ h
    · exact hB.1 g sP uP oP r s1 h
    · exact hB.2 g sP uP oP r s1 h

/-- **`New_call_7`'s contract over `PreR`**, the two halves of a round assumed. -/
theorem specR {k : Nat} (hp : Placed code k)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) (hA : ∀ m, PreR m → RoundA k m)
    (hB : ∀ m, PreR m → RoundB k m) : Spec (Host.addrOf k) PreR Post := fun m hpre =>
  Eventually.bind (entry hp hpre.toPre) fun s0 h0 =>
  Eventually.bind (tasks hp hpre.toPreA (roundOk_of (hA m hpre) (hB m hpre)) hca hfr htr s0
    (h0.imp (fun h => ⟨_, h⟩) id)) fun s1 h1 =>
  exit hp hpre.toPre s1 h1

end

end X86.Pilot.NC7Round1
