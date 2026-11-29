module

public import X86.Sym
public import X86.Sym.Facts
public import X86.Spec.Frame
public import X86.Model.Keccak
public import X86.Pilot.Memcpy
public import X86.Code.F.Hash_keccak_f
public meta import X86.Code.F.Hash_keccak_f
public meta import X86.Sym
public meta import X86.Sym.Facts
public meta import X86.Model.Keccak

/-!
# Pilot: `verifier::hash::keccak_f`, Keccak-f[1600] as compiled

`keccak_f(a)` (`crates/verifier/src/hash.rs`): the 24 rounds on the 25 lanes at RDI. It copies the round constants
to its stack with `memcpy`, whose contract (`X86.Pilot.Memcpy`) the proof takes as a hypothesis, then runs the loop of
rounds; each round's seven inner loops have constant trip counts and the walk unrolls them (`rnd`). The lanes a round
leaves have the normal forms of `X86.Model.Keccak.roundS`'s (`X86.Sym.Gf2`, decided by the kernel), so the state after
`r` rounds is `rounds r` of the input, and after 24 it is `keccakF1600` of it, as `formal/Statement/Keccak.lean`
defines it.
-/

namespace X86.Pilot.KeccakF

open X86.Sym X86.Model.Keccak X86.Code.F.Hash_keccak_f

@[expose] public section

/-! ## The tables -/

/-- The round constants, ρ's rotations and π's targets, in the program's read-only data. -/
def rcL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.16"
def rhoL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.2"
def piL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.1"

/-- `n` little-endian bytes of `c`. -/
def leBytes (n c : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (c / 2 ^ (8 * i))

def rcBytes : List UInt8 := keccakRC.flatMap fun c => leBytes 8 c.toNat
def rhoBytes : List UInt8 := keccakRho.flatMap (leBytes 4)
def piBytes : List UInt8 := (List.range 25).flatMap fun i => leBytes 8 (keccakPi i)

/-- ρ's and π's entries, as literals in regions 2 and 3 of a round's walk. -/
def rhoKnown : List Write := (List.range 25).map fun j => ⟨2, 4 * j, 4, .lit (keccakRho.getD j 0)⟩
def piKnown : List Write := (List.range 25).map fun j => ⟨3, 8 * j, 8, .lit (keccakPi j)⟩

theorem rho_ok : knownOk 2 rhoBytes rhoKnown = true := by decide +kernel
theorem pi_ok : knownOk 3 piBytes piKnown = true := by decide +kernel

/-! ## The walks -/

/-- The loop of rounds' head and the exit. -/
def cuts : List Nat := [18, 127]

/-- The entry: the saves and the locals, 640 bytes below RSP, region 0. -/
def SE : SState := init [640] [(.rsp, .ptr 0 640)]

sym_walk entry := run code jumps cuts 0 SE

sym_walk setup := run code jumps cuts 12 (init [])

/-- A round: the lanes at RBX, region 0; the locals at RSP, region 1; ρ's and π's tables, regions 2 and 3; the round
counter RDX below 24; YMM0 and YMM1 zero. -/
def SR : SState :=
  ((((init [200, 592, 100, 200]
      [(.rbx, .ptr 0 0), (.rsp, .ptr 1 0), (.rax, .ptr 1 128), (.rdi, .ptr 1 96), (.rsi, .lit 4)]
      [(rhoL, 2), (piL, 3)] [(.reg .rdx, 24)]).setVReg .mm0 (some (.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)))).setVReg
      .mm1 (some (.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)))).withKnownList rhoKnown).withKnownList piKnown

sym_walk rnd := run code jumps cuts 18 SR

/-- The exit: the saves and the return address, 48 bytes from RSP + 592, region 0. -/
def SX : SState := init [48] [(.rsp, .ptr 0 (-592))]

sym_walk restore := run code jumps cuts 127 SX

/-! ## The contract -/

section
variable [Host]

/-- A label's address. -/
def tbl (l : Label) : BitVec 64 := (Labels.label l).toBitVec

/-- The lanes' address. -/
def a (m : MachineData) : BitVec 64 := reg m .rdi

/-- The lowest byte the function and `memcpy` use, 680 below the return address. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 680

/-- The locals, 48 above `G`. -/
def F (m : MachineData) : BitVec 64 := G m + BitVec.ofNat 64 48

/-- The 25 lanes at `p`. -/
def lanesAt (d : DataMem) (p : BitVec 64) : KeccakState :=
  Vector.ofFn fun j => UInt64.ofBitVec (word d (p + BitVec.ofNat 64 (8 * j.val)))

/-- The input. -/
def A (m : MachineData) : KeccakState := lanesAt m.dmem (a m)

/-- The first `r` rounds. -/
def rounds (r : Nat) (s : KeccakState) : KeccakState := (keccakRC.take r).foldl round s

/-- The precondition: the lanes, the stack from `G` to the return address and the three tables data memory, apart
(but the tables from each other), none wrapping around; the stack aligned and the direction flag clear, as the ABI has
them; the tables' bytes; the round constants' address 32 bits wide (`movl $label, %esi`). -/
structure Pre (m : MachineData) : Prop where
  aMap : Mapped m.dmem (a m) 200
  aNw : NoWrap (a m) 200
  sp : 680 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  gMap : Mapped m.dmem (G m) 688
  gNw : NoWrap (G m) 688
  aG : Apart (a m) 200 (G m) 688
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcG : Apart (tbl rcL) 192 (G m) 688
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoA : Apart (tbl rhoL) 100 (a m) 200
  rhoG : Apart (tbl rhoL) 100 (G m) 688
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piA : Apart (tbl piL) 200 (a m) 200
  piG : Apart (tbl piL) 200 (G m) 688
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200

/-- The postcondition: the lanes are Keccak-f[1600] of the input; every other byte as it was but the stack below the
return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 25, word m'.dmem (a m + BitVec.ofNat 64 (8 * j)) = (lane (keccakF1600 (A m)) j).toBitVec) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (a m) 200 p ∨ InRange (G m) 680 p) ∧ Saved m m'

/-- Where the frame keeps each saved register, from `F`. -/
def slots : List (Reg64 × Nat) := [(.rbx, 592), (.r12, 600), (.r13, 608), (.r14, 616), (.r15, 624)]

/-- Memory after `r` rounds: the lanes `rounds r` of the input, the round constants copied, the saves; every other
byte as it was but the lanes and the stack. -/
structure Body (m : MachineData) (r : Nat) (d : MachineData) : Prop where
  lanes : ∀ j < 25, word d.dmem (a m + BitVec.ofNat 64 (8 * j)) = (lane (rounds r (A m)) j).toBitVec
  rc : BytesAt d.dmem (F m + BitVec.ofNat 64 400) rcBytes
  saves : ∀ p ∈ slots, word d.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1
  frame : SameOutside m.dmem d.dmem fun p => InRange (a m) 200 p ∨ InRange (G m) 680 p
  kept : Kept m.dmem d.dmem
  df : d.df = m.df

/-- The loop's head, `r` rounds done. -/
structure Head (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 18)
  lt : r < 24
  rdx : reg st.data .rdx = BitVec.ofNat 64 r
  rbx : reg st.data .rbx = a m
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = F m + BitVec.ofNat 64 128
  rdi : reg st.data .rdi = F m + BitVec.ofNat 64 96
  rsi : reg st.data .rsi = BitVec.ofNat 64 4
  rbp : reg st.data .rbp = reg m .rbp
  z0 : st.data.zmms.get512 .mm0 = 0
  z1 : st.data.zmms.get512 .mm1 = 0
  body : Body m r st.data

/-- The exit, the 24 rounds done. -/
structure AtExit (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 127)
  rsp : rspOf st.data = F m
  rbp : reg st.data .rbp = reg m .rbp
  body : Body m 24 st.data

omit [Host] in
theorem G_add (m : MachineData) : G m + BitVec.ofNat 64 680 = rspOf m := BitVec.sub_add_cancel _ _

/-- The bounds and apartness of `Pre` on `toNat`, as `range_omega` reads them. -/
theorem Pre.nat {m : MachineData} (hpre : Pre m) :
    (a m).toNat + 200 ≤ 2 ^ 64 ∧ (G m).toNat + 688 ≤ 2 ^ 64 ∧ (tbl rcL).toNat + 192 ≤ 2 ^ 64 ∧
    (tbl rhoL).toNat + 100 ≤ 2 ^ 64 ∧ (tbl piL).toNat + 200 ≤ 2 ^ 64 ∧
    ((a m).toNat + 200 ≤ (G m).toNat ∨ (G m).toNat + 688 ≤ (a m).toNat) ∧
    ((tbl rcL).toNat + 192 ≤ (G m).toNat ∨ (G m).toNat + 688 ≤ (tbl rcL).toNat) ∧
    ((tbl rhoL).toNat + 100 ≤ (a m).toNat ∨ (a m).toNat + 200 ≤ (tbl rhoL).toNat) ∧
    ((tbl rhoL).toNat + 100 ≤ (G m).toNat ∨ (G m).toNat + 688 ≤ (tbl rhoL).toNat) ∧
    ((tbl piL).toNat + 200 ≤ (a m).toNat ∨ (a m).toNat + 200 ≤ (tbl piL).toNat) ∧
    ((tbl piL).toNat + 200 ≤ (G m).toNat ∨ (G m).toNat + 688 ≤ (tbl piL).toNat) ∧
    ((tbl rhoL).toNat + 100 ≤ (tbl piL).toNat ∨ (tbl piL).toNat + 200 ≤ (tbl rhoL).toNat) :=
  ⟨hpre.aNw, hpre.gNw, hpre.rcNw, hpre.rhoNw, hpre.piNw, hpre.aG, hpre.rcG, hpre.rhoA, hpre.rhoG, hpre.piA, hpre.piG,
    hpre.rhoPi⟩

omit [Host] in
/-- The bytes `bytesOf` reads are the ones there. -/
theorem bytesOf_of_bytesAt {d : DataMem} {p : BitVec 64} {bs : List UInt8} (h : BytesAt d p bs) :
    bytesOf d p bs.length = bs := by
  apply List.ext_getElem (by simp [bytesOf])
  intro i h1 h2
  simp only [bytesOf, List.getElem_map, List.getElem_range, h i h2, Option.getD_some]

omit [Host] in
theorem bytesAt_of_bytesOf {d : DataMem} {p : BitVec 64} {n : Nat} {bs : List UInt8} (h : bytesOf d p n = bs)
    (hmap : Mapped d p n) : BytesAt d p bs := fun i hi => by
  subst h
  have hi' : i < n := by simpa [bytesOf] using hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi')
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  rw [hy]
  rfl

omit [Host] in
theorem rcBytes_length : rcBytes.length = 192 := by decide +kernel
omit [Host] in
theorem rhoBytes_length : rhoBytes.length = 100 := by decide +kernel
omit [Host] in
theorem piBytes_length : piBytes.length = 200 := by decide +kernel

omit [Host] in
/-- The lanes after the input, unchanged: the input. -/
theorem lane_A {m : MachineData} {j : Nat} (hj : j < 25) :
    (lane (A m) j).toBitVec = word m.dmem (a m + BitVec.ofNat 64 (8 * j)) := by
  rw [A, lanesAt, lane_ofFn hj, UInt64.toBitVec_ofBitVec]

/-- **The entry**: the saves made and the round constants copied by `memcpy`, the machine reaches the loop's head
with no round done. -/
theorem entry_step {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) : Eventually (step1 Host.exe) (Head k m 0) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨a0, G0, rc0, rho0, pi0, haG, hrcG, hrhoA, hrhoG, hpiA, hpiG, hrhoPi⟩ := hpre.nat
  let R0 : List (BitVec 64 × Nat) := [(G m + BitVec.ofNat 64 40, 640)]
  let E0 := Env.ofMachine m R0 (fun _ => 0) (Host.addrOf (k + 12)).toBitVec
  have hwf : E0.WF := Env.wf_of ⟨⟨hpre.gMap.shift (by omega), hpre.gNw.shift (by omega) (by omega)⟩, trivial⟩
    (by simp [E0, R0])
  have hm : Match E0 SE m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = G m + BitVec.ofNat 64 40 + BitVec.ofInt 64 640
    rw [BitVec.add_assoc, show BitVec.ofNat 64 40 + BitVec.ofInt 64 640 = BitVec.ofNat 64 680 by decide, G_add]
  refine walk_then hp entry hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) 640) :=
    hm1.sameOutside_one hwf (r := 0) (by decide) rfl
  have hd : Memcpy.dst st1.data = G m + BitVec.ofNat 64 448 := (hm1.regs .rdi _ rfl).trans (by
    show G m + BitVec.ofNat 64 40 + BitVec.ofInt 64 408 = _
    rw [BitVec.add_assoc]; rfl)
  have hs : Memcpy.src st1.data = tbl rcL := (hm1.regs .rsi _ rfl).trans (by
    simp only [Sym.eval, UnOp.apply, ext, low, Width.bits]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    show (tbl rcL).toNat % 2 ^ 32 % 2 ^ 64 = (tbl rcL).toNat
    rw [Nat.mod_eq_of_lt hpre.rcLo, Nat.mod_eq_of_lt (tbl rcL).isLt])
  have hn : Memcpy.len st1.data = 192 := by
    unfold Memcpy.len
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ rfl]
    rfl
  have hz : Memcpy.zone st1.data = G m := by
    unfold Memcpy.zone
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ rfl]
    show G m + BitVec.ofNat 64 40 + BitVec.ofInt 64 0 - BitVec.ofNat 64 40 = G m
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, BitVec.add_sub_cancel]
  have hrc1 : BytesAt st1.data.dmem (tbl rcL) rcBytes :=
    hpre.rcAt.of_sameOutside hf1 fun i hi => by rw [rcBytes_length] at hi; range_omega
  have hpreC : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd, hs, hn, hz]
    · exact (hpre.gMap.shift (by omega)).of_kept hk1
    · exact hpre.gNw.shift (by omega) (by omega)
    · exact rcBytes_length ▸ Mapped.of_bytesAt hrc1
    · exact hpre.rcNw
    · range_omega
    · exact (hpre.gMap.mono (by omega)).of_kept hk1
    · exact hpre.gNw.mono (by omega)
    · range_omega
    · range_omega
    · rw [show rspOf st1.data = _ from hm1.regs .rsp _ rfl]
      show (G m + BitVec.ofNat 64 40 + BitVec.ofInt 64 0).toNat % 16 = 8
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, toNat_add_ofNat _ _ (by omega)]
      have hG : (G m).toNat = (rspOf m).toNat - 680 := by
        unfold G; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; have := hpre.sp; omega)]; simp
      have := hpre.al
      have := hpre.sp
      omega
    · exact hm1.df.trans hpre.df
  refine call_leaf hpc1 hmc hpreC fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hbytes, -, hf2, hsv2⟩ := hQ
  simp only [hd, hs, hn, hz] at hbytes hf2
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hsp2' : rspOf st2.data = F m := by
    rw [hsp2, show rspOf st1.data = _ from hm1.regs .rsp _ rfl]
    show G m + BitVec.ofNat 64 40 + BitVec.ofInt 64 0 + 8#64 = G m + BitVec.ofNat 64 48
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have hbx2 : reg st2.data .rbx = a m := (hsv2.1 .rbx rfl).trans (hm1.regs .rbx _ rfl)
  -- The setup: no memory, the registers of the loop's head.
  have hm2 : Match (Env.ofMachine st2.data []) (init []) st2.data := match_nil _
  refine walk_then hp setup (Env.wf_nil _) (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 (Env.wf_nil _) rfl
  have hzero : ∀ r : RegMm, (VSym.bin .xor .W128 (.reg r) (.reg r)).eval (Env.ofMachine st2.data []) = 0 :=
    fun r => by simp [VSym.eval, VBin.apply, vext]
  refine .done _ ⟨hpc3, by decide, (hm3.regs .rdx _ rfl).trans rfl, (hm3.regs .rbx _ rfl).trans hbx2,
    (hm3.regs .rsp _ rfl).trans hsp2', (hm3.regs .rax _ rfl).trans ?_, (hm3.regs .rdi _ rfl).trans ?_,
    (hm3.regs .rsi _ rfl).trans rfl,
    (hm3.regs .rbp _ rfl).trans ((hsv2.1 .rbp rfl).trans (hm1.regs .rbp _ rfl)), (hm3.vregs .mm0 _ rfl).trans (hzero _), (hm3.vregs .mm1 _ rfl).trans (hzero _),
    ⟨fun j hj => ?_, ?_, fun p hp => ?_, ?_, hd3 ▸ hk2, hm3.df.trans (hsv2.2.2.trans hm1.df)⟩⟩
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st2.data.regs.get64 .rsp = _ from hsp2']
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st2.data.regs.get64 .rsp = _ from hsp2']
  · -- The lanes: untouched.
    rw [hd3, show rounds 0 (A m) = A m from rfl, lane_A hj]
    refine (hf2.word fun t ht => ?_).trans (hf1.word fun t ht => ?_) <;> range_omega
  · -- The round constants: copied.
    rw [hd3, F, BitVec.add_assoc, show BitVec.ofNat 64 48 + BitVec.ofNat 64 400 = BitVec.ofNat 64 448 by decide]
    refine bytesAt_of_bytesOf (n := 192) (hbytes.trans ?_) ((hpre.gMap.shift (by omega)).of_kept hk2)
    rw [← rcBytes_length]
    exact bytesOf_of_bytesAt hrc1
  · -- The saves: the entry's pushes, kept by `memcpy`.
    have h8 : p.2 + 8 + 8 ≤ 640 ∧ 592 ≤ p.2 ∧ p.2 ≤ 624 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    have heq := hm1.word hwf (r := 0) (o := p.2 + 8) rfl rfl h8.1
    rw [show G m + BitVec.ofNat 64 40 + BitVec.ofNat 64 (p.2 + 8) = F m + BitVec.ofNat 64 p.2 by
      rw [F, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega] at heq
    rw [hd3, hf2.word fun t ht => by unfold F; range_omega, heq]
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
  · -- The frame: the entry's region, `memcpy`'s destination and red zone.
    intro q hq
    rw [hd3, hf2 q fun h => hq (.inr (h.elim (fun h => h.widen (by omega) (hpre.gNw.mono (by omega)) (by omega))
      fun h => h.mono (by omega))), hf1 q fun h => hq (.inr (h.widen (by omega) (hpre.gNw.mono (by omega)) (by omega)))]

/-- The round constant a round loads: word `RDX` of the copy at offset 400 of region 1. -/
def rcS : Sym := .loadx 1 400 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8

omit [Host] in
/-- **Each lane a round leaves has the normal form of the spec's round's.** -/
theorem rnd_lanes : ∀ j < 25,
    Gf2.norm (loadSym rnd.S0.mem 0 (8 * j) 8) = Gf2.norm (roundS (fun i => .load 0 (8 * i) 8) rcS j) := by
  decide +kernel

omit [Host] in
theorem rc_word : ∀ r < 24, BitVec.ofInt 64 (Int.ofBytes ((rcBytes.drop (8 * r)).take 8)) =
    (keccakRC.getD r 0).toBitVec := by decide +kernel

omit [Host] in
/-- A round writes the lanes and the locals below the copy of the round constants. -/
theorem rnd_writes : writesBelow rnd.S0 [(0, 200), (1, 400)] = true := by decide +kernel

omit [Host] in
theorem eval_zero4 [Labels] (env : Env) : (VSym.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)).eval env = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_lanes4]
  simp only [Sym.eval, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  exact BitVec.toNat_zero.symm

omit [Host] in
theorem rounds_succ (s : KeccakState) {r : Nat} (hr : r < 24) :
    rounds (r + 1) s = round (rounds r s) (keccakRC.getD r 0) := by
  rw [rounds, rounds, List.take_add_one, List.foldl_append,
    show keccakRC[r]? = some (keccakRC.getD r 0) by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [keccakRC]; omega)]; rfl]
  rfl

/-- **One round**: from the loop's head with `r` rounds done, the machine reaches it with `r + 1` done or, the last,
the exit. -/
theorem loop_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (r : Nat) (st : MachineState)
    (hH : Head k m r st) :
    Eventually (step1 Host.exe) (fun st' => Head k m (r + 1) st' ∨ AtExit k m st') st := by
  obtain ⟨a0, G0, rc0, rho0, pi0, haG, hrcG, hrhoA, hrhoG, hpiA, hpiG, hrhoPi⟩ := hpre.nat
  have hB := hH.body
  have hr := hH.lt
  let RR : List (BitVec 64 × Nat) := [(a m, 200), (F m, 592), (tbl rhoL, 100), (tbl piL, 200)]
  let ER := Env.ofMachine st.data RR
  have hrdx : ER.regs .rdx = BitVec.ofNat 64 r := hH.rdx
  have hrho : BytesAt st.data.dmem (tbl rhoL) rhoBytes :=
    hpre.rhoAt.of_sameOutside hB.frame fun i hi => by rw [rhoBytes_length] at hi; range_omega
  have hpi : BytesAt st.data.dmem (tbl piL) piBytes :=
    hpre.piAt.of_sameOutside hB.frame fun i hi => by rw [piBytes_length] at hi; range_omega
  have hwf : ER.WF := Env.wf_of ⟨⟨hpre.aMap.of_kept hB.kept, hpre.aNw⟩,
    ⟨(hpre.gMap.shift (by omega)).of_kept hB.kept, hpre.gNw.shift (by omega) (by omega)⟩,
    ⟨rhoBytes_length ▸ Mapped.of_bytesAt hrho, hpre.rhoNw⟩, ⟨piBytes_length ▸ Mapped.of_bytesAt hpi, hpre.piNw⟩,
    trivial⟩ (by simp [ER, RR, List.pairwise_cons, F]; range_omega)
  have hzero : (VSym.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)).eval ER = 0 := eval_zero4 ER
  have hm : Match ER SR st.data := by
    have h0 : Match ER (init [200, 592, 100, 200]
        [(.rbx, .ptr 0 0), (.rsp, .ptr 1 0), (.rax, .ptr 1 128), (.rdi, .ptr 1 96), (.rsi, .lit 4)]
        [(rhoL, 2), (piL, 3)] [(.reg .rdx, 24)]) st.data := by
      refine match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, hH.rsi, trivial⟩ ⟨rfl, rfl, trivial⟩
        ⟨?_, trivial⟩ trivial
      · exact hH.rbx.trans (BitVec.add_zero _).symm
      · exact hH.rsp.trans (BitVec.add_zero _).symm
      · exact hH.rax
      · exact hH.rdi
      · show (ER.regs .rdx).toNat < 24
        rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hr
    exact (((h0.withVReg .mm0 (hH.z0.trans hzero.symm)).withVReg .mm1 (hH.z1.trans hzero.symm)).withKnownTable
      (r := 2) hrho rho_ok).withKnownTable (r := 3) hpi pi_ok
  -- What a round leaves, whichever way it exits.
  have hrcV : rcS.eval ER = (keccakRC.getD r 0).toBitVec := by
    simp only [rcS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hrdx]
    have h8 : (BitVec.ofNat 64 r * BitVec.ofNat 64 8).toNat = 8 * r := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [h8, Env.load_of_bytesAt (bs := (rcBytes.drop (8 * r)).take 8) (by simp [rcBytes_length]; omega)]
    · exact rc_word r hr
    · have := (hB.rc.drop (8 * r)).take 8
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
      exact this
  have hin : ∀ j < 25, ((fun i => Sym.load 0 (8 * i) 8) j).eval ER = (lane (rounds r (A m)) j).toBitVec :=
    fun j hj => (load_eq rfl (hpre.aMap.of_kept hB.kept) (by omega)).trans (hB.lanes j hj)
  have hpost : ∀ d : MachineData, Match ER rnd.S0 d → Body m (r + 1) d := fun d hd => by
    have hfr : SameOutside st.data.dmem d.dmem fun q => InRange (a m) 200 q ∨ InRange (F m) 400 q :=
      (hd.sameOutside_below hwf rnd_writes).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [ER, RR, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact .inl ((inRange_iff a0).mpr ⟨h1, h2⟩)
        · simp only [ER, RR, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact .inr ((inRange_iff (by unfold F; range_omega)).mpr ⟨h1, h2⟩)
    refine ⟨fun j hj => ?_, ?_, fun p hp => ?_, fun q hq => ?_, hB.kept.trans (hd.kept hwf), hd.df.trans hB.df⟩
    · rw [hd.word hwf (r := 0) (o := 8 * j) (sz := 200) rfl rfl (by omega), Gf2.eval_eq_of_norm (rnd_lanes j hj),
        eval_roundS hin hrcV hj, rounds_succ _ hr]
    · refine hB.rc.of_sameOutside hfr fun i hi => ?_
      rw [rcBytes_length] at hi
      unfold F
      range_omega
    · have h8 : 592 ≤ p.2 ∧ p.2 ≤ 624 := by
        simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hfr.word fun t ht => by unfold F; range_omega]
      exact hB.saves p hp
    · rw [hfr q fun h => hq (h.elim .inl fun h => .inr (by
        unfold F at h; exact h.widen (by omega) (hpre.gNw.mono (by omega)) (by omega))), hB.frame q hq]
  have hsum : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hiff : (BitVec.ofNat 64 (r + 1) = 24#64) ↔ r + 1 = 24 := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine walk_then hp rnd hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ⟨hpc', ?_,
    (hm'.regs .rdx _ rfl).trans ?_, (hm'.regs .rbx _ rfl).trans (BitVec.add_zero _),
    (hm'.regs .rsp _ rfl).trans (BitVec.add_zero _), hm'.regs .rax _ rfl, hm'.regs .rdi _ rfl, hm'.regs .rsi _ rfl,
    (hm'.regs .rbp _ rfl).trans hH.rbp, (hm'.vregs .mm0 _ rfl).trans hzero, (hm'.vregs .mm1 _ rfl).trans hzero, hpost _ hm'⟩),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ⟨hpc', (hm'.regs .rsp _ rfl).trans (BitVec.add_zero _),
      (hm'.regs .rbp _ rfl).trans hH.rbp, ?_⟩), trivial⟩
  · walk_conds at hc
    rw [hrdx, hsum, hiff] at hc
    omega
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hrdx, hsum]
  · walk_conds at hc
    rw [hrdx, hsum, hiff] at hc
    exact hc ▸ hpost _ hm'

omit [Host] in
theorem rounds_24 (s : KeccakState) : rounds 24 s = keccakF1600 s := rfl

/-- **The exit**: the saved registers restored, the machine returns. -/
theorem exit_step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : AtExit k m st) :
    Eventually (step1 Host.exe)
      (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  obtain ⟨a0, G0, rc0, rho0, pi0, haG, hrcG, hrhoA, hrhoG, hpiA, hpiG, hrhoPi⟩ := hpre.nat
  have hB := hA.body
  let RX : List (BitVec 64 × Nat) := [(F m + BitVec.ofNat 64 592, 48)]
  have hmapX : Mapped st.data.dmem (F m + BitVec.ofNat 64 592) 48 := by
    rw [F, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hpre.gMap.shift (by omega)).of_kept hB.kept
  have hnwX : NoWrap (F m + BitVec.ofNat 64 592) 48 := by
    rw [F, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hpre.gNw.shift (by omega) (by omega)
  have hwf : (Env.ofMachine st.data RX).WF := Env.wf_of ⟨⟨hmapX, hnwX⟩, trivial⟩ (by simp [RX])
  have hm : Match (Env.ofMachine st.data RX) SX st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans ?_, trivial⟩ trivial trivial trivial
    show F m = F m + BitVec.ofNat 64 592 + BitVec.ofInt 64 (-592)
    rw [BitVec.add_assoc, show BitVec.ofNat 64 592 + BitVec.ofInt 64 (-592) = 0#64 by decide, BitVec.add_zero]
  have hload : ∀ o, o + 8 ≤ 48 → (Env.ofMachine st.data RX).load 0 o 8 =
      word st.data.dmem (F m + BitVec.ofNat 64 (592 + o)) := fun o ho => by
    rw [load_eq rfl hmapX ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsave : ∀ p ∈ slots, (Env.ofMachine st.data RX).load 0 (p.2 - 592) 8 = reg m p.1 := fun p hp => by
    have h8 : 592 ≤ p.2 ∧ p.2 - 592 + 8 ≤ 48 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hload _ h8.2, Nat.add_sub_cancel' h8.1]
    exact hB.saves p hp
  refine walk_then hp restore hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_, ?_, ?_⟩, trivial⟩
  · simp only [Stop.Ok, Sym.eval] at hpc'
    rw [hpc', hload 40 (by omega), show F m + BitVec.ofNat 64 (592 + 40) = G m + BitVec.ofNat 64 680 by
      rw [F, BitVec.add_assoc, ← BitVec.ofNat_add], G_add,
      hB.frame.word fun t ht => by rw [← G_add]; range_omega]
    rfl
  · refine (hm'.regs .rsp _ rfl).trans ?_
    show F m + BitVec.ofNat 64 592 + BitVec.ofInt 64 48 = rspOf m + 8#64
    rw [← G_add, F, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf rfl
    refine ⟨fun j hj => ?_, fun p hp => (congrArg (·.get? p) hd).trans (hB.frame p hp), fun r hr => ?_,
      fun p h => hd ▸ hB.kept p h, hm'.df.trans hB.df⟩
    · rw [hd, hB.lanes j hj, rounds_24]
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact (hm'.regs .rbx _ rfl).trans (hsave (.rbx, 592) (by simp [slots]))
      · exact (hm'.regs .rbp _ rfl).trans hA.rbp
      · exact (hm'.regs .r12 _ rfl).trans (hsave (.r12, 600) (by simp [slots]))
      · exact (hm'.regs .r13 _ rfl).trans (hsave (.r13, 608) (by simp [slots]))
      · exact (hm'.regs .r14 _ rfl).trans (hsave (.r14, 616) (by simp [slots]))
      · exact (hm'.regs .r15 _ rfl).trans (hsave (.r15, 624) (by simp [slots]))

/-- **The contract**: placed anywhere, given `memcpy`'s contract, `keccak_f` returns with the lanes Keccak-f[1600] of
the input, as `formal/` defines it, the rest of memory as it was but its stack, the callee-saved registers kept. -/
theorem spec {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry_step hp hmc hpre) fun st hH => ?_
  exact Eventually.bind (Sym.loop (Q := AtExit k m) (fun j st => ∃ r, r + j = 24 ∧ Head k m r st)
    (fun j st ⟨r, hrj, hH⟩ => Eventually.mono (loop_step hp hpre r st hH) fun st' h =>
      h.elim (fun hH' => .inr ⟨j - 1, by have := hH.lt; omega, r + 1, by have := hH.lt; omega, hH'⟩) .inl)
    (n := 24) ⟨0, by omega, hH⟩) (exit_step hp hpre)

end

end

end X86.Pilot.KeccakF
