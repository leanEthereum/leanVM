module

public import X86.Pilot.NextScalar
public import X86.Code.F.Skip_scalars_b37c0158
public meta import X86.Code.F.Skip_scalars_b37c0158
public meta import X86.Sym

/-!
# Pilot: `verifier::transcript::Transcript::skip_scalars`, `next_scalar` in a loop

`skip_scalars(&mut self, count)` (`crates/verifier/src/transcript.rs`): `count` calls of `next_scalar`, its result in
a stack slot, the first error returned (`Result<(), VerifierError>` in RAX:RDX, `-1` for `Ok`). The transcript at RDI,
the count in RSI. The contract states the sponge as a value: the stream scalars from the offset absorbed in order with
the observe tag (`absN`), up to the count or the stream's end.

Per turn: a walk from the loop's head to the call (or the return), `next_scalar`'s contract, then a walk from its
return with the result's tag a known word (0 back to the head, 1 to the return).
-/

namespace X86.Pilot.SkipScalars

open X86.Sym X86.Model.Keccak X86.Model.Sponge X86.Code.F.Skip_scalars_b37c0158
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)

@[expose] public section

def nsL : Label := "_RNvMs_NtCsfS5akGJsFWA_8verifier10transcriptNtB4_10Transcript11next_scalar"

/-- The stack from `next_scalar`'s return slot to the return address (region 0): the slot at 0, the result at 16, the
pushes at 40, 48, 56, the return address at 64. -/
def S0 : SState := init [72] [(.rsp, .ptr 0 64)]
def SL : SState := init [72] [(.rsp, .ptr 0 8)]
/-- Back from `next_scalar`, the result's tag `v`. -/
def SC (v : Nat) : SState := (init [72] [(.rsp, .ptr 0 8)]).withKnownList [⟨0, 16, 8, .lit v⟩]

sym_walk wA := run code jumps [9] 0 S0
sym_walk wL := run code jumps [9] 9 SL
sym_walk wC0 := run code jumps [9] 15 (SC 0)
sym_walk wC1 := run code jumps [9] 15 (SC 1)

def kept3 : List Reg64 := [.rbp, .r12, .r13]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.reg .rbx == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    wA.S0.reg .r14 == some (.reg .rdi) && wA.S0.reg .r15 == some (.ptr 0 16) &&
    kept3.all (fun q => wA.S0.reg q == some (.reg q)) && loadSym wA.S0.mem 0 40 8 == .reg .rbx &&
    loadSym wA.S0.mem 0 48 8 == .reg .r14 && loadSym wA.S0.mem 0 56 8 == .reg .r15 &&
    writesWithin wA.S0 [(0, 40, 64)] && wA.S0.regions == [72]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rax == some (.lit 18446744073709551615) && wL.S0.reg .rsp == some (.ptr 0 72) &&
    wL.S0.reg .rbx == some (.load 0 40 8) && wL.S0.reg .r14 == some (.load 0 48 8) &&
    wL.S0.reg .r15 == some (.load 0 56 8) && kept3.all (fun q => wL.S0.reg q == some (.reg q)) &&
    wL.S0.mem == [] &&
    wL.S1.reg .rdi == some (.reg .r15) && wL.S1.reg .rsi == some (.reg .r14) && wL.S1.reg .rsp == some (.ptr 0 0) &&
    wL.S1.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && wL.S1.reg .r14 == some (.reg .r14) &&
    wL.S1.reg .r15 == some (.reg .r15) && kept3.all (fun q => wL.S1.reg q == some (.reg q)) &&
    writesWithin wL.S1 [(0, 0, 8)] && wL.S1.regions == [72]) = true := by decide +kernel

theorem wC0_ok : (wC0.S0.reg .rsp == some (.ptr 0 8) && wC0.S0.reg .rbx == some (.reg .rbx) &&
    wC0.S0.reg .r14 == some (.reg .r14) && wC0.S0.reg .r15 == some (.reg .r15) &&
    kept3.all (fun q => wC0.S0.reg q == some (.reg q)) && wC0.S0.mem == []) = true := by decide +kernel

theorem wC1_ok : (wC1.S0.reg .rax == some (.load 0 24 8) && wC1.S0.reg .rsp == some (.ptr 0 72) &&
    wC1.S0.reg .rbx == some (.load 0 40 8) && wC1.S0.reg .r14 == some (.load 0 48 8) &&
    wC1.S0.reg .r15 == some (.load 0 56 8) && kept3.all (fun q => wC1.S0.reg q == some (.reg q)) &&
    wC1.S0.mem == []) = true := by decide +kernel

theorem kept3_cs : ∀ r ∈ kept3, calleeSaved r = true := by
  intro r hr
  simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> rfl

/-- Stream scalar `i`'s address, from the stream's base. -/
def elemAt (b : BitVec 64) (i : Nat) : BitVec 64 := b + BitVec.ofNat 64 i <<< 4

/-- The stream scalars `i..i+t` absorbed in order with the observe tag. -/
def absN (d : DataMem) (b : BitVec 64) (s : Sponge) (i : Nat) : Nat → Sponge
  | 0 => s
  | t + 1 => absorb (absN d b s i t) (word d (elemAt b (i + t))) (word d (elemAt b (i + t) + BitVec.ofNat 64 8)) 1

theorem absN_len {d : DataMem} {b : BitVec 64} {s : Sponge} {i : Nat} (hs : s.pending.length ≤ 4) :
    ∀ t, (absN d b s i t).pending.length ≤ 4
  | 0 => hs
  | t + 1 => NextScalar.absorb_len (absN_len hs t) _ _ _

def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def cntOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def prOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 328)
def offN (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 336)).toNat
def lenN (m : MachineData) : Nat := (word m.dmem (prOf m + BitVec.ofNat 64 16)).toNat
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (prOf m + BitVec.ofNat 64 8)
/-- The sponge after `t` scalars from the offset. -/
def spN (m : MachineData) (t : Nat) : Sponge := absN m.dmem (baseOf m) (spongeOf m.dmem (selfOf m)) (offN m) t

/-- The stack the function and its callees use: 1064 bytes below the return address. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1064
/-- `next_scalar`'s return slot. -/
def R (m : MachineData) : BitVec 64 := G m + BitVec.ofNat 64 1000

theorem r_add (m : MachineData) (o : Nat) : R m + BitVec.ofNat 64 o = G m + BitVec.ofNat 64 (1000 + o) := by
  unfold R; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem g_add (m : MachineData) : G m + BitVec.ofNat 64 1064 = rspOf m := BitVec.sub_add_cancel _ _

theorem r64 (m : MachineData) : R m + BitVec.ofNat 64 64 = rspOf m := by rw [r_add]; exact g_add m

theorem r72 (m : MachineData) : R m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [← r64 m, BitVec.add_assoc]
  exact congrArg _ (by decide)

section
variable [XHostV]

/-- The precondition: `next_scalar`'s at each call: no challenge held, at most four pending; the transcript, the proof
record, every stream scalar from the offset to the end and the stack data memory, apart, not wrapping; the stack
aligned and DF clear, as at a call; `keccak_f`'s tables, apart from the stack and the transcript. -/
structure Pre (m : MachineData) : Prop where
  ground : word m.dmem (selfOf m) = 0
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  sMap : Mapped m.dmem (selfOf m) 344
  sNw : NoWrap (selfOf m) 344
  pMap : Mapped m.dmem (prOf m) 24
  pNw : NoWrap (prOf m) 24
  pS : Apart (prOf m) 24 (selfOf m) 344
  pG : Apart (prOf m) 24 (G m) 1072
  eMap : ∀ i, offN m ≤ i → i < lenN m → Mapped m.dmem (elemAt (baseOf m) i) 16
  eNw : ∀ i, offN m ≤ i → i < lenN m → NoWrap (elemAt (baseOf m) i) 16
  eS : ∀ i, offN m ≤ i → i < lenN m → Apart (elemAt (baseOf m) i) 16 (selfOf m) 344
  eG : ∀ i, offN m ≤ i → i < lenN m → Apart (elemAt (baseOf m) i) 16 (G m) 1072
  eP : ∀ i, offN m ≤ i → i < lenN m → Apart (elemAt (baseOf m) i) 16 (prOf m) 24
  sp : 1064 ≤ (rspOf m).toNat
  gMap : Mapped m.dmem (G m) 1072
  gNw : NoWrap (G m) 1072
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sG : Apart (selfOf m) 344 (G m) 1072
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcG : Apart (tbl rcL) 192 (G m) 1072
  rcS : Apart (tbl rcL) 192 (selfOf m) 344
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoG : Apart (tbl rhoL) 100 (G m) 1072
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 344
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piG : Apart (tbl piL) 200 (G m) 1072
  piS : Apart (tbl piL) 200 (selfOf m) 344
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200

/-- What a call may write: the sponge, the offset, the stack. -/
def Fr (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (selfOf m) 328 p ∨ InRange (selfOf m + BitVec.ofNat 64 336) 8 p ∨ InRange (G m) 1064 p

/-- The postcondition: with `o` the offset, `L` the stream's length, `k` the count: when the stream holds `k` more
scalars, `Ok` (RAX `-1`), the offset `o + k`, the sponge `k` scalars on; else `Err(StreamExhausted)` (RAX 2), the
offset past the stream's last scalar (unchanged when already past it), the sponge every scalar left on; the ground
word kept; every other byte as it was but the sponge, the offset and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (cntOf m ≤ lenN m - offN m → m'.regs.get64 .rax = 18446744073709551615#64 ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (offN m + cntOf m) ∧
    spongeOf m'.dmem (selfOf m) = spN m (cntOf m)) ∧
  (lenN m - offN m < cntOf m → m'.regs.get64 .rax = 2#64 ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (offN m + (lenN m - offN m)) ∧
    spongeOf m'.dmem (selfOf m) = spN m (lenN m - offN m)) ∧
  word m'.dmem (selfOf m) = 0 ∧ SameOutside m.dmem m'.dmem (Fr m) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At the loop's head, `t` scalars read. -/
structure SHead (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 9)
  tL : t ≤ lenN m - offN m
  tk : t ≤ cntOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (cntOf m + 1 - t)
  r14 : st.data.regs.get64 .r14 = selfOf m
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 16
  rsp : rspOf st.data = R m + BitVec.ofNat 64 8
  sbx : word st.data.dmem (R m + BitVec.ofNat 64 40) = m.regs.get64 .rbx
  s14 : word st.data.dmem (R m + BitVec.ofNat 64 48) = m.regs.get64 .r14
  s15 : word st.data.dmem (R m + BitVec.ofNat 64 56) = m.regs.get64 .r15
  cs : ∀ r ∈ kept3, st.data.regs.get64 r = m.regs.get64 r
  off : word st.data.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (offN m + t)
  spg : spongeOf st.data.dmem (selfOf m) = spN m t
  gnd : word st.data.dmem (selfOf m) = 0
  frame : SameOutside m.dmem st.data.dmem (Fr m)
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- At `next_scalar`'s entry. -/
structure AtCall (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  tL : t ≤ lenN m - offN m
  tk : t < cntOf m
  rdi : st.data.regs.get64 .rdi = R m + BitVec.ofNat 64 16
  rsi : st.data.regs.get64 .rsi = selfOf m
  rsp : rspOf st.data = R m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (cntOf m - t)
  r14 : st.data.regs.get64 .r14 = selfOf m
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 16
  sbx : word st.data.dmem (R m + BitVec.ofNat 64 40) = m.regs.get64 .rbx
  s14 : word st.data.dmem (R m + BitVec.ofNat 64 48) = m.regs.get64 .r14
  s15 : word st.data.dmem (R m + BitVec.ofNat 64 56) = m.regs.get64 .r15
  cs : ∀ r ∈ kept3, st.data.regs.get64 r = m.regs.get64 r
  off : word st.data.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (offN m + t)
  spg : spongeOf st.data.dmem (selfOf m) = spN m t
  cnt : (word st.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  gnd : word st.data.dmem (selfOf m) = 0
  frame : SameOutside m.dmem st.data.dmem (Fr m)
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

theorem g_nat {m : MachineData} (hpre : Pre m) :
    (G m).toNat = (rspOf m).toNat - 1064 ∧ (R m).toNat = (rspOf m).toNat - 64 := by
  have h := hpre.sp
  have hg : (G m).toNat = (rspOf m).toNat - 1064 := by
    unfold G
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨hg, ?_⟩
  have g0 := hpre.gNw
  unfold NoWrap at g0
  unfold R
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
theorem off_lt {m : MachineData} {t : Nat} (ht : t ≤ lenN m - offN m) : offN m + t < 2 ^ 64 := by
  have h1 := (word m.dmem (selfOf m + BitVec.ofNat 64 336)).isLt
  have h2 := (word m.dmem (prOf m + BitVec.ofNat 64 16)).isLt
  unfold offN lenN at *
  omega

omit [XHostV] in
/-- The words outside a call's writes keep their values. -/
theorem keep {m : MachineData} {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) {a : BitVec 64}
    (ha : ∀ i < 8, ¬Fr m (a + BitVec.ofNat 64 i)) : word d a = word m.dmem a :=
  hf.word ha

/-- `next_scalar`'s precondition at its call. -/
theorem nsPre {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (h : AtCall m t st) :
    NextScalar.Pre st.data := by
  obtain ⟨hG, hR⟩ := g_nat hpre
  have s0 := hpre.sNw; have g0 := hpre.gNw; have p0 := hpre.pNw
  have sG := hpre.sG; have pS := hpre.pS; have pG := hpre.pG; have hsp := hpre.sp; have hal := hpre.al
  unfold NoWrap at s0 g0 p0
  unfold Apart at sG pS pG
  have hts : NextScalar.tsOf st.data = selfOf m := h.rsi
  have hout : NextScalar.outOf st.data = G m + BitVec.ofNat 64 1016 := h.rdi.trans (r_add m 16)
  have hF : NextScalar.F st.data = G m := by
    unfold NextScalar.F; rw [h.rsp]; unfold R; exact BitVec.add_sub_cancel _ _
  have hprf : NextScalar.proofOf st.data = prOf m := by
    unfold NextScalar.proofOf; rw [hts]
    exact keep h.frame fun i hi => by unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega
  have hoff : NextScalar.offOf st.data = BitVec.ofNat 64 (offN m + t) := by unfold NextScalar.offOf; rw [hts]; exact h.off
  have hlen : NextScalar.lenOf st.data = lenN m := by
    unfold NextScalar.lenOf lenN; rw [hprf]
    exact congrArg BitVec.toNat (keep h.frame fun i hi => by unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega)
  have hel : NextScalar.elemOf st.data = elemAt (baseOf m) (offN m + t) := by
    unfold NextScalar.elemOf elemAt baseOf; rw [hprf, hoff]
    rw [keep h.frame fun i hi => by unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega]
  have hoN : (BitVec.ofNat 64 (offN m + t)).toNat = offN m + t := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (off_lt h.tL)
  have hin : (NextScalar.offOf st.data).toNat < NextScalar.lenOf st.data →
      offN m ≤ offN m + t ∧ offN m + t < lenN m := fun hl => by rw [hoff, hoN, hlen] at hl; omega
  have hk := h.kept
  have hfr := h.frame
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hl => ?_, fun hl => ?_, fun hl => ?_, fun hl => ?_,
    fun hl => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, hpre.rcLo, ?_, ?_, ?_, hpre.rhoNw, ?_, ?_, ?_, hpre.piNw, ?_,
    ?_, hpre.rhoPi⟩ <;> try simp only [hts, hout, hF, hprf, hel]
  · exact h.gnd
  · unfold NextScalar.nOf; rw [hts]; exact h.cnt
  · exact hpre.sMap.of_kept hk
  · exact hpre.sNw
  · exact (hpre.gMap.shift (by omega)).of_kept hk
  · exact hpre.gNw.shift (by omega) (by omega)
  · exact hpre.pMap.of_kept hk
  · exact hpre.pNw
  · exact hpre.pS
  · exact hpre.pG.mono (Nat.le_refl _) (by omega)
  · exact (hpre.sG.part hpre.sNw hpre.gNw (by omega) (by omega) (by omega)).symm
  · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · exact (hpre.pG.part hpre.pNw hpre.gNw (by omega) (by omega) (by omega)).symm
  · obtain ⟨h1, h2⟩ := hin hl; exact (hpre.eMap _ h1 h2).of_kept hk
  · obtain ⟨h1, h2⟩ := hin hl; exact hpre.eNw _ h1 h2
  · obtain ⟨h1, h2⟩ := hin hl; exact hpre.eS _ h1 h2
  · obtain ⟨h1, h2⟩ := hin hl; exact (hpre.eG _ h1 h2).mono (Nat.le_refl _) (by omega)
  · obtain ⟨h1, h2⟩ := hin hl; exact hpre.eP _ h1 h2
  · rw [h.rsp]; omega
  · exact (hpre.gMap.mono (by omega)).of_kept hk
  · exact hpre.gNw.mono (by omega)
  · rw [h.rsp]; omega
  · exact h.df.trans hpre.df
  · exact hpre.sG.mono (Nat.le_refl _) (by omega)
  · have r0 := hpre.rcNw; have rS := hpre.rcS; have rG := hpre.rcG
    unfold NoWrap at r0; unfold Apart at rS rG
    exact hpre.rcAt.of_sameOutside hfr fun i hi => by
      rw [rcBytes_length] at hi; unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega
  · exact hpre.rcG.mono (Nat.le_refl _) (by omega)
  · exact hpre.rcS
  · have r0 := hpre.rhoNw; have rS := hpre.rhoS; have rG := hpre.rhoG
    unfold NoWrap at r0; unfold Apart at rS rG
    exact hpre.rhoAt.of_sameOutside hfr fun i hi => by
      rw [rhoBytes_length] at hi; unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega
  · exact hpre.rhoG.mono (Nat.le_refl _) (by omega)
  · exact hpre.rhoS
  · have r0 := hpre.piNw; have rS := hpre.piS; have rG := hpre.piG
    unfold NoWrap at r0; unfold Apart at rS rG
    exact hpre.piAt.of_sameOutside hfr fun i hi => by
      rw [piBytes_length] at hi; unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega
  · exact hpre.piG.mono (Nat.le_refl _) (by omega)
  · exact hpre.piS

/-- **Back from `next_scalar`**: `Ok` returns to the head with `t + 1`, `Err` returns. -/
theorem after {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {st1 st2 : MachineState}
    (h : AtCall m t st1) (hpc : st2.pc = Host.addrOf (k + 15)) (hsp : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : NextScalar.Post st1.data st2.data) :
    Eventually (stepX) (fun st' => Ret m st' ∨ SHead k m (t + 1) st') st2 := by
  obtain ⟨hG, hR⟩ := g_nat hpre
  have s0 := hpre.sNw; have g0 := hpre.gNw; have p0 := hpre.pNw
  have sG := hpre.sG; have pS := hpre.pS; have pG := hpre.pG; have hsp0 := hpre.sp
  unfold NoWrap at s0 g0 p0
  unfold Apart at sG pS pG
  have hts : NextScalar.tsOf st1.data = selfOf m := h.rsi
  have hout : NextScalar.outOf st1.data = R m + BitVec.ofNat 64 16 := h.rdi
  have hF : NextScalar.F st1.data = G m := by
    unfold NextScalar.F; rw [h.rsp]; unfold R; exact BitVec.add_sub_cancel _ _
  have hprf : NextScalar.proofOf st1.data = prOf m := by
    unfold NextScalar.proofOf; rw [hts]
    exact keep h.frame fun i hi => by unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega
  have hoff : NextScalar.offOf st1.data = BitVec.ofNat 64 (offN m + t) := by
    unfold NextScalar.offOf; rw [hts]; exact h.off
  have hlen : NextScalar.lenOf st1.data = lenN m := by
    unfold NextScalar.lenOf lenN; rw [hprf]
    exact congrArg BitVec.toNat (keep h.frame fun i hi => by unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega)
  have hoN : (BitVec.ofNat 64 (offN m + t)).toNat = offN m + t := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (off_lt h.tL)
  obtain ⟨hok, herr, hgnd, hfr, hsv⟩ := hQ
  rw [hts, hout, hF] at hfr
  rw [hts] at hgnd
  have hgnd2 : word st2.data.dmem (selfOf m) = 0 := hgnd.trans h.gnd
  have hk2 : Kept m.dmem st2.data.dmem := h.kept.trans hsv.2.1
  have hmR : Mapped st2.data.dmem (R m) 72 := by
    unfold R; exact (hpre.gMap.shift (by omega)).of_kept hk2
  have hnR : NoWrap (R m) 72 := by unfold R; exact hpre.gNw.shift (by omega) (by omega)
  have hsp2 : rspOf st2.data = R m + BitVec.ofNat 64 8 := hsp.trans (by rw [h.rsp])
  -- The stack words above the result survive the call.
  have hstk : ∀ o, 40 ≤ o → o + 8 ≤ 72 → word st2.data.dmem (R m + BitVec.ofNat 64 o) =
      word st1.data.dmem (R m + BitVec.ofNat 64 o) := fun o h1 h2 => hfr.word fun i hi => by
    rw [r_add]; rintro (h | h | h | h) <;> revert h <;> range_omega
  have hret : word st1.data.dmem (R m + BitVec.ofNat 64 64) = word m.dmem (rspOf m) := by
    rw [keep h.frame fun i hi => by rw [r_add]; unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega, r64]
  have hcs2 : ∀ r ∈ kept3, st2.data.regs.get64 r = m.regs.get64 r := fun r hr =>
    (hsv.1 r (kept3_cs r hr)).trans (h.cs r hr)
  let EC := Env.ofMachine st2.data [(R m, 72)] (fun _ => 0) 0
  have hwf : EC.WF := Env.wf_of ⟨⟨hmR, hnR⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hlK : ∀ o, o + 8 ≤ 72 → (Sym.load 0 o 8).eval EC = word st2.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have hfr2 : SameOutside m.dmem st2.data.dmem (Fr m) := (h.frame.trans hfr).mono fun p hp => by
    rcases hp with hp | hp | hp | hp | hp
    · exact hp
    · rw [r_add] at hp; exact .inr (.inr (hp.widen (by omega) (hpre.gNw.mono (by omega)) (by omega)))
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (hp.mono (by omega)))
  rcases Nat.lt_or_ge (offN m + t) (lenN m) with hlt | hge
  · -- `Ok`: back to the head.
    obtain ⟨w0, w1, w2, wo, wsp⟩ := hok (by rw [hoff, hoN, hlen]; exact hlt)
    rw [hout] at w0 w1 w2
    rw [hts, hoff] at wo
    rw [hts] at wsp
    have hm0 : Match EC (SC 0) st2.data := by
      have h0 : Match EC (init [72] [(.rsp, .ptr 0 8)]) st2.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
      refine h0.withKnownWords fun w hw => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨rfl, R m, 72, rfl, hmR.shift (by decide), w0⟩
    have hok0 := wC0_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok0
    obtain ⟨⟨⟨⟨⟨hsp3, hbx3⟩, h143⟩, h153⟩, hk3⟩, hmem3⟩ := hok0
    refine walk_then hp wC0 hwf (by walk_ret) hpc hm0 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ (.inr ?_), trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf hmem3
    have hb8 : word st1.data.dmem (prOf m + BitVec.ofNat 64 8) = baseOf m :=
      keep h.frame fun i hi => by unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega
    have hel : NextScalar.elemOf st1.data = elemAt (baseOf m) (offN m + t) := by
      unfold NextScalar.elemOf elemAt; rw [hprf, hoff, hb8]
    have hc0 : NextScalar.c0Of st1.data = word m.dmem (elemAt (baseOf m) (offN m + t)) := by
      have hb := hpre.eS (offN m + t) (by omega) hlt; have hg := hpre.eG (offN m + t) (by omega) hlt
      have he := hpre.eNw (offN m + t) (by omega) hlt
      unfold Apart at hb hg; unfold NoWrap at he
      unfold NextScalar.c0Of; rw [hel]
      exact keep h.frame fun i hi => by unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega
    have hc1 : NextScalar.c1Of st1.data = word m.dmem (elemAt (baseOf m) (offN m + t) + BitVec.ofNat 64 8) := by
      have hb := hpre.eS (offN m + t) (by omega) hlt; have hg := hpre.eG (offN m + t) (by omega) hlt
      have he := hpre.eNw (offN m + t) (by omega) hlt
      unfold Apart at hb hg; unfold NoWrap at he
      unfold NextScalar.c1Of; rw [hel]
      exact keep h.frame fun i hi => by unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega
    refine ⟨hpc3, by omega, by have := h.tk; omega, ?_, (hm3.regs .r14 _ h143).trans ((hsv.1 .r14 rfl).trans h.r14),
      (hm3.regs .r15 _ h153).trans ((hsv.1 .r15 rfl).trans h.r15), (hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 8),
      by rw [hd3, hstk 40 (by decide) (by decide)]; exact h.sbx,
      by rw [hd3, hstk 48 (by decide) (by decide)]; exact h.s14,
      by rw [hd3, hstk 56 (by decide) (by decide)]; exact h.s15,
      fun r hr => (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr))).trans (hcs2 r hr), ?_, ?_,
      by rw [hd3]; exact hgnd2, hd3 ▸ hfr2, hd3 ▸ hk2, hm3.df.trans (hsv.2.2.trans h.df)⟩
    · rw [hm3.regs .rbx _ hbx3]
      show st2.data.regs.get64 .rbx = _
      rw [hsv.1 .rbx rfl, h.rbx, show cntOf m + 1 - (t + 1) = cntOf m - t by omega]
    · rw [hd3, wo, show offN m + (t + 1) = offN m + t + 1 by omega, BitVec.ofNat_add (offN m + t) 1]
      rfl
    · rw [hd3, wsp, h.spg, hc0, hc1]
      rfl
  · -- `Err`: the return.
    have htL : t = lenN m - offN m := by have := h.tL; omega
    obtain ⟨w0, w8, hfe⟩ := herr (by rw [hoff, hoN, hlen]; exact hge)
    rw [hout] at w0 w8 hfe
    have hm1 : Match EC (SC 1) st2.data := by
      have h0 : Match EC (init [72] [(.rsp, .ptr 0 8)]) st2.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
      refine h0.withKnownWords fun w hw => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact ⟨rfl, R m, 72, rfl, hmR.shift (by decide), w0⟩
    have hok1 := wC1_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok1
    obtain ⟨⟨⟨⟨⟨⟨hax3, hsp3⟩, hbx3⟩, h143⟩, h153⟩, hk3⟩, hmem3⟩ := hok1
    -- The error writes only the result and `next_scalar`'s pushes.
    have hkeep : ∀ a : BitVec 64, (∀ i < 8, ¬(InRange (R m + BitVec.ofNat 64 16) 16 (a + BitVec.ofNat 64 i) ∨
        InRange (NextScalar.Fr st1.data + BitVec.ofNat 64 8) 24 (a + BitVec.ofNat 64 i))) →
        word st2.data.dmem a = word st1.data.dmem a := fun a ha => hfe.word ha
    have hFr1 : NextScalar.Fr st1.data = G m + BitVec.ofNat 64 968 := by unfold NextScalar.Fr; rw [hF]
    refine walk_then hp wC1 hwf (by walk_ret) hpc hm1 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ (.inl ?_), trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf hmem3
    have hpc3' : st3.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval EC) := hpc3
    have hs336 : word st2.data.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (offN m + t) := by
      rw [hkeep _ fun i hi => by rw [hFr1, r_add, BitVec.add_assoc, ← BitVec.ofNat_add]; rintro (h | h) <;> revert h <;>
        range_omega]
      exact h.off
    have hsp2' : spongeOf st2.data.dmem (selfOf m) = spN m t := by
      rw [spongeOf_congr h.cnt fun i hi => hfe _ fun hh => by
        rw [hFr1, r_add, BitVec.add_assoc, ← BitVec.ofNat_add] at hh; revert hh; range_omega]
      exact h.spg
    refine ⟨by rw [hpc3', hlK 64 (by decide), hstk 64 (by decide) (by decide), hret]; rfl,
      (hm3.regs .rsp _ hsp3).trans ((eval_ptr rfl 72).trans (r72 m)), fun hc => absurd hc (by have := h.tk; omega),
      fun _ => ⟨?_, by rw [hd3, hs336, htL], by rw [hd3, hsp2', htL]⟩, by rw [hd3]; exact hgnd2, hd3 ▸ hfr2,
      fun r hr => ?_, hd3 ▸ hk2, hm3.df.trans (hsv.2.2.trans h.df)⟩
    · rw [hm3.regs .rax _ hax3, hlK 24 (by decide), show R m + BitVec.ofNat 64 24 = R m + BitVec.ofNat 64 16 +
        BitVec.ofNat 64 8 by rw [BitVec.add_assoc, ← BitVec.ofNat_add], w8]
      rfl
    · have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept3 := by cases r <;> simp_all [calleeSaved, kept3]
      rcases hcases with rfl | rfl | rfl | hmem
      · rw [hm3.regs .rbx _ hbx3, hlK 40 (by decide), hstk 40 (by decide) (by decide)]; exact h.sbx
      · rw [hm3.regs .r14 _ h143, hlK 48 (by decide), hstk 48 (by decide) (by decide)]; exact h.s14
      · rw [hm3.regs .r15 _ h153, hlK 56 (by decide), hstk 56 (by decide) (by decide)]; exact h.s15
      · exact (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hmem))).trans (hcs2 r hmem)

/-- **A turn**: the count done returns `Ok`; else `next_scalar` called, then `after`. -/
theorem turn {k : Nat} (hp : Placed code k) (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : SHead k m t st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ SHead k m (t + 1) st') st := by
  obtain ⟨hG, hR⟩ := g_nat hpre
  have s0 := hpre.sNw; have g0 := hpre.gNw; have sG := hpre.sG; have hsp0 := hpre.sp
  unfold NoWrap at s0 g0
  unfold Apart at sG
  have hmR : Mapped st.data.dmem (R m) 72 := by unfold R; exact (hpre.gMap.shift (by omega)).of_kept hH.kept
  have hnR : NoWrap (R m) 72 := by unfold R; exact hpre.gNw.shift (by omega) (by omega)
  let EL := Env.ofMachine st.data [(R m, 72)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec
  have hwf : EL.WF := Env.wf_of ⟨⟨hmR, hnR⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EL SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0'⟩, hbx0⟩, h140⟩, h150⟩, hk0⟩, hmem0⟩, hdi1⟩, hsi1⟩, hsp1⟩, hbx1⟩, h141⟩, h151⟩,
    hk1⟩, hww1⟩, hr1⟩ := hok
  have hlK : ∀ o, o + 8 ≤ 72 → (Sym.load 0 o 8).eval EL = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have hret : word st.data.dmem (R m + BitVec.ofNat 64 64) = word m.dmem (rspOf m) := by
    rw [keep hH.frame fun i hi => by rw [r_add]; unfold Fr; rintro (h | h | h) <;> revert h <;> range_omega, r64]
  have hcl : cntOf m - t < 2 ^ 64 := by
    have := (m.regs.get64 .rsi).isLt; simp only [Width.bits] at this; unfold cntOf; omega
  have hdec : BinOp.apply .sub .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (cntOf m - t) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.rbx]
    apply BitVec.eq_of_toNat_eq
    have := hH.tk
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt hcl]
    omega
  have hcond : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0)).eval EL = b →
      (b = true ↔ t = cntOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, show (Sym.bin .sub .W64 (.reg .rbx) (.lit 1)).eval EL = _ from hdec,
      show (Sym.lit 0).eval EL = BitVec.ofNat 64 0 from rfl, beq_iff_eq]
    constructor
    · intro h'
      have h2 := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at h2
      have := hH.tk
      omega
    · intro h'
      rw [h', Nat.sub_self]
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- The count done: `Ok`.
    have htk := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem0
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval EL) := hpc'
    refine ⟨by rw [hpc0, hlK 64 (by decide), hret]; rfl, (hm'.regs .rsp _ hsp0').trans ((eval_ptr rfl 72).trans (r72 m)),
      fun _ => ⟨(hm'.regs .rax _ hax0).trans rfl, by rw [hd, hH.off, htk], by rw [hd, hH.spg, htk]⟩,
      fun hc' => absurd hc' (by have := hH.tL; omega), by rw [hd]; exact hH.gnd, hd ▸ hH.frame, fun r hr => ?_,
      hd ▸ hH.kept, hm'.df.trans hH.df⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r ∈ kept3 := by cases r <;> simp_all [calleeSaved, kept3]
    rcases hcases with rfl | rfl | rfl | hmem
    · rw [hm'.regs .rbx _ hbx0, hlK 40 (by decide)]; exact hH.sbx
    · rw [hm'.regs .r14 _ h140, hlK 48 (by decide)]; exact hH.s14
    · rw [hm'.regs .r15 _ h150, hlK 56 (by decide)]; exact hH.s15
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hmem))).trans (hH.cs r hmem)
  · -- `next_scalar`.
    have htk : t ≠ cntOf m := fun h' => absurd ((hcond _ hc.1).mpr h') (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R m) 8) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hnR.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hstk : ∀ o, 8 ≤ o → o + 8 ≤ 72 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        word st.data.dmem (R m + BitVec.ofNat 64 o) := fun o h1 h2 => hf1.word fun i hi => by range_omega
    have hself : ∀ i < 344, st1.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
        st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hf1 _ (by unfold R; range_omega)
    have hw336 : word st1.data.dmem (selfOf m + BitVec.ofNat 64 336) =
        word st.data.dmem (selfOf m + BitVec.ofNat 64 336) := word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
    have hw320 : word st1.data.dmem (selfOf m + BitVec.ofNat 64 320) =
        word st.data.dmem (selfOf m + BitVec.ofNat 64 320) := word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
    have hw0 : word st1.data.dmem (selfOf m) = word st.data.dmem (selfOf m) := word_congr fun i hi => hself i (by omega)
    have hlen : (spongeOf st.data.dmem (selfOf m)).pending.length ≤ 4 := by
      rw [hH.spg]; exact absN_len (by rw [len_pending]; exact hpre.n4) t
    have hcnt : (word st.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending]; exact hlen
    have hA : AtCall m t st1 := by
      refine ⟨hH.tL, by have := hH.tk; omega, (hm1.regs .rdi _ hdi1).trans hH.r15,
        (hm1.regs .rsi _ hsi1).trans hH.r14, (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
        (hm1.regs .rbx _ hbx1).trans hdec, (hm1.regs .r14 _ h141).trans hH.r14, (hm1.regs .r15 _ h151).trans hH.r15,
        by rw [hstk 40 (by decide) (by decide)]; exact hH.sbx, by rw [hstk 48 (by decide) (by decide)]; exact hH.s14,
        by rw [hstk 56 (by decide) (by decide)]; exact hH.s15,
        fun r hr => (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 r hr))).trans (hH.cs r hr),
        by rw [hw336]; exact hH.off, by rw [spongeOf_congr hcnt fun i hi => hself i (by omega)]; exact hH.spg, by rw [hw320]; exact hcnt,
        by rw [hw0]; exact hH.gnd, (hH.frame.trans hf1).mono fun p hp => ?_, hH.kept.trans (hm1.kept hwf),
        hm1.df.trans hH.df⟩
      rcases hp with hp | hp
      · exact hp
      · unfold R at hp
        exact .inr (.inr (hp.widen (by omega) (hpre.gNw.mono (by omega)) (by decide)))
    exact call_leaf hpc1 hns (nsPre hpre hA) fun st2 hpc2 hsp2 hQ => after hp hpre hA hpc2 hsp2 hQ

/-- **The contract**: placed anywhere, `skip_scalars` reads and observes up to `count` stream scalars. -/
theorem spec {k : Nat} (hp : Placed code k) (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hG, hR⟩ := g_nat hpre
  have s0 := hpre.sNw; have g0 := hpre.gNw; have sG := hpre.sG; have hsp := hpre.sp
  unfold NoWrap at s0 g0
  unfold Apart at sG
  have hmR : Mapped m.dmem (R m) 72 := by unfold R; exact hpre.gMap.shift (by omega)
  have hnR : NoWrap (R m) 72 := by unfold R; exact hpre.gNw.shift (by omega) (by omega)
  let E := Env.ofMachine m [(R m, 72)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (r64 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp1, hbx1⟩, h141⟩, h151⟩, hk31⟩, hwbx⟩, hw14⟩, hw15⟩, hww1⟩, hr1⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R m + BitVec.ofNat 64 40) 24) :=
    hm1.sameOutside_range hwf hww1 (r := 0) (sz := 72) (lo := 40) (hi := 64) rfl (hnR.mono (by decide)) (by decide)
  have hw1 : ∀ o, o + 8 ≤ 72 → word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (by rw [hr1]; rfl) rfl ho
  have hself : ∀ i < 344, st1.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hf1 _ (by rw [r_add]; range_omega)
  have hw336 : word st1.data.dmem (selfOf m + BitVec.ofNat 64 336) = word m.dmem (selfOf m + BitVec.ofNat 64 336) :=
    word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
  have hw0 : word st1.data.dmem (selfOf m) = word m.dmem (selfOf m) := word_congr fun i hi => hself i (by omega)
  have hH : SHead k m 0 st1 := by
    refine ⟨hpc1, Nat.zero_le _, Nat.zero_le _, ?_, hm1.regs .r14 _ h141,
      (hm1.regs .r15 _ h151).trans (eval_ptr rfl 16), (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 8),
      by rw [hw1 40 (by decide), hwbx]; rfl, by rw [hw1 48 (by decide), hw14]; rfl, by rw [hw1 56 (by decide), hw15]; rfl,
      fun r hr => hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk31 r hr)), ?_, ?_, by rw [hw0]; exact hpre.ground,
      hf1.mono fun p h => ?_, hm1.kept hwf, hm1.df⟩
    · rw [hm1.regs .rbx _ hbx1, Nat.sub_zero]
      show BinOp.apply .add .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      unfold cntOf
      omega
    · rw [hw336, Nat.add_zero]
      exact BitVec.eq_of_toNat_eq (by unfold offN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    · rw [spongeOf_congr hpre.n4 fun i hi => hself i (by omega)]
      rfl
    · rw [r_add] at h
      exact .inr (.inr (h.widen (by omega) (hpre.gNw.mono (by omega)) (by decide)))
  exact Sym.loop (Q := Ret m) (fun n st => ∃ t, n = cntOf m + 1 - t ∧ SHead k m t st)
    (fun _ st ⟨t, hn, hH⟩ => Eventually.mono (turn hp hns hpre st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨cntOf m + 1 - (t + 1), by have := hH.tk; omega, t + 1, rfl, hH'⟩)
    ⟨0, rfl, hH⟩

end

end

end X86.Pilot.SkipScalars
