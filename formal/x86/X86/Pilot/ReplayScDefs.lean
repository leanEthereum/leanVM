module

public import X86.Pilot.PushLoopKit
public import X86.Pilot.SkipScalars
public import X86.Pilot.SpongeModel
public import X86.Pilot.ReplayScWalks
public import X86.Cfg.Tac2

/-!
# `transcript::replay_sumcheck`: the model, the contract

`replay_sumcheck(transcript, count, rounds, eq_factor, challenges)` (`crates/verifier/src/transcript.rs`): for each
round, `skip_scalars(count - 1)` (its error returned), then a challenge sampled and pushed on `challenges` when it is
some. The transcript at RDI, the count in RSI, the rounds in RDX, the option's vector header in RCX (zero for none).
The binary has no `grind_check`: the link-time optimizer found `grinding_bits` zero at every caller (a precondition the
Rust does not state, so `eq_factor` is gone too); the count is at least one (`count - 1` does not wrap).

The model (`runRS`): the sponge, the stream offset, the challenges and an error flag; a round reads `count - 1`
scalars from the offset (`SkipScalars.absN`) and samples, or, past the stream's end, reads what is left and stops
with the error (`skip_scalars`' `StreamExhausted`, RAX 2).

The frame is `B m`, 72 bytes up to the return address's end (the call slot, the transcript's spill, the pushes);
`Stk 1128` is the stack below it: `skip_scalars`' 1072 bytes, `grow_one`'s window.
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.SkipScalars (absN elemAt)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def cntOf (m : MachineData) : Nat := (reg m .rsi).toNat
def rndOf (m : MachineData) : Nat := (reg m .rdx).toNat
def vOf (m : MachineData) : BitVec 64 := reg m .rcx
/-- `count - 1`. -/
def c1Of (m : MachineData) : Nat := cntOf m - 1
def prOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 328)
def offN (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 336)).toNat
def lenN (m : MachineData) : Nat := (word m.dmem (prOf m + BitVec.ofNat 64 16)).toNat
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (prOf m + BitVec.ofNat 64 8)

/-- The replay's state: the sponge, the stream offset, the challenges (each as its two limbs), the error. -/
structure RS where
  s : Sponge
  off : Nat
  chs : List (List (BitVec 64))
  err : Bool

/-- A round over the stream's scalars at `b` (length `L`), `c` scalars each. -/
def stepRS (d : DataMem) (b : BitVec 64) (L c : Nat) (r : RS) : RS :=
  if r.err then r
  else if c ≤ L - r.off then
    ⟨(sample (absN d b r.s r.off c)).1, r.off + c,
      r.chs ++ [[(sample (absN d b r.s r.off c)).2.1, (sample (absN d b r.s r.off c)).2.2]], false⟩
  else ⟨absN d b r.s r.off (L - r.off), r.off + (L - r.off), r.chs, true⟩

/-- The state after `t` rounds from the entry's. -/
def runRS (m : MachineData) : Nat → RS
  | 0 => ⟨spongeOf m.dmem (selfOf m), offN m, [], false⟩
  | t + 1 => stepRS m.dmem (baseOf m) (lenN m) (c1Of m) (runRS m t)

theorem run_ok {m : MachineData} {t : Nat} (he : (runRS m t).err = false)
    (hc : c1Of m ≤ lenN m - (runRS m t).off) :
    runRS m (t + 1) = ⟨(sample (absN m.dmem (baseOf m) (runRS m t).s (runRS m t).off (c1Of m))).1,
      (runRS m t).off + c1Of m, (runRS m t).chs ++
        [[(sample (absN m.dmem (baseOf m) (runRS m t).s (runRS m t).off (c1Of m))).2.1,
          (sample (absN m.dmem (baseOf m) (runRS m t).s (runRS m t).off (c1Of m))).2.2]], false⟩ := by
  show stepRS _ _ _ _ _ = _
  unfold stepRS
  simp only [he, Bool.false_eq_true, ↓reduceIte, hc]

theorem run_fail {m : MachineData} {t : Nat} (he : (runRS m t).err = false)
    (hc : ¬c1Of m ≤ lenN m - (runRS m t).off) :
    runRS m (t + 1) = ⟨absN m.dmem (baseOf m) (runRS m t).s (runRS m t).off (lenN m - (runRS m t).off),
      (runRS m t).off + (lenN m - (runRS m t).off), (runRS m t).chs, true⟩ := by
  show stepRS _ _ _ _ _ = _
  unfold stepRS
  simp only [he, Bool.false_eq_true, ↓reduceIte, hc]

/-- An error stops the replay. -/
theorem run_stop {m : MachineData} {t : Nat} (he : (runRS m t).err = true) : ∀ k, runRS m (t + k) = runRS m t
  | 0 => rfl
  | k + 1 => by
    show stepRS _ _ _ _ (runRS m (t + k)) = _
    rw [run_stop he k]
    unfold stepRS
    simp only [he, ↓reduceIte]

theorem run_pend {m : MachineData} (h : (spongeOf m.dmem (selfOf m)).pending.length ≤ 4) :
    ∀ t, (runRS m t).s.pending.length ≤ 4
  | 0 => h
  | t + 1 => by
    show (stepRS _ _ _ _ _).s.pending.length ≤ 4
    unfold stepRS
    split
    · exact run_pend h t
    · split
      · exact Nat.le_trans (sample_len _) (SkipScalars.absN_len (run_pend h t) _)
      · exact SkipScalars.absN_len (run_pend h t) _

theorem run_len {m : MachineData} : ∀ t, (runRS m t).err = false → (runRS m t).chs.length = t
  | 0, _ => rfl
  | t + 1, h => by
    have he : (runRS m t).err = false := by
      cases h' : (runRS m t).err with
      | false => rfl
      | true => rw [run_stop h' 1] at h; rw [h'] at h; exact h
    by_cases hc : c1Of m ≤ lenN m - (runRS m t).off
    · rw [run_ok he hc, List.length_append, run_len t he]
      rfl
    · rw [run_fail he hc] at h
      exact Bool.noConfusion h

section
variable [AllocModel]

def lenM (m : MachineData) : Nat := lenAt m.dmem (vOf m)
def capM (m : MachineData) : Nat := capAt m.dmem (vOf m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (vOf m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (vOf m) 16
/-- The challenges at the entry. -/
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrM m) 2 (lenM m)

/-- The frame: the call slot, the spill, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 64 m
def W (m : MachineData) : BitVec 64 := MallocKit.W 1128 m

/-- The caller's words: the spill, the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, selfOf m), (16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15),
    (56, reg m .rbp), (64, word m.dmem (rspOf m))]

section
variable [XHostV]

/-- The precondition: the stack below the frame (`Stk 1128`), aligned as at a call; the count at least one; no
challenge held, at most four scalars pending; the transcript's 344 bytes, its proof record and the stream's scalars
data memory, not wrapping, apart from each other, the registry and the stack; `keccak_f`'s tables, apart from the
transcript, the registry and the stack; for some `challenges`, a vector of 16-byte elements whose header and block are
apart from all of these and room for `rounds` more pushes. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 1128 m
  al : (rspOf m).toNat % 16 = 8
  c1 : 1 ≤ cntOf m
  ground : word m.dmem (selfOf m) = 0
  n4 : (word m.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4
  sM : Mapped m.dmem (selfOf m) 344
  sN : NoWrap (selfOf m) 344
  sW : Apart (selfOf m) 344 (W m) (stack + 1136)
  sG : Apart (selfOf m) 344 base size
  pM : Mapped m.dmem (prOf m) 24
  pN : NoWrap (prOf m) 24
  pS : Apart (prOf m) 24 (selfOf m) 344
  pW : Apart (prOf m) 24 (W m) (stack + 1136)
  pG : Apart (prOf m) 24 base size
  eM : ∀ i < lenN m, Mapped m.dmem (elemAt (baseOf m) i) 16
  eN : ∀ i < lenN m, NoWrap (elemAt (baseOf m) i) 16
  eS : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (selfOf m) 344
  eW : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (W m) (stack + 1136)
  eP : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 (prOf m) 24
  eG : ∀ i < lenN m, Apart (elemAt (baseOf m) i) 16 base size
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcW : Apart (tbl rcL) 192 (W m) (stack + 1136)
  rcS : Apart (tbl rcL) 192 (selfOf m) 344
  rcG : Apart (tbl rcL) 192 base size
  rhoAt : BytesAt m.dmem (tbl rhoL) rhoBytes
  rhoNw : NoWrap (tbl rhoL) 100
  rhoW : Apart (tbl rhoL) 100 (W m) (stack + 1136)
  rhoS : Apart (tbl rhoL) 100 (selfOf m) 344
  rhoG : Apart (tbl rhoL) 100 base size
  piAt : BytesAt m.dmem (tbl piL) piBytes
  piNw : NoWrap (tbl piL) 200
  piW : Apart (tbl piL) 200 (W m) (stack + 1136)
  piS : Apart (tbl piL) 200 (selfOf m) 344
  piG : Apart (tbl piL) 200 base size
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  vM : vOf m ≠ 0 → Mapped m.dmem (vOf m) 24
  vN : vOf m ≠ 0 → NoWrap (vOf m) 24
  vG : vOf m ≠ 0 → Apart (vOf m) 24 base size
  vW : vOf m ≠ 0 → Apart (vOf m) 24 (W m) (stack + 1136)
  vS : vOf m ≠ 0 → Apart (vOf m) 24 (selfOf m) 344
  vP : vOf m ≠ 0 → Apart (vOf m) 24 (prOf m) 24
  vE : vOf m ≠ 0 → ∀ i < lenN m, Apart (vOf m) 24 (elemAt (baseOf m) i) 16
  vRc : vOf m ≠ 0 → Apart (vOf m) 24 (tbl rcL) 192
  vRho : vOf m ≠ 0 → Apart (vOf m) 24 (tbl rhoL) 100
  vPi : vOf m ≠ 0 → Apart (vOf m) 24 (tbl piL) 200
  vec : vOf m ≠ 0 → VecAt m.dmem (vOf m) 16
  bW : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W m) (stack + 1136)
  bS : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 344
  bP : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (prOf m) 24
  bE : vOf m ≠ 0 → capM m ≠ 0 → ∀ i < lenN m, Apart (ptrM m) (capM m * 16) (elemAt (baseOf m) i) 16
  bRc : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (tbl rcL) 192
  bRho : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (tbl rhoL) 100
  bPi : vOf m ≠ 0 → capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (tbl piL) 200
  fit : vOf m ≠ 0 → 32 * (lenM m + rndOf m) + 64 ≤ 2 ^ 63 - 8

end

/-- What every point may have written: the sponge, the offset, the registry, the stack; for some `challenges`, the
header. -/
def Y (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 328 q ∨ InRange (selfOf m + BitVec.ofNat 64 336) 8 q ∨ InRange base size q ∨
    InRange (W m) (stack + 1128) q ∨ (vOf m ≠ 0 ∧ InRange (vOf m) 24 q)

/-- The entry's block. -/
def obR (m : MachineData) (q : BitVec 64) : Prop := vOf m ≠ 0 ∧ InRange (ptrM m) (blkM m) q
/-- The current block. -/
def cuR (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  vOf m ≠ 0 ∧ InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 16) q

/-- The frame of the contract. -/
def Fr (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop := Y m q ∨ obR m q ∨ cuR m d q

/-- The postcondition: with `r` the state after `rounds` rounds, RAX `2` for an error, else `-1`; the sponge and the
offset `r`'s, no challenge held; for some `challenges`, still a vector (`VecRel` against the entry), its elements the
entry's with `r`'s challenges pushed; every byte outside `Fr` as it was; the callee-saved registers kept, every data
byte outside the entry's block still data memory. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = (if (runRS m (rndOf m)).err then 2#64 else 18446744073709551615#64) ∧
    spongeOf m'.dmem (selfOf m) = (runRS m (rndOf m)).s ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (runRS m (rndOf m)).off ∧
    word m'.dmem (selfOf m) = 0 ∧
    (vOf m ≠ 0 → VecRel m.dmem m'.dmem (vOf m) 16 (ptrM m) (blkM m) ∧
      elems m'.dmem (ptrAt m'.dmem (vOf m)) 2 (lenAt m'.dmem (vOf m)) = xsOf m ++ (runRS m (rndOf m)).chs) ∧
    SameOutside m.dmem m'.dmem (Fr m m'.dmem) ∧ SavedOut m m' (obR m)

def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Pilot.ReplaySc
