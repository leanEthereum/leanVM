module

public import X86.Pilot.MapErrWalks
public import X86.Pilot.DropKit
public import X86.Pilot.MallocKit
public import X86.Cfg.Tac2

/-!
# `Result::map_err` into `AggregateError::ProvingFailed`: the model, the contract, the points

`map_err(self, f)` on a `Result<(Proof, Stats), ProveError>` (120 bytes at RSI, moved) into RDI: `Ok` is copied;
`Err(e)` drops `e` and writes `Err(AggregateError::ProvingFailed)` (the niche word `-1`, then the variant `3`).
Dropping `e` frees what its variant owns, as the binary decides it from the niche-encoded tags (`ptrs`): an
`UnconstrainedReads` vector (tag 2), or for `Execution` (the dataful variant, tag 1) the function name's buffer and,
for fault 5, the buffer its own niche selects. Each such pointer is a live block (`blks`), freed by `free`.

The frame is `R 112 m` (120 bytes up to the return address's end; the error's words copied to 8..96 at the same
offsets as in the source), `free`'s window below it (`Stk 112`). The points: `Pt m L d` at directive 37 or 68 with the
blocks `L` freed, `Cl m L b d` at a call of `free` on the block `b`.
-/

namespace X86.Pilot.MapErr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DropKit X86.Pilot.MapErrWalks

@[expose] public section

def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The source's word at `o`. -/
def eAt (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (srcOf m + BitVec.ofNat 64 o)
/-- The source's four bytes at `o`. -/
def e4At (m : MachineData) (o : Nat) : BitVec 64 := wordN m.dmem (srcOf m + BitVec.ofNat 64 o) 4

/-- `cmp` of `x` with the constant `c` at width `w`. -/
def eqW (w : Width) (x : BitVec 64) (c : Nat) : Bool := CmpOp.apply .eq w x (BitVec.ofNat 64 c)

/-- `ProveError`'s variant from its niche word: the top bit flipped if set, else `1` (`Execution`). -/
def tagE (x : BitVec 64) : BitVec 64 :=
  if (low .W64 (BinOp.apply .and .W64 x x)).msb then BinOp.apply .xor .W64 x (BitVec.ofNat 64 9223372036854775808)
  else BitVec.ofNat 64 1

/-- The fault's inner variant from its niche word: the top bit flipped if set, else `2`. -/
def tagF (x : BitVec 64) : BitVec 64 :=
  if (low .W64 (BinOp.apply .and .W64 x x)).msb then BinOp.apply .xor .W64 (BitVec.ofNat 64 9223372036854775808) x
  else BitVec.ofNat 64 2

/-- The result is an error: the niche word `-1`. -/
def isErr (m : MachineData) : Bool := eqW .W64 (eAt m 0) 18446744073709551615

/-- `Execution`'s function name: its buffer if the capacity is nonzero. -/
def headP (m : MachineData) : List (BitVec 64) :=
  if eqW .W64 (BinOp.apply .and .W64 (eAt m 8) (eAt m 8)) 0 then [] else [eAt m 16]

/-- Fault 5's buffer, by its niche: capacity at 40 and pointer at 48 for tag 2, else capacity at 48 and pointer at
56. -/
def innerP (m : MachineData) : List (BitVec 64) :=
  if eqW .W32 (e4At m 32) 5 then
    if eqW .W64 (tagF (eAt m 40)) 2 then (if eqW .W64 (eAt m 40) 0 then [] else [eAt m 48])
    else (if eqW .W64 (eAt m 48) 0 then [] else [eAt m 56])
  else []

/-- The pointers dropping the error frees. -/
def ptrs (m : MachineData) : List (BitVec 64) :=
  if isErr m then
    if eqW .W64 (tagE (eAt m 8)) 2 then (if eqW .W64 (eAt m 16) 0 then [] else [eAt m 24])
    else if eqW .W64 (tagE (eAt m 8)) 1 then headP m ++ innerP m
    else []
  else []

section
variable [AllocModel]

/-- A pointer with its live block's size. -/
def blk (m : MachineData) (p : BitVec 64) : BitVec 64 × Nat := (p, (live m.dmem p).getD 0)

/-- The blocks freed. -/
def blks (m : MachineData) : List (BitVec 64 × Nat) := (ptrs m).map (blk m)

def R (m : MachineData) : BitVec 64 := MallocKit.R 112 m
def W (m : MachineData) : BitVec 64 := MallocKit.W 112 m

/-- The precondition: the frame and `free`'s window (`Stk 112`); the source and the destination, 120 bytes each,
data memory, not wrapping, apart from each other, the registry and the stack; each block freed nonnull, live, data
memory, not wrapping, apart from the registry, the stack and the destination, the blocks apart. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 112 m
  oM : Mapped m.dmem (outOf m) 120
  oN : NoWrap (outOf m) 120
  oG : Apart (outOf m) 120 base size
  oW : Apart (outOf m) 120 (W m) (stack + 120)
  sM : Mapped m.dmem (srcOf m) 120
  sN : NoWrap (srcOf m) 120
  sG : Apart (srcOf m) 120 base size
  sW : Apart (srcOf m) 120 (W m) (stack + 120)
  os : Apart (outOf m) 120 (srcOf m) 120
  own : ∀ b ∈ blks m, b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
    Apart b.1 b.2 base size ∧ Apart b.1 b.2 (W m) (stack + 120) ∧ Apart b.1 b.2 (outOf m) 120
  dis : (blks m).Pairwise fun a b => a.1 ≠ b.1 ∧ Apart a.1 a.2 b.1 b.2

/-- The postcondition: `Ok` copied byte for byte, or `Err(ProvingFailed)` written; the blocks freed, every other
registry entry kept; every byte outside the blocks, the registry, the stack and the destination as it was; the
callee-saved registers kept, every data byte outside the blocks still data memory. -/
def Post (m m' : MachineData) : Prop :=
  (isErr m = false → ∀ i < 120,
      m'.dmem.get? (outOf m + BitVec.ofNat 64 i) = m.dmem.get? (srcOf m + BitVec.ofNat 64 i)) ∧
    (isErr m = true → word m'.dmem (outOf m) = BitVec.ofNat 64 18446744073709551615 ∧
      word m'.dmem (outOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 3) ∧
    (∀ b ∈ blks m, (∀ i < b.2, m'.dmem.get? (b.1 + BitVec.ofNat 64 i) = none) ∧ live m'.dmem b.1 = none) ∧
    (∀ q, (∀ b ∈ blks m, q ≠ b.1) → live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun q => (∃ b ∈ blks m, InRange b.1 b.2 q) ∨ InRange base size q ∨
      InRange (W m) (stack + 112) q ∨ InRange (outOf m) 120 q) ∧
    SavedOut m m' (fun q => ∃ b ∈ blks m, InRange b.1 b.2 q)

def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What a point keeps of the entry: the destination in RBX, the callee-saved registers, the pushed RBX and the
return address, the error's copy, the blocks `L` freed (`Eff`) and a prefix of `blks`. -/
structure Keep (m : MachineData) (L : List (BitVec 64 × Nat)) (d : MachineData) : Prop where
  rbx : reg d .rbx = outOf m
  rbp : reg d .rbp = reg m .rbp
  r12 : reg d .r12 = reg m .r12
  r13 : reg d .r13 = reg m .r13
  r14 : reg d .r14 = reg m .r14
  r15 : reg d .r15 = reg m .r15
  push : word d.dmem (R m + BitVec.ofNat 64 104) = reg m .rbx
  ret : word d.dmem (R m + BitVec.ofNat 64 112) = word m.dmem (rspOf m)
  loc : ∀ i < 88, d.dmem.get? (R m + BitVec.ofNat 64 (8 + i)) = m.dmem.get? (srcOf m + BitVec.ofNat 64 (8 + i))
  eff : Eff m d L (W m) (stack + 112)

/-- At directive 37 or 68: RSP above the call slot. -/
structure Pt (m : MachineData) (L : List (BitVec 64 × Nat)) (d : MachineData) : Prop where
  rsp : rspOf d = R m + BitVec.ofNat 64 8
  keep : Keep m L d
  pfx : ∃ r, blks m = L ++ r

/-- At a call of `free` on `b`, the next block. -/
structure Cl (m : MachineData) (L : List (BitVec 64 × Nat)) (b : BitVec 64 × Nat) (d : MachineData) : Prop where
  rsp : rspOf d = R m
  rdi : reg d .rdi = b.1
  keep : Keep m L d
  pfx : ∃ r, blks m = L ++ b :: r

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hR : (R m).toNat = (rspOf m).toNat - 112
  hW : (W m).toNat = (rspOf m).toNat - (stack + 112)
  h0 : stack + 112 ≤ (rspOf m).toNat
  w0 : (W m).toNat + (stack + 120) ≤ 2 ^ 64
  oN : (outOf m).toNat + 120 ≤ 2 ^ 64
  sN : (srcOf m).toNat + 120 ≤ 2 ^ 64
  oW : (outOf m).toNat + 120 ≤ (W m).toNat ∨ (W m).toNat + (stack + 120) ≤ (outOf m).toNat
  sW : (srcOf m).toNat + 120 ≤ (W m).toNat ∨ (W m).toNat + (stack + 120) ≤ (srcOf m).toNat
  os : (outOf m).toNat + 120 ≤ (srcOf m).toNat ∨ (srcOf m).toNat + 120 ≤ (outOf m).toNat
  oG : (outOf m).toNat + 120 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat
  wG : (W m).toNat + (stack + 120) ≤ base.toNat ∨ base.toNat + size ≤ (W m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hW : (W m).toNat = (rspOf m).toNat - (stack + 112) := hpre.stk.nat.1
  have hR : (R m).toNat = (rspOf m).toNat - 112 := hpre.stk.nat.2
  have h0 := hpre.stk.sp
  have w0 : NoWrap (W m) (stack + 112 + 8) := hpre.stk.wNw
  have o0 := hpre.oN
  have s0 := hpre.sN
  have oW := hpre.oW
  have sW := hpre.sW
  have os := hpre.os
  have oG := hpre.oG
  have wG : Apart (W m) (stack + 112 + 8) base size := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 o0 s0 b0
  unfold Apart at oW sW os oG wG
  exact ⟨hR, hW, h0, by omega_only [w0], o0, s0, oW, sW, os, oG, by omega_only [wG], b0⟩

theorem R_eq (m : MachineData) : R m = W m + BitVec.ofNat 64 stack := r_eq 112 m

omit [AllocModel] in
theorem R_ret (m : MachineData) : R m + BitVec.ofNat 64 112 = rspOf m := r_add 112 m

omit [AllocModel] in
theorem R_ret8 (m : MachineData) : R m + BitVec.ofNat 64 120 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 120 = BitVec.ofNat 64 112 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, R_ret]

/-- The frame and the return address: mapped, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (R m) 120 ∧ NoWrap (R m) 120 :=
  hpre.stk.frame

/-- A byte of the frame lies in the stack window. -/
theorem frame_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (R m) 112 q) :
    InRange (W m) (stack + 112) q := by
  obtain ⟨hR, hW, h0, w0, -, -, -, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hR, hW, h0, w0, h, this]

/-- A block of `blks` is clear of the registry and the stack window. -/
theorem clear_of {m : MachineData} (hpre : Pre m) {b : BitVec 64 × Nat} (hb : b ∈ blks m) :
    Clear b (W m) (stack + 112) := by
  obtain ⟨-, -, -, h4, h5, h6, -⟩ := hpre.own b hb
  exact ⟨h4, h5, h6.mono (Nat.le_refl _) (by omega)⟩

/-- **A walk within the stack window** keeps an effect. -/
theorem Eff.walk {m d d' : MachineData} {L : List (BitVec 64 × Nat)} {WB : BitVec 64} {WN : Nat}
    (h : Eff m d L WB WN) (hc : ∀ b ∈ L, Clear b WB WN) (hw : NoWrap WB WN) (hg : Apart WB WN base size)
    (hs : SameOutside d.dmem d'.dmem (InRange WB WN)) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    Eff m d' L WB WN := by
  obtain ⟨f1, l1, s1, k1, d1⟩ := h
  have hl : ∀ q, live d'.dmem q = live d.dmem q := fun q => by
    rw [live_congr fun i hi => hs _ fun h => notIn_of_apart hg.symm base_nw hw hi h]
  refine ⟨fun b hb => ⟨fun i hi => ?_, by rw [hl]; exact (f1 b hb).2⟩, fun q hq => by rw [hl]; exact l1 q hq,
    (s1.trans hs).mono fun q h => h.elim id fun h => .inr (.inr h), fun q hq hm => hk q (k1 q hq hm),
    hdf.trans d1⟩
  obtain ⟨hn, -, hW⟩ := hc b hb
  rw [hs _ (notIn_of_apart hW hn hw hi)]
  exact (f1 b hb).1 i hi

end

end

end X86.Pilot.MapErr
