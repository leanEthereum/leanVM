module

public import X86.Pilot.PushKit
public import X86.Pilot.FsAbsorb
public import X86.Pilot.AddScalarWalks

/-!
# `ProverState::add_scalar`: the model, the contract, the points between calls

`add_scalar(&mut self, s)` (`crates/fiat_shamir_prover/src/transcript.rs`): `self.fs.observe(s)`, a call
`absorb(s, 1)` (the transcript's Fiat-Shamir state at `self`, `FsAbsorb`), then `s` pushed on the stream, a
`Vec<F128>` whose header is at `self + 232`. `self` in RDI, `s`'s limbs in RSI and RDX. The lanes after the call
are `FsAbsorb.laneAfter` at the call, whose tag is one (`laneA`, `nA` over the entry's registers).
-/

namespace X86.Pilot.AddScalar

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
open X86.Model.Keccak
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def c0Of (m : MachineData) : BitVec 64 := reg m .rsi
def c1Of (m : MachineData) : BitVec 64 := reg m .rdx
/-- The stream's header. -/
def vOf (m : MachineData) : BitVec 64 := selfOf m + BitVec.ofNat 64 232

/-- Lane `t` of the entry recorded, `[c0, c1, 0, 1]`. -/
def entA (m : MachineData) (t : Nat) : BitVec 64 := [c0Of m, c1Of m, 0, 1].getD t 0
/-- Lane `j` after `absorb(s, 1)` (`FsAbsorb.laneAfter` with tag one). -/
def laneA (m : MachineData) (j : Nat) : BitVec 64 :=
  if FsAbsorb.nOf m = 4 then
    (if j < 4 then entA m j else if j < 16 then 0 else (lane (keccakF1600 (FsAbsorb.stOf m)) j).toBitVec)
  else if 4 * FsAbsorb.nOf m ≤ j ∧ j < 4 * FsAbsorb.nOf m + 4 then entA m (j - 4 * FsAbsorb.nOf m)
  else word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j))
/-- The count after `absorb`. -/
def nA (m : MachineData) : Nat := FsAbsorb.nAfter m

/-- **`absorb`'s result at the call** in terms of the entry: same `self`, limbs and bytes of `self`, tag one. -/
theorem laneAfter_eq {m m1 : MachineData} (hs : reg m1 .rdi = reg m .rdi) (h0 : reg m1 .rsi = reg m .rsi)
    (h1 : reg m1 .rdx = reg m .rdx) (ht : reg m1 .rcx = 1)
    (hb : ∀ i < 232, m1.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i)) :
    (∀ j < 25, FsAbsorb.laneAfter m1 j = laneA m j) ∧ FsAbsorb.nAfter m1 = nA m := by
  have hself : FsAbsorb.selfOf m1 = selfOf m := hs
  have hw : ∀ o, o + 8 ≤ 232 →
      word m1.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hb (o + i) (by omega)
  have hn : FsAbsorb.nOf m1 = FsAbsorb.nOf m := by
    unfold FsAbsorb.nOf
    rw [hself, hw 224 (by decide)]
    rfl
  have hst : FsAbsorb.stOf m1 = FsAbsorb.stOf m := by
    unfold FsAbsorb.stOf KeccakF.lanesAt
    rw [hself]
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    show word m1.dmem (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j.val)) =
      word m.dmem (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j.val))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hw (24 + 8 * j.val) (by have := j.isLt; omega)
  have he : ∀ t, FsAbsorb.entryW m1 t = entA m t := fun t => by
    simp only [FsAbsorb.entryW, entA, FsAbsorb.c0Of, FsAbsorb.c1Of, FsAbsorb.tagOf, c0Of, c1Of, reg] at h0 h1 ht ⊢
    rw [h0, h1, ht]
  refine ⟨fun j hj => ?_, ?_⟩
  · unfold FsAbsorb.laneAfter laneA
    simp only [hn, hst, he, hself, hw _ (show 24 + 8 * j + 8 ≤ 232 by omega)]
  · unfold nA FsAbsorb.nAfter
    rw [hn]


section
variable [AllocModel] [XHostV]

def lenM (m : MachineData) : Nat := lenAt m.dmem (vOf m)
def capM (m : MachineData) : Nat := capAt m.dmem (vOf m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (vOf m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (vOf m) 16
/-- The stream's elements at the entry. -/
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrM m) 2 (lenM m)

/-- The frame: 48 bytes below the return address, then it. -/
def B (m : MachineData) : BitVec 64 := R 48 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r14), (40, reg m .r15), (48, word m.dmem (rspOf m))]

/-- The precondition: the stack `absorb` and `grow_one` need below the frame (`Stk 384`), aligned as at a call; no
challenge held and at most five scalars pending; `self`'s 256 bytes (the Fiat-Shamir state, then the stream's header)
data memory, not wrapping, apart from the registry and the stack; the stream a vector of 16-byte elements whose block
is apart from the stack and the state; the round constants, apart from `self` and the stack; a full stream's new
capacity valid. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 384 m
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n5 : FsAbsorb.nOf m ≤ 5
  sM : Mapped m.dmem (selfOf m) 256
  sN : NoWrap (selfOf m) 256
  sG : Apart (selfOf m) 256 base size
  sW : Apart (selfOf m) 256 (W 384 m) (stack + 392)
  vec : VecAt m.dmem (vOf m) 16
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W 384 m) (stack + 392)
  bS : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 232
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 232
  rcW : Apart (tbl rcL) 192 (W 384 m) (stack + 392)
  fit : lenM m = capM m → ncap 16 (capM m) * 16 ≤ 2 ^ 63 - 8

/-- The frame of the contract: the state and the header, the old and new blocks, the registry, the stack below the
return address. -/
def Fr (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (selfOf m + BitVec.ofNat 64 24) 232 q ∨ InRange (ptrM m) (blkM m) q ∨
    InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 16) q ∨ InRange base size q ∨ InRange (W 384 m) (stack + 384) q

/-- The postcondition: the state's lanes and count as `absorb(s, 1)` leaves them; the stream still a vector, its
elements the entry's with `s` pushed, its block reallocated (`Realloc`); every byte outside `Fr` as it was; the
callee-saved registers kept, every data byte outside the old block still data memory. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = laneA m j) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 224) = BitVec.ofNat 64 (nA m) ∧
    VecAt m'.dmem (vOf m) 16 ∧
    elems m'.dmem (ptrAt m'.dmem (vOf m)) 2 (lenAt m'.dmem (vOf m)) = xsOf m ++ [[c0Of m, c1Of m]] ∧
    Realloc m.dmem m'.dmem (ptrM m) (blkM m) (ptrAt m'.dmem (vOf m)) (capAt m'.dmem (vOf m) * 16) ∧
    SameOutside m.dmem m'.dmem (Fr m m'.dmem) ∧ SavedOut m m' (InRange (ptrM m) (blkM m))

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- Back from `absorb`. -/
structure Hd (m : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = selfOf m
  r14 : reg st.data .r14 = c1Of m
  r15 : reg st.data .r15 = c0Of m
  rbp : reg st.data .rbp = reg m .rbp
  r13 : reg st.data .r13 = reg m .r13
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem
    (fun q => InRange (selfOf m + BitVec.ofNat 64 24) 208 q ∨ InRange (W 384 m) (stack + 384) q)
  lanes : ∀ j < 25, word st.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = laneA m j
  cnt : word st.data.dmem (selfOf m + BitVec.ofNat 64 224) = BitVec.ofNat 64 (nA m)

/-- At the store: the stream not full, its elements the entry's. -/
structure St (m : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = selfOf m
  r14 : reg st.data .r14 = c1Of m
  r15 : reg st.data .r15 = c0Of m
  rbp : reg st.data .rbp = reg m .rbp
  r13 : reg st.data .r13 = reg m .r13
  r12 : reg st.data .r12 = BitVec.ofNat 64 (lenM m)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  vec : VecAt st.data.dmem (vOf m) 16
  len : lenAt st.data.dmem (vOf m) = lenM m
  lt : lenM m < capAt st.data.dmem (vOf m)
  xs : elems st.data.dmem (ptrAt st.data.dmem (vOf m)) 2 (lenM m) = xsOf m
  rel : Realloc m.dmem st.data.dmem (ptrM m) (blkM m) (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 16)
  bS : Apart (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 16) (selfOf m) 232
  bW : Apart (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 16) (W 384 m) (stack + 392)
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  ko : KeptOut m.dmem st.data.dmem (InRange (ptrM m) (blkM m))
  lanes : ∀ j < 25, word st.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) = laneA m j
  cnt : word st.data.dmem (selfOf m + BitVec.ofNat 64 224) = BitVec.ofNat 64 (nA m)
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (selfOf m + BitVec.ofNat 64 24) 208 q ∨
    InRange (vOf m) 16 q ∨ InRange (ptrM m) (blkM m) q ∨
    InRange (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 16) q ∨ InRange base size q ∨
    InRange (W 384 m) (stack + 384) q)

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 48
  hW : (W 384 m).toNat = (rspOf m).toNat - (stack + 384)
  h0 : stack + 384 ≤ (rspOf m).toNat
  w0 : (W 384 m).toNat + (stack + 392) ≤ 2 ^ 64
  sN : (selfOf m).toNat + 256 ≤ 2 ^ 64
  sW : (selfOf m).toNat + 256 ≤ (W 384 m).toNat ∨ (W 384 m).toNat + (stack + 392) ≤ (selfOf m).toNat
  wG : (W 384 m).toNat + (stack + 392) ≤ base.toNat ∨ base.toNat + size ≤ (W 384 m).toNat
  sG : (selfOf m).toNat + 256 ≤ base.toNat ∨ base.toNat + size ≤ (selfOf m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  hv : (vOf m).toNat = (selfOf m).toNat + 232

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  obtain ⟨hW, -⟩ := hpre.stk.nat
  have h0 := hpre.stk.sp
  have hR : (B m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have w0 := hpre.stk.wNw
  have s0 := hpre.sN
  have sW := hpre.sW
  have wG := hpre.stk.wG
  have sG := hpre.sG
  unfold NoWrap at w0 s0
  unfold Apart at sW wG sG
  refine ⟨hR, hW, h0, w0, s0, sW, wG, sG, base_nw, ?_⟩
  unfold vOf
  rw [toNat_add_ofNat _ _ (by omega)]

theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (B m) 56 ∧ NoWrap (B m) 56 := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by omega) (by omega)

theorem hdr_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (vOf m) 24 ∧ NoWrap (vOf m) 24 := by
  obtain ⟨-, -, -, -, s0, -, -, -, -, hv⟩ := geo hpre
  exact part_ok hpre.sM hpre.sN (Kept.refl _) (by omega) (by omega)

end

end

end X86.Pilot.AddScalar
