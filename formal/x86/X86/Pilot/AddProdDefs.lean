module

public import X86.Pilot.AddTermDefs
public import X86.Pilot.AddProdWalks

/-!
# `constraints::Form::add_product`: the model, the contract, the points

`add_product(&mut self, a, b, q)` (`crates/stable_prover/lean_vm_core/src/constraints.rs`): with `(a, b)` ordered as
`(min, max)`, the first group whose key is `a` (`gOf`), else a new group `(a, [])` pushed; then `add_term(group, b, q)`
on that group's terms (`AddTerm.addTerm`). `self` in RDI, `a` in RSI, `b` in RDX, `q`'s words in RCX and R8. The
groups are `self.groups: Vec<(usize, Lin)>` (header at `self + 24`, 32-byte elements: the key, then the terms'
header), each group's terms a `Vec<(usize, F128)>`.

The points: the scan's head (`Hd`, `Pt` with the groups passed), the store's point (`St`), the tail jump (`Tj`: the
group found, `MF`, or pushed, `MP`).
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit

@[expose] public section

/-- The first element whose first word is `c`, else the number of elements. -/
def firstKey (c : BitVec 64) : List (List (BitVec 64)) → Nat
  | [] => 0
  | x :: xs => if x.head? = some c then 0 else firstKey c xs + 1

theorem firstKey_none {c : BitVec 64} : ∀ {xs : List (List (BitVec 64))}, (∀ x ∈ xs, x.head? ≠ some c) →
    firstKey c xs = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have h0 : x.head? ≠ some c := h x (by simp)
    simp only [firstKey, h0, ↓reduceIte, firstKey_none fun y hy => h y (List.mem_cons_of_mem _ hy),
      List.length_cons]

theorem firstKey_at {c : BitVec 64} : ∀ {xs : List (List (BitVec 64))} {j : Nat}, j < xs.length →
    (∀ t < j, (xs.getD t []).head? ≠ some c) → (xs.getD j []).head? = some c → firstKey c xs = j
  | [], _, hj, _, _ => absurd hj (by simp)
  | x :: xs, 0, _, _, hc => by
    simp only [List.getD_cons_zero] at hc
    simp only [firstKey, hc, ↓reduceIte]
  | x :: xs, j + 1, hj, hb, hc => by
    simp only [List.getD_cons_succ] at hc
    have h0 : x.head? ≠ some c := by have := hb 0 (by omega); simpa using this
    simp only [firstKey, h0, ↓reduceIte]
    rw [firstKey_at (xs := xs) (j := j) (by simp at hj; omega)
      (fun t ht => by have := hb (t + 1) (by omega); simpa using this) hc]

theorem firstKey_le {c : BitVec 64} : ∀ {xs : List (List (BitVec 64))}, firstKey c xs ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
    simp only [firstKey, List.length_cons]
    split
    · omega
    · have := firstKey_le (c := c) (xs := xs); omega

/-- The arguments. -/
def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def aOf (m : MachineData) : BitVec 64 := reg m .rsi
def bOf (m : MachineData) : BitVec 64 := reg m .rdx
def loOf (m : MachineData) : BitVec 64 := reg m .rcx
def hiOf (m : MachineData) : BitVec 64 := reg m .r8
/-- `a.min(b)` and `a.max(b)`. -/
def mnOf (m : MachineData) : BitVec 64 := if (aOf m).toNat < (bOf m).toNat then aOf m else bOf m
def mxOf (m : MachineData) : BitVec 64 := if (bOf m).toNat < (aOf m).toNat then aOf m else bOf m
/-- The groups' header. -/
def gv (m : MachineData) : BitVec 64 := selfOf m + BitVec.ofNat 64 24

/-- The frame: 80 bytes below the return address, then it. -/
def B (m : MachineData) : BitVec 64 := R 80 m

section
variable [AllocModel]

def lenM (m : MachineData) : Nat := lenAt m.dmem (gv m)
def capM (m : MachineData) : Nat := capAt m.dmem (gv m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (gv m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (gv m) 32
/-- The groups at the entry, each four words. -/
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrM m) 4 (lenM m)
/-- Group `t`'s address. -/
def slot (m : MachineData) (t : Nat) : BitVec 64 := ptrM m + BitVec.ofNat 64 (32 * t)
/-- The group `add_term` acts on. -/
def gOf (m : MachineData) : Nat := firstKey (mnOf m) (xsOf m)
/-- A found group's terms' header at the entry. -/
def linV0 (m : MachineData) : BitVec 64 := slot m (gOf m) + BitVec.ofNat 64 8
/-- Its block and terms at the entry: none for a new group. -/
def lcap (m : MachineData) : Nat := capAt m.dmem (linV0 m)
def lptr (m : MachineData) : BitVec 64 := ptrAt m.dmem (linV0 m)
def linP0 (m : MachineData) : BitVec 64 := if gOf m < lenM m then ptrAt m.dmem (linV0 m) else 0
def linBlk0 (m : MachineData) : Nat := if gOf m < lenM m then blkAt m.dmem (linV0 m) 24 else 0
def linXs (m : MachineData) : List (List (BitVec 64)) :=
  if gOf m < lenM m then elems m.dmem (ptrAt m.dmem (linV0 m)) 3 (lenAt m.dmem (linV0 m)) else []
/-- Group `t`'s address and the acted-on group's terms' header in memory `d`. -/
def slotAt (d : DataMem) (m : MachineData) (t : Nat) : BitVec 64 := ptrAt d (gv m) + BitVec.ofNat 64 (32 * t)
def linV (d : DataMem) (m : MachineData) : BitVec 64 := slotAt d m (gOf m) + BitVec.ofNat 64 8

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r13), (56, reg m .r14), (64, reg m .r15), (72, reg m .rbp),
    (80, word m.dmem (rspOf m))]

/-- A found group's terms: a vector of 24-byte elements whose block is apart from the stack, the groups' block and
header; a full vector's new capacity valid. -/
structure LinOk (m : MachineData) : Prop where
  vec : VecAt m.dmem (linV0 m) 24
  bW : lcap m ≠ 0 → Apart (lptr m) (lcap m * 24) (W 296 m) (stack + 304)
  bB : lcap m ≠ 0 → Apart (lptr m) (lcap m * 24) (ptrM m) (capM m * 32)
  bV : lcap m ≠ 0 → Apart (lptr m) (lcap m * 24) (gv m) 24
  fit : lenAt m.dmem (linV0 m) = lcap m → ncap 24 (lcap m) * 24 ≤ 2 ^ 63 - 8

/-- The precondition: the stack `grow_one` and `add_term` need below the frame (`Stk 296`), aligned as at a call; the
groups' header data memory, not wrapping, apart from the registry and the stack; a vector of 32-byte groups whose block
is apart from the stack; a full vector's new capacity valid; the found group's terms as `LinOk`. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 296 m
  al : (rspOf m).toNat % 16 = 8
  vM : Mapped m.dmem (gv m) 24
  vN : NoWrap (gv m) 24
  vG : Apart (gv m) 24 base size
  vW : Apart (gv m) 24 (W 296 m) (stack + 304)
  vec : VecAt m.dmem (gv m) 32
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 32) (W 296 m) (stack + 304)
  fit : lenM m = capM m → ncap 32 (capM m) * 32 ≤ 2 ^ 63 - 8
  lin : gOf m < lenM m → LinOk m

/-- A block's bytes after the call: fresh at the entry, or of the groups' or the terms' old block. -/
def Old (m : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none ∨ InRange (ptrM m) (blkM m) (p + BitVec.ofNat 64 i) ∨
    InRange (linP0 m) (linBlk0 m) (p + BitVec.ofNat 64 i)

/-- The frame of the contract: the groups' header, their old and new blocks, the terms' old and new blocks, the
registry, the stack below the return address. -/
def Fr (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (gv m) 24 q ∨ InRange (ptrM m) (blkM m) q ∨ InRange (ptrAt d (gv m)) (capAt d (gv m) * 32) q ∨
    InRange (linP0 m) (linBlk0 m) q ∨ InRange (ptrAt d (linV d m)) (capAt d (linV d m) * 24) q ∨
    InRange base size q ∨ InRange (W 296 m) (stack + 296) q

/-- The postcondition: the groups still a vector, one longer when none had the key; every other group's words kept;
the acted-on group's key `a.min(b)`, its terms a vector, `addTerm` of the entry's (none for a new group); both blocks'
bytes `Old`; every other registry entry kept; every byte outside `Fr` as it was; the callee-saved registers kept, every
data byte outside the old blocks still data memory. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (gv m) 32 ∧
    lenAt m'.dmem (gv m) = (if gOf m < lenM m then lenM m else lenM m + 1) ∧
    (∀ t < lenM m, t ≠ gOf m → elem m'.dmem (ptrAt m'.dmem (gv m)) 4 t = elem m.dmem (ptrM m) 4 t) ∧
    word m'.dmem (slotAt m'.dmem m (gOf m)) = mnOf m ∧
    VecAt m'.dmem (linV m'.dmem m) 24 ∧
    elems m'.dmem (ptrAt m'.dmem (linV m'.dmem m)) 3 (lenAt m'.dmem (linV m'.dmem m)) =
      AddTerm.addTerm (mxOf m) (loOf m) (hiOf m) (linXs m) ∧
    Old m (ptrAt m'.dmem (gv m)) (capAt m'.dmem (gv m) * 32) ∧
    Old m (ptrAt m'.dmem (linV m'.dmem m)) (capAt m'.dmem (linV m'.dmem m) * 24) ∧
    (∀ q, q ≠ ptrM m → q ≠ ptrAt m'.dmem (gv m) → q ≠ linP0 m → q ≠ ptrAt m'.dmem (linV m'.dmem m) →
      live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (Fr m m'.dmem) ∧
    SavedOut m m' (fun q => InRange (ptrM m) (blkM m) q ∨ InRange (linP0 m) (linBlk0 m) q)

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At the scan with groups `0..j` passed: the registers, the frame, the keys missed. -/
structure Pt (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  rax : reg st.data .rax = ptrM m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (lenM m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (32 * lenM m)
  rcx : reg st.data .rcx = loOf m
  r8 : reg st.data .r8 = hiOf m
  r12 : reg st.data .r12 = aOf m
  r13 : reg st.data .r13 = selfOf m
  r14 : reg st.data .r14 = bOf m
  r15 : reg st.data .r15 = mnOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (B m + BitVec.ofNat 64 32) 48)
  miss : ∀ t < j, word m.dmem (slot m t) ≠ mnOf m

/-- At the scan's head, group `j` next. -/
structure Hd (m : MachineData) (j : Nat) (st : MachineState) : Prop extends Pt m j st where
  lt : j < lenM m
  rsi : reg st.data .rsi = BitVec.ofNat 64 j
  rdx : reg st.data .rdx = BitVec.ofNat 64 (32 * j)

/-- At the store: the groups not full, their words the entry's. -/
structure St (m : MachineData) (st : MachineState) : Prop where
  rax : reg st.data .rax = ptrAt st.data.dmem (gv m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (lenM m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (32 * lenM m)
  rcx : reg st.data .rcx = loOf m
  r8 : reg st.data .r8 = hiOf m
  r12 : reg st.data .r12 = aOf m
  r13 : reg st.data .r13 = selfOf m
  r14 : reg st.data .r14 = bOf m
  r15 : reg st.data .r15 = mnOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  vec : VecAt st.data.dmem (gv m) 32
  len : lenAt st.data.dmem (gv m) = lenM m
  lt : lenM m < capAt st.data.dmem (gv m)
  xs : elems st.data.dmem (ptrAt st.data.dmem (gv m)) 4 (lenM m) = xsOf m
  miss : ∀ t < lenM m, word m.dmem (slot m t) ≠ mnOf m
  rel : Realloc m.dmem st.data.dmem (ptrM m) (blkM m) (ptrAt st.data.dmem (gv m)) (capAt st.data.dmem (gv m) * 32)
  bW : Apart (ptrAt st.data.dmem (gv m)) (capAt st.data.dmem (gv m) * 32) (W 296 m) (stack + 304)
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  ko : KeptOut m.dmem st.data.dmem (InRange (ptrM m) (blkM m))
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (gv m) 16 q ∨ InRange (ptrM m) (blkM m) q ∨
    InRange (ptrAt st.data.dmem (gv m)) (capAt st.data.dmem (gv m) * 32) q ∨ InRange base size q ∨
    InRange (W 296 m) (stack + 296) q)

/-- The tail's memory, a group found: only the pushes written. -/
def MF (m : MachineData) (d : DataMem) : Prop :=
  gOf m < lenM m ∧ SameOutside m.dmem d (InRange (B m + BitVec.ofNat 64 32) 48) ∧ Kept m.dmem d

/-- The tail's memory, a group pushed: `[a, 0, 8, 0]` after the entry's groups, the block maybe moved. -/
def MP (m : MachineData) (d : DataMem) : Prop :=
  gOf m = lenM m ∧ VecAt d (gv m) 32 ∧ lenAt d (gv m) = lenM m + 1 ∧
    elems d (ptrAt d (gv m)) 4 (lenM m) = xsOf m ∧ elem d (ptrAt d (gv m)) 4 (lenM m) = [mnOf m, 0, 8, 0] ∧
    Realloc m.dmem d (ptrM m) (blkM m) (ptrAt d (gv m)) (capAt d (gv m) * 32) ∧
    Apart (ptrAt d (gv m)) (capAt d (gv m) * 32) (W 296 m) (stack + 304) ∧
    KeptOut m.dmem d (InRange (ptrM m) (blkM m)) ∧
    SameOutside m.dmem d (fun q => InRange (gv m) 24 q ∨ InRange (ptrM m) (blkM m) q ∨
      InRange (ptrAt d (gv m)) (capAt d (gv m) * 32) q ∨ InRange base size q ∨ InRange (W 296 m) (stack + 296) q)

/-- At the tail jump: the acted-on group's index in RBX. -/
structure Tj (m : MachineData) (st : MachineState) : Prop where
  rax : reg st.data .rax = ptrAt st.data.dmem (gv m)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (gOf m)
  rcx : reg st.data .rcx = loOf m
  r8 : reg st.data .r8 = hiOf m
  r12 : reg st.data .r12 = aOf m
  r14 : reg st.data .r14 = bOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  mem : MF m st.data.dmem ∨ MP m st.data.dmem

/-! ## Geometry -/

theorem nats {m : MachineData} (hs : Stk 296 m) :
    (B m).toNat = (rspOf m).toNat - 80 ∧ (W 296 m).toNat = (rspOf m).toNat - (stack + 296) ∧
      stack + 296 ≤ (rspOf m).toNat ∧ (W 296 m).toNat + (stack + 304) ≤ 2 ^ 64 := by
  have := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hs.nat
  exact ⟨by unfold B R; exact toNat_below (by omega), h1, this, w⟩

theorem frame_ok {m : MachineData} (hs : Stk 296 m) : Mapped m.dmem (B m) 88 ∧ NoWrap (B m) 88 := by
  obtain ⟨hB, hW, h0, w⟩ := nats hs
  exact part_ok hs.wMap hs.wNw (Kept.refl _) (by omega) (by omega)

/-- The header and the frame apart. -/
theorem vB {m : MachineData} (hpre : Pre m) : Apart (gv m) 24 (B m) 88 := by
  obtain ⟨hB, hW, h0, w⟩ := nats hpre.stk
  have := hpre.vW
  unfold Apart at this ⊢
  omega

theorem len32 {m : MachineData} (hpre : Pre m) : 32 * lenM m < 2 ^ 63 := by
  have h1 := hpre.vec.le
  have h2 := hpre.vec.capOk
  exact (show 32 * lenAt m.dmem (gv m) < 2 ^ 63 by omega)

/-- A group of the entry is in the block. -/
theorem slot_ok {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < lenM m) :
    Mapped m.dmem (slot m t) 32 ∧ NoWrap (slot m t) 32 ∧ Apart (slot m t) 32 (B m) 88 ∧
      Apart (slot m t) 32 (gv m) 24 ∧ (slot m t).toNat = (ptrM m).toNat + 32 * t := by
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  obtain ⟨-, -, o3, o4, -, o6⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  obtain ⟨hB, hW, h0, w⟩ := nats hpre.stk
  have h32 : 32 * t + 32 ≤ capM m * 32 := by unfold lenM capM at *; omega
  unfold NoWrap at o4
  unfold Apart at o6 bW
  unfold capM ptrM at *
  have e : (slot m t).toNat = (ptrAt m.dmem (gv m)).toNat + 32 * t := by
    unfold slot ptrM; rw [toNat_add_ofNat _ _ (by omega)]
  refine ⟨mapped_sub o3 o4 (by omega) (by omega), by unfold NoWrap; omega, ?_, ?_, e⟩
  · unfold Apart; rw [e, hB]; omega
  · unfold Apart; rw [e]; omega

end

end

end X86.Pilot.AddProd
