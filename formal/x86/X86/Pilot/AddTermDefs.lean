module

public import X86.Pilot.PushKit
public import X86.Pilot.AddTermWalks

/-!
# `constraints::add_term`: the model, the contract, the invariants

`add_term(terms, c, w)` (`crates/stable_prover/lean_vm_core/src/constraints.rs`): the first term with index `c` gains
`w` (an `F128` sum, the XOR of both words), else `(c, w)` is pushed. `terms: &mut Vec<(usize, F128)>` (24-byte elements:
the index, then `w`'s two words) in RDI, `c` in RSI, `w` in RDX and RCX. `addTerm` is the Rust over the elements' words.
-/

namespace X86.Pilot.AddTerm

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit

@[expose] public section

/-- The Rust: the first element whose index is `c` gains `(lo, hi)`, else `[c, lo, hi]` is pushed. -/
def addTerm (c lo hi : BitVec 64) : List (List (BitVec 64)) → List (List (BitVec 64))
  | [] => [[c, lo, hi]]
  | x :: xs => if x.head? = some c then [c, x.getD 1 0 ^^^ lo, x.getD 2 0 ^^^ hi] :: xs else x :: addTerm c lo hi xs

theorem addTerm_none {c lo hi : BitVec 64} : ∀ {xs : List (List (BitVec 64))}, (∀ x ∈ xs, x.head? ≠ some c) →
    addTerm c lo hi xs = xs ++ [[c, lo, hi]]
  | [], _ => rfl
  | x :: xs, h => by
    have h0 : x.head? ≠ some c := h x (by simp)
    simp only [addTerm, h0, ↓reduceIte, addTerm_none fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem addTerm_at {c lo hi : BitVec 64} : ∀ {xs : List (List (BitVec 64))} {j : Nat}, j < xs.length →
    (∀ t < j, (xs.getD t []).head? ≠ some c) → (xs.getD j []).head? = some c →
    addTerm c lo hi xs = xs.set j [c, (xs.getD j []).getD 1 0 ^^^ lo, (xs.getD j []).getD 2 0 ^^^ hi]
  | [], _, hj, _, _ => absurd hj (by simp)
  | x :: xs, 0, _, _, hc => by
    simp only [List.getD_cons_zero] at hc ⊢
    simp only [addTerm, hc, ↓reduceIte]
    rfl
  | x :: xs, j + 1, hj, hb, hc => by
    simp only [List.getD_cons_succ] at hc ⊢
    have h0 : x.head? ≠ some c := by have := hb 0 (by omega); simpa using this
    simp only [addTerm, h0, ↓reduceIte]
    rw [addTerm_at (xs := xs) (j := j) (by simp at hj; omega)
      (fun t ht => by have := hb (t + 1) (by omega); simpa using this) hc]
    rfl

theorem elems_getD {d : DataMem} {p : BitVec 64} {w n t : Nat} (ht : t < n) :
    (elems d p w n).getD t [] = elem d p w t := by
  simp [elems, List.getD_eq_getElem?_getD, ht]

/-- The arguments. -/
def vOf (m : MachineData) : BitVec 64 := reg m .rdi
def cOf (m : MachineData) : BitVec 64 := reg m .rsi
def loOf (m : MachineData) : BitVec 64 := reg m .rdx
def hiOf (m : MachineData) : BitVec 64 := reg m .rcx

section
variable [AllocModel]

def lenM (m : MachineData) : Nat := lenAt m.dmem (vOf m)
def capM (m : MachineData) : Nat := capAt m.dmem (vOf m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (vOf m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (vOf m) 24
/-- The elements at the entry. -/
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrM m) 3 (lenM m)
/-- Element `t`'s address. -/
def slot (m : MachineData) (t : Nat) : BitVec 64 := ptrM m + BitVec.ofNat 64 (24 * t)

/-- The frame: 48 bytes below the return address, then it. -/
def B (m : MachineData) : BitVec 64 := R 48 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .rbx), (16, reg m .r12), (24, reg m .r13), (32, reg m .r14), (40, reg m .r15), (48, word m.dmem (rspOf m))]

/-- The precondition: the stack `grow_one` needs below the frame (`Stk 264`), aligned as at a call; the header data
memory, not wrapping, apart from the registry and the stack; a vector of 24-byte elements whose block is apart from the
stack; a full vector's new capacity valid. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 264 m
  al : (rspOf m).toNat % 16 = 8
  vM : Mapped m.dmem (vOf m) 24
  vN : NoWrap (vOf m) 24
  vG : Apart (vOf m) 24 base size
  vW : Apart (vOf m) 24 (W 264 m) (stack + 272)
  vec : VecAt m.dmem (vOf m) 24
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 24) (W 264 m) (stack + 272)
  fit : lenM m = capM m → ncap 24 (capM m) * 24 ≤ 2 ^ 63 - 8

/-- The frame of the contract: the header, the old and new blocks, the registry, the stack below the return address. -/
def Fr (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (vOf m) 24 q ∨ InRange (ptrM m) (blkM m) q ∨ InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 24) q ∨
    InRange base size q ∨ InRange (W 264 m) (stack + 264) q

/-- The postcondition: still a vector, its elements `addTerm c lo hi` of the entry's, its block reallocated
(`Realloc`); every byte outside `Fr` as it was; the callee-saved registers kept, every data byte outside the old block
still data memory. -/
def Post (m m' : MachineData) : Prop :=
  VecAt m'.dmem (vOf m) 24 ∧
    elems m'.dmem (ptrAt m'.dmem (vOf m)) 3 (lenAt m'.dmem (vOf m)) = addTerm (cOf m) (loOf m) (hiOf m) (xsOf m) ∧
    Realloc m.dmem m'.dmem (ptrM m) (blkM m) (ptrAt m'.dmem (vOf m)) (capAt m'.dmem (vOf m) * 24) ∧
    SameOutside m.dmem m'.dmem (Fr m m'.dmem) ∧ SavedOut m m' (InRange (ptrM m) (blkM m))

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At the scan's head with elements `0..j` passed (and at its test, and after it). -/
structure Hd (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  le : j ≤ lenM m
  rax : reg st.data .rax = ptrM m
  rbx : reg st.data .rbx = hiOf m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (24 * (lenM m - j))
  rdx : reg st.data .rdx = slot m j + BitVec.ofInt 64 (-24)
  r12 : reg st.data .r12 = cOf m
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lenM m)
  r14 : reg st.data .r14 = vOf m
  r15 : reg st.data .r15 = loOf m
  rbp : reg st.data .rbp = reg m .rbp
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (B m) 48)
  miss : ∀ t < j, word m.dmem (slot m t) ≠ cOf m

/-- At the store: the vector not full, its elements the entry's. -/
structure St (m : MachineData) (st : MachineState) : Prop where
  rax : reg st.data .rax = ptrAt st.data.dmem (vOf m)
  rbx : reg st.data .rbx = hiOf m
  r12 : reg st.data .r12 = cOf m
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lenM m)
  r14 : reg st.data .r14 = vOf m
  r15 : reg st.data .r15 = loOf m
  rbp : reg st.data .rbp = reg m .rbp
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  vec : VecAt st.data.dmem (vOf m) 24
  len : lenAt st.data.dmem (vOf m) = lenM m
  lt : lenM m < capAt st.data.dmem (vOf m)
  xs : elems st.data.dmem (ptrAt st.data.dmem (vOf m)) 3 (lenM m) = xsOf m
  miss : ∀ t < lenM m, word m.dmem (slot m t) ≠ cOf m
  rel : Realloc m.dmem st.data.dmem (ptrM m) (blkM m) (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 24)
  bW : Apart (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 24) (W 264 m) (stack + 272)
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  ko : KeptOut m.dmem st.data.dmem (InRange (ptrM m) (blkM m))
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (vOf m) 16 q ∨ InRange (ptrM m) (blkM m) q ∨
    InRange (ptrAt st.data.dmem (vOf m)) (capAt st.data.dmem (vOf m) * 24) q ∨ InRange base size q ∨
    InRange (W 264 m) (stack + 264) q)

theorem nats {m : MachineData} (hs : Stk 264 m) :
    (B m).toNat = (rspOf m).toNat - 48 ∧ (W 264 m).toNat = (rspOf m).toNat - (stack + 264) ∧
      stack + 264 ≤ (rspOf m).toNat ∧ (W 264 m).toNat + (stack + 272) ≤ 2 ^ 64 := by
  have := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  refine ⟨?_, ?_, this, w⟩
  · unfold B R; exact toNat_below (by omega)
  · have e : W 264 m = rspOf m - BitVec.ofNat 64 (stack + 264) := rfl
    rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega

theorem frame_ok {m : MachineData} (hs : Stk 264 m) : Mapped m.dmem (B m) 56 ∧ NoWrap (B m) 56 := by
  obtain ⟨hB, hW, h0, w⟩ := nats hs
  exact part_ok hs.wMap hs.wNw (Kept.refl _) (by omega) (by omega)

/-- The header and the frame apart. -/
theorem vB {m : MachineData} (hpre : Pre m) : Apart (vOf m) 24 (B m) 56 := by
  obtain ⟨hB, hW, h0, w⟩ := nats hpre.stk
  have := hpre.vW
  unfold Apart at this ⊢
  omega

/-- The elements are in the block. -/
theorem slot_ok {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < lenM m) :
    Mapped m.dmem (slot m t) 24 ∧ NoWrap (slot m t) 24 ∧ Apart (slot m t) 24 (B m) 56 ∧
      Apart (slot m t) 24 (vOf m) 24 := by
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  obtain ⟨-, -, o3, o4, -, o6⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  obtain ⟨hB, hW, h0, w⟩ := nats hpre.stk
  have h24 : 24 * t + 24 ≤ capM m * 24 := by unfold lenM capM at *; omega
  unfold NoWrap at o4
  unfold Apart at o6 bW
  unfold capM ptrM at *
  have e : (slot m t).toNat = (ptrAt m.dmem (vOf m)).toNat + 24 * t := by
    unfold slot ptrM; rw [toNat_add_ofNat _ _ (by omega)]
  refine ⟨mapped_sub o3 o4 (by omega) (by omega), by unfold NoWrap; omega, ?_, ?_⟩
  · unfold Apart; rw [e, hB]; omega
  · unfold Apart; rw [e]; omega

end

end

end X86.Pilot.AddTerm
