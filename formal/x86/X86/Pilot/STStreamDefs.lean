module

public import X86.Pilot.PushKit
public import X86.Pilot.PushSiteKit
public import X86.Pilot.RustAllocKit
public import X86.Pilot.RustAlloc
public import X86.Pilot.Memcpy
public import X86.Pilot.STStreamWalks
public import X86.Cfg.Tac2

/-!
# `Hints::stream`: the model, the contract

`stream(&mut self, name: &str) -> &mut Vec<Vec<E>>` (`crates/aggregation/src/hints.rs`): `self` a vector of
`(String, Vec<Vec<E>>)` (48 bytes: the string's capacity, pointer and length, then the entries' vector) at RDI, the
name's pointer in RSI and its length `n` in RDX. The first element whose string's bytes are the name's (`idxOf`:
`position`, the length compared first, then the bytes in order) gives the entries' address `ptr + 48 i + 24`; else
`name.to_string()` (a fresh block of `n` bytes holding the name, `__rust_alloc` then `memcpy`, or the dangling pointer
1 when `n = 0`) and an empty vector (`[0, 8, 0]`) are pushed, through `grow_one` when the vector is full, and the new
element's entries returned.

The frame is `B m`, 72 bytes up to the return address's end (the call slot, the name copy's slot at 8, the pushes);
`Stk 280` is the stack `grow_one` needs below it.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks

@[expose] public section

def vOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The name's pointer. -/
def nmOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The name's length. -/
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat

/-- The name copy's capacity word: `n`, zero for an empty name. -/
def capW (m : MachineData) : BitVec 64 := if nOf m = 0 then 0 else reg m .rdx

/-- Element `i`'s string pointer and length. -/
def sPtr (d : DataMem) (p : BitVec 64) (i : Nat) : BitVec 64 := word d (p + BitVec.ofNat 64 (48 * i) + 8#64)
def sLen (d : DataMem) (p : BitVec 64) (i : Nat) : Nat := (word d (p + BitVec.ofNat 64 (48 * i) + 16#64)).toNat

/-- Whether element `i`'s string is the name: its length `n`, its bytes the name's. -/
def hitAt (d : DataMem) (p nm : BitVec 64) (n i : Nat) : Bool :=
  decide (sLen d p i = n) && decide (bytesOf d (sPtr d p i) n = bytesOf d nm n)

/-- `position`: the first element `i < len` whose string is the name. -/
def idxIn (d : DataMem) (p nm : BitVec 64) (n len : Nat) : Option Nat := (List.range len).find? (hitAt d p nm n)

theorem find_none {p : Nat → Bool} {n : Nat} (h : ∀ j < n, p j = false) : (List.range n).find? p = none :=
  List.find?_eq_none.mpr fun x hx => by rw [h x (List.mem_range.mp hx)]; decide

theorem find_some {p : Nat → Bool} {i : Nat} (hp : p i = true) (hb : ∀ j < i, p j = false) :
    ∀ {n : Nat}, i < n → (List.range n).find? p = some i := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge i n with h' | h'
    · rw [ih h']; rfl
    · have e : i = n := by omega
      subst e
      rw [find_none hb]
      simp [hp]

section
variable [AllocModel]

def lenM (m : MachineData) : Nat := lenAt m.dmem (vOf m)
def capM (m : MachineData) : Nat := capAt m.dmem (vOf m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (vOf m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (vOf m) 48
/-- The elements at the entry. -/
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrM m) 6 (lenM m)
/-- The entry's `position`. -/
def idxOf (m : MachineData) : Option Nat := idxIn m.dmem (ptrM m) (nmOf m) (nOf m) (lenM m)

/-- The frame: the call slot, the name copy's slot, the pushes, the return address. -/
def B (m : MachineData) : BitVec 64 := R 64 m
def W (m : MachineData) : BitVec 64 := MallocKit.W 280 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r12), (32, reg m .r13), (40, reg m .r14), (48, reg m .r15), (56, reg m .rbp),
    (64, word m.dmem (rspOf m))]

/-- The precondition: the stack `grow_one` needs below the frame (`Stk 280`), aligned as at a call; the elements a
vector of 48-byte elements, its header data memory apart from the registry and the stack, its block apart from the
stack, a full vector's new capacity valid; the name data memory, not wrapping, below `2 ^ 63` bytes, a nonempty one
apart from the stack and the registry; each string of the name's length, if nonempty, data memory, not wrapping, apart
from the stack and the name. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 280 m
  al : (rspOf m).toNat % 16 = 8
  vM : Mapped m.dmem (vOf m) 24
  vN : NoWrap (vOf m) 24
  vG : Apart (vOf m) 24 base size
  vW : Apart (vOf m) 24 (W m) (stack + 288)
  vec : VecAt m.dmem (vOf m) 48
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 48) (W m) (stack + 288)
  fit : lenM m = capM m → ncap 48 (capM m) * 48 ≤ 2 ^ 63 - 8
  n63 : nOf m < 2 ^ 63
  nM : Mapped m.dmem (nmOf m) (nOf m)
  nN : NoWrap (nmOf m) (nOf m)
  nW : nOf m ≠ 0 → Apart (nmOf m) (nOf m) (W m) (stack + 288)
  nG : nOf m ≠ 0 → Apart (nmOf m) (nOf m) base size
  sM : ∀ i < lenM m, sLen m.dmem (ptrM m) i = nOf m → nOf m ≠ 0 →
    Mapped m.dmem (sPtr m.dmem (ptrM m) i) (nOf m) ∧ NoWrap (sPtr m.dmem (ptrM m) i) (nOf m) ∧
      Apart (sPtr m.dmem (ptrM m) i) (nOf m) (W m) (stack + 288) ∧
      Apart (sPtr m.dmem (ptrM m) i) (nOf m) (nmOf m) (nOf m)

/-- The frame of a push: the header, the old and new blocks, the name's copy, the registry, the stack below the
return address. -/
def Fr (m : MachineData) (d : DataMem) (q : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (vOf m) 24 a ∨ InRange (ptrM m) (blkM m) a ∨ InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 48) a ∨
    InRange q (nOf m) a ∨ InRange base size a ∨ InRange (W m) (stack + 280) a

/-- A push: the name's copy `q`, the dangling 1 for an empty name, else a fresh live nonnull block holding the name's
bytes, apart from the new block; the elements still a vector, the entry's with `[capW, q, n, 0, 8, 0]` pushed, its
block reallocated, the registry otherwise kept; every byte outside `Fr` as it was; RAX the new element's entries. -/
def PushPost (m m' : MachineData) : Prop :=
  ∃ q : BitVec 64, (nOf m = 0 → q = 1) ∧
    (nOf m ≠ 0 → Fresh m.dmem m'.dmem q (nOf m) ∧ live m'.dmem q = some (nOf m) ∧
      bytesOf m'.dmem q (nOf m) = bytesOf m.dmem (nmOf m) (nOf m) ∧
      Apart (ptrAt m'.dmem (vOf m)) (capAt m'.dmem (vOf m) * 48) q (nOf m) ∧ q ≠ 0) ∧
    VecAt m'.dmem (vOf m) 48 ∧
    elems m'.dmem (ptrAt m'.dmem (vOf m)) 6 (lenAt m'.dmem (vOf m)) =
      xsOf m ++ [[capW m, q, reg m .rdx, 0, 8, 0]] ∧
    (∀ i < capAt m'.dmem (vOf m) * 48, ¬InRange (ptrM m) (blkM m) (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i) →
      m.dmem.get? (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i) = none) ∧
    (blkM m ≠ 0 → ptrM m ≠ ptrAt m'.dmem (vOf m) → live m'.dmem (ptrM m) = none) ∧
    (∀ a, (blkM m ≠ 0 → a ≠ ptrM m) → a ≠ ptrAt m'.dmem (vOf m) → (nOf m ≠ 0 → a ≠ q) →
      live m'.dmem a = live m.dmem a) ∧
    SameOutside m.dmem m'.dmem (Fr m m'.dmem q) ∧
    reg m' .rax = ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 (48 * lenM m + 24)

/-- The postcondition: the callee-saved registers kept, every data byte outside the old block still data memory; a
hit `i`: RAX element `i`'s entries, memory the entry's but the stack below the return address, the registry kept; a
miss: the push. -/
def Post (m m' : MachineData) : Prop :=
  SavedOut m m' (InRange (ptrM m) (blkM m)) ∧
    match idxOf m with
    | some i => reg m' .rax = ptrM m + BitVec.ofNat 64 (48 * i + 24) ∧
        SameOutside m.dmem m'.dmem (InRange (W m) (stack + 280)) ∧ Kept m.dmem m'.dmem ∧
        ∀ a, live m'.dmem a = live m.dmem a
    | none => PushPost m m'

def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 64
  hW : (W m).toNat = (rspOf m).toNat - (stack + 280)
  h0 : stack + 280 ≤ (rspOf m).toNat
  w0 : (W m).toNat + (stack + 288) ≤ 2 ^ 64
  wG : (W m).toNat + (stack + 288) ≤ base.toNat ∨ base.toNat + size ≤ (W m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  vN : (vOf m).toNat + 24 ≤ 2 ^ 64
  vW : (vOf m).toNat + 24 ≤ (W m).toNat ∨ (W m).toNat + (stack + 288) ≤ (vOf m).toNat
  vG : (vOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (vOf m).toNat

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hW : (W m).toNat = (rspOf m).toNat - (stack + 280) := hpre.stk.nat.1
  have hB : (B m).toNat = (rspOf m).toNat - 64 := toNat_below (by have := hpre.stk.sp; omega)
  have h0 := hpre.stk.sp
  have w0 : NoWrap (W m) (stack + 280 + 8) := hpre.stk.wNw
  have wG : Apart (W m) (stack + 280 + 8) base size := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  have vN := hpre.vN
  have vW := hpre.vW
  have vG := hpre.vG
  unfold NoWrap at w0 b0 vN
  unfold Apart at wG vW vG
  exact ⟨hB, hW, h0, by omega_only [w0], by omega_only [wG], b0, vN, vW, vG⟩

omit [AllocModel] in
theorem B_ret (m : MachineData) : B m + BitVec.ofNat 64 64 = rspOf m := r_add 64 m

omit [AllocModel] in
theorem B_ret8 (m : MachineData) : B m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 72 = BitVec.ofNat 64 64 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, B_ret]

/-- The frame: mapped, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (B m) 72 ∧ NoWrap (B m) 72 := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  have wM : Mapped m.dmem (W m) (stack + 280 + 8) := hpre.stk.wMap
  have wN : NoWrap (W m) (stack + 280 + 8) := hpre.stk.wNw
  exact part_ok wM wN (Kept.refl _) (by omega_only [hB, hW, h0]) (by omega_only [hB, hW, h0, w0])

/-- A byte of the frame's first 64 lies in the stack window. -/
theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 64 q) :
    InRange (W m) (stack + 280) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hB, hW, h0, w0, h, this]

/-- A byte of the frame is data memory. -/
theorem frame_get {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h1 : (B m).toNat ≤ a.toNat)
    (h2 : a.toNat < (B m).toNat + 72) : (m.dmem.get? a).isSome := by
  have e : B m + BitVec.ofNat 64 (a.toNat - (B m).toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    have := (frame_ok hpre).2
    unfold NoWrap at this
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [← e]
  exact (frame_ok hpre).1 _ (by omega)

/-- The caller's words miss a range that misses the frame from offset 16. -/
theorem ws_out {m : MachineData} (hpre : Pre m) {X : BitVec 64 → Prop}
    (hX : ∀ a, (B m).toNat + 16 ≤ a.toNat → a.toNat < (B m).toNat + 72 → ¬X a) :
    ∀ p ∈ ws m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi
  have ho : 16 ≤ p.1 ∧ p.1 ≤ 64 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hn := (frame_ok hpre).2
  unfold NoWrap at hn
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (B m).toNat + (p.1 + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  exact hX _ (by omega) (by omega)

end

end

end X86.Pilot.STStream
