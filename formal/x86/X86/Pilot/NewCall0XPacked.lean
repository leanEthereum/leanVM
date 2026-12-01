module

public import X86.Pilot.NewCall0XModel
public import X86.Code.F.Push_packed_e3db89c8

/-!
# `Hints::push_packed` on the streams

`push_packed(&mut self, name, bytes)` (`crates/aggregation/src/hints.rs`) is `self.push(name,
vec![pack_16_bytes(bytes)])`: stream `name` gains the one-element entry of the 16 bytes at RCX. `Pre hs`: the hints at
RDI are `hs`, their header and blocks pairwise apart and apart from the name, the stack window (`push_packed`'s 64
bytes and `Hints::push`'s 328) and the registry; the source data memory, apart from the window and the registry.
`Post hs`: the hints `hPush hs name [16 bytes]`, their blocks live, allocated, each byte an old block's or not data
memory; liveness elsewhere and every byte outside the header, the old blocks, the registry and the window kept.

This is `STPacked`'s contract (`hintsPushPacked`) with `ADCallees.HPush`'s stream-level postcondition and the
blocks' liveness; `PPk` states it at `push_packed`'s label. `Fit`: the counts' slack the precondition asks.
-/

namespace X86.Pilot.NewCall0XPacked

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees

@[expose] public section

/-- The window: `push_packed`'s frame and `Hints::push`'s. -/
abbrev KW : Nat := 64 + 328

/-- The streams' counts at least `n` below `2 ^ 32`. -/
def Fit (n : Nat) (hs : List Strm) : Prop := hs.length + n < 2 ^ 32 ∧ ∀ s ∈ hs, s.2.length + n < 2 ^ 32

theorem fit_push {n : Nat} {hs : List Strm} (h : Fit (n + 1) hs) (name : List UInt8) (e : List V) :
    Fit n (hPush hs name e) := by
  obtain ⟨h1, h2⟩ := h
  unfold hPush
  split
  · refine ⟨by rw [List.length_modify]; omega, fun s hs' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
    rw [List.getElem_modify] at hs' ⊢
    split
    · simp only [List.length_append, List.length_singleton]
      have := h2 _ (List.getElem_mem (l := hs) (by rw [List.length_modify] at hj; exact hj))
      omega
    · have := h2 _ (List.getElem_mem (l := hs) (by rw [List.length_modify] at hj; exact hj))
      omega
  · refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun s hs' => ?_⟩
    rcases List.mem_append.mp hs' with hs' | hs'
    · have := h2 s hs'
      omega
    · simp only [List.mem_singleton] at hs'
      subst hs'
      simp only [List.length_singleton]
      omega

theorem fit_fold (f : Nat → List UInt8) (g : Nat → List V) :
    ∀ (k : Nat) {n : Nat} {hs : List Strm}, Fit (n + k) hs →
      Fit n ((List.range k).foldl (fun hs j => hPush hs (f j) (g j)) hs)
  | 0, _, _, h => by simpa using h
  | k + 1, n, hs, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact fit_push (fit_fold f g k (by rw [show n + 1 + k = n + (k + 1) by omega]; exact h)) _ _

theorem fit_mono {n n' : Nat} {hs : List Strm} (h : Fit n hs) (hn : n' ≤ n) : Fit n' hs :=
  ⟨by have := h.1; omega, fun s hs' => by have := h.2 s hs'; omega⟩

theorem fit_nil {n : Nat} (h : n < 2 ^ 32) : Fit n [] := ⟨by simpa using h, fun _ h => absurd h List.not_mem_nil⟩

section
variable [AllocModel]

/-- The name's bytes. -/
def nameOf (m : MachineData) : List UInt8 := bytesAt m.dmem (reg m .rsi) (reg m .rdx).toNat

/-- The hints' header and blocks at `m`. -/
def hR (m : MachineData) (hs : List Strm) : List (BitVec 64 × Nat) :=
  (reg m .rdi, 24) :: hBlksOf m.dmem (reg m .rdi) hs

/-- **The precondition**. -/
structure Pre (hs : List Strm) (m : MachineData) : Prop where
  stk : MallocKit.Stk KW m
  al : (rspOf m).toNat % 16 = 8
  sM : Mapped m.dmem (reg m .rcx) 16
  sN : NoWrap (reg m .rcx) 16
  sW : Apart (reg m .rcx) 16 (MallocKit.W KW m) (stack + KW + 8)
  sG : Apart (reg m .rcx) 16 base size
  hints : HintsAt m.dmem (reg m .rdi) hs
  hMap : Mapped m.dmem (reg m .rdi) 24 ∧ NoWrap (reg m .rdi) 24
  sep : Sep (hR m hs)
  bNw : ∀ x ∈ hR m hs, x.2 ≠ 0 → NoWrap x.1 x.2
  bW : ∀ x ∈ hR m hs, x.2 ≠ 0 → Apart x.1 x.2 (MallocKit.W KW m) (stack + KW + 8)
  bG : ∀ x ∈ hR m hs, x.2 ≠ 0 → size ≠ 0 → Apart x.1 x.2 base size
  nMap : Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat ∧ NoWrap (reg m .rsi) (reg m .rdx).toNat
  nB : (reg m .rdx).toNat ≠ 0 → ∀ x ∈ hR m hs, x.2 ≠ 0 → Apart (reg m .rsi) (reg m .rdx).toNat x.1 x.2
  nW : (reg m .rdx).toNat ≠ 0 → Apart (reg m .rsi) (reg m .rdx).toNat (MallocKit.W KW m) (stack + KW + 8)
  nG : (reg m .rdx).toNat ≠ 0 → size ≠ 0 → Apart (reg m .rsi) (reg m .rdx).toNat base size
  fit : (reg m .rdx).toNat < 2 ^ 32 ∧ Fit 1 hs

/-- The hints after the push. -/
def hsP (hs : List Strm) (m : MachineData) : List Strm := hPush hs (nameOf m) [word128 m.dmem (reg m .rcx)]

/-- **The postcondition**. -/
def Post (hs : List Strm) (m m' : MachineData) : Prop :=
  HintsAt m'.dmem (reg m .rdi) (hsP hs m) ∧ Sep ((reg m .rdi, 24) :: hBlksOf m'.dmem (reg m .rdi) (hsP hs m)) ∧
    (∀ r ∈ hBlksOf m'.dmem (reg m .rdi) (hsP hs m), r.2 ≠ 0 →
      NoWrap r.1 r.2 ∧ Mapped m'.dmem r.1 r.2 ∧ Apart r.1 r.2 base size ∧ live m'.dmem r.1 = some r.2 ∧
      ∀ i < r.2, InAny (hBlksOf m.dmem (reg m .rdi) hs) (r.1 + BitVec.ofNat 64 i) ∨
        m.dmem.get? (r.1 + BitVec.ofNat 64 i) = none) ∧
    (∀ q, (m.dmem.get? q).isSome → ¬InAny (hBlksOf m.dmem (reg m .rdi) hs) q →
      live m'.dmem q = live m.dmem q) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (reg m .rdi) 24 q ∨ InAny (hBlksOf m.dmem (reg m .rdi) hs) q ∨
      InRange base size q ∨ InRange (MallocKit.W KW m) (stack + KW) q ∨ m.dmem.get? q = none) ∧
    SavedOut m m' (InAny (hBlksOf m.dmem (reg m .rdi) hs))

/-- **`push_packed` on the streams**, at its label. -/
def PPk [XHostV] : Prop := ∀ hs, Spec (Labels.label X86.Code.F.Push_packed_e3db89c8.sym) (Pre hs) (Post hs)

end

end

end X86.Pilot.NewCall0XPacked
