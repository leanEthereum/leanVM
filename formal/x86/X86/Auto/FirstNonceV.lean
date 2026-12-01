module

public import X86.Pilot.FirstNonceSpec
public import X86.Auto.ViewFn

/-!
# `first_nonce`'s precondition from views

`FirstNonce.Pre`'s 22 positional fields from one `Sep`: the stack window (`TOf d`, 2840 bytes with the return slot)
owned, the template and the three tables read-only (`roV`), plus `Tabs` (the tables' bytes, alignment and mutual
apartness: the image's, the same at every caller) and three pure facts. `Tabs.keep`/`lanes_keep`: the tables and the
template across a change that keeps their cells (`SameOn`).
-/

namespace X86.Pilot.FirstNonce

open X86 X86.Sym X86.Cfg X86.Auto.V
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

/-- The tables: bytes, alignment, apart from each other. -/
structure Tabs [XHostV] (d : DataMem) : Prop where
  rcAt : BytesAt d (tbl rcL) rcBytes
  m0At : BytesAt d (tbl m0L) (maskBytes 1)
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt d (tbl m1L) (maskBytes 7)
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- Bytes over a kept cell. -/
theorem bytesAt_keep {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : SameOn d d' (a, bs.length)) : BytesAt d' a bs := fun i hi => (hs _ (in_off a hi)).trans (h i hi)

/-- A word inside a kept cell. -/
theorem word_keep {d d' : DataMem} {a : BitVec 64} {n o : Nat} (hs : SameOn d d' (a, n)) (ho : o + 8 ≤ n) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by rw [← add_ofNat_add]; exact hs _ (in_off a (by omega))

/-- The state at a kept 200-byte cell. -/
theorem lanes_keep {d d' : DataMem} {p : BitVec 64} (hs : SameOn d d' (p, 200)) : lanesAt d' p = lanesAt d p :=
  congrArg Vector.ofFn (funext fun j => by rw [word_keep hs (by omega)])

section
variable [XHostV]

/-- The read-only cells: the template, the round constants, the two masks. -/
def roV (d : MachineData) : List Rng := [(tplOf d, 200), (tbl rcL, 192), (tbl m0L, 32), (tbl m1L, 32)]

theorem Tabs.keep {d d' : DataMem} (h : Tabs d) (h1 : SameOn d d' (tbl rcL, 192)) (h2 : SameOn d d' (tbl m0L, 32))
    (h3 : SameOn d d' (tbl m1L, 32)) : Tabs d' :=
  ⟨bytesAt_keep h.rcAt (by rw [rcBytes_length]; exact h1), bytesAt_keep h.m0At h2, h.m0Al, bytesAt_keep h.m1At h3,
    h.m1Al, h.rcM0, h.rcM1, h.m0M1⟩

variable [AllocModel]

/-- **`first_nonce`'s precondition from views.** -/
theorem preV {d : MachineData} (hS : Sep d.dmem [(TOf d, 2840)] (roV d)) (ht : Tabs d.dmem) (hat : atOf d < 25)
    (hsp : 2832 ≤ (rspOf d).toNat) (hdf : d.df = false) : Pre d := by
  have ap : ∀ y ∈ roV d, Apart (TOf d) 2840 y.1 y.2 := fun y hy =>
    (hS.ro _ (List.mem_singleton_self _) y hy).apart (by dsimp only; omega) (by
      simp only [roV, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> (dsimp only; omega))
  have mr : ∀ y ∈ roV d, y ∈ [(TOf d, 2840)] ++ roV d := fun y hy => List.mem_append_right _ hy
  have mk : (TOf d, 2840) ∈ [(TOf d, 2840)] ++ roV d := by simp
  have m1 : (tplOf d, 200) ∈ roV d := by simp [roV]
  have m2 : (tbl rcL, 192) ∈ roV d := by simp [roV]
  have m3 : (tbl m0L, 32) ∈ roV d := by simp [roV]
  have m4 : (tbl m1L, 32) ∈ roV d := by simp [roV]
  exact ⟨hS.map _ (mr _ m1), hS.nw _ (mr _ m1), hat, hsp, hS.map _ mk, hS.nw _ mk, hdf, (ap _ m1).symm, ht.rcAt,
    hS.nw _ (mr _ m2), ht.m0At, hS.nw _ (mr _ m3), ht.m0Al, ht.m1At, hS.nw _ (mr _ m4), ht.m1Al, ap _ m2, ap _ m3,
    ap _ m4, ht.rcM0, ht.rcM1, ht.m0M1⟩

end

end

end X86.Pilot.FirstNonce
