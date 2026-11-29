module

public import X86.Sym.Sound.Vec
public import X86.Spec.Frame

/-!
# Facts a proof adds to a symbolic state, and frames finer than regions

- A vector register's value (`Match.withVReg`).
- A table of read-only data as literal descriptions of a region's initial bytes (`SState.withKnownList`,
  `Match.withKnownTable`), checked against the table's bytes by `decide` (`knownOk`), so that loads from it with a
  constant offset give literals (an index, a rotation count).
- The frame of a state whose writes lie in a prefix of each region (`writesBelow`, `Match.sameOutside_below`).
- Bytes kept across a frame (`BytesAt.of_sameOutside`), and mapped (`Mapped.of_bytesAt`).
-/

namespace X86.Sym

@[expose] public section

/-- `S` with the descriptions `ks` of initial memory. -/
def SState.withKnownList (S : SState) (ks : List Write) : SState := { S with known := ks ++ S.known }

/-- The writes `ks` describe literals in region `r` whose bytes from its base are `bs`. -/
def knownOk (r : Nat) (bs : List UInt8) (ks : List Write) : Bool :=
  ks.all fun w => w.r == r && match w.v with
    | .lit c => (List.range w.n).all fun i => bs[w.off + i]? == some (byteOf (BitVec.ofNat 64 c) i)
    | _ => false

/-- The writes of `S` lie in the first `hi` bytes of a region `r` for some `(r, hi)` of `lim`. -/
def writesBelow (S : SState) (lim : List (Nat × Nat)) : Bool :=
  S.mem.all fun w => lim.any fun p => p.1 == w.r && decide (w.off + w.n ≤ p.2)

variable [Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A vector register's value** may be given. -/
theorem Match.withVReg (hm : Match env S m) (r : RegMm) {v : VSym} (h : m.zmms.get512 r = v.eval env) :
    Match env (S.setVReg r (some v)) m :=
  { hm with
    vregs := fun r' v' h' => by
      rcases S.vreg_setVReg r r' (some v) h' with ⟨rfl, hv⟩ | ⟨_, hv⟩
      · cases hv
        exact h
      · exact hm.vregs r' v' hv }

/-- **A table's entries**, literals that `knownOk` checks against its bytes. -/
theorem Match.withKnownTable (hm : Match env S m) {r : Nat} {bs : List UInt8} {ks : List Write}
    (hb : BytesAt env.mem0 (env.base r) bs) (hk : knownOk r bs ks = true) : Match env (S.withKnownList ks) m :=
  { hm with
    known := fun w hw i hi => by
      rcases List.mem_append.mp hw with hw | hw
      · have h := List.all_eq_true.mp hk w hw
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hr, hv⟩ := h
        split at hv
        · rename_i c hc
          have hi' := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
          rw [beq_iff_eq] at hi'
          obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi'
          rw [hr, hb _ hlt, hget, hc]
          rfl
        · cases hv
      · exact hm.known w hw i hi }

/-- **The frame of writes in prefixes of regions.** -/
theorem Match.sameOutside_below (hm : Match env S m) (hwf : env.WF) {lim : List (Nat × Nat)}
    (h : writesBelow S lim = true) :
    SameOutside env.mem0 m.dmem fun a => ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + p.2 := by
  refine (hm.sameOutside hwf).mono fun a ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
  obtain ⟨p, hp, hpw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpw
  obtain ⟨hr, hle⟩ := hpw
  exact ⟨p, hp, b, sz, hr ▸ hb, by omega, by omega⟩

omit [Labels] in
/-- Bytes outside a frame are kept. -/
theorem _root_.X86.BytesAt.of_sameOutside {d d' : DataMem} {a : BitVec 64} {bs : List UInt8}
    {R : BitVec 64 → Prop} (h : BytesAt d a bs) (hs : SameOutside d d' R)
    (hout : ∀ i < bs.length, ¬R (a + BitVec.ofNat 64 i)) : BytesAt d' a bs :=
  fun i hi => (hs _ (hout i hi)).trans (h i hi)

omit [Labels] in
theorem _root_.X86.Mapped.of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length :=
  fun i hi => by rw [h i hi]; rfl

omit [Labels] in
/-- The bytes after `o` of bytes at `a`. -/
theorem _root_.X86.BytesAt.drop {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (o : Nat) :
    BytesAt d (a + BitVec.ofNat 64 o) (bs.drop o) := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_drop]
  exact h _ (by simp at hi; omega)

omit [Labels] in
/-- The first `n` of bytes at `a`. -/
theorem _root_.X86.BytesAt.take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (n : Nat) :
    BytesAt d a (bs.take n) := fun i hi => by
  rw [List.getElem_take]
  exact h _ (by simp at hi; omega)

end

end X86.Sym
