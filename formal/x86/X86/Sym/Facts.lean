module

public import X86.Sym.Sound.Vec
public import X86.Spec.Frame
public import X86.Spec.Word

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

/-- **A pointer's value**: the region's base and the offset. -/
theorem eval_ptr {r : Nat} {b : BitVec 64} {sz : Nat} (h : env.regions[r]? = some (b, sz)) (n : Nat) :
    (Sym.ptr r (n : Int)).eval env = b + BitVec.ofNat 64 n := by
  show env.base r + BitVec.ofInt 64 (n : Int) = _
  rw [Env.base_eq h, BitVec.ofInt_natCast]

/-- The writes of `S` lie in bytes `[lo, hi)` of a region `r` for some `(r, lo, hi)` of `lim`. -/
def writesWithin (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  S.mem.all fun w => lim.any fun p => p.1 == w.r && decide (p.2.1 ≤ w.off) && decide (w.off + w.n ≤ p.2.2)

/-- **The frame of a walk, by ranges**: memory outside the ranges of `lim` is as it was. -/
theorem Match.sameOutside_within (hm : Match env S m) (hwf : env.WF) {lim : List (Nat × Nat × Nat)}
    (h : writesWithin S lim = true) :
    SameOutside env.mem0 m.dmem fun a => ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2 := by
  refine (hm.sameOutside hwf).mono fun a ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
  obtain ⟨p, hp, hpw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpw
  obtain ⟨⟨hr, hlo⟩, hle⟩ := hpw
  exact ⟨p, hp, b, sz, hr ▸ hb, by omega, by omega⟩

/-- **The frame of a walk, in one region**: where every range of `lim` lies in bytes `[lo, hi)` of region `r`, memory
outside them is as it was. -/
theorem Match.sameOutside_range (hm : Match env S m) (hwf : env.WF) {lim : List (Nat × Nat × Nat)}
    (h : writesWithin S lim = true) {r : Nat} {b : BitVec 64} {sz lo hi : Nat} (hb : env.regions[r]? = some (b, sz))
    (hnw : NoWrap b hi) (hlim : lim.all (fun p => p.1 == r && decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) :
    SameOutside env.mem0 m.dmem (InRange (b + BitVec.ofNat 64 lo) (hi - lo)) := by
  unfold NoWrap at hnw
  refine (hm.sameOutside_within hwf h).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => ?_
  have hp' := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
  obtain ⟨⟨hr, hlo⟩, hhi⟩ := hp'
  rw [hr, hb, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A leaf's branch condition, by membership. -/
theorem CondsOk.of_mem {cs : List (SBool × Bool)} (h : CondsOk env cs) {c : SBool} {b : Bool} (hm : (c, b) ∈ cs) :
    c.eval env = b :=
  mem_of_allOf h hm

/-- The callee-saved registers as at the walk's start. -/
def csOk (S : SState) : Bool := ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all fun q => S.reg q == some (.reg q)

/-- **The callee-saved registers** a walk leaves as `csOk` says are the environment's. -/
theorem Match.calleeSaved (hm : Match env S m) (h : csOk S = true) :
    ∀ r, calleeSaved r = true → m.regs.get64 r = env.regs r := by
  intro r hr
  have hq : ∀ q ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), S.reg q = some (.reg q) := by
    simpa [csOk, List.all_eq_true] using h
  have hmem : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64) := by
    cases r <;> simp [X86.calleeSaved] at hr ⊢
  exact hm.regs r _ (hq r hmem)

/-- **A leaf function's return**: from a walk over `Env.ofMachine d R` whose region `r` is the `sz` bytes from the
entry's return address, returning through it with RSP 8 above, the return address as at the entry. -/
theorem Match.ret_frame {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} {m : MachineData} (hm : Match (Env.ofMachine d R vars ret) S st.data) {r sz : Nat}
    (hr : R[r]? = some (rspOf m, sz)) (hmap : Mapped d.dmem (rspOf m) sz) (h8 : 8 ≤ sz)
    (hret : X86.word d.dmem (rspOf m) = X86.word m.dmem (rspOf m))
    (hsp : S.reg .rsp = some (.ptr r 8))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load r 0 8).eval (Env.ofMachine d R vars ret))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 := by
  refine ⟨?_, ?_⟩
  · rw [hpc, show (Sym.load r 0 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).load r 0 8 from rfl,
      load_eq hr hmap h8, BitVec.add_zero, hret]
    rfl
  · rw [show rspOf st.data = _ from hm.regs .rsp _ hsp]
    exact eval_ptr (env := Env.ofMachine d R vars ret) (r := r) (sz := sz) hr 8

omit [Labels] in
/-- The bytes of a mapped word. -/
theorem _root_.X86.get?_of_word {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (word d a) i) := by
  have hl : (Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)]).load 0 0 8 = word d (a + BitVec.ofNat 64 0) :=
    load_eq (m := ({ dmem := d } : MachineData)) (R := [(a, 8)]) (r := 0) rfl hmap (by decide)
  rw [BitVec.add_zero] at hl
  have hb := byteOf_load (env := Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)]) (r := 0) (off := 0) hi
    (by decide)
  rw [hl, Nat.zero_add, show (Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)]).base 0 = a from rfl] at hb
  rw [hb]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
  show d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0)
  rw [hy]
  rfl

/-- **Words of initial memory a proof knows**: 8-byte descriptions whose words are their values. -/
theorem Match.withKnownWords (hm : Match env S m) {ks : List Write}
    (hk : ∀ w ∈ ks, w.n = 8 ∧ ∃ b sz, env.regions[w.r]? = some (b, sz) ∧
      Mapped env.mem0 (b + BitVec.ofNat 64 w.off) 8 ∧ X86.word env.mem0 (b + BitVec.ofNat 64 w.off) = w.v.eval env) :
    Match env (S.withKnownList ks) m :=
  { hm with
    known := fun w hw i hi => by
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨hn, b, sz, hb, hmap, hword⟩ := hk w hw
        rw [Env.base_eq hb, add_ofNat_add, get?_of_word hmap (by omega), hword]
      · exact hm.known w hw i hi }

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

omit [Labels] in
/-- `BZHI` at a count below 64: the low bits of the source. -/
theorem bzhi_toNat (x y : BitVec 64) (hy : (low .W8 y).toNat < 64) :
    (BinOp.apply .bzhi .W64 x y).toNat = x.toNat % 2 ^ (low .W8 y).toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits, hy, ↓reduceIte]
  rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_shiftLeft, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
    Nat.shiftLeft_eq, Nat.one_mul]
  have hp : 2 ^ (low .W8 y).toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hy
  have hp1 : 1 ≤ 2 ^ (low .W8 y).toNat := Nat.one_le_two_pow
  rw [Nat.mod_eq_of_lt hp, show (2 ^ 64 - 1 + 2 ^ (low .W8 y).toNat) % 2 ^ 64 = 2 ^ (low .W8 y).toNat - 1 by omega]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

end

end X86.Sym
