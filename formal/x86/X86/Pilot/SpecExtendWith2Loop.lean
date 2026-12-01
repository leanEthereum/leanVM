module

public import X86.Pilot.SpecExtendWith2Defs
public meta import X86.Sym

/-!
# `Vec<F64>::spec_extend_with` (zeros): the fill loop

`LHead`: the machine at the loop's head, room made, slots `0..i` past the old elements zero. `turn`: one slot, back
to the head or to the return (`len += n`). `fromHead`: the loop by `Sym.loop`, to the return.
-/

namespace X86.Pilot.SpecExtendWith2

open X86.Sym X86.Code.F.Spec_extend_with_e5b0e19e X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

theorem end_eq (p w : BitVec 64) : p + w * BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (8 * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem slot_eq (p : BitVec 64) (l i : Nat) :
    p + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 i * BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (8 * (l + i)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem stepC_eval [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {i n : Nat} (hi : i < n) (hn : n < 2 ^ 64) (hr14 : reg d .r14 = BitVec.ofNat 64 n)
    (hrcx : reg d .rcx = BitVec.ofNat 64 i) {b : Bool}
    (hb : (SBool.not (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval
      (Env.ofMachine d R vars ret) = b) : b = true ↔ i + 1 ≠ n := by
  rw [← hb]
  show (!(CmpOp.apply .eq .W64 (reg d .r14) (BinOp.apply .add .W64 (reg d .rcx) (BitVec.ofNat 64 1)))) = true ↔ _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hr14, hrcx, ← BitVec.ofNat_add, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  constructor
  · intro h h'
    exact h (by rw [h'])
  · intro h h'
    apply h
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm

section
variable [AllocModel] [XHostV]

/-- At the loop's head: room made, slots `0..i` zero. -/
structure LHead (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  lt : i < nOf m
  rax : reg st.data .rax = ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * lenOf m)
  rcx : reg st.data .rcx = BitVec.ofNat 64 i
  rsi : reg st.data .rsi = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = selfOf m
  r14 : reg st.data .r14 = nB m
  kept : ∀ q ∈ kept4, reg st.data q = reg m q
  room : Room 8 (nOf m) m.dmem st.data.dmem (selfOf m)
  len : word st.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  done : ∀ t < i, word st.data.dmem (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * (lenOf m + t))) = 0
  frame : SameOutside m.dmem st.data.dmem (Chg m st.data.dmem)
  words : WordsAt st.data.dmem (F m) (ws m)
  data : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome
  df : st.data.df = false

/-- The slot of turn `i`. -/
def slot (m : MachineData) (d : DataMem) (i : Nat) : BitVec 64 :=
  ptrW d (selfOf m) + BitVec.ofNat 64 (8 * (lenOf m + i))

/-- What a turn's writes (the slot, and the length at the exit) leave. -/
structure Aft (m : MachineData) (i : Nat) (d : DataMem) : Prop where
  room : Room 8 (nOf m) m.dmem d (selfOf m)
  done : ∀ t < i + 1, word d (ptrW d (selfOf m) + BitVec.ofNat 64 (8 * (lenOf m + t))) = 0
  frame : SameOutside m.dmem d (Chg m d)
  words : WordsAt d (F m) (ws m)
  data : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (d.get? q).isSome
  ptr : ptrW d (selfOf m) = ptrW d (selfOf m)

theorem aft {k : Nat} {m : MachineData} (h : Pre m) {i : Nat} {st : MachineState} (hH : LHead k m i st)
    {d : DataMem} (hf : SameOutside st.data.dmem d (fun q => InRange (slot m st.data.dmem i) 8 q ∨
      InRange (selfOf m + BitVec.ofNat 64 16) 8 q)) (hk : Kept st.data.dmem d)
    (hz : word d (slot m st.data.dmem i) = 0) :
    Aft m i d ∧ ptrW d (selfOf m) = ptrW st.data.dmem (selfOf m) ∧
      capW d (selfOf m) = capW st.data.dmem (selfOf m) := by
  have g := roomGeo h hH.room (by have := hH.lt; omega)
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have hlt := hH.lt
  have gle := g.le
  have hlen : lenOf m = lenW m.dmem (selfOf m) := rfl
  have pN := g.pNw
  have pS := g.pS
  have pW := g.pW
  have pG := g.pG
  have sN := h.hdr.sNw
  have sG := h.hdr.sG
  have sW := h.hdr.sW
  have b0 := base_nw (self := ‹AllocModel›)
  have wGa := h.wG
  have wN := h.wNw
  unfold NoWrap at pN sN b0 wN
  unfold Apart at pS pW pG wGa sG sW
  unfold slot at hf hz
  have hs16 : ∀ j < 16, ¬(InRange (ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * (lenOf m + i))) 8
      (selfOf m + BitVec.ofNat 64 j) ∨ InRange (selfOf m + BitVec.ofNat 64 16) 8 (selfOf m + BitVec.ofNat 64 j)) := by
    intro j hj hx
    rcases hx with hx | hx <;> revert hx <;> range_omega
  have hp : ptrW d (selfOf m) = ptrW st.data.dmem (selfOf m) := by
    unfold ptrW
    refine hf.word fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs16 _ (by omega)
  have hc : capW d (selfOf m) = capW st.data.dmem (selfOf m) := by
    unfold capW; rw [hf.word fun j hj => hs16 j (by omega)]
  refine ⟨⟨hH.room.post hf hk hs16 (fun j hj hx => ?_) (fun j hj hx => ?_), fun t ht => ?_,
    (hH.frame.trans hf).mono fun q hq => ?_, hH.words.keep hf fun p hp i hi hx => ?_,
    fun q hq hs => hk _ (hH.data q hq hs), rfl⟩, hp, hc⟩
  · rcases hx with hx | hx <;> revert hx <;> range_omega
  · rcases hx with hx | hx <;> revert hx <;> range_omega
  · rw [hp]
    rcases Nat.lt_or_ge t i with ht' | ht'
    · rw [hf.word fun j hj hx => by rcases hx with hx | hx <;> revert hx <;> range_omega]
      exact hH.done t ht'
    · obtain rfl : t = i := by omega
      exact hz
  · unfold Chg at hq ⊢
    rw [hp, hc]
    rcases hq with hq | (hq | hq)
    · exact hq
    · refine .inr (.inr (.inl ?_))
      revert hq
      range_omega
    · refine .inl ?_
      revert hq
      range_omega
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rcases hx with hx <;> revert hx <;> range_omega

end

end

end X86.Pilot.SpecExtendWith2
