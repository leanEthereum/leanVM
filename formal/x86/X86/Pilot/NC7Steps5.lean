module

public import X86.Pilot.NC7Steps4
public meta import X86.Code.F.New_call_d2ffa4e2
public meta import X86.Pilot.NC7Walks
public meta import X86.Sym

/-!
# `New_call_7`: a task's head to its first `calloc`

From the head (58): `depth` to frame word 112, the inputs' second word to 24, `keep`'s byte to 23, then
`calloc(102400, 1)` for the state (`A74`, at 74 with the block at RAX).
-/

namespace X86.Pilot.NC7Steps5

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4

@[expose] public section

/-! The head's walk again, with `keep`'s byte. -/

/-- A byte stored by `movzbl` then `movb`. -/
theorem byte_tz (x : BitVec 64) : byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 x)) 0 = byteOf x 0 := by
  unfold byteOf
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

variable [XHostV] [AllocModel]

/-! ## Places -/

theorem len_pos {m : MachineData} (hpre : Pre m) : 0 < lenOf m := by
  have h1 := hpre.d1
  have h2 := hpre.d24
  unfold lenOf NC7Model.outLen
  split
  · decide
  · exact Nat.mul_pos (by decide) (Nat.div_pos h2 (by omega))

/-- The frame's bytes below the return address are the windows'. -/
theorem fr_in0 {m : MachineData} (hpre : Pre m) {lo n : Nat} {q : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 lo) n q)
    (hle : lo + n ≤ 41712) : InRange (WB m) (WIN + 41712) q := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hGl := toNat_add_ofNat (G m) lo (by omega)
  have hi1 := @inRange_iff (G m + BitVec.ofNat 64 lo) q n
  have hi2 := @inRange_iff (WB m) q (WIN + 41712)
  generalize (G m + BitVec.ofNat 64 lo).toNat = a8 at *
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  generalize q.toNat = x at *
  generalize WIN = w at *
  subst hGl
  simp only [← Nat.add_assoc] at hi1 hi2 ⊢
  exact (hi2 (by omega)).mpr (by have := (hi1 (by omega)).mp h; omega)

/-- The callees' window is the windows'. -/
theorem win_in {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = G m) {q : BitVec 64}
    (h : InRange (win d) stack q) : InRange (WB m) (WIN + 41712) q := by
  obtain ⟨e, hG, -⟩ := nums hpre
  have hw : win d = G m - BitVec.ofNat 64 stack := by unfold win; rw [hsp]
  have ht : (G m - BitVec.ofNat 64 stack).toNat = (G m).toNat - stack := toNat_below (by unfold WIN at e; omega)
  have hi1 := @inRange_iff (G m - BitVec.ofNat 64 stack) q stack
  have hi2 := @inRange_iff (WB m) q (WIN + 41712)
  rw [hw] at h
  unfold WIN at e hi2 ⊢
  generalize (G m - BitVec.ofNat 64 stack).toNat = c at *
  generalize (G m).toNat = a at *
  generalize (WB m).toNat = b at *
  generalize q.toNat = x at *
  generalize stack = s at *
  subst ht
  simp only [← Nat.add_assoc] at hi1 hi2 e ⊢
  exact (hi2 (by omega)).mpr (by have := (hi1 (by omega)).mp h; omega)

theorem ax_xt {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m) {g : Nat}
    {q : BitVec 64} (h : AX d q) : XT m g q := by
  rcases h with h | h | h
  · refine .inr (.inr (.inr ?_))
    rcases hm : m.dmem.get? q with _ | x
    · rfl
    · have := hk q (by rw [hm]; rfl)
      rw [h] at this
      exact absurd this (by decide)
  · exact .inr (.inr (.inl h))
  · exact .inl (win_in hpre hsp h)

theorem ax_out {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = G m) {q : BitVec 64} (h : AX d q) :
    Out m d.dmem q := by
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · exact .inl (win_in hpre hsp h)

/-- Bytes the entry maps apart from the frame and windows, the slots and the registry are not `XT`. -/
theorem notXT {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hn : NoWrap a n)
    (hW : Apart (WB m) (WIN + 41720) a n) (hO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) a n)
    (hR : Apart base size a n) {g : Nat} (hg : g ≤ eOf m) : ∀ i < n, ¬XT m g (a + BitVec.ofNat 64 i) := by
  intro i hi h
  rcases h with h | h | h | h
  · exact not_inRange_of_apart hW.symm hn hpre.fNw hi (h.mono (by omega))
  · exact not_inRange_of_apart hO.symm hn hpre.oNw hi (h.mono (Nat.mul_le_mul_left _ (by omega)))
  · exact not_inRange_of_apart hR.symm hn base_nw hi h
  · have := hm i hi
    rw [h] at this
    exact absurd this (by decide)

omit [XHostV] [AllocModel] in
theorem inFrame_of {ws : List (Nat × BitVec 64)} (h : (ws.map Prod.fst).all (· + 8 ≤ 41720) = true) : InFrame ws :=
  fun _ hp => of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem hp))

/-- A frame byte is not `AX`. -/
theorem frame_notAX {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m) {o : Nat}
    (ho : o < 41720) : ¬AX d (G m + BitVec.ofNat 64 o) := by
  have hw : win d = G m - BitVec.ofNat 64 stack := by unfold win; rw [hsp]
  obtain ⟨h1, h2, h3⟩ := frame_byte hpre hk ho
  rintro (h | h | h)
  · rw [h] at h1
    exact absurd h1 (by decide)
  · exact h2 h
  · rw [hw] at h
    exact h3 h

/-- The registry's bytes are not the frame's. -/
theorem reg_notG {m : MachineData} (hpre : Pre m) {lo n : Nat} (hle : lo + n ≤ 41712) :
    ∀ i < size, ¬InRange (G m + BitVec.ofNat 64 lo) n (base + BitVec.ofNat 64 i) := fun i hi h =>
  not_inRange_of_apart hpre.fR.symm base_nw hpre.fNw hi ((fr_in0 hpre h hle).mono (by omega))

/-- A done slot's words through a change at `Out` bytes. -/
theorem slot_word {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {g' : Nat}
    (h1 : sOf m ≤ g') (h2 : g' < eOf m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → Out m d q) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, slot_add h1] at h
    exact slot_out hpre hkm (by
      have : 24 * (g' - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega) (hX _ h)

/-! ## The first `calloc` -/

/-- The task's words past the head: `depth` at 112, the inputs' second word at 24. -/
def ws74 (m : MachineData) (g : Nat) : List (Nat × BitVec 64) :=
  wsG m g ++ [(112, BitVec.ofNat 64 (depthOf m)), (24, inW m 1)]

/-- **After the first `calloc`** (74): the state's block `sP` at RAX, zero, apart from the done slots' blocks. -/
structure A74 (k : Nat) (m : MachineData) (g : Nat) (sP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 74)
  lo : sOf m ≤ g
  hi : g < eOf m
  cf : CallFrame m (G m) (ws74 m g) st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rax : reg st.data .rax = sP
  rbx : reg st.data .rbx = BitVec.ofNat 64 (4096 * g)
  r12 : reg st.data .r12 = inW m 3
  r13 : reg st.data .r13 = inW m 0
  r14 : reg st.data .r14 = inW m 2
  done : ∀ g', sOf m ≤ g' → g' < g → Done m g' st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (XT m g)
  keep : st.data.dmem.get? (G m + BitVec.ofNat 64 23) = some (keepB m)
  sB : Blk m st.data.dmem sP 102400
  sZ : ∀ i < 102400, st.data.dmem.get? (sP + BitVec.ofNat 64 i) = some 0
  sD : ∀ g', sOf m ≤ g' → g' < g →
    Apart sP 102400 (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)

end

end X86.Pilot.NC7Steps5
