module

public import X86.Pilot.NC7Steps7

/-!
# `New_call_7`: what the inputs' loops keep

Changes in the frame, the windows and the state (`WS`) keep `TF` (`TF.step`) and the done slots (`Done.keepW`); the
state's words through a change elsewhere (`Loaded.keep`) or a column's store (`Loaded.col`); the rows buffer's turn
(`RowsAt.step`). The committed rows read (145, `K145`) and the inputs' end (238, `A238`).
-/

namespace X86.Pilot.NC7Steps8

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps2
  X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7

@[expose] public section

variable [XHostV] [AllocModel]

/-- Where the inputs' loops write: the frame and windows below the return address, the state. -/
def WS (m : MachineData) (sP : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (WB m) (WIN + 41712) q ∨ InRange sP 102400 q

/-- A block allocated since the entry is apart from the frame and windows. -/
theorem blk_apart {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    (hn : 0 < n) : Apart p n (WB m) (WIN + 41720) :=
  AllocZeroed.fresh_apart ⟨hb.nw, hb.fresh, hb.map, hb.rg⟩ hn hpre.fMap (by omega) hpre.fNw

omit [XHostV] [AllocModel] in
theorem slot_lt {m : MachineData} {g' : Nat} (h1 : sOf m ≤ g') (h2 : g' < eOf m) {o : Nat} (ho : o < 24) :
    24 * (g' - sOf m) + o < 24 * (eOf m - sOf m) := by
  have : 24 * (g' - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- **A slot done stays done** through a change at `Out` bytes or in a block apart from the slot's block. -/
theorem Done.keepW {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {g' : Nat}
    (hD : Done m g' d) (h1 : sOf m ≤ g') (h2 : g' < eOf m) {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    (hpD : Apart p n (word d (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → Out m d q ∨ InRange p n q) (hk : Kept d d')
    (hl : live d' (word d (slot m g' + BitVec.ofNat 64 8)) = live d (word d (slot m g' + BitVec.ofNat 64 8))) :
    Done m g' d' := by
  have hs : ∀ o, o < 24 → ¬X (slot m g' + BitVec.ofNat 64 o) := fun o ho h => by
    rw [slot_add h1] at h
    rcases hX _ h with h | h
    · exact slot_out hpre hkm (slot_lt h1 h2 ho) h
    · exact notIn_none hb.nw hb.fresh (hpre.oMap _ (slot_lt h1 h2 ho)) h
  have hw : ∀ o, o + 8 ≤ 24 → word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi h => hs (o + i) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
  have hc := hw 0 (by decide)
  rw [BitVec.add_zero] at hc
  have hp := hw 8 (by decide)
  have hB := hD.blk
  refine ⟨hc.trans hD.cap, (hw 16 (by decide)).trans hD.len, ?_, fun j hj => ?_⟩
  · rw [hp]
    exact ⟨hB.ne, hB.nw, hB.map.of_kept hk, hB.rg, hB.fresh, hl.trans hB.lv⟩
  · rw [hp, ← hD.val j hj]
    refine hf.word fun i hi h => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases hX _ h with h | h
    · exact blk_out hpre hB (i := 8 * j + i) (by omega) h
    · exact not_inRange_of_apart hpD.symm hB.nw hb.nw (by omega) h

/-- A done slot's words through a change at `Out` bytes or in a block. -/
theorem slot_wordW {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {g' : Nat}
    (h1 : sOf m ≤ g') (h2 : g' < eOf m) {p : BitVec 64} {n : Nat} (hb : Blk m d p n) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → Out m d q ∨ InRange p n q) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, slot_add h1] at h
    rcases hX _ h with h | h
    · exact slot_out hpre hkm (slot_lt h1 h2 (by omega)) h
    · exact notIn_none hb.nw hb.fresh (hpre.oMap _ (slot_lt h1 h2 (by omega))) h

/-- **The task's facts through a change at `WS` bytes** but `keep`'s byte, the frame's words kept. -/
theorem TF.step {m : MachineData} (hpre : Pre m) {g : Nat} {sP uP : BitVec 64} {ws ws' : List (Nat × BitVec 64)}
    {d d' : MachineData} (h : TF m g sP uP ws d) (hcf : CallFrame m (G m) ws' d')
    (hsp : rspOf d' = G m + BitVec.ofNat 64 8) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ q, X q → WS m sP q) (hk : Kept d.dmem d'.dmem) (h23 : ¬X (G m + BitVec.ofNat 64 23)) :
    TF m g sP uP ws' d' := by
  have hkm := h.cf.kept
  have hO : ∀ q, X q → Out m d.dmem q ∨ InRange sP 102400 q := fun q hq => (hX q hq).imp_left .inl
  have hreg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hq => by
    rcases hX _ hq with h' | h'
    · exact not_inRange_of_apart hpre.fR.symm base_nw hpre.fNw hi (h'.mono (by omega))
    · exact not_inRange_of_apart h.sB.rg.symm base_nw h.sB.nw hi h'
  have hl := MallocKit.live_eq hf hreg
  have hgi := h.hi
  refine ⟨h.lo, h.hi, hcf, hsp, fun g' h1 h2 => ?_, ?_,
    ⟨h.sB.ne, h.sB.nw, h.sB.map.of_kept hk, h.sB.rg, h.sB.fresh, (hl sP).trans h.sB.lv⟩,
    ⟨h.uB.ne, h.uB.nw, h.uB.map.of_kept hk, h.uB.rg, h.uB.fresh, (hl uP).trans h.uB.lv⟩, h.su,
    fun g' h1 h2 => ?_, fun g' h1 h2 => ?_, ?_⟩
  · exact Done.keepW hpre hkm (h.done g' h1 h2) h1 (by omega) h.sB (h.sD g' h1 h2) hf hO hk (hl _)
  · refine (h.frame.trans hf).mono fun q hq => ?_
    rcases hq with hq | hq
    · exact hq
    rcases hX q hq with h' | h'
    · exact .inl h'
    · refine .inr (.inr (.inr ?_))
      rcases hm : m.dmem.get? q with _ | x
      · rfl
      · exact absurd h' (notIn_none h.sB.nw h.sB.fresh (by rw [hm]; rfl))
  · rw [slot_wordW hpre hkm h1 (by omega) h.sB hf hO (by decide)]
    exact h.sD g' h1 h2
  · rw [slot_wordW hpre hkm h1 (by omega) h.sB hf hO (by decide)]
    exact h.uD g' h1 h2
  · rw [hf _ h23]
    exact h.keep

/-- A frame word outside a changed range of the frame is kept. -/
theorem fw_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lo n o : Nat}
    (hf : SameOutside d d' (InRange (G m + BitVec.ofNat 64 lo) n)) (h1 : o + 8 ≤ lo ∨ lo + n ≤ o)
    (h2 : lo + n < 41720) (h3 : o + 8 ≤ 41720) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact notIn_fr2 hpre (by omega) h2 (by omega) h

/-- The frame's words outside `[lo, hi)`. -/
def wsOff (ws : List (Nat × BitVec 64)) (lo hi : Nat) : Bool :=
  ws.all fun p => decide (p.1 + 8 ≤ lo) || decide (hi ≤ p.1 ∧ p.1 + 8 ≤ 41720)

theorem ws_off {m : MachineData} (hpre : Pre m) {ws : List (Nat × BitVec 64)} {lo hi : Nat}
    (hw : wsOff ws lo hi = true) {o n : Nat} (h1 : lo ≤ o) (h2 : o + n ≤ hi) (h3 : hi < 41720) :
    ∀ p ∈ ws, ∀ j < 8, ¬InRange (G m + BitVec.ofNat 64 o) n (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj h
  have hq := List.all_eq_true.mp hw p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact notIn_fr2 hpre (by omega) (by omega) (by omega) h

omit [XHostV] [AllocModel] in
theorem wsB_off (m : MachineData) (g : Nat) (sP uP : BitVec 64) : wsOff (wsB m g sP uP) 184 696 = true := by
  simp [wsOff, wsB, wsG, wsE, wsX]

/-- The state's words through a change in the frame and windows. -/
theorem Loaded.keep {m : MachineData} (hpre : Pre m) {g : Nat} {sP : BitVec 64} {l w : Nat} {d d' : DataMem}
    (hb : Blk m d sP 102400) (h : Loaded m g sP l w d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (WB m) (WIN + 41712) q) : Loaded m g sP l w d' := fun k hk => by
  rw [← h k hk]
  refine hf.word fun i hi hq => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
  exact not_inRange_of_apart (blk_apart hpre hb (by decide)) hb.nw hpre.fNw (i := 8 * k + i) (by omega)
    ((hX _ hq).mono (by omega))

omit [XHostV] [AllocModel] in
/-- **A column stored**: lane `l`'s words `w` (at `4096 l + 8 w + 64 i`) loaded, the rest kept. -/
theorem Loaded.col {m : MachineData} {g : Nat} {sP : BitVec 64} {l w : Nat} (hl : l < 25) (hw : w < 8)
    {d d' : DataMem} (hnw : NoWrap sP 102400) (h : Loaded m g sP l w d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → ∃ i < 64, InRange (sP + BitVec.ofNat 64 (4096 * l + 8 * w + 64 * i)) 8 q)
    (hv : ∀ i < 64, word d' (sP + BitVec.ofNat 64 (4096 * l + 8 * w + 64 * i)) =
      load (inpOf m) g (512 * l + 8 * i + w)) : Loaded m g sP l (w + 1) d' := fun k hk => by
  by_cases hc : k / 512 = l ∧ k % 8 = w
  · have e : 4096 * l + 8 * w + 64 * (k % 512 / 8) = 8 * k := by omega
    have e2 : 512 * l + 8 * (k % 512 / 8) + w = k := by omega
    rw [← e, hv _ (by omega), e2]
    split
    · rfl
    · next h' => exact absurd (.inr ⟨hc.1, by omega⟩) h'
  · have hiff : (k / 512 < l ∨ (k / 512 = l ∧ k % 8 < w + 1)) ↔ (k / 512 < l ∨ (k / 512 = l ∧ k % 8 < w)) := by
      clear hf hX hv h hnw
      constructor <;> intro h' <;> omega
    rw [hf.word fun j hj hq => ?_, h k hk]
    · simp only [hiff]
    · obtain ⟨i, hi, hq⟩ := hX _ hq
      unfold NoWrap at hnw
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hq
      omega

/-- **The rows buffer's turn**: row `i` written, the rows before it kept. -/
theorem RowsAt.step {m : MachineData} (hpre : Pre m) {g l w i : Nat} (hi : i < 64) {d d' : DataMem}
    (h : RowsAt m g l w i d) (hf : SameOutside d d' (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8))
    (hv : word d' (G m + BitVec.ofNat 64 (184 + 8 * i)) = inpOf m (512 * g + 64 * w + i) l) :
    RowsAt m g l w (i + 1) d' := fun i' hi' => by
  rcases Nat.lt_or_ge i' i with h' | h'
  · rw [fw_keep hpre hf (by omega) (by omega) (by omega)]
    exact h i' h'
  · obtain rfl : i' = i := by omega
    exact hv

/-- **Committed inputs, the rows read** (145): block `w`'s 64 rows in the buffer. -/
structure K145 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (l w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 145)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  com : inW m 0 ≠ 0
  l25 : l < 25
  w8 : w < 8
  kl : KL m g sP l st.data
  r9 : reg st.data .r9 = BitVec.ofNat 64 (w + 1)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (512 * g + 64 * w)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g + 64 * w)
  r15 : reg st.data .r15 = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w))
  r13 : reg st.data .r13 = sP + BitVec.ofNat 64 (4096 * l + 8 * w)
  rows : RowsAt m g l w 64 st.data.dmem
  st0 : Loaded m g sP l w st.data.dmem

/-- **The inputs loaded** (238): every lane of the state. -/
structure A238 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 238)
  tf : TF m g sP uP (wsB m g sP uP) st.data
  st0 : Loaded m g sP 25 0 st.data.dmem

end

end X86.Pilot.NC7Steps8
