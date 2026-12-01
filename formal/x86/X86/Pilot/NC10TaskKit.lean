module

public import X86.Pilot.NC10Entry
public import X86.Pilot.NC10TaskWalks

/-!
# `New_call_10`'s task turn: the cuts between the task head and the tail, and what every step keeps

Three cuts of the task turn besides `NC10Model`'s: after `vec!` (56, `At56`), after `tasks[t]` is read (61, `At61`),
and the tail with only the words the tail needs (464, `AtTail`, which `At464` gives; the walk from 61 reaches 464
for an empty task without writing the stage loop's words). `Nc` is what a walk or a callee of the turn may write:
the frame and window, the registry, bytes that were not data memory at the entry; task rows (`DoneR`) are kept by
it (`done_keep`), from `Pre`'s columns apart from all three.
-/

namespace X86.Pilot.NC10TaskKit

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10Entry
  X86.Pilot.NC10TaskWalks

@[expose] public section

section
variable [AllocModel]

/-- What a step of the turn may write: the frame and window, the registry, bytes not data memory at the entry. -/
def Nc (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (WB m) (WIN + 384) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- A byte of the window or the frame below the return address, as numbers, is `Nc`. -/
theorem nc_of_nat {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h1 : (WB m).toNat ≤ q.toNat)
    (h2 : q.toNat < (G m).toNat + 384) : Nc m q := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  exact .inl ((inRange_iff (by omega_only [g1, g2])).mpr ⟨h1, by omega_only [g1, h2]⟩)

/-- A walk's writes in the frame below the return address (`frR`'s form) are `Nc`. -/
theorem nc_frR {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 384)) = true) {q : BitVec 64}
    (h : ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) : Nc m q := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨p, hp, h1, h2⟩ := h
  have := List.all_eq_true.mp hl p hp
  simp only [decide_eq_true_eq] at this
  exact nc_of_nat hpre (by omega_only [g1, h1]) (by omega_only [this, h2])

/-- A byte of a range inside the window and the frame is `Nc`. -/
theorem nc_in {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (h1 : (WB m).toNat ≤ a.toNat) (h2 : a.toNat + n ≤ (G m).toNat + 384) {q : BitVec 64} (h : InRange a n q) :
    Nc m q := by
  rw [inRange_iff hnw] at h
  exact nc_of_nat hpre (by omega_only [h, h1]) (by omega_only [h, h2])

theorem nc_xt {m : MachineData} {t : Nat} {q : BitVec 64} (h : Nc m q) : XT m t q := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

theorem xt_mono {m : MachineData} {t t' : Nat} (ht : t ≤ t') {q : BitVec 64} (h : XT m t q) : XT m t' q := by
  rcases h with h | h | h | ⟨u, h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨u, h1, by omega, h3⟩))

/-- A byte of a column of a task in range is not `Nc`. -/
theorem col_notNc {m : MachineData} (hpre : Pre m) {t k i : Nat} (ht : InT m t) (hk : k < nch m t)
    (hi : i < 8 * colN m t k) : ¬Nc m (colP m t k + BitVec.ofNat 64 i) := by
  have hnw := hpre.colNw t ht k hk
  rintro (h | h | h)
  · exact (hpre.fCol t ht k hk).notIn0 hpre.fNw hnw (by omega) hi h
  · exact (hpre.rCol t ht k hk).notIn0 base_nw hnw (Nat.le_refl _) hi h
  · have := hpre.colMap t ht k hk i hi
    rw [h] at this
    exact absurd this (by decide)

/-- **Task rows kept** through a change within `Nc`. -/
theorem done_keep {m : MachineData} (hpre : Pre m) {cv : Cv} {t r : Nat} (ht : InT m t) {d d' : DataMem}
    (hD : DoneR cv m t r d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → Nc m q) :
    DoneR cv m t r d' := fun k hk i hi hl => by
  refine (hf.word fun j hj hx => ?_).trans (hD k hk i hi hl)
  have hc := hpre.colLen t ht k hk
  have e : colP m t k + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j = colP m t k + BitVec.ofNat 64 (8 * i + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e] at hx
  exact col_notNc hpre ht hk (by omega) (hX _ hx)

/-- All tasks before `t` done, kept through a change within `Nc`. -/
theorem dones_keep {m : MachineData} (hpre : Pre m) {cv : Cv} {t : Nat} (ht : t ≤ eOf m) {d d' : DataMem}
    (hD : ∀ t', sOf m ≤ t' → t' < t → DoneR cv m t' (lenOf m t') d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → Nc m q) :
    ∀ t', sOf m ≤ t' → t' < t → DoneR cv m t' (lenOf m t') d' := fun t' h1 h2 =>
  done_keep hpre ⟨h1, by omega⟩ (hD t' h1 h2) hf hX

end

/-! ## The stage count -/

theorem subW (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem nstS_eval [Labels] (E : Env) (L : Sym) : (nstS L).eval E = BitVec.ofNat 64 (((L.eval E).toNat + 63) / 64) := by
  simp only [nstS, Sym.eval, SBool.eval, subW]
  apply BitVec.eq_of_toNat_eq
  have hx := (L.eval E).isLt
  have hand : (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (L.eval E)) (BitVec.ofNat 64 63)).toNat =
      (L.eval E).toNat % 64 := by
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat]
    rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hshr : (BinOp.apply .shr .W64 (L.eval E) (BitVec.ofNat 64 6)).toNat = (L.eval E).toNat / 64 := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
    rw [show (L.eval E).ushiftRight 6 = L.eval E >>> 6 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  by_cases h0 : (L.eval E).toNat % 64 = 0
  · have hc : CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (L.eval E))
        (BitVec.ofNat 64 63)) (BitVec.ofNat 64 1) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, hand, BitVec.toNat_ofNat, decide_eq_true_eq, Width.bits]
      omega
    simp only [hc, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat, hshr]
    omega
  · have hc : CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (L.eval E))
        (BitVec.ofNat 64 63)) (BitVec.ofNat 64 1) = false := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, hand, BitVec.toNat_ofNat, decide_eq_false_iff_not, Width.bits]
      omega
    simp only [hc, Bool.false_eq_true, ite_false, BitVec.toNat_sub, BitVec.toNat_ofNat, hshr]
    omega


/-! ## Objects the turn reads -/

section
variable [AllocModel]

/-- A byte of an object apart from the frame and window, the registry and every column, data memory at the entry,
is not in `XT`. -/
theorem obj_notXT {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hmap : Mapped m.dmem a n) (hW : Apart (WB m) (WIN + 392) a n) (hR : Apart base size a n)
    (hC : ∀ t', InT m t' → ∀ k < nch m t', Apart (colP m t' k) (8 * colN m t' k) a n) {t : Nat} (ht : t ≤ eOf m)
    {i : Nat} (hi : i < n) : ¬XT m t (a + BitVec.ofNat 64 i) := by
  rintro (h | h | h | ⟨t', h1, h2, k, hk, h⟩)
  · exact hW.notIn0 hpre.fNw hnw (by omega) hi h
  · exact hR.notIn0 base_nw hnw (Nat.le_refl _) hi h
  · have := hmap i hi
    rw [h] at this
    exact absurd this (by decide)
  · exact (hC t' ⟨h1, by omega⟩ k hk).notIn0 (hpre.colNw t' ⟨h1, by omega⟩ k hk) hnw (Nat.le_refl _) hi h

/-- A word of such an object keeps its entry value. -/
theorem obj_word {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hmap : Mapped m.dmem a n) (hW : Apart (WB m) (WIN + 392) a n) (hR : Apart base size a n)
    (hC : ∀ t', InT m t' → ∀ k < nch m t', Apart (colP m t' k) (8 * colN m t' k) a n) {t : Nat} (ht : t ≤ eOf m)
    {d : DataMem} (hf : SameOutside m.dmem d (XT m t)) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => obj_notXT hpre hnw hmap hW hR hC ht (i := o + j) (by omega)
    (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)

/-- `&width`'s word. -/
theorem width_word {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (XT m t)) : word d (widthP m) = word m.dmem (widthP m) := by
  have h := obj_word hpre hpre.wNw hpre.wMap hpre.fW hpre.rW (fun t' h k hk => hpre.colW t' h k hk) ht hf
    (o := 0) (by decide)
  rwa [BitVec.add_zero] at h

/-- A word of the tasks' array. -/
theorem tasks_word {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (XT m t)) {o : Nat} (ho : o + 8 ≤ 24 * tlenOf m) :
    word d (tasksP m + BitVec.ofNat 64 o) = word m.dmem (tasksP m + BitVec.ofNat 64 o) :=
  obj_word hpre hpre.tNw hpre.tMap hpre.fT hpre.rT (fun t' h k hk => hpre.colT t' h k hk) ht hf ho

/-- A word of task `u`'s chunks. -/
theorem chunks_word {m : MachineData} (hpre : Pre m) {u : Nat} (hu : InT m u) {t : Nat} (ht : t ≤ eOf m)
    {d : DataMem} (hf : SameOutside m.dmem d (XT m t)) {o : Nat} (ho : o + 8 ≤ 16 * nch m u) :
    word d (chP m u + BitVec.ofNat 64 o) = word m.dmem (chP m u + BitVec.ofNat 64 o) :=
  obj_word hpre (hpre.chNw u hu) (hpre.chMap u hu) (hpre.fCh u hu) (hpre.rCh u hu)
    (fun t' h k hk => hpre.colCh t' h k hk u hu) ht hf ho

end

/-! ## The cuts -/

/-- The task's words with `staged` at `(c, p)` after `vec!`. -/
def wsV (m : MachineData) (t : Nat) (c p : BitVec 64) : List (Nat × BitVec 64) :=
  wsT m t ++ [(312, c), (320, p), (328, BitVec.ofNat 64 (64 * widthOf m))]

/-- The words the tail needs: the task's and the vector's capacity and pointer. -/
def wsL (m : MachineData) (t : Nat) (c p : BitVec 64) : List (Nat × BitVec 64) := wsT m t ++ [(312, c), (320, p)]

section
variable [AllocModel] [XHostV]

/-- **After `vec!`** (directive 56) in task `t`, `staged` at `(c, p)`: RBX `&tasks[t]`. -/
structure At56 (k : Nat) (cv : Cv) (m : MachineData) (t : Nat) (c p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 56)
  lo : sOf m ≤ t
  hi : t < eOf m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = tv m t
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = widthP m
  stg : Stg m st.data.dmem c p
  cf : CallFrame m (G m) (wsV m t c p) st.data
  frame : SameOutside m.dmem st.data.dmem (XT m t)
  done : ∀ t', sOf m ≤ t' → t' < t → DoneR cv m t' (lenOf m t') st.data.dmem

/-- **After `tasks[t]` is read** (directive 61): RAX the chunks, RBP their count, the chunks at frame offset 24. -/
structure At61 (k : Nat) (cv : Cv) (m : MachineData) (t : Nat) (c p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 61)
  lo : sOf m ≤ t
  hi : t < eOf m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rax : reg st.data .rax = chP m t
  rbp : reg st.data .rbp = word m.dmem (tv m t + BitVec.ofNat 64 16)
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = widthP m
  stg : Stg m st.data.dmem c p
  cf : CallFrame m (G m) (wsV m t c p ++ [(24, chP m t)]) st.data
  frame : SameOutside m.dmem st.data.dmem (XT m t)
  done : ∀ t', sOf m ≤ t' → t' < t → DoneR cv m t' (lenOf m t') st.data.dmem

/-- **The tail** (directive 464) with only the words it needs. -/
structure AtTail (k : Nat) (cv : Cv) (m : MachineData) (t : Nat) (c p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 464)
  lo : sOf m ≤ t
  hi : t < eOf m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = widthP m
  stg : Stg m st.data.dmem c p
  cf : CallFrame m (G m) (wsL m t c p) st.data
  frame : SameOutside m.dmem st.data.dmem (XT m (t + 1))
  done : ∀ t', sOf m ≤ t' → t' ≤ t → DoneR cv m t' (lenOf m t') st.data.dmem

theorem AtTail.of_464 {k : Nat} {cv : Cv} {m : MachineData} {t : Nat} {c p : BitVec 64} {st : MachineState}
    (h : At464 k cv m t c p st) : AtTail k cv m t c p st :=
  ⟨h.pc, h.lo, h.hi, h.rsp, h.r12, h.r13, h.stg, ⟨WordsAt.sub h.cf.words fun q hq => by
    simp only [wsL, wsS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq)), h.cf.df, h.cf.kept⟩, h.frame, h.done⟩

end


/-! ## `staged` and the frame's words through a walk -/

section
variable [AllocModel]

/-- `staged`'s buffer kept by a change keeping data memory and the registry. -/
theorem Stg.keep {m : MachineData} {d d' : DataMem} {c p : BitVec 64} (h : Stg m d c p) (hk : Kept d d')
    (hl : ∀ q, live d' q = live d q) : Stg m d' c p :=
  ⟨h.ge, h.lt, fun hc => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.blk hc
    exact ⟨a1, a2, a3.of_kept hk, a4, a5, (hl p).trans a6⟩⟩

/-- The registry kept by a walk writing the frame (`frR`'s form). -/
theorem live_walk {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 392)) = true)
    (hf : SameOutside d d' (fun q => ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2)) :
    ∀ q, live d' q = live d q := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  have fR := hpre.fR
  have bN := (base_nw : NoWrap base size)
  unfold Apart at fR
  unfold NoWrap at bN
  refine MallocKit.live_eq hf fun i hi ⟨p, hp, h1, h2⟩ => ?_
  have := List.all_eq_true.mp hl p hp
  simp only [decide_eq_true_eq] at this
  rw [toNat_add_ofNat _ _ (by omega_only [bN, hi])] at h1 h2
  omega_only [fR, g1, h1, h2, this, hi]

end

/-- The stage head's words at stage 0 from the task's, `staged`'s and the chunks' and those the walk writes. -/
theorem wsJ0_of {m : MachineData} {t : Nat} {c p : BitVec 64} {d : DataMem}
    (h1 : WordsAt d (G m) (wsV m t c p ++ [(24, chP m t)]))
    (h2 : WordsAt d (G m) [(168, BitVec.ofNat 64 t), (32, chP m t + BitVec.ofNat 64 (16 * nch m t)),
      (80, BitVec.ofNat 64 (16384 * t + 256 * 0)), (112, BitVec.ofNat 64 (512 * 0)),
      (16, BitVec.ofNat 64 (64 * widthOf m)), (88, p), (152, BitVec.ofNat 64 (4096 * t)),
      (176, BitVec.ofNat 64 (nst m t))]) : WordsAt d (G m) (wsJ m t c p 0) := fun q hq => by
  simp only [wsJ, wsS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (h | h | h | h | h | h | h | h | h) | h | h | h | h
  · exact h1 q (by simp [wsV, h])
  all_goals subst h
  all_goals first | (apply h1; simp [wsV]; done) | (apply h2; simp; done)

end

end X86.Pilot.NC10TaskKit
