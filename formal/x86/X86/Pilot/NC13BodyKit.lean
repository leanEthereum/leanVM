module

public import X86.Pilot.NC13BodyInv
public import X86.Cfg.TacKit
public import X86.Pilot.NC13Steps3b

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): what the task body's steps share

The callees' labels; what a write to the stack keeps of a cut (`tc_keep`, outside the frame words the cuts read,
`Prot`); a walk's frame as intervals (`walkF`); the bytes the task reads, kept (`rdW`); `known` over memory that agrees
on its ranges (`known_congr`); a write of the current group's values (`tc_grp`).
-/

namespace X86.Pilot.NC13BodyKit

open X86.Sym X86.Cfg X86.Pilot.NC13Model X86.Pilot.NC13Inv X86.Pilot.NC13Task X86.Pilot.NC13Steps2
  X86.Pilot.NC13BodyInv X86.Pilot.NC13Steps3b

@[expose] public section

def knownL : Label := "_RNvNtCs6aX68PUoJQI_19stable_lean_vm_core3gkr5known"
def mulL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"
def lanesL : Label := "_RNvMNtCsfbRHrTo4UN0_17stable_primitives11multilinearNtB2_7SplitEq5lanes"
def addL : Label := "_RNvNtCs6aX68PUoJQI_19stable_lean_vm_core3gkr11add_message"

section
variable [XHostV]

/-- The frame words every cut reads: the task (48), the constants (96..224), the messages (512..704), the slices
(744..800). -/
def Prot (m : MachineData) (p : BitVec 64) : Prop :=
  (G m).toNat + 48 ≤ p.toNat ∧ p.toNat < (G m).toNat + 56 ∨ (G m).toNat + 96 ≤ p.toNat ∧ p.toNat < (G m).toNat + 224 ∨
    (G m).toNat + 512 ≤ p.toNat ∧ p.toNat < (G m).toNat + 704 ∨
    (G m).toNat + 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 800

/-- A frame word kept by writes off its 8 bytes. -/
theorem fwd_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 2368) (hX : ∀ p, X p → p.toNat < (G m).toNat + o ∨ (G m).toNat + o + 8 ≤ p.toNat) :
    fwd m d' o = fwd m d o := by
  have e := g_add hpre (o := o) (by omega)
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  exact keepW hf (by rw [e]; omega) fun p hp => by rw [e]; exact hX p hp

/-- **A cut through writes to the stack** off the frame words the cuts read. -/
theorem tc_keep {m : MachineData} (hpre : PreX m) {b task t J : Nat} {d d' : MachineData} (h : TC m b task t J d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p, X p → (Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p)
    (hrsp : rspOf d' = G m + BitVec.ofNat 64 32) (hrbp : d'.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (hcf : CallFrame m (SA m) (svWs m) d') : TC m b task t J d' := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hZ : ∀ p, X p → InRange (Z m) 8200 p := fun p hp => by
    have := hX p hp
    rw [inRange_iff (by omega)]
    omega
  have hk : ∀ o, o + 8 ≤ 2368 → (48 ≤ o ∧ o + 8 ≤ 56 ∨ 96 ≤ o ∧ o + 8 ≤ 224 ∨ 512 ≤ o ∧ o + 8 ≤ 704 ∨
      744 ≤ o ∧ o + 8 ≤ 800) → fwd m d'.dmem o = fwd m d.dmem o := fun o ho hp =>
    fwd_keep hP hf ho fun p hq => by
      have := hX p hq
      unfold Prot at this
      omega
  have c2 := h.c2
  refine ⟨hrsp, hrbp, hcf, cst_keep hP h.cst hf fun p hp => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.lo, h.hi, h.ge,
    h.lt, ?_, ?_, fun t' ht' => ?_, fun t' ht' c hc w hw => ?_, (h.frame.trans hf).mono fun p hp => ?_,
    prog_keep hpre (Nat.le_of_lt h.lt) h.prog hf hZ, fun task' t' j' h1 hg q hq => ?_,
    fun t' j' hg hb q hq => ?_⟩
  · have := hX p hp
    unfold Prot at this
    omega
  · rw [hk 136 (by decide) (by omega)]; exact c2.c136
  · rw [hk 144 (by decide) (by omega)]; exact c2.c144
  · rw [hk 152 (by decide) (by omega)]; exact c2.c152
  · rw [hk 168 (by decide) (by omega)]; exact c2.c168
  · rw [hk 184 (by decide) (by omega)]; exact c2.c184
  · rw [hk 192 (by decide) (by omega)]; exact c2.c192
  · rw [hk 200 (by decide) (by omega)]; exact c2.c200
  · rw [hk 208 (by decide) (by omega)]; exact c2.c208
  · rw [hk 216 (by decide) (by omega)]; exact c2.c216
  · rw [hk 48 (by decide) (by omega)]; exact h.w48
  · rw [hk 160 (by decide) (by omega)]; exact h.w160
  · rw [hk (744 + 16 * t') (by omega) (by omega), hk (752 + 16 * t') (by omega) (by omega)]
    exact h.sl t' ht'
  · rw [hk (512 + 64 * t' + 16 * c + 8 * w) (by omega) (by omega)]
    exact h.msg t' ht' c hc w hw
  · exact hp.elim id fun hp => .inl (.inr (.inr (hZ p hp)))
  · rw [grp_keep hpre hg hq hf hZ]
    exact h.old task' t' j' h1 hg q hq
  · rw [grp_keep hpre hg hq hf hZ]
    exact h.cur t' j' hg hb q hq

/-- The ranges of a decided `lim`, as numbers past `g`. -/
def LimX (g : Nat) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, g + q.2.1 ≤ p.toNat ∧ p.toNat < g + q.2.2

omit [XHostV] in
theorem limX_cons {g : Nat} {q : Nat × Nat × Nat} {lim : List (Nat × Nat × Nat)} {p : BitVec 64} :
    LimX g (q :: lim) p ↔ (g + q.2.1 ≤ p.toNat ∧ p.toNat < g + q.2.2) ∨ LimX g lim p := by
  unfold LimX
  simp only [List.mem_cons, exists_eq_or_imp]

omit [XHostV] in
theorem limX_nil {g : Nat} {p : BitVec 64} : ¬ LimX g [] p := by
  unfold LimX
  simp

/-- **A walk writing the frame's region**: the saves kept, the bytes written as numbers. -/
theorem walkF [Labels] {m : MachineData} (hpre : Pre m) {st : MachineState} {d : MachineData}
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    {lim : List (Nat × Nat × Nat)} (hR : R[0]? = some (G m, 2368))
    (hm : Match (Env.ofMachine st.data R vars ret) S d) (hwf : (Env.ofMachine st.data R vars ret).WF)
    (hw : writesWithin S lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2368)) = true)
    (hcf : CallFrame m (SA m) (svWs m) st.data) :
    CallFrame m (SA m) (svWs m) d ∧ SameOutside st.data.dmem d.dmem (LimX (G m).toNat lim) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hf : SameOutside st.data.dmem d.dmem (LimX (G m).toNat lim) :=
    frR hm hwf hw hR (List.all_eq_true.mpr fun q hq => by
      have := List.all_eq_true.mp hl q hq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      simp [this.1])
  have hin : ∀ p, LimX (G m).toNat lim p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 2368 :=
    fun p ⟨q, hq, h1, h2⟩ => by
      have := List.all_eq_true.mp hl q hq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      omega
  exact ⟨hcf.keep hf (fun p hp j hj h => svWs_G hpre p hp j hj (hin _ h)) hm.df (hm.kept hwf), hf⟩

/-! ## What the task reads -/

/-- A written byte is apart from the rows, `ones`, the table and `eq`. -/
theorem wr_rd {m : MachineData} (hpre : PreX m) {p : BitVec 64} (h : Wr m p) :
    (∀ t < 3, ¬ InRange (rowsP m t) (16 * (rowsN m t).toNat) p ∧ ¬ InRange (onesP m t) (16 * onesN m t) p) ∧
      ¬ InRange AccReduce.T 16 p ∧ (eqS m ≠ 0 → ¬ InRange (eqS m) 56 p) := by
  by_cases hz : InRange (Z m) 8200 p
  · exact hpre.zRd p hz
  · exact (hpre.wAp p h hz).2

omit [XHostV] in
/-- A word of a range no write reaches keeps its entry value. -/
theorem rdW {m : MachineData} {d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside m.dmem d X)
    {P : BitVec 64} {n : Nat} (hap : ∀ p, X p → ¬ InRange P n p) (hn : NoWrap P n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (P + BitVec.ofNat 64 o) = word m.dmem (P + BitVec.ofNat 64 o) := by
  unfold NoWrap at hn
  have e : (P + BitVec.ofNat 64 o).toNat = P.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine keepW hf (by rw [e]; omega) fun p hp => ?_
  have h := hap p hp
  rw [inRange_iff (by omega)] at h
  rw [e]
  omega

end

/-! ## `known` over memory that agrees on its ranges -/

section
variable {d d' : DataMem} {P key : BitVec 64} {len : Nat}

theorem halve_lt : ∀ size base, 0 < size →
    base ≤ GkrKnown.halve d P key size base ∧ GkrKnown.halve d P key size base < base + size := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base hs
    rw [GkrKnown.halve]
    by_cases h1 : size ≤ 1
    · simp only [h1, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      by_cases hc : (word d (P + BitVec.ofNat 64 (16 * (base + size / 2) + 8))).toNat < key.toNat
      · simp only [hc, ↓reduceIte]
        have := ih (size - size / 2) (by omega) (base + size / 2) (by omega)
        omega
      · simp only [hc, ↓reduceIte]
        have := ih (size - size / 2) (by omega) base (by omega)
        omega

theorem halve_congr (h8 : ∀ i < len, word d (P + BitVec.ofNat 64 (16 * i + 8)) =
    word d' (P + BitVec.ofNat 64 (16 * i + 8))) :
    ∀ size base, base + size ≤ len → GkrKnown.halve d P key size base = GkrKnown.halve d' P key size base := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base hb
    conv => lhs; rw [GkrKnown.halve]
    conv => rhs; rw [GkrKnown.halve]
    by_cases h1 : size ≤ 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      rw [h8 (base + size / 2) (by omega)]
      by_cases hc : (word d' (P + BitVec.ofNat 64 (16 * (base + size / 2) + 8))).toNat < key.toNat
      · simp only [hc, ↓reduceIte]
        exact ih _ (by omega) _ (by omega)
      · simp only [hc, ↓reduceIte]
        exact ih _ (by omega) _ (by omega)

theorem search_congr (h8 : ∀ i < len, word d (P + BitVec.ofNat 64 (16 * i + 8)) =
    word d' (P + BitVec.ofNat 64 (16 * i + 8))) : GkrKnown.search d P key len = GkrKnown.search d' P key len := by
  unfold GkrKnown.search
  split
  · rfl
  · rw [halve_congr h8 len 0 (by omega)]
    have := (halve_lt (d := d') (P := P) (key := key) len 0 (by omega)).2
    rw [h8 _ (by omega)]

theorem known_congr (h0 : ∀ i < len, word d (P + BitVec.ofNat 64 (16 * i)) = word d' (P + BitVec.ofNat 64 (16 * i)))
    (h8 : ∀ i < len, word d (P + BitVec.ofNat 64 (16 * i + 8)) = word d' (P + BitVec.ofNat 64 (16 * i + 8)))
    (first n : BitVec 64) : GkrKnown.known d P len first n = GkrKnown.known d' P len first n := by
  unfold GkrKnown.known
  simp only
  rw [search_congr h8]
  by_cases hi : GkrKnown.search d' P (first + n) len < len
  · rw [h0 _ hi]
  · simp [hi]

end

section
variable [XHostV]

/-- `known` on tree `t`'s `ones` after writes the task makes. -/
theorem known_keep {m : MachineData} (hpre : PreX m) {d : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d X) (hX : ∀ p, X p → Wr m p) {t : Nat} (ht : t < 3) (first n : BitVec 64) :
    GkrKnown.known d (onesP m t) (onesN m t) first n = GkrKnown.known m.dmem (onesP m t) (onesN m t) first n := by
  have hn := hpre.oNw t ht
  have hap : ∀ p, X p → ¬ InRange (onesP m t) (16 * onesN m t) p := fun p hp => ((wr_rd hpre (hX p hp)).1 t ht).2
  exact known_congr (fun i hi => rdW hf hap hn (by omega)) (fun i hi => rdW hf hap hn (by omega)) first n

/-! ## The current group's values written -/

/-- **A cut through writes of group `j` of tree `t` and to the stack**, each of the group's words as it was or its
final value: the cut kept, groups `j'` before `J`. -/
theorem tc_grp {m : MachineData} (hpre : PreX m) {b task t J j : Nat} {d d' : MachineData} (h : TC m b task t J d)
    (hg : Grp m b task t j) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p, X p → InRange (grA m t task j) 1024 p ∨
      ((Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p))
    (hv : ∀ q < 128, word d'.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
      word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) ∨
      word d'.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q)
    (hrsp : rspOf d' = G m + BitVec.ofNat 64 32) (hrbp : d'.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (hcf : CallFrame m (SA m) (svWs m) d') : TC m b task t J d' := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hgn := hP.gNw b task t j hg
  have hgz := hpre.zGrp b task t j hg
  have hgo := hP.goAp b task t j hg
  unfold NoWrap at hgn
  unfold Apart at hgz hgo
  -- `X` as numbers: inside the group or the stack.
  have hXn : ∀ p, X p → ((grA m t task j).toNat ≤ p.toNat ∧ p.toNat < (grA m t task j).toNat + 1024) ∨
      ((Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p) := fun p hp => by
    rcases hX p hp with h | h
    · rw [inRange_iff (by omega)] at h
      exact .inl h
    · exact .inr h
  -- A word apart from the group and the stack is kept.
  have hkeep : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 →
      (a.toNat + 8 ≤ (grA m t task j).toNat ∨ (grA m t task j).toNat + 1024 ≤ a.toNat) →
      (a.toNat + 8 ≤ (Z m).toNat ∨ (Z m).toNat + 8200 ≤ a.toNat) → word d'.dmem a = word d.dmem a :=
    fun a ha h1 h2 => keepW hf ha fun p hp => by
      have := hXn p hp
      omega
  -- Another group's word is kept.
  have hother : ∀ b' task' t' j', Grp m b' task' t' j' → (task', t', j') ≠ (task, t, j) → ∀ q < 128,
      word d'.dmem (grA m t' task' j' + BitVec.ofNat 64 (8 * q)) =
        word d.dmem (grA m t' task' j' + BitVec.ofNat 64 (8 * q)) := fun b' task' t' j' hg' hne q hq => by
    have ha := hP.gAp b task t j b' task' t' j' hg hg' (Ne.symm hne)
    have hn' := hP.gNw b' task' t' j' hg'
    have hz' := hpre.zGrp b' task' t' j' hg'
    unfold Apart at ha hz'
    unfold NoWrap at hn'
    have e : (grA m t' task' j' + BitVec.ofNat 64 (8 * q)).toNat = (grA m t' task' j').toNat + 8 * q :=
      toNat_add_ofNat _ _ (by omega)
    exact hkeep _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  -- A group's word: the same group as written, or another's kept.
  have hgrp : ∀ b' task' t' j', Grp m b' task' t' j' → ∀ q < 128,
      word d.dmem (grA m t' task' j' + BitVec.ofNat 64 (8 * q)) = grpW m t' task' j' q →
      word d'.dmem (grA m t' task' j' + BitVec.ofNat 64 (8 * q)) = grpW m t' task' j' q :=
    fun b' task' t' j' hg' q hq h0 => by
      by_cases hne : (task', t', j') = (task, t, j)
      · simp only [Prod.mk.injEq] at hne
        obtain ⟨rfl, rfl, rfl⟩ := hne
        rcases hv q hq with h1 | h1
        · rw [h1, h0]
        · exact h1
      · rw [hother b' task' t' j' hg' hne q hq, h0]
  have hk : ∀ o, o + 8 ≤ 2368 → (48 ≤ o ∧ o + 8 ≤ 56 ∨ 96 ≤ o ∧ o + 8 ≤ 224 ∨ 512 ≤ o ∧ o + 8 ≤ 704 ∨
      744 ≤ o ∧ o + 8 ≤ 800) → fwd m d'.dmem o = fwd m d.dmem o := fun o ho hp =>
    fwd_keep hP hf ho fun p hq => by
      rcases hXn p hq with h1 | ⟨h1, h2, h3⟩
      · omega
      · unfold Prot at h3
        omega
  have c2 := h.c2
  have hO := hP.outNw
  have hZO := hpre.zOut
  unfold NoWrap at hO
  unfold Apart at hZO
  refine ⟨hrsp, hrbp, hcf, cst_keep hP h.cst hf fun p hp => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.lo, h.hi, h.ge,
    h.lt, ?_, ?_, fun t' ht' => ?_, fun t' ht' c hc w hw => ?_, (h.frame.trans hf).mono fun p hp => ?_,
    ⟨fun b' h1 h2 t' ht' c hc w hw => ?_, fun b' task' t' j' h2 hg' q hq => hgrp b' task' t' j' hg' q hq
      (h.prog.grp b' task' t' j' h2 hg' q hq)⟩,
    fun task' t' j' h1 hg' q hq => hgrp b task' t' j' hg' q hq (h.old task' t' j' h1 hg' q hq),
    fun t' j' hg' hb q hq => hgrp b task t' j' hg' q hq (h.cur t' j' hg' hb q hq)⟩
  · rcases hXn p hp with h1 | ⟨h1, h2, h3⟩
    · omega
    · unfold Prot at h3
      omega
  · rw [hk 136 (by decide) (by omega)]; exact c2.c136
  · rw [hk 144 (by decide) (by omega)]; exact c2.c144
  · rw [hk 152 (by decide) (by omega)]; exact c2.c152
  · rw [hk 168 (by decide) (by omega)]; exact c2.c168
  · rw [hk 184 (by decide) (by omega)]; exact c2.c184
  · rw [hk 192 (by decide) (by omega)]; exact c2.c192
  · rw [hk 200 (by decide) (by omega)]; exact c2.c200
  · rw [hk 208 (by decide) (by omega)]; exact c2.c208
  · rw [hk 216 (by decide) (by omega)]; exact c2.c216
  · rw [hk 48 (by decide) (by omega)]; exact h.w48
  · rw [hk 160 (by decide) (by omega)]; exact h.w160
  · rw [hk (744 + 16 * t') (by omega) (by omega), hk (752 + 16 * t') (by omega) (by omega)]
    exact h.sl t' ht'
  · rw [hk (512 + 64 * t' + 16 * c + 8 * w) (by omega) (by omega)]
    exact h.msg t' ht' c hc w hw
  · refine hp.elim id fun hp => ?_
    rcases hX p hp with h1 | h1
    · exact .inr ⟨task, t, j, Nat.lt_succ_self _, hg, h1⟩
    · refine .inl (.inr (.inr ?_))
      rw [inRange_iff (by omega)]
      omega
  · have hbl := h.lt
    have e : (outB m + BitVec.ofNat 64 (192 * b' + 64 * t' + 16 * c + 8 * w)).toNat =
        (outA m (sOf m)).toNat + 192 * (b' - sOf m) + (64 * t' + 16 * c + 8 * w) := by
      rw [show 192 * b' + 64 * t' + 16 * c + 8 * w = 192 * b' + (64 * t' + 16 * c + 8 * w) by omega]
      exact outW_nat hP h1 (by omega) (by omega)
    have hlt : 192 * (b' - sOf m) + 192 ≤ 192 * (eOf m - sOf m) := by
      have : b' - sOf m + 1 ≤ eOf m - sOf m := by omega
      omega
    rw [← h.prog.out b' h1 h2 t' ht' c hc w hw]
    unfold outA at e
    exact keepW hf (by rw [e]; omega) fun p hp => by
      rw [e]
      rcases hXn p hp with h3 | ⟨h3, h4, -⟩ <;> omega

omit [XHostV] in
/-- Group `j` done: the cut's groups grow by it. -/
theorem tc_next {m : MachineData} {b task t j : Nat} {d : MachineData} (h : TC m b task t j d)
    (hv : ∀ q < 128, word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q) :
    TC m b task t (j + 1) d :=
  { h with
    cur := fun t' j' hg hb => by
      by_cases he : t' = t ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := he
        exact hv
      · refine h.cur t' j' hg (hb.elim (fun hb => .inl ?_) .inr)
        unfold Before at hb ⊢
        omega }

end

end

end X86.Pilot.NC13BodyKit
