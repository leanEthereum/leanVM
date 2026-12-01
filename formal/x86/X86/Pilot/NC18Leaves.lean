module

public import X86.Pilot.LeavesModel

/-!
# `Formula::leaves` from a caller: its precondition and its leaves across a change

`leaves` reads `self`, its terms, their columns' headers and words, and read-only tables (`Avoid`: none of them in
`X`). Across a change of memory outside `X` that keeps the data memory, with the argument registers, RSP and DF the
same, `LeavesModel.Pre` still holds and every leaf is the same (`tr`).
-/

namespace X86.Pilot.NC18Leaves

open X86.Sym X86.Pilot.LeavesModel

@[expose] public section

variable [XHostV]

/-- None of the `n` bytes from `a` is in `X`. -/
def Out (X : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop := ∀ j < n, ¬X (a + BitVec.ofNat 64 j)

/-- Column `c`'s header and the words `leaves` reads of it. -/
def ColAv (v : MachineData) (X : BitVec 64 → Prop) (c : Nat) : Prop := Out X (hA v c) 16 ∧ Out X (dataA v c) (8 * wn v)

/-- **What `leaves` reads at `v` misses `X`**: `self`, the tables, each term and its columns. -/
structure Avoid (v : MachineData) (X : BitVec 64 → Prop) : Prop where
  self : Out X (selfP v) 64
  on : Out X onesT 128
  g : Out X gT 16
  p3 : Out X p3T 4
  p4 : Out X p4T 4
  r : Out X AccReduce.T 16
  lo : Out X GPow.loT 524288
  hi : Out X GPow.hiT 524288
  mt : Out X GPow.mT 8
  terms : zN v < rowsN v → ∀ t < termsN v, Out X (tA v t) 40 ∧ (tag v t ≠ 2 → ColAv v X (tI v t)) ∧
    (tag v t = 1 → ColAv v X (tJ v t))

/-- The registers `leaves` reads. -/
def args : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]

section
variable {v v' : MachineData} {X : BitVec 64 → Prop}

omit [XHostV] in
theorem wd (hf : SameOutside v.dmem v'.dmem X) {a : BitVec 64} {n o : Nat} (h : Out X a n) (ho : o + 8 ≤ n) :
    word v'.dmem (a + BitVec.ofNat 64 o) = word v.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

omit [XHostV] in
theorem wd0 (hf : SameOutside v.dmem v'.dmem X) {a : BitVec 64} {n : Nat} (h : Out X a n) (ho : 8 ≤ n) :
    word v'.dmem a = word v.dmem a := by
  have := wd hf h (o := 0) ho
  simpa only [BitVec.add_zero] using this

/-- The registers and the reads' words the same: the derived values the same. -/
structure Same (v v' : MachineData) (X : BitVec 64 → Prop) : Prop where
  regs : ∀ r ∈ args, reg v' r = reg v r
  hf : SameOutside v.dmem v'.dmem X
  av : Avoid v X

theorem Same.e_sw (h : Same v v' X) {o : Nat} (ho : o + 8 ≤ 64) : sw v' o = sw v o := by
  unfold sw selfP
  rw [show v'.regs.get64 .rsi = v.regs.get64 .rsi from h.regs .rsi (by simp [args])]
  exact wd h.hf h.av.self ho

theorem Same.e_self (h : Same v v' X) : selfP v' = selfP v := h.regs .rsi (by simp [args])
theorem Same.e_cols (h : Same v v' X) : colsP v' = colsP v := h.regs .rdx (by simp [args])
theorem Same.e_ncols (h : Same v v' X) : colsN v' = colsN v := by
  unfold colsN; rw [show v'.regs.get64 .rcx = v.regs.get64 .rcx from h.regs .rcx (by simp [args])]
theorem Same.e_z (h : Same v v' X) : zW v' = zW v := h.regs .r8 (by simp [args])
theorem Same.e_zN (h : Same v v' X) : zN v' = zN v := by unfold zN; rw [h.e_z]
theorem Same.e_rsp (h : Same v v' X) : rspOf v' = rspOf v := h.regs .rsp (by simp [args])
theorem Same.e_out (h : Same v v' X) : outP v' = outP v := h.regs .rdi (by simp [args])
theorem Same.e_T (h : Same v v' X) : T v' = T v := by unfold T; rw [h.e_rsp]
theorem Same.e_rows (h : Same v v' X) : rowsN v' = rowsN v := by unfold rowsN; rw [h.e_sw (by decide)]
theorem Same.e_termsN (h : Same v v' X) : termsN v' = termsN v := by unfold termsN; rw [h.e_sw (by decide)]
theorem Same.e_termsP (h : Same v v' X) : termsP v' = termsP v := by unfold termsP; rw [h.e_sw (by decide)]
theorem Same.e_nN (h : Same v v' X) : nN v' = nN v := by unfold nN; rw [h.e_rows, h.e_zN]
theorem Same.e_wn (h : Same v v' X) : wn v' = wn v := by unfold wn; rw [h.e_nN]
theorem Same.e_tA (h : Same v v' X) (t : Nat) : tA v' t = tA v t := by unfold tA; rw [h.e_termsP]
theorem Same.e_hA (h : Same v v' X) (c : Nat) : hA v' c = hA v c := by unfold hA; rw [h.e_cols]

theorem Same.e_tw (h : Same v v' X) (hz : zN v < rowsN v) {t : Nat} (ht : t < termsN v) {o : Nat} (ho : o + 8 ≤ 40) :
    tw v' t o = tw v t o := by
  unfold tw
  rw [h.e_tA]
  exact wd h.hf (h.av.terms hz t ht).1 ho

theorem Same.e_tag (h : Same v v' X) (hz : zN v < rowsN v) {t : Nat} (ht : t < termsN v) : tag v' t = tag v t := by
  unfold tag; rw [h.e_tw hz ht (by decide)]
theorem Same.e_tI (h : Same v v' X) (hz : zN v < rowsN v) {t : Nat} (ht : t < termsN v) : tI v' t = tI v t := by
  unfold tI; rw [h.e_tw hz ht (by decide)]
theorem Same.e_tJ (h : Same v v' X) (hz : zN v < rowsN v) {t : Nat} (ht : t < termsN v) : tJ v' t = tJ v t := by
  unfold tJ; rw [h.e_tw hz ht (by decide)]

theorem Same.e_colData (h : Same v v' X) {c : Nat} (hc : ColAv v X c) : colData v' c = colData v c := by
  unfold colData; rw [h.e_hA]; exact wd0 h.hf hc.1 (by decide)
theorem Same.e_colLen (h : Same v v' X) {c : Nat} (hc : ColAv v X c) : colLen v' c = colLen v c := by
  unfold colLen; rw [h.e_hA, wd h.hf hc.1 (o := 8) (by decide)]
theorem Same.e_dataA (h : Same v v' X) {c : Nat} (hc : ColAv v X c) : dataA v' c = dataA v c := by
  unfold dataA; rw [h.e_colData hc, h.e_z]

theorem Same.e_ld (h : Same v v' X) {c : Nat} (hc : ColAv v X c) {e : Nat} (he : e < 8) : ld v' c e = ld v c e := by
  unfold ld
  rw [h.e_nN, h.e_dataA hc]
  split
  · exact wd h.hf hc.2 (by unfold wn; omega)
  · rfl

theorem Same.e_gLo (h : Same v v' X) {i : Nat} (hi : i < 65536) : GPow.gLo v' i = GPow.gLo v i := by
  unfold GPow.gLo; exact wd h.hf h.av.lo (by omega)
theorem Same.e_gHi (h : Same v v' X) {i : Nat} (hi : i < 65536) : GPow.gHi v' i = GPow.gHi v i := by
  unfold GPow.gHi; exact wd h.hf h.av.hi (by omega)

theorem Same.e_gz (h : Same v v' X) : gz v' = gz v := by
  unfold gz
  simp only [h.e_zN]
  split
  · exact h.e_gLo (by omega)
  · rw [h.e_gLo (Nat.mod_lt _ (by decide)), h.e_gHi (by omega)]

theorem Same.e_kT (h : Same v v' X) (hz : zN v < rowsN v) {t : Nat} (ht : t < termsN v) {e : Nat} (he : e < 8) :
    kT v' t e = kT v t e := by
  have ha := h.av.terms hz t ht
  unfold kT
  rw [h.e_tag hz ht, h.e_tI hz ht, h.e_tJ hz ht]
  by_cases h0 : tag v t = 0
  · simp only [h0, ↓reduceIte]
    exact h.e_ld (ha.2.1 (by omega)) he
  by_cases h1 : tag v t = 1
  · simp only [h1, ↓reduceIte, Nat.one_ne_zero]
    rw [h.e_ld (ha.2.1 (by omega)) he, h.e_ld (ha.2.2 h1) he]
  · simp only [h0, h1, ↓reduceIte]

theorem Same.e_wT (h : Same v v' X) (hz : zN v < rowsN v) {t : Nat} (ht : t < termsN v) {c : Nat} (hc : c < 2) :
    wT v' t c = wT v t c := by
  unfold wT
  rw [h.e_tag hz ht, h.e_tw hz ht (by omega), h.e_gz]

theorem Same.e_dotW (h : Same v v' X) (hz : zN v < rowsN v) {e c j : Nat} (he : e < 8) (hc : c < 2) :
    dotW v' e c j = dotW v e c j := by
  unfold dotW
  rw [h.e_termsN]
  suffices ∀ (l : List Nat), (∀ t ∈ l, t < termsN v) → ∀ a,
      l.foldl (fun a t => a ^^^ (BitVec.clmul (wT v' t c) (kT v' t e)).extractLsb' (64 * j) 64) a =
        l.foldl (fun a t => a ^^^ (BitVec.clmul (wT v t c) (kT v t e)).extractLsb' (64 * j) 64) a from
    this _ (fun t ht => List.mem_range.mp ht) 0
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons t l ih =>
    intro hl a
    simp only [List.foldl_cons]
    have ht := hl t (List.mem_cons_self ..)
    rw [h.e_wT hz ht hc, h.e_kT hz ht he]
    exact ih (fun t' h' => hl t' (List.mem_cons_of_mem _ h')) _

/-- **Every leaf the same.** -/
theorem Same.e_leafW (h : Same v v' X) {e c : Nat} (he : e < 8) (hc : c < 2) : leafW v' e c = leafW v e c := by
  unfold leafW
  rw [h.e_rows, h.e_zN, h.e_nN]
  split
  · rfl
  · split
    · rw [h.e_dotW (by omega) he hc, h.e_dotW (by omega) he hc, h.e_sw (by omega)]
    · rfl

theorem Same.e_colOk (h : Same v v' X) {t c : Nat} (hc : ColAv v X c)
    (hk : Kept v.dmem v'.dmem) (ho : ColOk v t c) : ColOk v' t c := by
  have e1 := h.e_hA c
  have e2 := h.e_dataA hc
  have e3 := h.e_wn
  have e4 := h.e_T
  have e5 := h.e_tA t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.e_ncols]; exact ho.lt
  · rw [h.e_zN, e3, h.e_colLen hc]; exact ho.len
  · rw [e1]; exact ho.hMap.of_kept hk
  · rw [e1]; exact ho.hNw
  · rw [e2, e3]; exact ho.dMap.of_kept hk
  · rw [e2, e3]; exact ho.dNw
  · rw [e1, e4]; exact ho.hT
  · rw [e2, e3, e4]; exact ho.dT
  · rw [e1, e2, e3]; exact ho.hd
  · rw [e1, e5]; exact ho.ht
  · rw [e2, e3, e5]; exact ho.dt
  · rw [e1]; exact ho.hg
  · rw [e2, e3]; exact ho.dg

/-- **The precondition the same**, the data memory and DF kept. -/
theorem Same.e_pre (h : Same v v' X) (hk : Kept v.dmem v'.dmem) (hdf : v'.df = v.df) (hp : Pre v) : Pre v' := by
  have av := h.av
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.onAt.of_sameOutside h.hf av.on, hp.onNw,
    hp.gAt.of_sameOutside h.hf av.g, hp.gNw, hp.p3At.of_sameOutside h.hf av.p3, hp.p3Nw,
    hp.p4At.of_sameOutside h.hf av.p4, hp.p4Nw, hp.rMap.of_kept hk, hp.rNw, ?_, ?_, hp.lMap.of_kept hk, hp.lNw,
    hp.hMap.of_kept hk, hp.hNw, hp.mAt.of_sameOutside h.hf av.mt, hp.mNw, ?_, ?_⟩
  · rw [h.e_rsp]; exact hp.kLo
  · rw [h.e_T]; exact hp.kMap.of_kept hk
  · rw [h.e_T]; exact hp.kNw
  · rw [h.e_rsp]; exact hp.al
  · rw [hdf]; exact hp.df
  · rw [h.e_self]; exact hp.sMap.of_kept hk
  · rw [h.e_self]; exact hp.sNw
  · rw [h.e_out]; exact hp.oMap.of_kept hk
  · rw [h.e_out]; exact hp.oNw
  · rw [wd0 h.hf av.r (by decide)]; exact hp.r0
  · rw [wd h.hf av.r (o := 8) (by decide)]; exact hp.r1
  · rw [h.e_T, h.e_self, h.e_out]; exact hp.sep
  · intro hz t ht
    rw [h.e_zN, h.e_rows] at hz
    rw [h.e_termsN] at ht
    have ho := hp.terms hz t ht
    have ha := av.terms hz t ht
    have eg := h.e_tag hz ht
    have e5 := h.e_tA t
    refine ⟨by rw [eg]; exact ho.kind, by rw [e5]; exact ho.tMap.of_kept hk, by rw [e5]; exact ho.tNw,
      by rw [e5, h.e_T]; exact ho.tT, fun h2 => ?_, fun h1 => ?_, fun h1 => ?_⟩
    · rw [eg] at h2
      rw [h.e_tI hz ht]
      exact h.e_colOk (ha.2.1 h2) hk (ho.colI h2)
    · rw [eg] at h1
      rw [h.e_tJ hz ht]
      exact h.e_colOk (ha.2.2 h1) hk (ho.colJ h1)
    · rw [eg] at h1
      rw [h.e_tJ hz ht, h.e_tI hz ht, h.e_hA, h.e_dataA (ha.2.1 (by omega)), h.e_wn]
      exact ho.hjdi h1

end

end

end X86.Pilot.NC18Leaves
