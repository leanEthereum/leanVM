module

public import X86.Auto.RoundClassic
public import X86.Auto.RoundWalks
public import X86.Auto.RoundKit
public import X86.Auto.ViewFn
public import X86.Auto.Outer
public import X86.Auto.Leaf
public meta import X86.Auto.RoundWalks
public meta import X86.Sym

/-!
# `Sumcheck::round`: the erased entry, the state's views since the entry

The cuts run over the entry with the two blocks the callees may move erased (`XB`: the stream's and `point`'s,
`At2H.erase`), the outer ranges the callees' window below the frame and the registry (`OA`) with the one-byte ranges
`J` of the bytes the callees allocate and free. `ps` and `self` are regions of the cuts (dirty ranges cover what the
callees write there). The state since the entry is `Ps`: `PSV` over the entry's cells for the transcript `t` and the
stream with `ds` pushed, and the stream's move.
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The bytes the callees may move or write: `ps`, the stream's block and `point`'s. -/
def XB (m : MachineData) (a : BitVec 64) : Prop :=
  In (psOf m, 256) a ∨ InBlk m.dmem (vS (psOf m)) 16 a ∨ InBlk m.dmem (selfOf m) 16 a

/-- The entry with them erased. -/
noncomputable abbrev E0 (m : MachineData) : MachineData := eraseM m (XB m)

/-- The outer ranges: the callees' window below the frame, the registry. -/
noncomputable abbrev OA (m : MachineData) : List (BitVec 64 × Nat) := allocO (E0 m) 112 648

/-- The owned cells the cuts work over: the stack cut into the callees' window with the call's return slot, the
frame's other bytes and the return address with the stack arguments; `ps`, the `Sumcheck`, `point`'s block. -/
def ownI (m : MachineData) : List Rng :=
  [(W 760 m, stack + 656), (R 104 m, 104), (rspOf m, 32), (psOf m, 256), (selfOf m, 40)] ++
    blkCells m.dmem (selfOf m) 16

/-- **The state since the entry** as views: the transcript `t`, the stream with `ds` pushed, the stream's move. -/
def Ps (m : MachineData) (t : T) (ds : List (List (BitVec 64))) (d : DataMem) : Prop :=
  PSV d (ownI m) (ro m) (psOf m) t (ys0 m ++ ds) ∧ VecMov m.dmem d (vS (psOf m)) 16 (FS0 m)

/-- The numbers the views give. -/
theorem geo (hv : PreV m) : Round.Geo m := Round.geo hv.toClassic

omit [XHostV] in
theorem winBase_eq (m : MachineData) : winBase (E0 m) 112 648 = W 760 m := by
  unfold winBase W
  rw [show stack + 648 + 112 = stack + 760 by omega]
  rfl

/-- A cell of the entry's views other than `point`'s block holds no byte of the erased ones. -/
theorem xbOut (hv : PreV m) {c : Rng} (hc : (∃ i, (own m)[i]? = some c ∧ i ≠ 1 ∧ i ≠ 3) ∨ c ∈ ro m) {a : BitVec 64}
    (h : In c a) : ¬XB m a := by
  have hS := hv.ps.sepO
  have hcm : c ∈ own m ++ ro m := by
    rcases hc with ⟨i, hi, -⟩ | hc
    · exact List.mem_append_left _ (List.mem_of_getElem? hi)
    · exact List.mem_append_right _ hc
  rintro (h' | h' | ⟨b, hb, h'⟩)
  · have hps : (own m)[1]? = some (psOf m, 256) := rfl
    have hap : Ap c (psOf m, 256) := by
      rcases hc with ⟨i, hi, hne, -⟩ | hc
      · exact hS.ap_own hi hps hne
      · exact ap_symm (hS.ro _ (List.mem_of_getElem? hps) c hc)
    exact not_in_ap hap (hS.nw c hcm) (hS.nw _ (mem_own hps)) h h'
  · exact hv.ps.sep.notBlk hcm h h'
  · have hb' : (own m)[3]? = some b := by
      unfold blkCells at hb
      split at hb
      · cases hb
      · rename_i h0
        rw [List.mem_singleton] at hb
        subst hb
        unfold own blkCells
        simp [h0]
    have hap : Ap c b := by
      rcases hc with ⟨i, hi, -, hne⟩ | hc
      · exact hS.ap_own hi hb' hne
      · exact ap_symm (hS.ro b (List.mem_of_getElem? hb') c hc)
    exact not_in_ap hap (hS.nw c hcm) (hS.nw b (mem_own hb')) h h'

/-- The window below the frame, at the erased entry. -/
theorem allocWin (hv : PreV m) : AllocWin (E0 m) 112 648 := by
  have hS := hv.ps.sepO
  have hWm : (W 760 m, stack + 792) ∈ own m ++ ro m := by simp [own]
  have e : winBase (E0 m) 112 648 = W 760 m := winBase_eq m
  have h0 := hv.sp
  refine ⟨by show stack + 648 + 112 ≤ (rspOf m).toNat; omega_only [h0], ?_, ?_, ?_, hv.df⟩
  · rw [e]
    intro i hi
    rw [eraseM_out (xbOut hv (.inl ⟨0, rfl, by decide, by decide⟩) (in_off _ (by omega_only [hi])))]
    exact hS.map _ hWm i (by dsimp only; omega_only [hi])
  · rw [e]
    exact (hS.nw _ hWm).mono (by omega)
  · rw [e]
    exact (hS.reg _ hWm).mono (by dsimp only; omega) (Nat.le_refl _)

omit [XHostV] in
theorem r104 {m : MachineData} (h0 : stack + 760 ≤ (rspOf m).toNat) :
    R 104 m = W 760 m + BitVec.ofNat 64 (stack + 656) := by
  apply BitVec.eq_of_toNat_eq
  unfold R W
  have := (rspOf m).isLt
  rw [toNat_add_ofNat _ _ (by rw [toNat_below (by omega_only [h0])]; omega_only [h0, this]),
    toNat_below (by omega_only [h0]), toNat_below (by omega_only [h0])]
  omega_only [h0]

omit [XHostV] [AllocModel] in
theorem rsp_eq104 (m : MachineData) : R 104 m + BitVec.ofNat 64 104 = rspOf m := below_add _ _

/-- The frame below the return slot, and the callees' return slot with it, lie in the stack below the return
address. -/
theorem fWi (hv : PreV m) :
    Wi (R 112 m, 8) (W 760 m, stack + 760) ∧ Wi (R 104 m, 104) (W 760 m, stack + 760) := by
  have g := geo hv
  have h0 := g.h0
  have hW := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  refine ⟨?_, ?_⟩ <;> (show Within _ _ _ _; unfold Within; omega_only [e1, e2, hW, h0])

/-- **A write inside cells `F` of the stack below the return address** (matched into the owned cells `I`, other than
`ps`'s and `self`'s): the state kept, the move extended, `self` unchanged. -/
theorem psGen (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d d' : DataMem} (h : Ps m t ds d)
    {F : List Rng} {I : List Nat} (hF : All2 (WIn (ownI m)) I F) (h3 : 3 ∉ I) (h4 : 4 ∉ I)
    (hFw : ∀ c ∈ F, Wi c (W 760 m, stack + 760)) (hs : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hk : Kept d d') :
    Ps m t ds d' ∧ SameOn d d' (selfOf m, 40) := by
  have g := geo hv
  have hnw : NoWrap (W 760 m) (stack + 760) := by
    have h1 := g.w0
    have h2 := g.hW
    have h3 := g.h0
    unfold NoWrap
    omega_only [h1, h2, h3]
  obtain ⟨hV', hm, hown, -⟩ := h.1.leaf hs hk hF (iS := 3) rfl h3
  refine ⟨⟨hV', (h.2.trans hm).mono fun a ⟨x, hx, h'⟩ => ?_⟩, hown 4 _ rfl h4⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨x, hx, h'⟩
  · exact ⟨(W 760 m, stack + 760), by simp [FS0], in_wi (hFw x hx) hnw h'⟩

/-- **A write inside the frame below the return address**: the state kept, the move extended. -/
theorem psLeaf2 (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d d' : DataMem} (h : Ps m t ds d)
    (hs : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 112)], In c a) (hk : Kept d d') :
    Ps m t ds d' ∧ SameOn d d' (selfOf m, 40) := by
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  have ⟨w1, w2⟩ := fWi hv
  have hs' : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 8), (R 104 m, 104)], In c a := hs.mono fun a ⟨c, hc, h'⟩ => by
    rw [List.mem_singleton] at hc
    subst hc
    have n1 : (R 112 m).toNat + 112 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
    have n2 : (R 112 m).toNat + 8 ≤ 2 ^ 64 := by omega_only [e1, hw0, h0]
    have n3 : (R 104 m).toNat + 104 ≤ 2 ^ 64 := by omega_only [e2, hw0, h0]
    simp only [In] at h'
    rw [inRange_iff n1] at h'
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, In]
    rw [inRange_iff n2, inRange_iff n3]
    omega_only [h', e1, e2, h0]
  have hF : All2 (WIn (ownI m)) [0, 1] [(R 112 m, 8), (R 104 m, 104)] :=
    .cons ⟨_, rfl, by
      show Within _ _ _ _
      unfold Within
      omega_only [e1, hW, h0]⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)
  refine psGen hv h hF (by decide) (by decide) (fun c hc => ?_) hs' hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact w1
  · exact w2

theorem psLeaf (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d d' : DataMem} (h : Ps m t ds d)
    (hs : SameOutside d d' fun a => ∃ c ∈ [(R 112 m, 112)], In c a) (hk : Kept d d') : Ps m t ds d' :=
  (psLeaf2 hv h hs hk).1

/-- **A write inside a callee's window** (`K` bytes below the frame's return slot, `K ≤ stack + 648`): the state
kept, the move extended, `self` unchanged. -/
theorem psWin (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d d' : DataMem} (h : Ps m t ds d) {K : Nat}
    (hK : K ≤ stack + 648) (hs : SameOutside d d' fun a => InRange (R 112 m - BitVec.ofNat 64 K) K a)
    (hk : Kept d d') : Ps m t ds d' ∧ SameOn d d' (selfOf m, 40) := by
  have g := geo hv
  have h0 := g.h0
  have hW := g.hW
  have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e3 : (R 112 m - BitVec.ofNat 64 K).toNat = (rspOf m).toNat - 112 - K := by
    rw [toNat_below (by omega_only [e1, h0, hK])]
    omega_only [e1]
  have hw : Wi (R 112 m - BitVec.ofNat 64 K, K) (W 760 m, stack + 656) := by
    show Within _ _ _ _
    unfold Within
    omega_only [e3, hW, h0, hK]
  refine psGen hv h (F := [(R 112 m - BitVec.ofNat 64 K, K)]) (I := [0]) (.cons ⟨_, rfl, hw⟩ .nil) (by decide)
    (by decide) (fun c hc => ?_) (hs.mono fun a h' => ⟨_, List.mem_singleton_self _, h'⟩) hk
  rw [List.mem_singleton] at hc
  subst hc
  show Within _ _ _ _
  unfold Within
  omega_only [e3, hW, h0, hK]

omit [XHostV] [AllocModel] in
theorem mapped_same {d d' : DataMem} {c : Rng} (hm : Mapped d c.1 c.2) (h : SameOn d d' c) : Mapped d' c.1 c.2 :=
  fun i hi => by rw [h _ (in_off c.1 hi)]; exact hm i hi

omit [XHostV] [AllocModel] in
theorem bytes_same {d d' : DataMem} {c : Rng} {bs : List UInt8} (h : BytesAt d c.1 bs) (hs : SameOn d d' c)
    (hl : bs.length ≤ c.2) : BytesAt d' c.1 bs := fun i hi => by
  rw [hs _ (in_off c.1 (by omega))]
  exact h i hi

/-- **A cell inside the stack cell and apart from its part below the return address** (the arguments, the return
address) unchanged since the entry. -/
theorem stkKeep (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d : DataMem} (h : Ps m t ds d) {c : Rng}
    (hc : Wi c (W 760 m, stack + 792)) (hw : ∀ a, In c a → ¬In (W 760 m, stack + 760) a) :
    SameOn m.dmem d c := by
  intro a ha
  refine h.2.same a fun hx => ?_
  have hS := hv.ps.sepO
  have hm0 : (W 760 m, stack + 792) ∈ own m ++ ro m := by simp [own]
  have hnA := hS.nw _ hm0
  have hA : In (W 760 m, stack + 792) a := in_wi hc hnA ha
  rcases hx with ⟨b, hb, hb'⟩ | ⟨x, hx, hx'⟩ | hreg | hnone
  · exact hv.ps.sep.notBlk hm0 hA ⟨b, hb, hb'⟩
  · simp only [FS0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact not_in_ap (hS.ap_own (i := 0) (j := 1) rfl rfl (by decide)) hnA (hS.nw _ (by simp [own])) hA hx'
    · exact not_in_ap (hS.ap_own (i := 0) (j := 2) rfl rfl (by decide)) hnA (hS.nw _ (by simp [own])) hA hx'
    · exact hw a ha hx'
  · exact not_in_apart hnA base_nw (hS.reg _ hm0) hA hreg
  · have := mapped_at (hS.map _ hm0) hnA hA
    rw [hnone] at this
    cases this

/-- **`point`'s block** (the entry's) unchanged since the entry, while no call has moved it. -/
theorem blkKeep (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d : DataMem} (h : Ps m t ds d) :
    ∀ c ∈ blkCells m.dmem (selfOf m) 16, SameOn m.dmem d c := by
  intro c hc a ha
  refine h.2.same a fun hx => ?_
  have hS := hv.ps.sepO
  have hcb : ∃ i, (own m)[i]? = some c ∧ i = 3 := by
    unfold blkCells at hc
    split at hc
    · cases hc
    · rename_i h0
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨3, by unfold own blkCells; simp [h0], rfl⟩
  obtain ⟨i, hi, rfl⟩ := hcb
  have hnc := hS.nw _ (mem_own hi)
  have hg := hv.toClassic
  have g := geo hv
  have hnwW : NoWrap (W 760 m) (stack + 760) := by
    have h1 := g.w0
    have h2 := g.hW
    have h3 := g.h0
    unfold NoWrap
    omega_only [h1, h2, h3]
  have hm0 : (W 760 m, stack + 792) ∈ own m ++ ro m := by simp [own]
  rcases hx with ⟨b, hb, hb'⟩ | ⟨x, hx, hx'⟩ | hreg | hnone
  · exact hv.ps.sep.notBlk (mem_own hi) ha ⟨b, hb, hb'⟩
  · simp only [FS0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact not_in_ap (hS.ap_own (i := 1) (j := 3) rfl hi (by decide)) (hS.nw _ (by simp [own])) hnc hx' ha
    · exact not_in_ap (hS.ap_own (i := 2) (j := 3) rfl hi (by decide)) (hS.nw _ (by simp [own])) hnc hx' ha
    · have wW : Wi (W 760 m, stack + 760) (W 760 m, stack + 792) := ⟨Nat.le_refl _, by dsimp only; omega_only []⟩
      exact not_in_ap (hS.ap_own (i := 0) (j := 3) rfl hi (by decide)) (hS.nw _ hm0) hnc
        (in_wi wW (hS.nw _ hm0) hx') ha
  · exact not_in_apart hnc base_nw (hS.reg _ (mem_own hi)) ha hreg
  · have := mapped_at (hS.map _ (mem_own hi)) hnc ha
    rw [hnone] at this
    cases this

omit [XHostV] in
/-- The written cells inside the entry's owned cells. -/
theorem fsIn (m : MachineData) : ∃ I, All2 (WIn (own m)) I (FS0 m) :=
  ⟨[1, 2, 0], .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, ⟨Nat.le_refl _, by
    dsimp only; omega_only []⟩⟩ .nil))⟩

/-- **The read-only cells** unchanged since the entry. -/
theorem roKeep (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d : DataMem} (h : Ps m t ds d) {c : Rng}
    (hc : c ∈ ro m) : SameOn m.dmem d c := by
  obtain ⟨I, hI⟩ := fsIn m
  exact (hv.ps.sep.vecMov h.2 h.1.ps.vec hI).2.2 c hc

end

end

end X86.Auto.Rnd
