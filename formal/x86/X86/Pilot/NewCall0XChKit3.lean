module

public import X86.Pilot.NewCall0XChKit2
public import X86.Pilot.NewCall0XChAl
public import X86.Pilot.NewCall0XKit6

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, memory through a change

`KF m Y o n`: the change `Y` misses the `n` frame bytes at `SP m + o` (`kf_walk` for a walk's ranges, `kf_out` for a
change outside the frame); `kf_get`, `kf_word`, `kf_bytes`, `kf_cw`, `kf_ds` carry them; `YK` what `YB` reads.
`Chg d0 d d' L Y`: a change in `Y` touching, among the blocks allocated since the head, only those of `L`; `Chg.fb`
(a block apart from `L`), `Chg.hat` (the hints), `Chg.ob`; `chg_walk`, `chg_blk`, `chg_alloc`, `chg_free`,
`chg_trans`. `yb_chg`: `YB` through a change.
-/

namespace X86.Pilot.NewCall0XChKit3

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChModel
  X86.Pilot.NewCall0XChCuts X86.Pilot.NewCall0XChKit X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

/-! ## Frame bytes -/

/-- The change `Y` misses the `n` frame bytes at `SP m + o`. -/
def KF (m : MachineData) (Y : BitVec 64 → Prop) (o n : Nat) : Prop :=
  16 + o + n ≤ 3392 ∧ ∀ q, Y q → q.toNat < (R m).toNat + (16 + o) ∨ (R m).toNat + (16 + o + n) ≤ q.toNat

section
variable {m : MachineData} {Y Y' : BitVec 64 → Prop} {o n : Nat}

omit [AllocModel] in
theorem kf_walk {lim : List (Nat × Nat × Nat)} (h : keepB lim o n = true) : KF m (WW m lim) o n := by
  obtain ⟨hn, hl⟩ := keepB_of h
  refine ⟨hn, fun q ⟨p, hp, h1, h2⟩ => ?_⟩
  have := hl p hp
  omega

omit [AllocModel] in
theorem kf_or (h1 : KF m Y o n) (h2 : KF m Y' o n) : KF m (fun q => Y q ∨ Y' q) o n :=
  ⟨h1.1, fun q hq => hq.elim (h1.2 q) (h2.2 q)⟩

omit [AllocModel] in
theorem kf_out (hY : ∀ q, Y q → q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat)
    (hn : 16 + o + n ≤ 3392) : KF m Y o n :=
  ⟨hn, fun q hq => by have := hY q hq; omega⟩

omit [AllocModel] in
theorem kf_sub (h : KF m Y o n) {o' n' : Nat} (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : KF m Y o' n' :=
  ⟨by have := h.1; omega, fun q hq => by have := h.2 q hq; omega⟩

theorem kf_miss (hpre : Pre m) (h : KF m Y o n) : ∀ j < n, ¬Y (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
  fun j hj hy => by
    have := h.2 _ hy
    rw [sp_add, r_off hpre (by have := h.1; omega)] at this
    omega

variable {d d' : DataMem}

theorem kf_get (hpre : Pre m) (hf : SameOutside d d' Y) (h : KF m Y o n) :
    ∀ j < n, d'.get? (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      d.get? (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj =>
  hf _ (kf_miss hpre h j hj)

theorem kf_byte (hpre : Pre m) (hf : SameOutside d d' Y) (h : KF m Y o 1) :
    d'.get? (SP m + BitVec.ofNat 64 o) = d.get? (SP m + BitVec.ofNat 64 o) := by
  have := kf_get hpre hf h 0 (by decide)
  rwa [BitVec.add_zero] at this

theorem kf_word (hpre : Pre m) (hf : SameOutside d d' Y) (h : KF m Y o 8) :
    word d' (SP m + BitVec.ofNat 64 o) = word d (SP m + BitVec.ofNat 64 o) :=
  word_congr (kf_get hpre hf h)

theorem kf_bytes (hpre : Pre m) (hf : SameOutside d d' Y) (h : KF m Y o n) :
    bytesOf d' (SP m + BitVec.ofNat 64 o) n = bytesOf d (SP m + BitVec.ofNat 64 o) n := by
  unfold bytesOf
  exact List.map_congr_left fun t ht => congrArg (fun o => Option.getD o 0)
    (kf_get hpre hf h t (List.mem_range.mp ht))

theorem kf_cw (hpre : Pre m) (hf : SameOutside d d' Y) (h : KF m Y o 58) {x : BitVec 128}
    (hc : CwAt d (SP m + BitVec.ofNat 64 o) x) : CwAt d' (SP m + BitVec.ofNat 64 o) x := fun j hj =>
  (kf_get hpre hf h j hj).trans (hc j hj)

theorem kf_ds (hpre : Pre m) (hf : SameOutside d d' Y) {k : Nat} (h : KF m Y o (16 * k)) {v : Nat → List UInt8}
    (hd : DsAt d (SP m + BitVec.ofNat 64 o) k v) : DsAt d' (SP m + BitVec.ofNat 64 o) k v := fun j hj => by
  rw [← hd j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact kf_bytes hpre hf (kf_sub h (by omega) (by omega))

theorem kf_ws (hpre : Pre m) (hf : SameOutside d d' Y) {ws : List (Nat × BitVec 64)} (hw : WordsAt d (SP m) ws)
    (h : ∀ p ∈ ws, KF m Y p.1 8) : WordsAt d' (SP m) ws := fun p hp =>
  (kf_word hpre hf (h p hp)).trans (hw p hp)

end

/-- What `YB` reads of the frame, and the hints' header. -/
structure YK (m : MachineData) (Y : BitVec 64 → Prop) : Prop where
  a : KF m Y 16 16
  b : KF m Y 64 17
  c : KF m Y 88 8
  d : KF m Y 136 8
  hd : KF m Y 176 24
  e : KF m Y 256 58
  f : KF m Y 896 58

/-- `YK` of a walk's ranges. -/
def ykB (lim : List (Nat × Nat × Nat)) : Bool :=
  keepB lim 16 16 && keepB lim 64 17 && keepB lim 88 8 && keepB lim 136 8 && keepB lim 176 24 &&
    keepB lim 256 58 && keepB lim 896 58

section
variable {m : MachineData} {Y Y' : BitVec 64 → Prop}

omit [AllocModel] in
theorem yk_walk {lim : List (Nat × Nat × Nat)} (h : ykB lim = true) : YK m (WW m lim) := by
  simp only [ykB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨kf_walk a, kf_walk b, kf_walk c, kf_walk d, kf_walk e, kf_walk f, kf_walk g⟩

omit [AllocModel] in
theorem yk_or (h1 : YK m Y) (h2 : YK m Y') : YK m (fun q => Y q ∨ Y' q) :=
  ⟨kf_or h1.a h2.a, kf_or h1.b h2.b, kf_or h1.c h2.c, kf_or h1.d h2.d, kf_or h1.hd h2.hd, kf_or h1.e h2.e,
    kf_or h1.f h2.f⟩

omit [AllocModel] in
theorem yk_out (hY : ∀ q, Y q → q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat) : YK m Y :=
  ⟨kf_out hY (by decide), kf_out hY (by decide), kf_out hY (by decide), kf_out hY (by decide),
    kf_out hY (by decide), kf_out hY (by decide), kf_out hY (by decide)⟩

omit [AllocModel] in
theorem yk_tbF (h : YK m Y) (i : Nat) : ∀ p ∈ tbF m i, KF m Y p.1 8 := fun p hp => by
  simp only [tbF, tbT, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact kf_sub h.b (by dsimp only; omega) (by dsimp only; omega)
  · exact kf_sub h.b (by dsimp only; omega) (by dsimp only; omega)
  · exact h.c
  · exact h.d
  · exact kf_sub h.a (by dsimp only; omega) (by dsimp only; omega)
  · exact kf_sub h.a (by dsimp only; omega) (by dsimp only; omega)

end

/-! ## Changes -/

section

/-- A change's bytes: data memory at the head, the registry's, not data memory before, or in a block of `L`. -/
def Cov (d0 d : DataMem) (L : List (BitVec 64 × Nat)) (Y : BitVec 64 → Prop) : Prop :=
  ∀ q, Y q → (d0.get? q).isSome ∨ InRange base size q ∨ d.get? q = none ∨ ∃ x ∈ L, InRange x.1 x.2 q

/-- **A change of `d` to `d'`** in `Y`, touching among the blocks allocated since the head only those of `L`: data
memory and the registry's entries kept outside `L`'s blocks. -/
structure Chg (d0 d d' : DataMem) (L : List (BitVec 64 × Nat)) (Y : BitVec 64 → Prop) : Prop where
  sf : SameOutside d d' Y
  cov : Cov d0 d L Y
  kp : ∀ q, (d.get? q).isSome → (∀ x ∈ L, ¬InRange x.1 x.2 q) → (d'.get? q).isSome
  lv : ∀ q, (d.get? q).isSome → (∀ x ∈ L, ¬InRange x.1 x.2 q) → live d' q = live d q
  nw : ∀ x ∈ L, NoWrap x.1 x.2

omit [AllocModel] in
/-- Apart ranges share no byte. -/
theorem nin_ap {a b x : BitVec 64} {n n' : Nat} (h : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (hx : InRange a n x) (hx' : InRange b n' x) : False := by
  unfold Apart at h
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at hx
  rw [inRange_iff hb] at hx'
  omega

omit [AllocModel] in
theorem in_self {p : BitVec 64} {n : Nat} (hn : 0 < n) : InRange p n p := by
  unfold InRange
  rw [BitVec.sub_self]
  exact hn

variable {d0 d d' : DataMem} {L : List (BitVec 64 × Nat)} {Y : BitVec 64 → Prop}

/-- A block allocated since the head and apart from `L`: no byte in the change nor in `L`. -/
theorem Chg.miss (h : Chg d0 d d' L Y) {p : BitVec 64} {n : Nat} (hF : FB d0 d p n)
    (hL : ∀ x ∈ L, Apart p n x.1 x.2) : ∀ q, InRange p n q → ¬Y q ∧ ∀ x ∈ L, ¬InRange x.1 x.2 q := by
  intro q hq
  have hL' : ∀ x ∈ L, ¬InRange x.1 x.2 q := fun x hx hin => nin_ap (hL x hx) hF.nw (h.nw x hx) hq hin
  refine ⟨fun hy => ?_, hL'⟩
  rcases h.cov q hy with h1 | h1 | h1 | ⟨x, hx, h1⟩
  · rw [fresh_at hF.fresh hq] at h1
    exact absurd h1 (by decide)
  · exact nin_ap hF.rg hF.nw base_nw hq h1
  · have := hF.map _ hq
    rw [inRange_at, h1] at this
    exact absurd this (by decide)
  · exact hL' x hx h1

/-- **A block apart from `L`** through the change: still allocated since the head, its bytes kept. -/
theorem Chg.fb (h : Chg d0 d d' L Y) {p : BitVec 64} {n : Nat} (hF : FB d0 d p n)
    (hL : ∀ x ∈ L, Apart p n x.1 x.2) : FB d0 d' p n ∧ KB d d' p n := by
  have hm := h.miss hF hL
  have hkb : KB d d' p n := fun k hk => h.sf _ (hm _ (inRange_add hF.nw hk)).1
  have hp0 : (d.get? p).isSome := by
    have := hF.map 0 hF.pos
    rwa [BitVec.add_zero] at this
  have hlv : live d' p = live d p := h.lv p hp0 (hm p (in_self hF.pos)).2
  exact ⟨⟨hF.pos, hF.nw, fun j hj => by rw [hkb j hj]; exact hF.map j hj, hF.rg, hF.fresh,
    by rw [hlv]; exact hF.lv⟩, hkb⟩

/-- **The hints through the change**, their header and blocks missed. -/
theorem Chg.hat (h : Chg d0 d d' L Y) {v : BitVec 64} {hs : List Strm} (hH : HAt d0 d v hs)
    (hv : ∀ k < 24, ¬Y (v + BitVec.ofNat 64 k))
    (hL : ∀ x ∈ L, ∀ y ∈ hBlksOf d v hs, y.2 ≠ 0 → Apart y.1 y.2 x.1 x.2) :
    HAt d0 d' v hs ∧ hBlksOf d' v hs = hBlksOf d v hs := by
  obtain ⟨hHi, hS, hF⟩ := hH
  have hbk : ∀ r ∈ hBlksOf d v hs, BK d d' r := fun r hr hne => by
    have fb := hF r hr hne
    obtain ⟨hf, hk⟩ := h.fb fb fun x hx => hL x hx r hr hne
    exact ⟨hk, by rw [hf.lv, fb.lv]⟩
  obtain ⟨hH', he⟩ := hints_keep hHi (List.pairwise_cons.mp hS).2 (fun k hk => h.sf _ (hv k hk)) hbk
  refine ⟨⟨hH', by rw [he]; exact hS, fun x hx hne => ?_⟩, he⟩
  rw [he] at hx
  exact (h.fb (hF x hx hne) fun z hz => hL z hz x hx hne).1

/-- **A change outside the frame and the blocks allocated since the head**, missing `L`'s complement. -/
theorem chg_trans {d1 d2 : DataMem} {L1 L2 : List (BitVec 64 × Nat)} {Y1 Y2 : BitVec 64 → Prop}
    (h1 : Chg d0 d d1 L1 Y1) (h2 : Chg d0 d1 d2 L2 Y2) : Chg d0 d d2 (L1 ++ L2) fun q => Y1 q ∨ Y2 q := by
  have nL : ∀ q, (∀ x ∈ L1 ++ L2, ¬InRange x.1 x.2 q) → (∀ x ∈ L1, ¬InRange x.1 x.2 q) ∧
      ∀ x ∈ L2, ¬InRange x.1 x.2 q := fun q hq =>
    ⟨fun x hx => hq x (List.mem_append_left _ hx), fun x hx => hq x (List.mem_append_right _ hx)⟩
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq hL => ?_, fun q hq hL => ?_, fun x hx => ?_⟩
  · rw [h2.sf q fun hy => hq (.inr hy), h1.sf q fun hy => hq (.inl hy)]
  · rcases hq with hq | hq
    · rcases h1.cov q hq with e | e | e | ⟨x, hx, e⟩
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
      · exact .inr (.inr (.inr ⟨x, List.mem_append_left _ hx, e⟩))
    · rcases h2.cov q hq with e | e | e | ⟨x, hx, e⟩
      · exact .inl e
      · exact .inr (.inl e)
      · cases ed : d.get? q with
        | none => exact .inr (.inr (.inl rfl))
        | some b =>
          by_cases hin : ∃ x ∈ L1, InRange x.1 x.2 q
          · obtain ⟨x, hx, hin⟩ := hin
            exact .inr (.inr (.inr ⟨x, List.mem_append_left _ hx, hin⟩))
          · have := h1.kp q (by rw [ed]; rfl) fun x hx hin' => hin ⟨x, hx, hin'⟩
            rw [e] at this
            exact absurd this (by decide)
      · exact .inr (.inr (.inr ⟨x, List.mem_append_right _ hx, e⟩))
  · exact h2.kp q (h1.kp q hq (nL q hL).1) (nL q hL).2
  · rw [h2.lv q (h1.kp q hq (nL q hL).1) (nL q hL).2, h1.lv q hq (nL q hL).1]
  · rcases List.mem_append.mp hx with hx | hx
    · exact h1.nw x hx
    · exact h2.nw x hx

variable [XHostV] {m : MachineData} {i : Nat}

omit [XHostV] in
/-- A frame byte: data memory at the head. -/
theorem fr_d0 (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {q : BitVec 64} (h1 : (R m).toNat ≤ q.toNat)
    (h2 : q.toNat < (R m).toNat + 3392) : (d0.get? q).isSome :=
  STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)

omit [XHostV] in
/-- **A walk's frame writes** as a change. -/
theorem chg_walk (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside st.data.dmem d' (WW m lim)) (hk : Kept st.data.dmem d') (hl : inF lim = true) :
    Chg d0 st.data.dmem d' [] (WW m lim) := by
  have hlv := live_walk hpre hf hl
  refine ⟨hf, fun q ⟨p, hp, h1, h2⟩ => .inl (fr_d0 hpre hB (by omega) ?_), fun q hq _ => hk q hq,
    fun q _ _ => by rw [hlv], fun x hx => absurd hx (List.not_mem_nil)⟩
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  omega

omit [XHostV] in
/-- **A walk's writes in the frame and a block** allocated since the head, as a change. -/
theorem chg_blk (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {lim : List (Nat × Nat × Nat)}
    {p : BitVec 64} {n : Nat} (hF : FB d0 st.data.dmem p n)
    (hf : SameOutside st.data.dmem d' fun q => WW m lim q ∨ InRange p n q) (hk : Kept st.data.dmem d')
    (hl : inF lim = true) : Chg d0 st.data.dmem d' [(p, n)] fun q => WW m lim q ∨ InRange p n q := by
  have hl' : ∀ q ∈ lim, q.2.2 ≤ 3392 := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this.2
  have hlv : live d' = live st.data.dmem := live_congr fun j hj => hf _ fun hy => by
    rcases hy with ⟨x, hx, h1, h2⟩ | hy
    · exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by have := hl' x hx; omega) j hj rfl
    · exact nin_ap hF.rg hF.nw base_nw hy (inRange_add base_nw hj)
  refine ⟨hf, fun q hq => ?_, fun q hq _ => hk q hq, fun q _ _ => by rw [hlv], fun x hx => ?_⟩
  · rcases hq with ⟨x, hx, h1, h2⟩ | hq
    · exact .inl (fr_d0 hpre hB (by omega) (by have := hl' x hx; omega))
    · exact .inr (.inr (.inr ⟨(p, n), List.mem_singleton_self _, hq⟩))
  · rw [List.mem_singleton.mp hx]
    exact hF.nw

omit [XHostV] in
/-- The allocator's stack window below the return address: frame-region bytes of the head. -/
theorem win_d0 (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {q : BitVec 64} {s : Nat}
    (hs : s ≤ stack + 32) (h : (R m).toNat + 8 - s ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) : (d0.get? q).isSome := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  refine STKAt.mapped_in (z_d0 hpre hB) ?_
  rw [inRange_iff g4]
  omega_only [h, g0, g2, g3, g4, hK, hs]

omit [XHostV] in
/-- **An allocation of `n` bytes at `a`** (`malloc`, `__rust_alloc`), as a change. -/
theorem chg_alloc (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d1 d2 : DataMem} {a : BitVec 64}
    {n s : Nat} (hn : 0 < n) (hs : s ≤ stack + 32) (hfa : ∀ j < n, d1.get? (a + BitVec.ofNat 64 j) = none)
    (hlv : ∀ q, q ≠ a → live d2 q = live d1 q) (hk : Kept d1 d2)
    (hf : SameOutside d1 d2 fun q => InRange a n q ∨ InRange base size q ∨
      (R m).toNat + 8 - s ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :
    Chg d0 d1 d2 [] fun q => InRange a n q ∨ InRange base size q ∨
      (R m).toNat + 8 - s ≤ q.toNat ∧ q.toNat < (R m).toNat + 8 := by
  refine ⟨hf, fun q hq => ?_, fun q hq _ => hk q hq, fun q hq _ => hlv q fun e => ?_,
    fun x hx => absurd hx (List.not_mem_nil)⟩
  · rcases hq with hq | hq | hq
    · exact .inr (.inr (.inl (fresh_at hfa hq)))
    · exact .inr (.inl hq)
    · exact .inl (win_d0 hpre hB hs hq)
  · have := hfa 0 hn
    rw [BitVec.add_zero, ← e] at this
    rw [this] at hq
    exact absurd hq (by decide)

omit [XHostV] in
/-- **A `free(p)` of a block allocated since the head**, as a change. -/
theorem chg_free (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d1 d2 : DataMem} {p : BitVec 64} {n : Nat}
    (hF : FB d0 d1 p n) (hlv : ∀ q, q ≠ p → live d2 q = live d1 q)
    (hk : ∀ q, ¬InRange p n q → (d1.get? q).isSome → (d2.get? q).isSome)
    (hf : SameOutside d1 d2 fun q => InRange p n q ∨ InRange base size q ∨
      (R m).toNat + 8 - stack ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :
    Chg d0 d1 d2 [(p, n)] fun q => InRange p n q ∨ InRange base size q ∨
      (R m).toNat + 8 - stack ≤ q.toNat ∧ q.toNat < (R m).toNat + 8 := by
  refine ⟨hf, fun q hq => ?_, fun q hq hL => hk q (hL _ (List.mem_singleton_self _)) hq,
    fun q _ hL => hlv q fun e => hL _ (List.mem_singleton_self _) (by rw [e]; exact in_self hF.pos),
    fun x hx => by rw [List.mem_singleton.mp hx]; exact hF.nw⟩
  rcases hq with hq | hq | hq
  · exact .inr (.inr (.inr ⟨(p, n), List.mem_singleton_self _, hq⟩))
  · exact .inr (.inl hq)
  · exact .inl (win_d0 hpre hB (by omega) hq)

/-- **`YB` through a change** missing what it reads, given `XB` and the hints after it. -/
theorem yb_chg (hpre : Pre m) {f f' : Nat} {st st' : MachineState} (h : YB m i d0 f st) (hB : XB m i d0 st')
    (hH : HAt d0 st'.data.dmem (SP m + BitVec.ofNat 64 176) (hs0 m.dmem (xT m i)))
    (hf : SameOutside st.data.dmem st'.data.dmem Y) (hk : YK m Y) (hf' : f' < 3) : YB m i d0 f' st' :=
  ⟨⟨hB, hH⟩, kf_ws hpre hf h.ws (yk_tbF hk i), h.ok,
    (kf_byte hpre hf (kf_sub hk.b (by decide) (by decide))).trans h.tag, kf_cw hpre hf hk.e h.cw1,
    kf_cw hpre hf hk.f h.cw2, hf'⟩

/-- **The hints through a change** from a cut's `YB`, the change's blocks apart from theirs. -/
theorem hat_chg (hpre : Pre m) {f : Nat} {st : MachineState} (h : YB m i d0 f st)
    (hc : Chg d0 st.data.dmem d' L Y) (hk : YK m Y)
    (hL : ∀ x ∈ L, ∀ y ∈ HB m i st.data.dmem, y.2 ≠ 0 → Apart y.1 y.2 x.1 x.2) :
    HAt d0 d' (SP m + BitVec.ofNat 64 176) (hs0 m.dmem (xT m i)) ∧ HB m i d' = HB m i st.data.dmem :=
  hc.hat h.xh.h (fun k hk' => kf_miss hpre hk.hd k hk') hL

/-- `L`'s blocks of the round: apart from the hints'. -/
theorem hb_apart {L : List (BitVec 64 × Nat)} (hO : ∀ x ∈ L, OB m i d0 d x.1 x.2) :
    ∀ x ∈ L, ∀ y ∈ HB m i d, y.2 ≠ 0 → Apart y.1 y.2 x.1 x.2 := fun x hx y hy hne =>
  ((hO x hx).2 y hy hne).symm

/-- **A block of the round** apart from `L` through the change. -/
theorem Chg.ob (hc : Chg d0 d d' L Y) {p : BitVec 64} {n : Nat} (hO : OB m i d0 d p n)
    (hb : HB m i d' = HB m i d) (hL : ∀ x ∈ L, Apart p n x.1 x.2) : OB m i d0 d' p n ∧ KB d d' p n :=
  have h := hc.fb hO.1 hL
  ⟨⟨h.1, by rw [hb]; exact hO.2⟩, h.2⟩

omit [AllocModel] [XHostV] in
theorem u64s_kb {p : BitVec 64} {n : Nat} {es : List Nat} (hk : KB d d' p n) (hn : 8 * es.length ≤ n)
    (h : U64s d p es) : U64s d' p es := fun k hk' =>
  (word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk _ (by omega)).trans (h k hk')

/-- **The running chains' block** through the change. -/
theorem rb_chg (hc : Chg d0 d d' L Y) {es : List Nat} (h : RB m i d0 d es)
    (h32 : word d' (SP m + BitVec.ofNat 64 32) = word d (SP m + BitVec.ofNat 64 32))
    (h40 : word d' (SP m + BitVec.ofNat 64 40) = word d (SP m + BitVec.ofNat 64 40))
    (hb : HB m i d' = HB m i d) (hL : ∀ x ∈ L, Apart (pR m d) (cR m d * 8) x.1 x.2) : RB m i d0 d' es := by
  obtain ⟨hO, hk⟩ := hc.ob h.blk hb hL
  refine ⟨by rw [h40]; exact h.le, by rw [h40]; exact h.pos, by rw [h40]; exact h.fit, by rw [h32, h40]; exact hO,
    by rw [h32]; exact u64s_kb hk (by have := h.le; omega) h.els⟩

/-- **The running chains' vector at 2240** through the change. -/
theorem rv_chg (hc : Chg d0 d d' L Y) {es : List Nat} (h : RV m i d0 d es)
    (hh : KB d d' (SP m + BitVec.ofNat 64 2240) 24) (hb : HB m i d' = HB m i d)
    (hL : ∀ x ∈ L, Apart (ptrAt d (SP m + BitVec.ofNat 64 2240)) (capAt d (SP m + BitVec.ofNat 64 2240) * 8)
      x.1 x.2) : RV m i d0 d' es := by
  obtain ⟨hO, hk⟩ := hc.ob h.blk hb hL
  obtain ⟨c, p, l⟩ := hdr_at hh (Nat.le_refl _)
  have hc' : capAt d' (SP m + BitVec.ofNat 64 2240) = capAt d (SP m + BitVec.ofNat 64 2240) := by
    unfold capAt; rw [c]
  have hbk : BK d d' (blkR d (SP m + BitVec.ofNat 64 2240) 8) := fun _ => by
    rw [blk_of h.pos]
    exact ⟨hk, by rw [hO.1.lv, h.blk.1.lv]⟩
  have hle : 8 * es.length ≤ capAt d (SP m + BitVec.ofNat 64 2240) * 8 := by
    have := h.va.le
    rw [h.len] at this
    omega
  exact ⟨vec_keep h.va (by decide) hh hbk, by rw [l]; exact h.len, by rw [hc']; exact h.pos,
    by rw [hc', p]; exact hO, by rw [p]; exact u64s_kb hk hle h.els⟩

/-- **The inputs' vector at 96** through the change. -/
theorem dv_chg (hc : Chg d0 d d' L Y) {bs : List UInt8} (h : DV m i d0 d bs)
    (hh : KB d d' (SP m + BitVec.ofNat 64 96) 24)
    (h32 : word d' (SP m + BitVec.ofNat 64 32) = word d (SP m + BitVec.ofNat 64 32))
    (h40 : word d' (SP m + BitVec.ofNat 64 40) = word d (SP m + BitVec.ofNat 64 40)) (hb : HB m i d' = HB m i d)
    (hL : ∀ x ∈ L, Apart (ptrAt d (SP m + BitVec.ofNat 64 96)) (capAt d (SP m + BitVec.ofNat 64 96) * 1)
      x.1 x.2) : DV m i d0 d' bs := by
  obtain ⟨hO, hk⟩ := hc.ob h.blk hb hL
  obtain ⟨c, p, l⟩ := hdr_at hh (Nat.le_refl _)
  have hc' : capAt d' (SP m + BitVec.ofNat 64 96) = capAt d (SP m + BitVec.ofNat 64 96) := by
    unfold capAt; rw [c]
  have hbk : BK d d' (blkR d (SP m + BitVec.ofNat 64 96) 1) := fun _ => by
    rw [blk_of h.pos]
    exact ⟨hk, by rw [hO.1.lv, h.blk.1.lv]⟩
  have hle : bs.length ≤ capAt d (SP m + BitVec.ofNat 64 96) * 1 := by
    have := h.va.le
    rw [h.len] at this
    omega
  refine ⟨vec_keep h.va (by decide) hh hbk, by rw [l]; exact h.len, by rw [hc']; exact h.pos,
    by rw [hc', p]; exact hO, by unfold pR cR; rw [hc', p, h32, h40]; exact h.sep, ?_⟩
  rw [p]
  refine Eq.trans ?_ h.bytes
  unfold bytesOf
  exact List.map_congr_left fun t ht => congrArg (fun o => Option.getD o 0)
    (hk t (by have := List.mem_range.mp ht; omega))

end

end

end X86.Pilot.NewCall0XChKit3
