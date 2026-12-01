module

public import X86.Pilot.NewCall0CKit
public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.SkipScalars
public import X86.Pilot.SOCImg

/-!
# `New_call`: a child slot's transcript in the frame

`T`: the transcript at frame 1232 (`1216(%rsp)` in the body). `TM m i x d`: its observable state `x` in `d` (the
sponge, the proof's pointer `prA`, the offsets, the ground word and the checked byte zero; `TM.keep` through writes
missing its 360 bytes). The announced scalars: `nsN` from `absN` (`nsN_absN`, `nsN_none`), the replay's error on a
short stream or a nonzero high limb (`rpl_short`, `rpl_hi`), the slot's meaning on an error (`rvc_none`, `blc_none`).
At any cut a range the slot reads (`RC`) is as at the entry (`rc_get`, `rc_word`), the image loaded (`img_st`); a
call writing away from the frame's words keeps `CB` (`cb_call`).
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CModel X86.Pilot.SpongeModel X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0CKit

@[expose] public section

/-! ## The announced scalars -/

theorem ns_absN (z : RVKc.Strm) (s : Sponge) (oo : Nat) {a : Nat} (h : a < z.L) :
    ns z (SkipScalars.absN z.d z.b s 0 a, a, oo) = some (SkipScalars.absN z.d z.b s 0 (a + 1), a + 1, oo) := by
  simp only [ns, RV2.lift, RVKc.nextScalar, h, ↓reduceIte, opt, SkipScalars.absN, Nat.zero_add, RVKc.c0, RVKc.c1]

theorem ns_end (z : RVKc.Strm) (s : Sponge) (oo : Nat) {a : Nat} (h : z.L ≤ a) :
    ns z (SkipScalars.absN z.d z.b s 0 a, a, oo) = none := by
  simp only [ns, RV2.lift, RVKc.nextScalar, show ¬a < z.L by omega, ↓reduceIte, opt]

/-- `n` next scalars from offset `a`, all in the stream. -/
theorem nsN_absN (z : RVKc.Strm) (s : Sponge) (oo : Nat) :
    ∀ n a, a + n ≤ z.L → nsN z n (SkipScalars.absN z.d z.b s 0 a, a, oo) =
      some (SkipScalars.absN z.d z.b s 0 (a + n), a + n, oo)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    show (ns z _).bind (nsN z n) = _
    rw [ns_absN z s oo (by omega), Option.bind_some, nsN_absN z s oo n (a + 1) (by omega),
      show a + 1 + n = a + (n + 1) by omega]

/-- `n` next scalars from offset `a`, past the stream's end. -/
theorem nsN_none (z : RVKc.Strm) (s : Sponge) (oo : Nat) :
    ∀ n a, a ≤ z.L → z.L < a + n → nsN z n (SkipScalars.absN z.d z.b s 0 a, a, oo) = none
  | 0, _, _, h => absurd h (by omega)
  | n + 1, a, h1, h2 => by
    show (ns z _).bind (nsN z n) = _
    by_cases ha : a < z.L
    · rw [ns_absN z s oo ha, Option.bind_some]
      exact nsN_none z s oo n (a + 1) (by omega) (by omega)
    · rw [ns_end z s oo (by omega)]
      rfl

section
variable [XHostV]

/-- **A short stream**: the replay fails. -/
theorem rpl_short {P : CP} {s : Sponge} (h : P.z.L < 8) : rpl P s = none := by
  have e : nsN P.z 8 (s, 0, 0) = none := nsN_none P.z s 0 8 0 (Nat.zero_le _) (by omega)
  unfold rpl
  rw [e]
  rfl

/-- **A nonzero high limb**: the replay fails. -/
theorem rpl_hi {P : CP} {s : Sponge} (hL : 8 ≤ P.z.L) (h : ¬∀ k ∈ List.range 8, RVKc.c1 P.z k = 0) :
    rpl P s = none := by
  have e : nsN P.z 8 (s, 0, 0) = some (SkipScalars.absN P.z.d P.z.b s 0 8, 8, 0) :=
    nsN_absN P.z s 0 8 0 (by omega)
  unfold rpl
  rw [e]
  simp only [Option.bind_eq_bind, Option.bind_some, h, not_false_eq_true, ↓reduceIte]

variable [AllocModel]

omit [AllocModel] in
theorem chRes_none {m : MachineData} {i : Nat} (h : rpl (cIn m i) (s0 m i) = none) : chRes m i = none := by
  unfold chRes
  rw [h]
  rfl

/-- The error's words mean an error slot. -/
theorem rvc_none {m : MachineData} {i : Nat} (h : chRes m i = none) {d : DataMem} {ws : List (BitVec 64)}
    (hw : ws.take 2 = errWs) : RVc m i d ws := by
  unfold RVc
  rw [h]
  exact hw

omit [AllocModel] in
theorem blc_none {m : MachineData} {i : Nat} (h : chRes m i = none) (d : DataMem) (ws : List (BitVec 64)) :
    BLc m i d ws = [] := by
  unfold BLc
  rw [h]

end

/-! ## The transcript -/

/-- The transcript: frame 1232. -/
def T (m : MachineData) : BitVec 64 := R m + BitVec.ofNat 64 1232

/-- **The transcript's state `x` in `d`**. -/
structure TM [AllocModel] (m : MachineData) (i : Nat) (x : WS) (d : DataMem) : Prop where
  sp : spongeOf d (T m) = x.1
  pend : x.1.pending.length ≤ 4
  gnd : word d (T m) = 0
  pr : word d (T m + BitVec.ofNat 64 328) = prA m i
  off : word d (T m + BitVec.ofNat 64 336) = BitVec.ofNat 64 x.2.1
  olt : x.2.1 < 2 ^ 64
  oo : word d (T m + BitVec.ofNat 64 344) = BitVec.ofNat 64 x.2.2
  oolt : x.2.2 < 2 ^ 64
  chk : d.get? (T m + BitVec.ofNat 64 352) = some 0

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- The sponge after the first `j` announced scalars. -/
def annS (m : MachineData) (i j : Nat) : Sponge := SkipScalars.absN (cIn m i).z.d (cIn m i).z.b (s0 m i) 0 j

/-- The announced scalars' first `j` limbs at frame 2256. -/
def Ann (m : MachineData) (i j : Nat) (d : DataMem) : Prop :=
  ∀ k < j, word d (R m + BitVec.ofNat 64 (2256 + 16 * k)) = RVKc.c0 (cIn m i).z k ∧
    word d (R m + BitVec.ofNat 64 (2264 + 16 * k)) = RVKc.c1 (cIn m i).z k

omit [AllocModel] in
theorem annS_succ (m : MachineData) (i j : Nat) :
    annS m i (j + 1) = absorb (annS m i j) (RVKc.c0 (cIn m i).z j) (RVKc.c1 (cIn m i).z j) 1 := by
  simp only [annS, SkipScalars.absN, Nat.zero_add, RVKc.c0, RVKc.c1]

/-- **The announced limbs through writes** missing frame 2256 to 2384. -/
theorem Ann.keep (hpre : Pre m) {j : Nat} {d d' : DataMem} (h : Ann m i j d) (hj : j ≤ 8) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → q.toNat < (R m).toNat + 2256 ∨ (R m).toNat + 2384 ≤ q.toNat) :
    Ann m i j d' := fun k hk => by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have e : ∀ o, o + 8 ≤ 2384 → 2256 ≤ o →
      word d' (R m + BitVec.ofNat 64 o) = word d (R m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    X86.Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := hY q hq; rw [r_off hpre (by omega)]; omega
  rw [e _ (by omega) (by omega), e _ (by omega) (by omega)]
  exact h k hk

/-- **The next announced limbs**: slot `j` written, the first `j` slots kept. -/
theorem Ann.snoc (hpre : Pre m) {j : Nat} {d d' : DataMem} (h : Ann m i j d) (hj : j < 8) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → q.toNat < (R m).toNat + 2256 ∨ (R m).toNat + 2256 + 16 * j ≤ q.toNat)
    (h0 : word d' (R m + BitVec.ofNat 64 (2256 + 16 * j)) = RVKc.c0 (cIn m i).z j)
    (h1 : word d' (R m + BitVec.ofNat 64 (2264 + 16 * j)) = RVKc.c1 (cIn m i).z j) : Ann m i (j + 1) d' :=
      fun k hk => by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  by_cases hkj : k < j
  · have e : ∀ o, o + 8 ≤ 2256 + 16 * j → 2256 ≤ o →
        word d' (R m + BitVec.ofNat 64 o) = word d (R m + BitVec.ofNat 64 o) := fun o h1 h2 =>
      X86.Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        have := hY q hq; rw [r_off hpre (by omega)]; omega
    rw [e _ (by omega) (by omega), e _ (by omega) (by omega)]
    exact h k hkj
  · obtain rfl : k = j := by omega
    exact ⟨h0, h1⟩

theorem t_off (hpre : Pre m) {o : Nat} (ho : o < 2160) : (T m + BitVec.ofNat 64 o).toNat = (R m).toNat + 1232 + o := by
  unfold T
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)]
  omega

/-- **The transcript through writes** missing its 360 bytes. -/
theorem TM.keep (hpre : Pre m) {x : WS} {d d' : DataMem} (h : TM m i x d) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hY : ∀ q, Y q → q.toNat < (R m).toNat + 1232 ∨ (R m).toNat + 1592 ≤ q.toNat) :
    TM m i x d' := by
  have g : ∀ o, o < 360 → d'.get? (T m + BitVec.ofNat 64 o) = d.get? (T m + BitVec.ofNat 64 o) := fun o ho =>
    hf _ fun hq => by have := hY _ hq; rw [t_off hpre (by omega)] at this; omega
  have w : ∀ o, o + 8 ≤ 360 → word d' (T m + BitVec.ofNat 64 o) = word d (T m + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact g _ (by omega)
  have hn : (word d (T m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending, h.sp]; exact h.pend
  have hs : spongeOf d' (T m) = spongeOf d (T m) := spongeOf_congr hn fun j hj => g j (by omega)
  have hb : d'.get? (T m) = d.get? (T m) := by have := g 0 (by decide); rwa [BitVec.add_zero] at this
  exact ⟨hs.trans h.sp, h.pend, by rw [← BitVec.add_zero (T m), w 0 (by decide), BitVec.add_zero]; exact h.gnd,
    (w 328 (by decide)).trans h.pr, (w 336 (by decide)).trans h.off, h.olt, (w 344 (by decide)).trans h.oo, h.oolt,
    (g 352 (by decide)).trans h.chk⟩

/-! ## What a slot reads -/

/-- **A byte of a range the slot reads**, as at the entry. -/
theorem rc_get (hpre : Pre m) {d : DataMem} (hfr : NewCall0XKit4.Fr m d0 d) (h0 : SameOutside m.dmem d0 (XT m i))
    (hi : i < eOf m) {a : BitVec 64} {n : Nat} (h : RC m a n) {o : Nat} (ho : o < n) :
    d.get? (a + BitVec.ofNat 64 o) = m.dmem.get? (a + BitVec.ofNat 64 o) :=
  NewCall0XKit4.m_st hfr h0 (h.M o ho)
    (fun hq => not_inRange_of_apart (h.O (Nat.zero_lt_of_lt ho)) h.N hpre.oNw ho (NewCall0XKit4.out_le hi hq))
    (fun hq => not_inRange_of_apart (h.G (Nat.zero_lt_of_lt ho)) h.N base_nw ho hq)
    (fun hq => not_inRange_of_apart (h.K (Nat.zero_lt_of_lt ho)) h.N hpre.kNw ho hq)

theorem rc_word (hpre : Pre m) {d : DataMem} (hfr : NewCall0XKit4.Fr m d0 d) (h0 : SameOutside m.dmem d0 (XT m i))
    (hi : i < eOf m) {a : BitVec 64} {n : Nat} (h : RC m a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rc_get hpre hfr h0 hi h (by omega)

/-- A part of a range the slot reads. -/
theorem RC.sub {a : BitVec 64} {n : Nat} (h : RC m a n) {o k : Nat} (hk : o + k ≤ n) (ho : o < n) :
    RC m (a + BitVec.ofNat 64 o) k := by
  have hN := h.N
  unfold NoWrap at hN
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨h.M.shift hk, by unfold NoWrap; omega, ?_, ?_, ?_⟩
  · intro _; have := h.K (by omega); unfold Apart at this ⊢; omega
  · intro _; have := h.G (by omega); unfold Apart at this ⊢; omega
  · intro _; have := h.O (by omega); unfold Apart at this ⊢; omega

variable [XHostV]

/-- **The image loaded** at a cut. -/
theorem img_st (hc : PC m) {d : DataMem} (hfr : NewCall0XKit4.Fr m d0 d) (h0 : SameOutside m.dmem d0 (XT m i))
    (hi : i < eOf m) : Loaded X86.Code.image d := by
  refine Loaded.of_sameOutside hc.img (h0.trans hfr)
    ((DataTree.All.and hc.img hc.imgS).imp fun l ds a ⟨hd, hs⟩ j hj hw => ?_)
  have hm := SOCImg.DirsAt.mapped hd j hj
  have hn : ¬InRange (outE m (sOf m)) (48 * (eOf m - sOf m)) ((Labels.label l).toBitVec + BitVec.ofNat 64 j) ∧
      ¬InRange base size ((Labels.label l).toBitVec + BitVec.ofNat 64 j) ∧
      ¬InRange (Z m) (stack + KS + 8) ((Labels.label l).toBitVec + BitVec.ofNat 64 j) :=
    ⟨fun h => hs j hj ⟨_, List.mem_cons_self, h⟩, fun h => hs j hj ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩,
      fun h => hs j hj ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩⟩
  have e : d0.get? ((Labels.label l).toBitVec + BitVec.ofNat 64 j) =
      m.dmem.get? ((Labels.label l).toBitVec + BitVec.ofNat 64 j) := h0 _ fun hx => by
    rcases hx with hx | hx | hx | hx
    · exact hn.1 (NewCall0XKit4.out_le hi hx)
    · exact hn.2.1 hx
    · exact hn.2.2 hx
    · rw [hx] at hm; exact absurd hm (by decide)
  rcases hw with h | h
  · rcases h with h | h | h | h
    · exact hn.1 (NewCall0XKit4.out_le hi h)
    · exact hn.2.1 h
    · exact hn.2.2 h
    · rw [h] at hm; exact absurd hm (by decide)
  · rcases h with h | h | h
    · exact hn.2.2 h
    · exact hn.2.1 h
    · rw [← e, h] at hm
      exact absurd hm (by decide)

omit [XHostV] in
/-- **A call's writes away from the frame's words** keep `CB`. -/
theorem cb_call (hpre : Pre m) {st st' : MachineState} (h : CB m i d0 st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y)
    (hY : ∀ q, Y q → (R m).toNat ≤ q.toNat + 60000 ∧
      (q.toNat < (R m).toNat + 832 ∨ (R m).toNat + 1184 ≤ q.toNat ∧ q.toNat < (R m).toNat + 3336))
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) :
    CB m i d0 st' := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hZ : ∀ q, Y q → InRange (Z m) (stack + KS + 8) q := fun q hq => by
    have := hY q hq
    rw [inRange_iff g4]
    omega
  refine cb_move hpre h hf (fun q hq => .inl (hZ q hq)) (fun q hq o ho => ?_) (h.kp.trans hk) hdf hrsp
    fun q _ => congrFun (live_congr fun j hj => hf _ fun hq => ?_) q
  · have := (hY q hq).2
    simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho
    omega
  · have := hZ _ hq
    rw [inRange_iff g4, toNat_add_ofNat _ _ (by omega)] at this
    omega

end

end X86.Pilot.NewCall0CCuts
