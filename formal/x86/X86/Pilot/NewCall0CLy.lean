module

public import X86.Pilot.NewCall0CBd

/-!
# `New_call`: the bus's layers

The layers' loop as the binary runs it: no `grind_check` (its bits are zero, `gr0`), a layer is `layer1_eq`, the
fuel one per layer (`LyAt`: from `rp7`, `t` layers done, `l` left). `HL`: `HB` but RBP (the loop holds a length in
it); `HL.keep` through writes missing the two blocks and the frame's words (`HLok`). `VF`: a vector of field elements
whose header is in the frame, its block fresh since the head.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit X86.Pilot.PushKit

@[expose] public section

/-! ## The model -/

theorem gr0 (z : RVKc.Strm) (x : WS) : gr z 0 x = some x := by
  simp only [gr, RV2.lift, RVKc.grindCheck, ite_true, opt]

theorem stp_cases (l : Nat) : stp l = 1 ∧ l % 2 = 1 ∨ stp l = 2 ∧ l % 2 = 0 := by
  unfold stp
  split <;> omega

theorem gb2 : RVKc.grindingBits 2 = 0 := by decide

theorem gbS (l : Nat) : RVKc.grindingBits (stp l * (if l = stp l then 2 else 1)) = 0 := by
  rcases stp_cases l with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> split <;> decide

/-- **A layer** as the binary runs it. -/
theorem layer1_eq (z : RVKc.Strm) (l : Nat) (pt : List E) (x : WS) :
    layer1 z l pt x = (rsc z (2 ^ stp l + 1) pt.length ((X86.Model.Sponge.sample x.1).1, x.2)).bind fun r =>
      (skS z (3 * 2 ^ stp l) r.2).bind fun y => some ((smps (stp l) y).1 ++ r.1, (smps (stp l) y).2) := by
  simp only [layer1, gb2, gbS, gr0, Option.bind_eq_bind, Option.bind_some]

theorem layers_step (z : RVKc.Strm) {f l : Nat} (pt : List E) (x : WS) (hl : l ≠ 0) :
    layers z (f + 1) l pt x = (layer1 z l pt x).bind fun r => layers z f (l - stp l) r.1 r.2 := by
  simp only [layers, hl, ite_false]

theorem layers_zero (z : RVKc.Strm) (f : Nat) (pt : List E) (x : WS) : layers z (f + 1) 0 pt x = some (pt, x) := by
  simp only [layers, ite_true]

theorem smps_snd : ∀ (k : Nat) (x : WS), (smps k x).2.2 = x.2
  | 0, _ => rfl
  | k + 1, x => by
    simp only [smps]
    exact smps_snd k _

/-- **One more sample** at the end. -/
theorem smps_snoc : ∀ (k : Nat) (x : WS), smps (k + 1) x =
    ((smps k x).1 ++ [(X86.Model.Sponge.sample (smps k x).2.1).2], ((X86.Model.Sponge.sample (smps k x).2.1).1, x.2))
  | 0, x => rfl
  | k + 1, x => by
    have ih := smps_snoc k ((X86.Model.Sponge.sample x.1).1, x.2)
    rw [smps, ih]
    simp only [smps, List.cons_append]

theorem stp_le {l : Nat} (h : 0 < l) : stp l ≤ l := by
  rcases stp_cases l with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- `k` samples. -/
theorem smps_len : ∀ (k : Nat) (x : WS), (smps k x).1.length = k
  | 0, _ => rfl
  | k + 1, x => by
    simp only [smps, List.length_cons]
    rw [smps_len k _]

/-- **The sumcheck's challenges**: one a round. -/
theorem rsIter_len (z : RVKc.Strm) (c : Nat) (r : ReplaySc.RS) : ∀ t, (RVKc.rsIter z c t r).err = false →
    (RVKc.rsIter z c t r).chs.length = r.chs.length + t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := rsIter_len z c r t
    show (ReplaySc.stepRS z.d z.b z.L (c - 1) (RVKc.rsIter z c t r)).chs.length = _
    change (ReplaySc.stepRS z.d z.b z.L (c - 1) (RVKc.rsIter z c t r)).err = false at h
    unfold ReplaySc.stepRS at h ⊢
    cases he : (RVKc.rsIter z c t r).err
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hc : c - 1 ≤ z.L - (RVKc.rsIter z c t r).off
      · simp only [hc, ↓reduceIte, List.length_append, ih he, List.length_cons, List.length_nil]
        omega
      · simp only [hc, ↓reduceIte] at h
        cases h
    · simp only [he, ↓reduceIte] at h
      cases h

theorem rsc_length {z : RVKc.Strm} {c n : Nat} {x : WS} {r : List E × WS} (h : rsc z c n x = some r) :
    r.1.length = n := by
  unfold rsc at h
  dsimp only at h
  split at h
  · cases h
  · rename_i herr
    cases h
    rw [List.length_map, rsIter_len _ _ _ _ (by simpa using herr)]
    simp only [List.length_nil, Nat.zero_add]

/-- **A layer's point**: `stp l` samples before the sumcheck's challenges, one a coordinate of `pt`. -/
theorem layer1_len {z : RVKc.Strm} {l : Nat} {pt pt' : List E} {x x' : WS} (h : layer1 z l pt x = some (pt', x')) :
    pt'.length = stp l + pt.length := by
  rw [layer1_eq] at h
  cases e : rsc z (2 ^ stp l + 1) pt.length ((X86.Model.Sponge.sample x.1).1, x.2) with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e, Option.bind_some] at h
    cases e2 : skS z (3 * 2 ^ stp l) r.2 with
    | none => rw [e2] at h; cases h
    | some y =>
      rw [e2, Option.bind_some] at h
      cases h
      rw [List.length_append, smps_len, rsc_length e]

/-- **The layers' loop**: from `rp7`, `t` layers done, `l > 0` left at the point `pt` (two coordinates at most a
layer) and the state `x`. -/
def LyAt (m : MachineData) (i t l : Nat) (pt : List E) (x : WS) : Prop :=
  ∃ x7, rp7 m i = some x7 ∧ 0 < l ∧ t + l ≤ busDepth (szOf m i) ∧ pt.length ≤ 2 * t ∧
    layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 = layers (cIn m i).z (64 - t) l pt x

/-- **The layer at `l` failed**: the layers fail. -/
theorem LyAt.none {m : MachineData} {i t l : Nat} {pt : List E} {x : WS} (h : LyAt m i t l pt x)
    (hd : busDepth (szOf m i) < 64) (hn : layer1 (cIn m i).z l pt x = none) :
    ∃ x7, rp7 m i = some x7 ∧ busT (cIn m i).z (szOf m i) x7 = none := by
  obtain ⟨x7, h7, hl, htl, -, he⟩ := h
  refine ⟨x7, h7, ?_⟩
  have e : 64 - t = (63 - t) + 1 := by omega
  unfold busT
  rw [he, e, layers_step _ _ _ (by omega), hn]
  rfl

/-- **The next layer**: `l` done, the point and state `layer1`'s. -/
theorem LyAt.next {m : MachineData} {i t l : Nat} {pt pt' : List E} {x x' : WS} (h : LyAt m i t l pt x)
    (hd : busDepth (szOf m i) < 64) (hs : layer1 (cIn m i).z l pt x = some (pt', x')) :
    ∃ x7, rp7 m i = some x7 ∧ t + 1 < 64 ∧ stp l ≤ l ∧ t + l ≤ busDepth (szOf m i) ∧ pt'.length ≤ 2 * (t + 1) ∧
      layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 = layers (cIn m i).z (64 - (t + 1)) (l - stp l) pt' x' := by
  obtain ⟨x7, h7, hl, htl, hpl, he⟩ := h
  have := layer1_len hs
  have := stp_le hl
  refine ⟨x7, h7, by omega, stp_le hl, htl, by rcases stp_cases l with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega, ?_⟩
  have e : 64 - t = (64 - (t + 1)) + 1 := by omega
  rw [he, e, layers_step _ _ _ (by omega), hs]
  rfl

/-! ## The state the loop keeps -/

section
variable [AllocModel]

/-- A frame word's address. -/
def vA (m : MachineData) (o : Nat) : BitVec 64 := R m + BitVec.ofNat 64 o

section
variable [XHostV]

omit [XHostV] in
theorem fb_base {d0 d : DataMem} {p : BitVec 64} {n : Nat} (h : FB d0 d p n) : (d.get? p).isSome := by
  have := h.map 0 h.pos
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **`HB` but RBP**. -/
structure HL (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (Nat.log2 (cIn m i).bl - 4)
  l8 : 8 ≤ (cIn m i).z.L
  hi0 : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0
  rt : 1 ≤ annLo (cIn m i).z 7 ∧ annLo (cIn m i).z 7 ≤ 4
  pw : (cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl = (cIn m i).bl
  lm : 1 ≤ annLo (cIn m i).z 0 ∧ annLo (cIn m i).z 0 ≤ 30
  lb : 4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34
  ck : ∀ k < 6, annLo (cIn m i).z (k + 1) ≤ 2 ^ 30
  sl : lc (wsum (cIn m i) 6) ≤ 30
  rw : ∀ k < 6, word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  hw : ∀ k < 6, word st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32) + BitVec.ofNat 64 (8 * k)) =
    BitVec.ofNat 64 (hsM (cIn m i).z k)
  w48 : word st.data.dmem (R m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (slOf m i)
  w96 : word st.data.dmem (R m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (hsM (cIn m i).z 5)
  w64 : word st.data.dmem (R m + BitVec.ofNat 64 64) = RVKc.c0 (cIn m i).z 0
  w72 : word st.data.dmem (R m + BitVec.ofNat 64 72) = RVKc.c0 (cIn m i).z 7
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

variable {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
theorem HB.toL {st : MachineState} (h : HB m i d0 st) : HL m i d0 st :=
  ⟨h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, h.rw, h.blk, h.hb, h.ap, h.hw, h.w48, h.w96, h.w64, h.w72,
    h.w40⟩

omit [XHostV] in
theorem HL.toB {st : MachineState} (h : HL m i d0 st) (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1) :
    HB m i d0 st :=
  ⟨hbp, h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, h.rw, h.blk, h.hb, h.ap, h.hw, h.w48, h.w96, h.w64,
    h.w72, h.w40⟩

theorem HL.rplBus {st : MachineState} (hs : HL m i d0 st) {y : WS} (h : rp4 m i = some y) :
    rpl (cIn m i) (s0 m i) = (bus (cIn m i).z (szOf m i) y).bind (rpT m i) :=
  rpl_bus hs.l8 hs.hi0 hs.rt hs.pw hs.lm hs.ck hs.lb hs.sl h

/-- **The layers failed**: the replay fails. -/
theorem HL.nr {st : MachineState} (hs : HL m i d0 st) (h4 : ∃ y, rp4 m i = some y)
    (hd : busDepth (szOf m i) < 64) (h : ∃ x7, rp7 m i = some x7 ∧ busT (cIn m i).z (szOf m i) x7 = none) :
    chRes m i = none := by
  obtain ⟨y, hy⟩ := h4
  obtain ⟨x7, h7, hn⟩ := h
  refine chRes_none ?_
  rw [hs.rplBus hy, bus_eq hd]
  simp only [rp7, rp6, rp5, hy, Option.bind_some] at h7
  revert h7
  cases e : gr (cIn m i).z (RVKc.grindingBits (2 ^ busDepth (szOf m i))) y with
  | none => intro h7; cases h7
  | some y5 =>
    simp only [Option.bind_some, Option.map_some]
    intro h7
    rw [h7, Option.bind_some, hn]
    rfl

/-- What a write must miss to keep `HL`: the rows' and the heights' blocks, the frame's words 32, 48, 64, 72, 96. -/
def HLok (m : MachineData) (st : MachineState) (q : BitVec 64) : Prop :=
  ¬InRange (st.data.regs.get64 .rbx) 48 q ∧ ¬InRange (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48 q ∧
    ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 48 ≤ q.toNat ∧
      q.toNat < (R m).toNat + 56 ∨ (R m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R m).toNat + 80 ∨
      (R m).toNat + 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104)

omit [XHostV] in
/-- **`HL` through a change** missing `HLok`'s, the same RBX, R12. -/
theorem HL.keep (hpre : Pre m) {st st' : MachineState} (h : HL m i d0 st) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y) (hY : ∀ q, Y q → HLok m st q)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12) : HL m i d0 st' := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have kf : ∀ {p : BitVec 64}, FB d0 st.data.dmem p 48 → (∀ q, Y q → ¬InRange p 48 q) → ∀ o, o + 8 ≤ 48 →
      word st'.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
    intro p hF hp o ho
    have hnw := hF.nw
    unfold NoWrap at hnw
    refine Cfg.keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
    have hn := hp q hq
    rw [toNat_add_ofNat _ _ (by omega)]
    refine Classical.byContradiction fun hc => hn ?_
    rw [inRange_iff hnw]
    omega
  have kw : ∀ o, (32 ≤ o ∧ o + 8 ≤ 48 ∨ 48 ≤ o ∧ o + 8 ≤ 56 ∨ 64 ≤ o ∧ o + 8 ≤ 80 ∨ 96 ≤ o ∧ o + 8 ≤ 104) →
      word st'.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => Cfg.keepW hf (by rw [r_off hpre (by omega)]; omega) fun q hq => by
      have := (hY q hq).2.2
      rw [r_off hpre (by omega)]
      omega
  have h32 := kw 32 (by decide)
  refine ⟨h12.trans h.r12, h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, fun k hk => ?_,
    by rw [hbx]; exact h.blk.keep hk (hlv _ (fb_base h.blk)), by rw [h32]; exact h.hb.keep hk (hlv _ (fb_base h.hb)),
    by rw [hbx, h32]; exact h.ap, fun k hk => ?_, (kw 48 (by decide)).trans h.w48,
    (kw 96 (by decide)).trans h.w96, (kw 64 (by decide)).trans h.w64, (kw 72 (by decide)).trans h.w72,
    (kw 40 (by decide)).trans h.w40⟩
  · rw [hbx, kf h.blk (fun q hq => (hY q hq).1) (8 * k) (by omega)]
    exact h.rw k hk
  · rw [h32, kf h.hb (fun q hq => (hY q hq).2.1) (8 * k) (by omega)]
    exact h.hw k hk

omit [XHostV] in
/-- **A stack write** off the frame's words keeps `HL`'s blocks. -/
theorem hlok_stk (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) (h : HL m i d0 st) {q : BitVec 64}
    (hq : (R m).toNat ≤ q.toNat + 60000 ∧ q.toNat < (R m).toNat + 3392)
    (hw : ¬((R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 48 ≤ q.toNat ∧
      q.toNat < (R m).toNat + 56 ∨ (R m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R m).toNat + 80 ∨
      (R m).toNat + 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104)) : HLok m st q :=
  ⟨fun hi => by have := fresh_win hpre hB h.blk.fresh hi; omega,
    fun hi => by have := fresh_win hpre hB h.hb.fresh hi; omega, hw⟩

/-- **A vector's header in the frame** at `o`: its length `n`, at most its capacity (`16 cap` below `2 ^ 63`); with
a nonzero capacity a nonzero block of `16 cap` bytes fresh since the head and live, apart from the rows' (RBX) and
the heights' blocks. -/
structure VH (m : MachineData) (d0 : DataMem) (o n : Nat) (st : MachineState) : Prop where
  len : lenAt st.data.dmem (vA m o) = n
  le : n ≤ capAt st.data.dmem (vA m o)
  cap : capAt st.data.dmem (vA m o) * 16 < 2 ^ 63
  blk : capAt st.data.dmem (vA m o) ≠ 0 →
    FB d0 st.data.dmem (ptrAt st.data.dmem (vA m o)) (capAt st.data.dmem (vA m o) * 16)
  nz : capAt st.data.dmem (vA m o) ≠ 0 → ptrAt st.data.dmem (vA m o) ≠ 0
  apR : capAt st.data.dmem (vA m o) ≠ 0 →
    Apart (ptrAt st.data.dmem (vA m o)) (capAt st.data.dmem (vA m o) * 16) (st.data.regs.get64 .rbx) 48
  apH : capAt st.data.dmem (vA m o) ≠ 0 → Apart (ptrAt st.data.dmem (vA m o)) (capAt st.data.dmem (vA m o) * 16)
    (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48

/-- Field elements as the words a vector holds. -/
def ews (xs : List E) : List (List (BitVec 64)) := xs.map fun e => [e.1, e.2]

/-- **A vector of field elements in the frame** at `o`: its header (`VH`), its elements `xs`. -/
structure VF (m : MachineData) (d0 : DataMem) (o : Nat) (xs : List E) (st : MachineState) : Prop
    extends VH m d0 o xs.length st where
  el : elems st.data.dmem (ptrAt st.data.dmem (vA m o)) 2 xs.length = ews xs

/-- **Two vectors' blocks apart**. -/
def VA (m : MachineData) (o o' : Nat) (st : MachineState) : Prop :=
  capAt st.data.dmem (vA m o) ≠ 0 → capAt st.data.dmem (vA m o') ≠ 0 →
    Apart (ptrAt st.data.dmem (vA m o)) (capAt st.data.dmem (vA m o) * 16) (ptrAt st.data.dmem (vA m o'))
      (capAt st.data.dmem (vA m o') * 16)

/-- A sample's state. -/
def smp1 (x : WS) : WS := ((X86.Model.Sponge.sample x.1).1, x.2)

/-- Layer `l`'s sumcheck and its `skip_scalars`. -/
def rscL (m : MachineData) (i l : Nat) (pt : List E) (x : WS) : Option (List E × WS) :=
  rsc (cIn m i).z (2 ^ stp l + 1) pt.length (smp1 x)
def skL (m : MachineData) (i l : Nat) (x : WS) : Option WS := skS (cIn m i).z (3 * 2 ^ stp l) x

/-- **The samples' loop of layer `l`** at sample `s`: the sumcheck's challenges `r.1`, the state `y` past its
`skip_scalars`; the frame's layer (80), step (56) and `16 r.1.len` (104); the point `pt` (480), apart from `x`'s. -/
def LyIn (m : MachineData) (i : Nat) (d0 : DataMem) (t s l : Nat) (pt : List E) (x : WS) (r : List E × WS) (y : WS)
    (st : MachineState) : Prop :=
  LyAt m i t l pt x ∧ rscL m i l pt x = some r ∧ skL m i l r.2 = some y ∧ s < stp l ∧
    word st.data.dmem (vA m 80) = BitVec.ofNat 64 l ∧ word st.data.dmem (vA m 56) = BitVec.ofNat 64 (stp l) ∧
    word st.data.dmem (vA m 104) = BitVec.ofNat 64 (16 * r.1.length) ∧ VF m d0 480 pt st ∧ VA m 480 592 st

end

end

end

end X86.Pilot.NewCall0CCuts
