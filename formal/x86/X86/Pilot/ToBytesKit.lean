module

public import X86.Pilot.ToBytesPhSteps
public import X86.Pilot.SdVec
public import X86.Cfg.Tac2

/-!
# `AggregateProof::to_bytes`: the frame's kit

`gT`: the frame's numbers (`B G m` 280 below the entry's RSP, the window `stack + 520` below it). `frameT`: region 0
(288 bytes from `B G m`) data memory. `Mid.walk0`: `Mid` through a walk whose writes stay in region 0 between the
callee's return address and the pushes, off the vector's header and the frame's words (`limOk`, `wordsAvoid`).
`Mid.sub`: fewer frame words. `post_of`: the postcondition from the vector holding the encoding and `out` its header.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg

@[expose] public section

/-- A walk's writes in region 0, between the callee's return address and the pushes, off the vector's header. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => p.1 == 0 && decide (8 ≤ p.2.1) && decide (p.2.2 ≤ 280) &&
    (decide (p.2.2 ≤ 120) || decide (144 ≤ p.2.1))

theorem limOk_mem {lim : List (Nat × Nat × Nat)} (h : limOk lim = true) {p : Nat × Nat × Nat} (hp : p ∈ lim) :
    p.1 = 0 ∧ 8 ≤ p.2.1 ∧ p.2.2 ≤ 280 ∧ (p.2.2 ≤ 120 ∨ 144 ≤ p.2.1) := by
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

section
variable [AllocModel]

/-- **The frame's numbers.** -/
theorem gT {m : MachineData} (h : Win G m) :
    (B G m).toNat + 280 = (rspOf m).toNat ∧ (Wc G m).toNat + (stack + 520) = (rspOf m).toNat ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (B G m).toNat % 16 = 0 ∧ (V G m).toNat = (B G m).toNat + 120 := by
  obtain ⟨hW, hB, hE, hal⟩ := geo h
  have h0 := h.sp
  have hv := vN h
  have gc : G.c = 264 := rfl
  have gh : G.h = 104 := rfl
  exact ⟨by omega_only [hB, h0, gc], by omega_only [hW, h0, gc], hE, hal, by omega_only [hv, gh]⟩

/-- **Region 0** at a memory kept from the entry. -/
theorem frameT {m : MachineData} {d : DataMem} (h : Win G m) (hk : Kept m.dmem d) :
    Mapped d (B G m) 288 ∧ NoWrap (B G m) 288 ∧ Apart (B G m) 288 base size :=
  frame_ok h hk

/-- A frame byte the walks write: in the window, data memory at the entry, off the header and the registry. -/
theorem inWinT {m : MachineData} (h : Win G m) {q : BitVec 64} (h1 : (B G m).toNat + 8 ≤ q.toNat)
    (h2 : q.toNat < (B G m).toNat + 280) (h3 : q.toNat < (B G m).toNat + 120 ∨ (B G m).toNat + 144 ≤ q.toNat) :
    InRange (Wc G m) (stack + G.c + 256) q ∧ (m.dmem.get? q).isSome ∧ ¬InRange (V G m) 24 q ∧
      ¬InRange base size q := by
  obtain ⟨hB, hW, hE, -, hV⟩ := gT h
  have wM := h.wMap
  have wN := h.wNw
  have wG := h.wG
  have b0 := base_nw (self := ‹AllocModel›)
  have gc : G.c = 264 := rfl
  rw [gc] at wM wN wG ⊢
  unfold NoWrap at wN b0
  unfold Apart at wG
  refine ⟨(inRange_iff (by omega_only [wN])).mpr ⟨by omega_only [hB, hW, h1], by omega_only [hB, hW, h2]⟩, ?_,
    fun hx => ?_, fun hx => ?_⟩
  · have := wM (q.toNat - (Wc G m).toNat) (by omega_only [hB, hW, h1, h2])
    rwa [show Wc G m + BitVec.ofNat 64 (q.toNat - (Wc G m).toNat) = q from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega_only [hB, hW, h1, hE])]; omega_only [hB, hW, h1])]
      at this
  · rw [inRange_iff (by omega_only [hV, hB, hE])] at hx
    omega_only [hx, hV, h3]
  · rw [inRange_iff b0] at hx
    omega_only [hx, wG, hB, hW, h1, h2, b0]

/-- **`Mid` through fewer frame words.** -/
theorem Mid.sub {m d : MachineData} {ws ws' : List (Nat × BitVec 64)} {bs : List UInt8} (hM : Mid G ws m bs d)
    (h : ∀ p ∈ ws', p ∈ ws) : Mid G ws' m bs d :=
  ⟨⟨⟨fun p hp => hM.cf.words p (h p hp), hM.cf.df, hM.cf.kept⟩, hM.vec, hM.fr⟩, hM.lv⟩

/-- **`Mid` through a walk** writing region 0 only, between the callee's return address and the pushes, off the
vector's header and the frame's words. -/
theorem Mid.walk0 [Labels] {m d : MachineData} {ws : List (Nat × BitVec 64)} {bs : List UInt8} (h : Win G m)
    (hM : Mid G ws m bs d) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B G m, 288))
    (hav : wordsAvoid ws 0 288 lim = true) (hl : limOk lim = true) : Mid G ws m bs st.data := by
  have hf := frR hm hwf hw (r := 0) hr (List.all_eq_true.mpr fun p hp => by
    simp only [beq_iff_eq]
    exact (limOk_mem hl hp).1)
  have hX : ∀ q, (∃ p ∈ lim, (B G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B G m).toNat + p.2.2) →
      InRange (Wc G m) (stack + G.c + 256) q ∧ (m.dmem.get? q).isSome ∧ ¬InRange (V G m) 24 q ∧
        ¬InRange base size q := fun q ⟨p, hp, h1, h2⟩ => by
    obtain ⟨-, l1, l2, l3⟩ := limOk_mem hl hp
    exact inWinT h (by omega) (by omega) (by omega)
  refine ⟨⟨CallFrame.walk hM.cf hm hwf hw hr hav fun q hq hne => absurd (limOk_mem hl hq).1 hne,
    Sd.vecOk_keep hM.vec hf (hm.kept hwf) fun q hq => (hX q hq).2,
    (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => .inl (hX q hq).1⟩, fun q hq => ?_⟩
  rw [MallocKit.live_eq hf (fun i hi hx => (hX _ hx).2.2.2 (inRange_add base_nw hi)) q]
  exact hM.lv q hq

omit [AllocModel] in
theorem enc_ne (m : MachineData) : enc m ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [enc, le8] at this

/-- **The postcondition** from the vector holding `enc m`, `out` its header, the frame and what is kept. -/
theorem post_of {m d : MachineData} (hv : VecOk G m d.dmem (enc m))
    (hfr : SameOutside m.dmem d.dmem (fun q => InRange (outOf m) 24 q ∨ Xf G m q)) (hk : Kept m.dmem d.dmem)
    (hdf : d.df = m.df) (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r)
    (hc : word d.dmem (outOf m) = word d.dmem (V G m)) (hp : outP m d = ptrW d.dmem (V G m))
    (hl : word d.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (enc m).length) : Post m d := by
  have hd := hv.hdr
  have hL := hv.len
  have hle := hd.lenle
  have hco := hd.capOk
  have hC : outC m d = capW d.dmem (V G m) := by unfold outC capW; rw [hc]
  have hpos : (enc m).length ≠ 0 := fun h0 => enc_ne m (List.eq_nil_of_length_eq_zero h0)
  have hc0 : capW d.dmem (V G m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := hd.own hc0
  simp only [Nat.mul_one] at o2 o3 o4 o5
  exact ⟨hl, by rw [hp]; exact hv.bytes, by rw [hC]; omega, by rw [hC]; omega, by rw [hp]; exact o1,
    by rw [hp, hC]; exact o2, by rw [hp, hC]; exact o3, by rw [hp, hC]; exact o4, by rw [hp, hC]; exact o5,
    by rw [hp, hC]; exact hv.fresh, hfr, hcs, hk, hdf⟩

omit [AllocModel] in
theorem vB (m : MachineData) : V G m = B G m + BitVec.ofNat 64 120 := rfl

/-- **Read-only bytes** apart from region 0, from the callees' window and the header; outside `Xf`. -/
theorem Src.frame {m : MachineData} {a : BitVec 64} {n : Nat} (h : Win G m) (hs : Src m a n) (hn : n ≠ 0) :
    Apart a n (B G m) 288 ∧ Apart a n (Wc G m) (stack + 256) ∧ Apart a n (V G m) 24 := by
  obtain ⟨hB, hW, hE, -, hV⟩ := gT h
  have hw := hs.win hn
  unfold Apart at hw ⊢
  exact ⟨by omega_only [hw, hB, hW], by omega_only [hw], by omega_only [hw, hB, hW, hV]⟩

theorem Src.notXf {m : MachineData} {a : BitVec 64} {n : Nat} (h : Win G m) (hs : Src m a n) :
    ∀ j < n, ¬Xf G m (a + BitVec.ofNat 64 j) := by
  intro j hj hx
  obtain ⟨hB, hW, hE, -, -⟩ := gT h
  have hn : n ≠ 0 := by omega
  have nw := hs.nw
  have hw := hs.win hn
  have hg := hs.reg hn
  have b0 := base_nw (self := ‹AllocModel›)
  have gc : G.c = 264 := rfl
  unfold NoWrap at nw b0
  unfold Apart at hw hg
  rcases hx with hx | hx | hx
  · rw [gc, inRange_iff (by omega_only [hW, hE]), toNat_add_ofNat _ _ (by omega_only [nw, hj])] at hx
    omega_only [hx, hw, hj]
  · rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega_only [nw, hj])] at hx
    omega_only [hx, hg, hj]
  · have := hs.map j hj
    rw [hx] at this
    exact absurd this (by decide)

/-- Read-only bytes as at the entry. -/
theorem Src.bytes {m d : MachineData} {ws : List (Nat × BitVec 64)} {bs : List UInt8} {a : BitVec 64} {n : Nat}
    (h : Win G m) (hs : Src m a n) (hM : Mid G ws m bs d) : bytesOf d.dmem a n = bytesOf m.dmem a n :=
  bytesOf_congr hM.fr (hs.notXf h)

/-- A read-only word as at the entry. -/
theorem Src.word {m d : MachineData} {ws : List (Nat × BitVec 64)} {bs : List UInt8} {a : BitVec 64} {n o : Nat}
    (h : Win G m) (hs : Src m a n) (hM : Mid G ws m bs d) (ho : o + 8 ≤ n) :
    word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hM.fr.word fun j hj => by rw [← add_ofNat_add]; exact hs.notXf h _ (by omega)

/-- A part of read-only bytes. -/
theorem Src.part {m : MachineData} {a : BitVec 64} {n : Nat} (hs : Src m a n) {o l : Nat} (hl : o + l ≤ n)
    (hl0 : 0 < l) :
    Src m (a + BitVec.ofNat 64 o) l := by
  have nw := hs.nw
  unfold NoWrap at nw
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨hs.map.shift hl, by unfold NoWrap; omega, fun hn => ?_, fun hn => ?_,
    fun hn => ?_⟩
  · have := hs.win (by omega); unfold Apart at this ⊢; rw [e]; omega
  · have := hs.reg (by omega); unfold Apart at this ⊢; rw [e]; omega
  · have := hs.out (by omega); unfold Apart at this ⊢; rw [e]; omega

/-- **A part of region 0**: data memory, not wrapping, its place. -/
theorem fpart {m : MachineData} {d : DataMem} (h : Win G m) (hk : Kept m.dmem d) {o l : Nat} (hl : o + l ≤ 288)
    (hl0 : 0 < l) : Mapped d (fa m o) l ∧ NoWrap (fa m o) l ∧ (fa m o).toNat = (B G m).toNat + o := by
  obtain ⟨hB, hW, hE, -, -⟩ := gT h
  obtain ⟨fM, fN, -⟩ := frameT h hk
  have e : (fa m o).toNat = (B G m).toNat + o := toNat_add_ofNat _ _ (by omega_only [hB, hE, hl, hl0])
  refine ⟨fM.shift hl, ?_, e⟩
  unfold NoWrap
  rw [e]
  omega_only [hB, hE, hl]

/-- **A frame slice a callee copies from** (`spec_extend`'s source): data memory at the entry, not wrapping, apart
from the callees' window, the header and the registry. -/
theorem fsrc {m : MachineData} (h : Win G m) {o l : Nat} (h16 : 16 ≤ o) (hl : o + l ≤ 120) (hl0 : 0 < l) :
    Mapped m.dmem (fa m o) l ∧ NoWrap (fa m o) l ∧ Apart (fa m o) l (Wc G m) (stack + 256) ∧
      Apart (fa m o) l (V G m) 24 ∧ Apart (fa m o) l base size := by
  obtain ⟨hB, hW, hE, -, hV⟩ := gT h
  obtain ⟨-, -, fG⟩ := frameT h (Kept.refl m.dmem)
  obtain ⟨sM, sN, e⟩ := fpart h (Kept.refl m.dmem) (o := o) (l := l) (by omega) hl0
  unfold Apart at fG ⊢
  rw [e]
  exact ⟨sM, sN, by omega_only [hB, hW, h16], by omega_only [hV, hl], by omega_only [fG, hl]⟩

omit [AllocModel] in
/-- Two places of one array, the first inside, the second up to its end: equal exactly when the offsets are. -/
theorem ptr_step_eq {p : BitVec 64} {a b : Nat} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have h' : p + BitVec.ofNat 64 a - p = p + BitVec.ofNat 64 b - p := by rw [h]
    rw [BitVec.add_comm p (BitVec.ofNat 64 a), BitVec.add_comm p (BitVec.ofNat 64 b), BitVec.add_sub_cancel,
      BitVec.add_sub_cancel] at h'
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    by_cases hb' : b = 2 ^ 64
    · subst hb'
      rw [Nat.mod_self] at this
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
  · intro h
    rw [h]

omit [AllocModel] in
/-- A `cmp`-`eq` leaf condition, negated, as an equation of values. -/
theorem cmp_not [Labels] {E : Env} {a b : Sym} {v : Bool} (h : ((SBool.cmp .eq .W64 a b).not).eval E = v) :
    a.eval E = b.eval E ↔ v = false := by
  subst h
  simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq]

end

section
variable [AllocModel] [XHostV]

/-- **A call to a `spec_extend` copy** (`Sd.extCallLv`), the registry's entries at data memory at the entry kept: the
old and the new buffers were not data memory at the entry. -/
theorem extCallT {ws : List (Nat × BitVec 64)} {L : Label} {k i : Nat} {env : Env} {st : MachineState}
    {R : MachineState → Prop} {m : MachineData} {bs : List UInt8} (hwin : Win G m) (hws : WsOk G ws)
    (hse : Spec (Labels.label L) SpecExtend.Pre SpecExtend.PostLv) (hpc : Stop.Ok env k st (.call L i))
    (hM : Mid G ws m bs st.data) (hsp : rspOf st.data = B G m + BitVec.ofNat 64 8) (hdi : reg st.data .rdi = V G m)
    {src : BitVec 64} {n : Nat} (hsi : reg st.data .rsi = src) (hdx : reg st.data .rdx = src + BitVec.ofNat 64 n)
    (hn : 0 < n) (hsM : Mapped m.dmem src n) (hsN : NoWrap src n) (hsW : Apart src n (Wc G m) (stack + 256))
    (hsV : Apart src n (V G m) 24) (hsG : Apart src n base size) (hlen : bs.length + n < 2 ^ 62)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B G m + BitVec.ofNat 64 16 →
      Mid G ws m (bs ++ bytesOf st.data.dmem src n) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → SpecExtend.PostLv st.data st'.data →
      Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  refine Sd.extCallLv hwin hws hse hpc hM.toMid hsp hdi hsi hdx hn hsM hsN hsW hsV hsG hlen
    fun st' hpc' hsp' hM' hcs hQ => cont st' hpc' hsp' (Mid.ofLv hM' hM fun q hq => ?_) hcs hQ
  have hself : SpecExtend.selfOf st.data = V G m := hdi
  refine hQ.2 q (fun hc e => ?_) (fun e => ?_)
  · unfold SpecExtend.capOf at hc
    unfold SpecExtend.ptrOf at e
    rw [hself] at hc e
    have h0 := hM.vec.fresh 0 (Nat.pos_of_ne_zero hc)
    rw [BitVec.add_zero, ← e] at h0
    rw [h0] at hq
    exact absurd hq (by decide)
  · rw [hself] at e
    have hl := hM'.vec.len
    have hle := hM'.vec.hdr.lenle
    simp only [List.length_append, bytesOf_length] at hl
    have h0 := hM'.vec.fresh 0 (by omega)
    rw [BitVec.add_zero, ← e] at h0
    rw [h0] at hq
    exact absurd hq (by decide)

end

end

end X86.Pilot.ToBytes
