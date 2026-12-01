module

public import X86.Pilot.ConstraintsProveKit2

/-!
# `constraints::prove`: what a cut keeps through a call

A callee that does not touch the transcript writes below the saves (its frame and window), in the registry and in
bytes that were not data memory (a fresh block), keeps data memory and the registry of every byte that was data
memory (`CallX`). Through such a step: `Body` (`body_call`), the owned blocks (`heap_call`), and a fresh block added
to them (`heap_add`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.ConstraintsProveDefs X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProvePs
open X86.Pilot.StackOpenDefs (PsBytes at')

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The bytes a call may write: below the saves, the registry, bytes not data memory at the call. -/
def CallX (K : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  Lo K m q ∨ InRange base size q ∨ d.get? q = none

/-- A byte of the stack: data memory at a cut, off the registry. -/
theorem stk_byte (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {q : BitVec 64}
    (hq : (W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat + 56) :
    (st.data.dmem.get? q).isSome ∧ ¬InRange base size q := by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  have h4 := hpre.stk.wNw
  unfold NoWrap at h4
  have hin : InRange (W K m) (stack + K + 8) q := by rw [inRange_iff (by omega)]; omega
  refine ⟨hB.ko q (fun hp => (hpre.psBlk q hp).1 (Stack K m) (by simp [wrL]) hin) ?_, fun hr => ?_⟩
  · have e : W K m + BitVec.ofNat 64 (q.toNat - (W K m).toNat) = q := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have := hpre.stk.wMap (q.toNat - (W K m).toNat) (by omega)
    rwa [e] at this
  · have wG := hpre.stk.wG
    have bnw := AllocModel.base_nw
    unfold Apart at wG
    unfold NoWrap at bnw
    rw [inRange_iff bnw] at hr
    omega

omit [XHostV] in
/-- A call's writes miss a byte that is data memory, off the registry, not below the saves. -/
theorem callX_not {d : DataMem} {X : BitVec 64 → Prop} (hX : ∀ q, X q → CallX K m d q) {q : BitVec 64}
    (h1 : (d.get? q).isSome) (h2 : ¬InRange base size q) (h3 : ¬Lo K m q) : ¬X q := fun hx => by
  rcases hX q hx with h | h | h
  · exact h3 h
  · exact h2 h
  · rw [h] at h1; exact absurd h1 (by simp)

omit [XHostV] in
/-- The transcript's bytes, through a call. -/
theorem ps_call {st : MachineState} (hB : Body K m st) {d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d' X) (hX : ∀ q, X q → CallX K m st.data.dmem q) :
    ∀ q, PsBytes st.data.dmem (psP m) q → d'.get? q = st.data.dmem.get? q := fun q hq =>
  hf q (callX_not hX (hB.psD q hq).1 (hB.psD q hq).2 (hB.psSt q hq))

omit [XHostV] in
/-- A vector whose header words are kept, through a step keeping data memory and its registry. -/
theorem vec_call {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (he : 0 < e) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) (h0 : word d' v = word d v)
    (h8 : word d' (v + BitVec.ofNat 64 8) = word d (v + BitVec.ofNat 64 8))
    (h16 : word d' (v + BitVec.ofNat 64 16) = word d (v + BitVec.ofNat 64 16)) : VecAt d' v e := by
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
  have hp : ptrAt d' v = ptrAt d v := h8
  have hl : lenAt d' v = lenAt d v := by unfold lenAt; rw [h16]
  refine ⟨by rw [hl, hc]; exact h.le, by rw [hc]; exact h.capOk, fun hc0 => ?_⟩
  rw [hc] at hc0 ⊢
  rw [hp]
  obtain ⟨a, b, c, d1, e1, f⟩ := h.own hc0
  have hd : (d.get? (ptrAt d v)).isSome := by
    have := c 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc0) he)
    rwa [add_ofNat_zero] at this
  exact ⟨a, (hlv _ hd).trans b, c.of_kept hk, d1, e1, f⟩

/-- **What every cut keeps, through a call** (`CallX`) keeping data memory and its registry. -/
theorem body_call (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X) (hX : ∀ q, X q → CallX K m st.data.dmem q)
    (hk : Kept st.data.dmem d'.dmem)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live d'.dmem q = live st.data.dmem q) (hdf : d'.df = st.data.df)
    (hsp : rspOf d' = G m) (hbp : reg d' .rbp = SA m + 40#64) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, hs, -⟩ := geo hpre
  obtain ⟨pA, pN⟩ := ps_stack hpre
  have pN' := pN
  unfold NoWrap at pN'
  have hps := ps_call hB hf hX
  have hpw : ∀ o, o + 8 ≤ 280 → word d'.dmem (psP m + BitVec.ofNat 64 o) =
      word st.data.dmem (psP m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => hps _ (.inl (by
    rw [inRange_iff pN, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega))
  have hv : ∀ o e, 0 < e → o + 24 ≤ 280 → VecAt st.data.dmem (at' (psP m) o) e → VecAt d'.dmem (at' (psP m) o) e :=
    fun o _ he ho h => vec_call h he hk hlv (hpw o (by omega))
      (by simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpw (o + 8) (by omega))
      (by simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpw (o + 16) (by omega))
  refine ⟨hsp, hbp, hB.saves.keep hf fun p hp i hi hx => ?_, hdf.trans hB.df, ?_, hB.ko.trans hk, ?_,
    ⟨hv 232 16 (by decide) (by decide) hB.psOk.stream, hv 256 24 (by decide) (by decide) hB.psOk.merkle⟩,
    fun q hq => hB.psSt q ((psBytes_congr hps q).mp hq), fun q hq => by
      have hq' := (psBytes_congr hps q).mp hq
      exact ⟨by rw [hps q hq']; exact (hB.psD q hq').1, (hB.psD q hq').2⟩,
    fun q hq => hB.psO q ((psBytes_congr hps q).mp hq), (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).1,
    (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.1, (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.1,
    (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.2.1, (ps_facts hps hB.gw hB.n4 hB.pcO hB.sm hB.mkO).2.2.2.2⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (SA m).toNat + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    have hWS : (W K m).toNat + 48 ≤ (SA m).toNat := by omega
    have hb := stk_byte hpre hB (q := SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ⟨by omega, by omega⟩
    exact callX_not hX hb.1 hb.2 (fun ⟨_, b⟩ => by rw [e] at b; omega) hx
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => ?_
    rcases hX q hx with h | h | h
    · refine .inl ⟨Stack K m, by simp [wrL], ?_⟩
      obtain ⟨a, b⟩ := h
      show InRange (W K m) (stack + K + 8) q
      rw [inRange_iff (by omega)]
      omega
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
    · exact Classical.byContradiction fun hw => hw (.inr (.inl ((hB.fr q hw).symm.trans h)))
  · intro q hq hn
    rw [hlv q (hB.ko q hn hq)]
    exact hB.lv q hq hn

omit [XHostV] in
/-- A byte of a fresh block was not data memory. -/
theorem fresh_none {d d' : DataMem} {p : BitVec 64} {n : Nat} (hF : Fresh d d' p n) {q : BitVec 64}
    (hq : InRange p n q) : d.get? q = none := by
  have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hF.2.1 _ hq
  rwa [e] at this

/-- The bytes a call from the frame may write: below the frame, the registry, bytes not data memory at the call. -/
def CallG (K : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ((W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat) ∨ InRange base size q ∨ d.get? q = none

theorem callG_callX (hpre : Pre K Kc D m) {d : DataMem} {q : BitVec 64} (h : CallG K m d q) : CallX K m d q := by
  obtain ⟨h1, h2, h3, hw, hs, hg, -⟩ := geo hpre
  rcases h with ⟨a, b⟩ | h | h
  · exact .inl ⟨a, by omega⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **The frame's words, through a call from the frame** (`CallG`). -/
theorem ws_call (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {ws : List (Nat × BitVec 64)}
    (h : WordsAt st.data.dmem (G m) ws) {d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d' X)
    (hX : ∀ q, X q → CallG K m st.data.dmem q) (hws : ∀ p ∈ ws, p.1 + 8 ≤ 800) : WordsAt d' (G m) ws := by
  obtain ⟨h1, h2, h3, hw, hs, hg, -⟩ := geo hpre
  refine h.keep hf fun p hp i hi hx => ?_
  have ho := hws p hp
  have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (G m).toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hb := stk_byte hpre hB (q := G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ⟨by omega, by omega⟩
  rcases hX _ hx with ⟨-, b⟩ | h' | h'
  · rw [e] at b; omega
  · exact hb.2 h'
  · rw [h'] at hb; exact absurd hb.1 (by simp)

omit [XHostV] in
/-- **The owned blocks, through a call** (`CallX`) keeping data memory and its registry. -/
theorem heap_call {st : MachineState} (hB : Body K m st) {bs : List (BitVec 64 × Nat)}
    (hH : Heap K m st.data.dmem bs) {d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d' X)
    (hX : ∀ q, X q → CallX K m st.data.dmem q) (hk : Kept st.data.dmem d')
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live d' q = live st.data.dmem q) : Heap K m d' bs := by
  have hps := ps_call hB hf hX
  refine ⟨hH.sep, hH.new, fun r hr => ⟨(hH.map r hr).1.of_kept hk, (hH.map r hr).2⟩, fun r hr hn => ?_,
    fun r hr q hq => hH.ps r hr q ((psBytes_congr hps q).mp hq),
    fun r hr q hq => hH.pc r hr q ((psCap_congr hps q).mp hq), hH.rg⟩
  have hd := (hH.map r hr).1 0 (Nat.pos_of_ne_zero hn)
  rw [add_ofNat_zero] at hd
  exact (hlv _ hd).trans (hH.live r hr hn)

/-- The writable ranges other than the registry: data memory at a cut. -/
theorem wr_map (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {w : BitVec 64 × Nat}
    (hw : w ∈ [(outP m, 48), Stack K m, (psP m, 280)]) : Mapped st.data.dmem w.1 w.2 :=
  mapped_ko hB.ko (hpre.wMap w hw).1 fun i hi hp => (hpre.psBlk _ hp).1 w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with rfl | rfl | rfl <;> simp [wrL]) (by
    have := (hpre.wMap w hw).2
    unfold NoWrap at this
    rw [inRange_iff this, toNat_add_ofNat _ _ (by omega)]
    omega)

omit [XHostV] in
/-- A byte of the transcript's vectors' blocks is data memory at a cut. -/
theorem psCap_data {st : MachineState} (hB : Body K m st) {q : BitVec 64} (hq : PsCap st.data.dmem (psP m) q) :
    (st.data.dmem.get? q).isSome := by
  have key : ∀ (v : BitVec 64) (e : Nat), VecAt st.data.dmem v e → InRange (ptrAt st.data.dmem v)
      (e * capAt st.data.dmem v) q → (st.data.dmem.get? q).isSome := fun v e hv hin => by
    have hc0 : capAt st.data.dmem v ≠ 0 := by intro h0; rw [h0] at hin; unfold InRange at hin; omega
    have hm := (hv.own hc0).2.2.1
    have e' : ptrAt st.data.dmem v + BitVec.ofNat 64 (q - ptrAt st.data.dmem v).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := hm _ (by unfold InRange at hin; rw [Nat.mul_comm]; exact hin)
    rwa [e'] at this
  rcases hq with hq | hq
  · exact key _ 16 hB.psOk.stream hq
  · exact key _ 24 hB.psOk.merkle hq

/-- **A fresh block added to the owned ones**: not data memory at the call (`st`), mapped and live after it (`d'`),
the transcript's bytes kept. -/
theorem heap_add (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {bs : List (BitVec 64 × Nat)}
    (hH0 : Heap K m st.data.dmem bs) {d' : DataMem} {p : BitVec 64} {n : Nat} (hF : Fresh st.data.dmem d' p n)
    (hH : Heap K m d' bs) (hl : live d' p = some n)
    (hps : ∀ q, PsBytes st.data.dmem (psP m) q → d'.get? q = st.data.dmem.get? q) :
    Heap K m d' ((p, n) :: bs) := by
  have hnb : NewBlk st.data.dmem 0 0 (p, n) := fun i hi _ => hF.2.1 i hi
  have hout : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange p n q := fun q hq hin => by
    rw [fresh_none hF hin] at hq
    exact absurd hq (by simp)
  refine ⟨List.Pairwise.cons (fun r hr hn0 hr0 => ?_) hH.sep, fun r hr => ?_, fun r hr => ?_, fun r hr hn0 => ?_,
    fun r hr q hq => ?_, fun r hr q hq => ?_, fun r hr hn0 => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact apart_new hnb hF.1 (hH0.map r hr).1 hn0 hr0
    · simp only [wrL, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact apart_new hnb hF.1 (wr_map hpre hB (by simp)) hn0 hr0
      · exact apart_new hnb hF.1 (wr_map hpre hB (by simp)) hn0 hr0
      · exact apart_new hnb hF.1 (wr_map hpre hB (by simp)) hn0 hr0
      · exact hF.2.2.2
  · rcases List.mem_cons.mp hr with rfl | hr
    · intro i hi
      refine Classical.byContradiction fun hc => ?_
      simp only [OldFree, not_or] at hc
      have hs := hB.ko _ hc.2 (Option.ne_none_iff_isSome.mp hc.1)
      rw [hF.2.1 i hi] at hs
      exact absurd hs (by simp)
    · exact hH.new r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hF.2.2.1, hF.1⟩
    · exact hH.map r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hl
    · exact hH.live r hr hn0
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hout q (hB.psD q ((psBytes_congr hps q).mp hq)).1
    · exact hH.ps r hr q hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hout q (psCap_data hB ((psCap_congr hps q).mp hq))
    · exact hH.pc r hr q hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hF.2.2.2
    · exact hH.rg r hr hn0

end

end

end X86.Pilot.ConstraintsProveKit
