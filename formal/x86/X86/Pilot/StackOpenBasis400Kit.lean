module

public import X86.Pilot.StackOpenBasisKitW

/-!
# `stack_open::open`'s basis: writes into the patterns' blocks

`ClOld` (the claims' blocks data memory at the base: `BaseB.clOld`), `Fix353.moveF` (`Fix353` through a step writing
the stack, the registry, bytes not data memory before it and bytes not data memory at the base: `FixB` from the base
by `FixB.moveW`), `PatsFresh.keepH`, `OwnV.keepL`, `pat_keep` (a pattern through a change keeping its bytes).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenPs

@[expose] public section

theorem mp_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  unfold InRange at h
  rw [← e]
  exact hm _ h

theorem inR_at {P q : BitVec 64} {o w N : Nat} (hN : P.toNat + N ≤ 2 ^ 64) (hw : 0 < w) (h : o + w ≤ N) :
    InRange (at' P o) w q ↔ P.toNat + o ≤ q.toNat ∧ q.toNat < P.toNat + o + w := by
  have e : (at' P o).toNat = P.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e]

/-- A vector's header (capacity, pointer, length) through a change keeping its 24 bytes. -/
theorem hdr3 {d d' : DataMem} {v : BitVec 64} (h : ∀ q, InRange v 24 q → d'.get? q = d.get? q) :
    word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧ lenAt d' v = lenAt d v := by
  have hw := word_in (a := v) (o := 0) (by decide) h
  obtain ⟨hp, hl⟩ := hdr_in (a := v) (o := 0) (by decide) h
  rw [show at' v 0 = v from BitVec.add_zero _] at hw hp hl
  exact ⟨hw, hp, hl⟩

/-- **The claims' blocks, each `gamma`'s and the rings'** data memory at `d0` (the terms at `a`). -/
structure ClOld (d0 d : DataMem) (a : BitVec 64) : Prop where
  cl : ∀ q, InBlk d a 40 q → (d0.get? q).isSome
  gam : ∀ c < lenAt d a, ∀ q, InBlk d (at' (ptrAt d a) (40 * c)) 16 q → (d0.get? q).isSome
  rg : ∀ q, InBlk d (at' a 48) 88 q → (d0.get? q).isSome

/-- **The patterns' blocks stay fresh** through a change keeping the patterns' header and each pattern's capacity
and pointer. -/
theorem PatsFresh.keepH {d0 d d' : DataMem} {a : BitVec 64} (h : PatsFresh d0 d a)
    (h24 : ∀ q, InRange (at' a 24) 24 q → d'.get? q = d.get? q)
    (hh : ∀ p < lenAt d (at' a 24), capAt d' (patV d a p) = capAt d (patV d a p) ∧
      ptrAt d' (patV d a p) = ptrAt d (patV d a p)) : PatsFresh d0 d' a := by
  obtain ⟨hw, hp, hlen⟩ := hdr3 h24
  have hc : capAt d' (at' a 24) = capAt d (at' a 24) := by unfold capAt; rw [hw]
  have hbl : InBlk d' (at' a 24) 1048 = InBlk d (at' a 24) 1048 := by unfold InBlk; rw [hp, hc]
  have hpv : ∀ p, patV d' a p = patV d a p := fun p => by unfold patV; rw [hp]
  have hpH : ∀ p < lenAt d (at' a 24), InBlk d' (patV d' a p) 8 = InBlk d (patV d a p) 8 := fun p hpl => by
    unfold InBlk
    rw [hpv, (hh p hpl).1, (hh p hpl).2]
  refine ⟨fun q hq => h.pats q (by rw [← hbl]; exact hq), fun p hpl q hq => ?_, fun p hpl q hq => ?_,
    fun p hpl p' hpl' hne q hq => ?_⟩
  · rw [hlen] at hpl; rw [hpH p hpl] at hq; exact h.cl p hpl q hq
  · rw [hlen] at hpl; rw [hpH p hpl] at hq; rw [hbl]; exact h.clP p hpl q hq
  · rw [hlen] at hpl hpl'; rw [hpH p hpl] at hq; rw [hpH p' hpl']; exact h.clQ p hpl p' hpl' hne q hq

/-- **A pattern through a change** keeping its 1048 bytes and its claims' words. -/
theorem pat_keep {d d' : DataMem} {e : BitVec 64} {pt : Pattern}
    (h : (vecW d e).map BitVec.toNat = pt.claims ∧ esAt d (at' e 24) 64 = pt.pi)
    (hh : ∀ q, InRange e 1048 q → d'.get? q = d.get? q)
    (hcb : ∀ q, InRange (ptrAt d e) (8 * lenAt d e) q → d'.get? q = d.get? q) :
    (vecW d' e).map BitVec.toNat = pt.claims ∧ esAt d' (at' e 24) 64 = pt.pi := by
  obtain ⟨hp0, hl0⟩ := hdr_in (a := e) (o := 0) (by decide) (n := 1048) hh
  rw [show at' e 0 = e from BitVec.add_zero _] at hp0 hl0
  refine ⟨?_, ?_⟩
  · unfold vecW
    rw [hp0, hl0, wsAt_congr hcb]
    exact h.1
  · rw [← h.2]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    exact word_in (o := 24 + o) (by omega) hh

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **An owned vector** through a change keeping its capacity and pointer, its block's entry and bytes, its length at
most the capacity. -/
theorem OwnV.keepL {m : MachineData} {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : OwnV m d v e)
    (hw : word d' v = word d v) (hp : ptrAt d' v = ptrAt d v) (hle : lenAt d' v ≤ capAt d v)
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hk : capAt d v ≠ 0 → ∀ q, InBlk d v e q → (d'.get? q).isSome) : OwnV m d' v e := by
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [hw]
  refine ⟨⟨by rw [hc]; exact hle, by rw [hc]; exact h.vec.capOk, fun h0 => ?_⟩, fun h0 q hq => ?_⟩
  · rw [hc] at h0 ⊢; rw [hp]
    obtain ⟨o1, o2, -, o4, o5, o6⟩ := h.vec.own h0
    exact ⟨o1, by rw [hl h0]; exact o2, fun i hi => hk h0 _ (inR hi), o4, o5, o6⟩
  · rw [hc] at h0; rw [hc, hp] at hq; exact h.fr h0 q hq

omit [XHostV] in
/-- An owned vector through a change keeping its header, its block's entry and bytes. -/
theorem OwnV.keepH {m : MachineData} {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : OwnV m d v e)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q)
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hk : capAt d v ≠ 0 → ∀ q, InBlk d v e q → (d'.get? q).isSome) : OwnV m d' v e := by
  obtain ⟨hw, hp, hln⟩ := hdr3 h24
  exact h.keepL hw hp (by rw [hln]; exact h.vec.le) hl hk

omit [XHostV] in
/-- An owned block's byte: data memory, none of the erased entry, no registry byte. -/
theorem OwnV.blk {m : MachineData} {d : DataMem} {v : BitVec 64} {e : Nat} (h : OwnV m d v e) {q : BitVec 64}
    (hq : InBlk d v e q) : (d.get? q).isSome ∧ (mE m).dmem.get? q = none ∧ ¬InRange base size q := by
  have h0 : capAt d v ≠ 0 := fun h0 => by unfold InBlk InRange at hq; rw [h0, Nat.zero_mul] at hq; omega
  obtain ⟨-, -, oM, oN, oA, -⟩ := h.vec.own h0
  exact ⟨mp_in oM hq, h.fr h0 q hq, notIn_of_apart oA oN base_nw hq⟩

omit [XHostV] in
/-- An owned vector through a change keeping its header, the registry and data memory. -/
theorem OwnV.keepK {m : MachineData} {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : OwnV m d v e)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q) (hl : ∀ q, live d' q = live d q) (hk : Kept d d') :
    OwnV m d' v e :=
  h.keepH h24 (fun _ => hl _) fun _ q hq => hk q (h.blk hq).1

omit [XHostV] in
/-- A nonempty block's first byte. -/
theorem OwnV.self {m : MachineData} {d : DataMem} {v : BitVec 64} {e : Nat} (_h : OwnV m d v e) (he : 0 < e)
    (h0 : capAt d v ≠ 0) : InBlk d v e (ptrAt d v) := by
  have := inR (a := ptrAt d v) (o := 0) (n := capAt d v * e) (Nat.mul_pos (by omega) he)
  rwa [show ptrAt d v + BitVec.ofNat 64 0 = ptrAt d v from BitVec.add_zero _] at this

/-- A byte of data memory at the base, none of the erased entry and no registry byte, kept since. -/
theorem BaseB.old {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {sb st : MachineState}
    (hpre : Pre C K m) (hb : BaseB C K m lam phi sb st) {q : BitVec 64} (hs : (sb.data.dmem.get? q).isSome)
    (hn : (mE m).dmem.get? q = none) (hg : ¬InRange base size q) : st.data.dmem.get? q = sb.data.dmem.get? q :=
  hb.since.fr q fun hx => by
    rcases hx with hx | hx | hx
    · have := inStk_mE hpre hx; rw [hn] at this; exact absurd this (by decide)
    · exact hg hx
    · rw [hx] at hs; exact absurd hs (by decide)

/-- **The claims' blocks are the base's.** -/
theorem BaseB.clOld {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {sb st : MachineState}
    (hpre : Pre C K m) (hb : BaseB C K m lam phi sb st) : ClOld sb.data.dmem st.data.dmem (at' (B m) 304) := by
  obtain ⟨hw, hp, hl⟩ := hdr3 (v := at' (B m) 304) fun q hq => hb.since.kb q (.inr (.inl hq))
  have hc : capAt st.data.dmem (at' (B m) 304) = capAt sb.data.dmem (at' (B m) 304) := by unfold capAt; rw [hw]
  have hbl : InBlk st.data.dmem (at' (B m) 304) 40 = InBlk sb.data.dmem (at' (B m) 304) 40 := by
    unfold InBlk; rw [hp, hc]
  have hO := hb.own
  obtain ⟨hwr, hpr, -⟩ := hdr3 (v := at' (at' (B m) 304) 48) fun q hq => hb.since.kb q (.inr (.inr (by
    rw [at2] at hq; exact hq)))
  refine ⟨fun q hq => ?_, fun c hc' q hq => ?_, fun q hq => ?_⟩
  · rw [hbl] at hq; exact (hO.claims.blk hq).1
  · rw [hl] at hc'
    have hcb : ∀ q, InRange (at' (ptrAt sb.data.dmem (at' (B m) 304)) (40 * c)) 24 q →
        st.data.dmem.get? q = sb.data.dmem.get? q := fun q hq' => by
      have hle := hO.claims.vec.le
      have hq2 : InBlk sb.data.dmem (at' (B m) 304) 40 q := inR_shift (o := 40 * c) hq' (by
        have := Nat.mul_le_mul_left 40 (show c + 1 ≤ capAt sb.data.dmem (at' (B m) 304) by omega); omega)
      obtain ⟨b1, b2, b3⟩ := hO.claims.blk hq2
      exact hb.old hpre b1 b2 b3
    obtain ⟨hw0, hp0, -⟩ := hdr3 hcb
    have hblk : InBlk st.data.dmem (at' (ptrAt sb.data.dmem (at' (B m) 304)) (40 * c)) 16 =
        InBlk sb.data.dmem (at' (ptrAt sb.data.dmem (at' (B m) 304)) (40 * c)) 16 := by
      unfold InBlk capAt; rw [hp0, hw0]
    rw [hp, hblk] at hq
    exact ((hO.gamma c hc').blk hq).1
  · have hq' : InBlk sb.data.dmem (at' (at' (B m) 304) 48) 88 q := by
      unfold InBlk capAt at hq ⊢; rw [hpr, hwr] at hq; exact hq
    exact (hO.rings.blk hq').1

/-- **`Fix353` through a step** writing the stack, the registry, bytes not data memory before it and bytes not data
memory at the base (the patterns' blocks), the terms' blocks owned and fresh after it: `FixB` from the base. -/
theorem Fix353.moveF {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {c : Nat}
    {sb st st' : MachineState} (hpre : Pre C K m) (h : Fix353 C K m lam phi c st) (hb : BaseB C K m lam phi sb st)
    (hf : SameOutside st.data.dmem st'.data.dmem fun q => WrC K m st.data.dmem q ∨ sb.data.dmem.get? q = none)
    (hk : ∀ q, (sb.data.dmem.get? q).isSome → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome)
    (hl : ∀ q, (sb.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hsp : rspOf st'.data = B m) (hcf : CallFrame (mE m) (B m) (svWs m) st'.data)
    (hri : Alloc.RegInv st'.data.dmem)
    (kw : ∀ o, KeepB o → word st'.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o))
    (k8 : word st'.data.dmem (at' (B m) 8) = word st.data.dmem (at' (B m) 8))
    (k136 : word st'.data.dmem (at' (B m) 136) = word st.data.dmem (at' (B m) 136))
    (k624 : word st'.data.dmem (at' (B m) 624) = word st.data.dmem (at' (B m) 624))
    (kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st'.data.dmem.get? q = st.data.dmem.get? q)
    (own : TermsOwn m st'.data.dmem (at' (B m) 304)) (pf : PatsFresh sb.data.dmem st'.data.dmem (at' (B m) 304)) :
    Fix353 C K m lam phi c st' := by
  have s' := hb.since.step hf hk hl (fun o ho _ _ => kw o ho) k136 k624 kb
  refine ⟨FixB.moveW hpre hb.fx s'.fr s'.kp hsp hcf s'.lv hri s'.kw s'.k136 s'.k624 fun q hq => s'.kb q (.inl hq),
    h.lt, ?_, ?_, own, ⟨sb, hb.fx, hb.own, s', pf⟩⟩
  · rw [k8, h.w8]; unfold slotP; rw [kw 296 (.inl (by decide))]
  · rw [kw 96 (.inl (by decide))]; exact h.w96

end

end

end X86.Pilot.StackOpenBasis
