module

public import X86.Pilot.LeafBalanceCuts
public import X86.Pilot.StackOpenHeadKit3
public import X86.Pilot.LeafBalancePsKit

/-!
# `prove_balance`'s steps: what every cut keeps, through writes

`Body.keep`: `Body` through writes within `Wr` that avoid the caller's saves and the frame's fixed words.
`Body.stackOnly`: the same for writes within the stack alone, the prover state's vectors and the registry kept from the
precondition's apartness (`Pre.psS`, `Stk.wG`).
-/

namespace X86.Pilot.LeafBalanceStepKit

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.StackOpenDefs (at' PSOk PsBytes psOf)

@[expose] public section

/-- A byte of one range is outside a range apart from it. -/
theorem apart_notIn {a b q : BitVec 64} {n n' : Nat} (hA : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (h : InRange a n q) : ¬InRange b n' q := by
  unfold NoWrap at ha hb
  rw [X86.Sym.inRange_iff ha] at h
  rw [X86.Sym.inRange_iff hb]
  unfold Apart at hA
  omega

/-- The prover state's vectors' blocks, their headers kept. -/
theorem psCap_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, InRange (at' p 232) 48 q → d'.get? q = d.get? q)
    (q : BitVec 64) : PsCap d' p q ↔ PsCap d p q := by
  have c1 := StackOpenPs.word_in (o := 0) (by decide) h
  have c2 := StackOpenPs.word_in (o := 24) (by decide) h
  have p1 := (StackOpenPs.hdr_in (o := 0) (by decide) h).1
  have p2 := (StackOpenPs.hdr_in (o := 24) (by decide) h).1
  rw [LeafBalancePsKit.at_zero'] at c1 p1
  have e : at' (at' p 232) 24 = at' p 256 := by
    simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e] at c2 p2
  unfold PsCap capAt
  rw [c1, c2, p1, p2]

/-- The stream's block, its header kept. -/
theorem stBlk_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, InRange (at' p 232) 48 q → d'.get? q = d.get? q)
    (q : BitVec 64) : StBlk d' p q ↔ StBlk d p q := by
  have c1 := StackOpenPs.word_in (o := 0) (by decide) h
  have p1 := (StackOpenPs.hdr_in (o := 0) (by decide) h).1
  rw [LeafBalancePsKit.at_zero'] at c1 p1
  unfold StBlk capAt
  rw [c1, p1]

/-- **The hints apart**, the vectors' headers and the hints kept. -/
theorem MkSep.congr {d d' : DataMem} {p : BitVec 64} (h : MkSep d p)
    (hh : ∀ q, InRange (at' p 232) 48 q → d'.get? q = d.get? q)
    (hmk : ∀ q, StackOpenHead.MkBytes d' p q ↔ StackOpenHead.MkBytes d p q) : MkSep d' p := by
  have c2 := StackOpenPs.word_in (o := 24) (by decide) hh
  have p2 := (StackOpenPs.hdr_in (o := 24) (by decide) hh).1
  have e : at' (at' p 232) 24 = at' p 256 := by
    simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e] at c2 p2
  unfold MkSep at h ⊢
  intro q
  rw [stBlk_congr hh, hmk]
  unfold capAt
  rw [c2, p2]
  exact h q

/-- The headers inside the state's 280 bytes. -/
theorem hdr_of_280 {d d' : DataMem} {p : BitVec 64} (h : ∀ q, InRange p 280 q → d'.get? q = d.get? q) :
    ∀ q, InRange (at' p 232) 48 q → d'.get? q = d.get? q :=
  fun q hq => h q (StackOpenPs.inR_shift hq (by decide))

/-- The pending count, the state's 280 bytes kept. -/
theorem n_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, InRange p 280 q → d'.get? q = d.get? q) :
    (psOf d' p).t.n = (psOf d p).t.n := by
  show (word d' (at' p 224)).toNat = (word d (at' p 224)).toNat
  rw [StackOpenPs.word_in (o := 224) (by decide) h]

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- A byte of a vector's block is data memory. -/
theorem vec_mapped {d : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) {q : BitVec 64}
    (hq : InRange (ptrAt d v) (e * capAt d v) q) : (d.get? q).isSome := by
  have h0 : capAt d v ≠ 0 := fun h0 => by unfold InRange at hq; rw [h0] at hq; omega
  obtain ⟨-, -, hM, -⟩ := h.own h0
  have e1 : ptrAt d v + BitVec.ofNat 64 (q - ptrAt d v).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hM (q - ptrAt d v).toNat (by unfold InRange at hq; rw [Nat.mul_comm]; exact hq)
  rwa [e1] at this

omit [XHost] in
/-- A byte of the prover state's vectors' blocks is data memory. -/
theorem psCap_mapped {d : DataMem} {p : BitVec 64} (h : PSOk d p) {q : BitVec 64} (hq : PsCap d p q) :
    (d.get? q).isSome :=
  hq.elim (vec_mapped h.stream) (vec_mapped h.merkle)

omit [XHost] in
/-- **`Body` through writes** within `Wr` that avoid the saves and the fixed words. -/
theorem Body.keep {K : Nat} {m : MachineData} {st st' : MachineState} (h : Body K m st) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → Wr K m q) (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hko : ∀ q, ¬PsBlk m q → (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome →
      (st'.data.dmem.get? q).isSome)
    (hsv : ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hws : ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hps : PSOk st'.data.dmem (psR m)) (hg : word st'.data.dmem (psR m) = 0) (hrsp : rspOf st'.data = B m)
    (hrbp : reg st'.data .rbp = rspOf m - 8#64) (hdf : st'.data.df = m.df)
    (hpsS : ∀ q, PsBytes st'.data.dmem (psR m) q → (st'.data.dmem.get? q).isSome ∧
      ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q)
    (hpsV : ∀ q, (StackOpenHead.MkBytes st'.data.dmem (psR m) q ∨ StackOpenHead.StBytes st'.data.dmem (psR m) q) →
      ¬InRange (psR m) 232 q)
    (hpc : ∀ q, PsCap st'.data.dmem (psR m) q → ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange (psR m) 280 q ∧
      ¬InRange (outOf m) 312 q)
    (hn4 : (psOf st'.data.dmem (psR m)).t.n ≤ 4)
    (hso : ∀ q, PsCap st'.data.dmem (psR m) q → PsBlk m q ∨ m.dmem.get? q = none)
    (hmks : MkSep st'.data.dmem (psR m)) : Body K m st' :=
  ⟨hrsp, hrbp, h.saves.keep hf hsv, h.ws.keep hf hws, hdf, (h.fr.trans hf).mono fun q hq => hq.elim id (hX q),
    fun q hq hs => hko q hq hs (h.ko q hq hs), hps, hg, hpsS, hpsV, hpc, hn4, hso, hmks⟩

omit [XHost] in
/-- `Body`'s facts on the prover state's blocks' origin and the hints, the headers and the hints kept. -/
theorem Body.soMks {K : Nat} {m : MachineData} {st : MachineState} {d' : DataMem} (h : Body K m st)
    (hh : ∀ q, InRange (at' (psR m) 232) 48 q → d'.get? q = st.data.dmem.get? q)
    (hmk : ∀ q, StackOpenHead.MkBytes d' (psR m) q ↔ StackOpenHead.MkBytes st.data.dmem (psR m) q) :
    (∀ q, PsCap d' (psR m) q → PsBlk m q ∨ m.dmem.get? q = none) ∧ MkSep d' (psR m) :=
  ⟨fun q hq => h.so q ((psCap_congr hh q).mp hq), MkSep.congr h.mks hh hmk⟩

omit [XHost] in
/-- `Body`'s facts on the prover state's blocks and count, the state's 280 bytes kept. -/
theorem Body.pc_n4 {K : Nat} {m : MachineData} {st : MachineState} {d' : DataMem} (h : Body K m st)
    (hps : ∀ q, InRange (psR m) 280 q → d'.get? q = st.data.dmem.get? q) :
    (∀ q, PsCap d' (psR m) q → ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange (psR m) 280 q ∧
      ¬InRange (outOf m) 312 q) ∧ (psOf d' (psR m)).t.n ≤ 4 :=
  ⟨fun q hq => h.pc q ((psCap_congr (hdr_of_280 hps) q).mp hq), by rw [n_congr hps]; exact h.n4⟩

/-- The stack does not wrap and is apart from the registry. -/
theorem stack_ok {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m) :
    NoWrap (Stack K m).1 (Stack K m).2 ∧ Apart (Stack K m).1 (Stack K m).2 base size := by
  have e : stack + (FR + K) + 8 = (Stack K m).2 := by simp only [Stack]; omega
  have h1 := hpre.stk.wNw
  have h2 := hpre.stk.wG
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- The registry is apart from the stack. -/
theorem stack_notBase {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {q : BitVec 64} (h : InRange (Stack K m).1 (Stack K m).2 q) : ¬InRange base size q :=
  apart_notIn (stack_ok hpre).2 (stack_ok hpre).1 base_nw h

/-- The prover state's 280 bytes are apart from the stack. -/
theorem stack_notPs {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {q : BitVec 64} (h : InRange (Stack K m).1 (Stack K m).2 q) : ¬InRange (psR m) 280 q :=
  apart_notIn hpre.psS.symm (stack_ok hpre).1 hpre.psN h

/-- **`Body` through writes within the stack** that keep data memory and avoid the saves and the fixed words. -/
theorem Body.stackOnly {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {st st' : MachineState} (h : Body K m st) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q) (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hsv : ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hws : ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hrsp : rspOf st'.data = B m) (hrbp : reg st'.data .rbp = rspOf m - 8#64) (hdf : st'.data.df = m.df) :
    Body K m st' := by
  have hps : ∀ q, InRange (psR m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => stack_notPs hpre (hX q hx) hq
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => stack_notBase hpre (hX _ hx) (inRange_add base_nw hi)
  have hag : ∀ q, PsBytes st.data.dmem (psR m) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (h.psS q hq).2.1 (hX q hx)
  have hpb : ∀ q, PsBytes st'.data.dmem (psR m) q ↔ PsBytes st.data.dmem (psR m) q :=
    ConstraintsProvePs.psBytes_congr hag
  have hmk : ∀ q, StackOpenHead.MkBytes st'.data.dmem (psR m) q ↔ StackOpenHead.MkBytes st.data.dmem (psR m) q :=
    LeafBalancePsKit.mk_congr fun q hq => hag q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq)))
  have hst : ∀ q, StackOpenHead.StBytes st'.data.dmem (psR m) q ↔ StackOpenHead.StBytes st.data.dmem (psR m) q :=
    LeafBalancePsKit.st_congr fun q hq => hag q ((LeafBalancePsKit.psBytes_split _ _ _).mpr
      (.inr (.inl (.inl hq))))
  refine Body.keep h (fun q hq => .inr (.inl (hX q hq))) hf (fun q _ _ hs => hk q hs) hsv hws ?_ ?_ hrsp hrbp hdf
    (fun q hq => ?_) (fun q hq => h.psV q (hq.elim (fun h => .inl ((hmk q).mp h)) fun h => .inr ((hst q).mp h)))
    (Body.pc_n4 h hps).1 (Body.pc_n4 h hps).2 (Body.soMks h (hdr_of_280 hps) hmk).1
    (Body.soMks h (hdr_of_280 hps) hmk).2
  · refine StackOpenHead.psOk_keep2 h.psOk (fun q hq => hps q ?_) hk fun q _ => hlv q
    exact StackOpenPs.inR_shift (o := 232) (m := 48) hq (by decide)
  · rw [← h.ground]
    exact word_congr fun i hi => hps _ (inRange_add hpre.psN (by omega))
  · have hq' := (hpb q).mp hq
    obtain ⟨h1, h2, h3⟩ := h.psS q hq'
    exact ⟨by rw [hf q fun hx => h2 (hX q hx)]; exact h1, h2, h3⟩

end

end

end X86.Pilot.LeafBalanceStepKit
