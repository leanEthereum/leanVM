module

public import X86.Pilot.Prove2Kit
public import X86.Pilot.StackOpenHeadPs2
public import X86.Pilot.StackOpenHeadKit3
public import X86.Pilot.ConstraintsProvePs

/-!
# `StableProver::prove`: what a body step keeps

The frame as numbers (`inF`, `inS`, `inLo`: a frame part, the stack, the stack below the body's RSP); an object
(`ObjAt`) and the transcript's vectors (`PsHeap`) through a change that misses the bytes they read (`ObjAt.keep`,
`psHeap_keep`); the walks' environment over region 0 and its match at a cut with RSP at `B m` and the prover state's
address in RBX (`envB`, `envB_wf`, `envB_match`).
-/

namespace X86.Pilot.Prove2BodyKit

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.Prove2Model X86.Pilot.Prove2Defs X86.Pilot.Prove2Cuts X86.Pilot.Prove2Kit
open X86.Pilot.StackOpenDefs (at' psOf PSOk)
open X86.Pilot.StackOpenHead (StBytes MkBytes)
open X86.Pilot.StackOpenPs (hdr_in)
open X86.Pilot.ConstraintsProvePs (at_at')

@[expose] public section

/-! ## The transcript's vectors' bytes read only themselves -/

/-- The stream's bytes, the memories agreeing on them. -/
theorem st_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, StBytes d p q → d'.get? q = d.get? q) (q : BitVec 64) :
    StBytes d' p q ↔ StBytes d p q := by
  have h24 : ∀ q, InRange (at' p 232) 24 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨sp, sl⟩ := hdr_in (a := at' p 232) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at sp sl
  unfold StBytes
  simp only [at'] at *
  rw [sp, sl]

/-- The hints' bytes, the memories agreeing on them. -/
theorem mk_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, MkBytes d p q → d'.get? q = d.get? q) (q : BitVec 64) :
    MkBytes d' p q ↔ MkBytes d p q := by
  have h24 : ∀ q, InRange (at' p 256) 24 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨mp, ml⟩ := hdr_in (a := at' p 256) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at mp ml
  have hv : ∀ q, InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inl hq))
  unfold MkBytes
  simp only []
  rw [mp, ml]
  refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_))
  obtain ⟨vp, vl⟩ := hdr_in (o := 24 * i) (by have hi' : i < lenAt d (at' p 256) := hi; omega) hv
  rw [vp, vl]
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
  have ha : ∀ q, InRange (ptrAt d (at' (ptrAt d (at' p 256)) (24 * i)))
      (56 * lenAt d (at' (ptrAt d (at' p 256)) (24 * i))) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr ⟨i, hi, .inl hq⟩))
  obtain ⟨ap, al⟩ := hdr_in (o := 56 * j) (by omega) ha
  obtain ⟨bp, bl⟩ := hdr_in (o := 56 * j + 24) (by omega) ha
  rw [at_at', ap, al, bp, bl]

section
variable [XHostV] [AllocModel]

/-! ## The frame as numbers -/

theorem bLo {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K) :
    stack + K ≤ (B m).toNat ∧ (B m).toNat + 2448 ≤ 2 ^ 64 := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre hK
  omega

/-- **A part of the frame** (below the return address's end). -/
theorem inF {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K) {o n : Nat}
    (h : o + n ≤ 2448) (h0 : 0 < n) {q : BitVec 64} :
    InRange (at' (B m) o) n q ↔ (B m).toNat + o ≤ q.toNat ∧ q.toNat < (B m).toNat + o + n := by
  obtain ⟨h1, h2⟩ := bLo hpre hK
  have e : (at' (B m) o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; omega), e]

/-- **The stack**: from `stack + K` bytes below the body's RSP to the return address's end. -/
theorem inS {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K) {q : BitVec 64} :
    InRange (Stack K m).1 (Stack K m).2 q ↔ (B m).toNat - (stack + K) ≤ q.toNat ∧ q.toNat < (B m).toNat + 2448 := by
  obtain ⟨hB, -, hS1, hS2, h0, h8⟩ := geo hpre hK
  rw [inRange_iff (by rw [hS1, hS2]; omega), hS1, hS2]
  omega

/-- **The stack below the body's RSP.** -/
theorem inLo {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {q : BitVec 64} :
    InRange (Stack K m).1 (stack + K) q ↔ (B m).toNat - (stack + K) ≤ q.toNat ∧ q.toNat < (B m).toNat := by
  obtain ⟨hB, -, hS1, hS2, h0, h8⟩ := geo hpre hK
  rw [inRange_iff (by rw [hS1]; omega), hS1]
  omega

/-- Region 0's offsets as numbers. -/
theorem gNat {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K) {o : Nat}
    (h : o < 2464) : (G m + BitVec.ofNat 64 o).toNat = (B m).toNat - 16 + o := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre hK
  rw [toNat_add_ofNat _ _ (by omega), hG]
  omega

/-- **A part of the stack**, mapped in a memory that kept the entry's. -/
theorem stkPart {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat} (h1 : (B m).toNat - (stack + K) ≤ b.toNat)
    (h2 : b.toNat + n ≤ (B m).toNat + 2448) : Mapped d b n ∧ NoWrap b n ∧ Apart b n base size := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre hK
  obtain ⟨hm, hn, hg⟩ := stackPart hpre (b := b) (n := n) (by omega) (by omega)
  exact ⟨hm.of_kept hk, hn, hg⟩

/-- The registry misses the stack. -/
theorem stk_reg {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K) :
    ∀ i < size, ¬InRange (Stack K m).1 (Stack K m).2 (base + BitVec.ofNat 64 i) := by
  obtain ⟨hB, -, hS1, hS2, h0, h8⟩ := geo hpre hK
  have g : Apart base size (Stack K m).1 (Stack K m).2 := by
    have := hpre.stk.wG
    have e1 : (Stack K m).1 = W (FR + K) m := rfl
    unfold Apart at this ⊢
    rw [hS2, e1]
    unfold FR at this ⊢
    omega
  intro i hi
  exact not_inRange_of_apart g base_nw (by unfold NoWrap; rw [hS1, hS2]; omega) hi

/-- **The caller's words** miss a change below frame offset 2392. -/
theorem sv_out {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {X : BitVec 64 → Prop} (hX : ∀ q, X q → q.toNat < (B m).toNat + 2392) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨h1, h2⟩ := bLo hpre hK
  intro p hp j hj hx
  have h := hX _ hx
  obtain ⟨o1, o2⟩ : 2392 ≤ p.1 ∧ p.1 ≤ 2440 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

omit [XHostV] in
/-- A byte of a fresh block was not data memory. -/
theorem fresh_none {d d' : DataMem} {p : BitVec 64} {n : Nat} (hF : Fresh d d' p n) {q : BitVec 64}
    (h : InRange p n q) : d.get? q = none := by
  have := hF.2.1 (q - p).toNat h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [XHostV] [AllocModel] in
/-- Not data memory after a change that kept the data memory: not before either. -/
theorem none_back {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  rcases hq : d.get? q with _ | x
  · rfl
  · have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

/-- **A byte of the stack**: data memory in a memory that kept the entry's, off the registry. -/
theorem stk_byte {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {d : DataMem} (hk : Kept m.dmem d) {q : BitVec 64} (h1 : (B m).toNat - (stack + K) ≤ q.toNat)
    (h2 : q.toNat < (B m).toNat + 2448) : (d.get? q).isSome ∧ ¬InRange base size q := by
  obtain ⟨hM, -, hA⟩ := stkPart hpre hK hk (b := q) (n := 1) h1 (by omega)
  refine ⟨by have := hM 0 (by decide); rwa [add_ofNat_zero] at this, fun hq => ?_⟩
  unfold Apart at hA
  rw [inRange_iff base_nw] at hq
  omega

/-- **The caller's words** miss a change below frame offset 2392, to bytes not data memory and to the registry. -/
theorem sv_out2 {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {d : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → q.toNat < (B m).toNat + 2392 ∨ d.get? q = none ∨ InRange base size q) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨h1, h2⟩ := bLo hpre hK
  intro p hp j hj hx
  obtain ⟨o1, o2⟩ : 2392 ≤ p.1 ∧ p.1 ≤ 2440 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  obtain ⟨hd, hr⟩ := stk_byte hpre hK hk (q := B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) (by omega)
    (by omega)
  rcases hX _ hx with h | h | h
  · omega
  · rw [h] at hd; exact absurd hd (by decide)
  · exact hr h

/-- An image table apart from a part of the stack. -/
theorem tbl_apart {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {a : BitVec 64} {n : Nat} (hT : TblOk K m a n) {b : BitVec 64} {n' : Nat}
    (h1 : (B m).toNat - (stack + K) ≤ b.toNat) (h2 : b.toNat + n' ≤ (B m).toNat + 2448) : Apart a n b n' := by
  obtain ⟨hB, -, hS1, hS2, h0, h8⟩ := geo hpre hK
  have g := hT.2.1
  unfold Apart at g ⊢
  rw [hS1, hS2] at g
  omega

/-- **An image table's bytes at a later point**: as at the entry, the change since missing the result, the registry
and bytes not data memory at the entry, and the rest in the stack. -/
theorem tbl_keep {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {a : BitVec 64} {n : Nat} (hT : TblOk K m a n) (hM : Mapped m.dmem a n) {d : DataMem} {Y : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d fun q => Wr K m q ∨ Y q)
    (hY : ∀ q, Y q → (B m).toNat - (stack + K) ≤ q.toNat ∧ q.toNat < (B m).toNat + 2448) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) := by
  obtain ⟨tN, tS, tG, tO⟩ := hT
  intro i hi
  refine hf _ fun hw => ?_
  have hS : ¬InRange (Stack K m).1 (Stack K m).2 (a + BitVec.ofNat 64 i) := not_inRange_of_apart tS tN
    (by obtain ⟨hB, -, hS1, hS2, h0, h8⟩ := geo hpre hK; unfold NoWrap; rw [hS1, hS2]; omega) hi
  rcases hw with (hw | hw | hw | hw) | hw
  · exact not_inRange_of_apart tO tN hpre.oN hi hw
  · exact hS hw
  · exact not_inRange_of_apart tG tN base_nw hi hw
  · have := hM i hi
    rw [hw] at this
    exact absurd this (by decide)
  · exact hS ((inS hpre hK).mpr (hY _ hw))

/-! ## Objects and the transcript through a change -/

omit [XHostV] in
/-- **An object through a change** that writes only bytes that were not data memory, the registry, and the stack
outside its slot, keeping the data memory and the registry's entries at it. -/
theorem ObjAt.keep {α : Type} {ob : Obj α} {K : Nat} {m : MachineData} {d d' : DataMem} {o n : Nat} {x : α}
    (h : ObjAt K m ob d o n x) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → d.get? q = none ∨ InRange base size q ∨
      (InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange (at' (B m) o) n q))
    (hk : Kept d d') (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) : ObjAt K m ob d' o n x := by
  have hu : ∀ q, ob.foot d (at' (B m) o) x q → d'.get? q = d.get? q := fun q hq => hf q fun hx => by
    obtain ⟨h1, h2, h3⟩ := h.foot q hq
    rcases hX q hx with h4 | h4 | ⟨h4, h5⟩
    · rw [h4] at h1; exact absurd h1 (by decide)
    · exact h2 h4
    · exact h3.elim h5 fun h6 => h6 h4
  obtain ⟨ha, hiff⟩ := ob.congr h.at_ hu hk hl
  refine ⟨ha, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.foot q ((hiff q).mp hq)
  exact ⟨hk q h1, h2, h3⟩

/-- **An object a callee returned into its slot**: its footprint in the slot or in bytes that were not data memory at
the callee's entry `d1` (a memory that kept the entry's), data memory now, off the registry. -/
theorem ObjAt.ofFresh {C : Callees} {R' : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    {α : Type} {ob : Obj α} {d1 d : DataMem} {o n : Nat} {x : α} (hk : Kept m.dmem d1)
    (ha : ob.at_ d (at' (B m) o) x)
    (hf : ∀ q, ob.foot d (at' (B m) o) x q → (d.get? q).isSome ∧ ¬InRange base size q ∧
      (InRange (at' (B m) o) n q ∨ d1.get? q = none)) : ObjAt K m ob d o n x := by
  refine ⟨ha, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hf q hq
  refine ⟨h1, h2, h3.imp_right fun h4 hS => ?_⟩
  obtain ⟨hB, -, hS1, hS2, h0, h8⟩ := geo hpre hK
  rw [inS hpre hK] at hS
  obtain ⟨hd, -⟩ := stk_byte hpre hK hk (q := q) (by omega) (by omega)
  rw [h4] at hd
  exact absurd hd (by decide)

omit [XHostV] in
/-- **The transcript's vectors through a change** that writes only bytes that were not data memory, the registry, the
prover state's first 232 bytes and the stack outside its vectors' headers: kept, the stream and the hints the same. -/
theorem psHeap_keep {K : Nat} {m : MachineData} {d d' : DataMem} {p : BitVec 64} (h : PsHeap K m d p)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → d.get? q = none ∨ InRange base size q ∨ InRange p 232 q ∨
      (InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange (at' p 232) 48 q))
    (hp1 : ∀ q, InRange p 232 q → ¬InRange (at' p 232) 48 q)
    (hp2 : ∀ q, InRange p 232 q → InRange (Stack K m).1 (Stack K m).2 q) (hk : Kept d d') :
    PsHeap K m d' p ∧ (psOf d' p).stream = (psOf d p).stream ∧ (psOf d' p).merkle = (psOf d p).merkle := by
  have hu : ∀ q, (StBytes d p q ∨ MkBytes d p q) → d'.get? q = d.get? q := fun q hq => hf q fun hx => by
    obtain ⟨h1, h2, h3⟩ := h q hq
    rcases hX q hx with h4 | h4 | h4 | ⟨h4, h5⟩
    · rw [h4] at h1; exact absurd h1 (by decide)
    · exact h2 h4
    · exact h3.elim (hp1 q h4) fun h6 => h6 (hp2 q h4)
    · exact h3.elim h5 fun h6 => h6 h4
  have hs := st_congr fun q hq => hu q (.inl hq)
  have hm := mk_congr fun q hq => hu q (.inr hq)
  refine ⟨fun q hq => ?_, StackOpenHead.stream_congr fun q hq => hu q (.inl hq),
    StackOpenHead.merkle_congr fun q hq => hu q (.inr hq)⟩
  obtain ⟨h1, h2, h3⟩ := h q (hq.elim (fun h => .inl ((hs q).mp h)) fun h => .inr ((hm q).mp h))
  exact ⟨hk q h1, h2, h3⟩

/-! ## The walks' environment -/

/-- The walks' environment at a cut: region 0 the stack from `G m`. -/
def envB (m d : MachineData) (r : BitVec 64) : Env := Env.ofMachine d [(G m, 2464)] (fun _ => 0) r

/-- A cut's walk state: RSP at the body's, the prover state's address in RBX. -/
def SB : SState := (init [2464] [(.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4

theorem envB_wf {C : Callees} {R' : Rep C} {K : Nat} {m d : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    (hk : Kept m.dmem d.dmem) (r : BitVec 64) : (envB m d r).WF := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre hK
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 2464) (by omega) (by omega)
  have gM' := gM.of_kept hk
  unfold envB
  env_with [⟨gM', gN⟩] [hG, h0, h8, hK]

theorem envB_match {C : Callees} {R' : Rep C} {K : Nat} {m d : MachineData} (hpre : Pre C R' K m) (hK : 16 ≤ K)
    (hsp : rspOf d = B m) (hbx : reg d .rbx = at' (B m) 1536) (r : BitVec 64) : Match (envB m d r) SB d := by
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre hK
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hrsp : d.regs.get64 .rsp = G m + BitVec.ofNat 64 16 := by
    have := aG hpre hK 0
    simp only [at', add_ofNat_zero] at this
    exact hsp.trans this
  have hrbx : d.regs.get64 .rbx = G m + BitVec.ofNat 64 1552 := hbx.trans (aG hpre hK 1536)
  unfold envB
  match_with using [SB] [hrsp, hrbx] [hG, hal, h0, h8, hGa]

end

end

end X86.Pilot.Prove2BodyKit
