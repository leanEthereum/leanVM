module

public import X86.Pilot.StackOpenHeadKit
public import X86.Pilot.WdcKit

/-!
# `stack_open::open`'s head: frames from region 0, and what a step's writes keep

The walks' region 0 starts at `G m`, 32 bytes below `B m`: a table of frame words at `B m` is one at `G m` shifted
(`wordsAt_shift`, `cf_toG`, `cf_ofG`). A step whose writes are each in the stack, the registry or not data memory before
(`Cls`) keeps every block fresh since the entry (`Wb`: `blk_keep`, `blk_word`), the bytes of the prover state `Pre`
reads (`ps_cls`) and `Body.fr` (`cls_wr`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs

@[expose] public section

/-! ## Frame words from region 0 -/

/-- A table's offsets moved up by `c`. -/
def shiftWs (c : Nat) (ws : List (Nat × BitVec 64)) : List (Nat × BitVec 64) := ws.map fun p => (p.1 + c, p.2)

theorem wordsAt_shift {d : DataMem} {a : BitVec 64} {c : Nat} {ws : List (Nat × BitVec 64)} :
    WordsAt d (a + BitVec.ofNat 64 c) ws ↔ WordsAt d a (shiftWs c ws) := by
  constructor
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := h q hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] at this
    exact this
  · intro h q hq
    have := h (q.1 + c, q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    exact this

section
variable [XHostV] [AllocModel]

theorem bG {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) : B m = G m + BitVec.ofNat 64 32 := by
  have := aG hpre 0
  rw [at', Nat.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact this

theorem cf_toG {C : Callees} {K : Nat} {m m0 d : MachineData} (hpre : Pre C K m) {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 (B m) ws d) : CallFrame m0 (G m) (shiftWs 32 ws) d :=
  ⟨wordsAt_shift.mp (by rw [← bG hpre]; exact h.words), h.df, h.kept⟩

theorem cf_ofG {C : Callees} {K : Nat} {m m0 d : MachineData} (hpre : Pre C K m) {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 (G m) (shiftWs 32 ws) d) : CallFrame m0 (B m) ws d :=
  ⟨by rw [bG hpre]; exact wordsAt_shift.mpr h.words, h.df, h.kept⟩

theorem ws_toG {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d : DataMem}
    {ws : List (Nat × BitVec 64)} (h : WordsAt d (B m) ws) : WordsAt d (G m) (shiftWs 32 ws) :=
  wordsAt_shift.mp (by rw [← bG hpre]; exact h)

theorem ws_ofG {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d : DataMem}
    {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) (shiftWs 32 ws)) : WordsAt d (B m) ws := by
  rw [bG hpre]; exact wordsAt_shift.mpr h

omit [XHostV] [AllocModel] in
/-- Memories that agree everywhere are equal. -/
theorem dmem_ext {d d' : DataMem} (h : ∀ q, d'.get? q = d.get? q) : d' = d :=
  Std.ExtHashMap.ext_getElem? fun q => by simpa only [Std.ExtHashMap.get?_eq_getElem?] using h q

omit [XHostV] in
/-- `Body` through a step that changes no memory, RSP or DF. -/
theorem Body.of_mem {K : Nat} {m : MachineData} {st st' : MachineState} (h : Body K m st)
    (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = rspOf st.data) (hdf : st'.data.df = st.data.df) :
    Body K m st' :=
  ⟨hsp.trans h.rsp, ⟨by rw [hd]; exact h.cf.words, hdf.trans h.cf.df, by rw [hd]; exact h.cf.kept⟩,
    by rw [hd]; exact h.fr, by rw [hd]; exact h.lv, by rw [hd]; exact h.psOk, by rw [hd]; exact h.ri,
    by rw [hd]; exact h.ood⟩

omit [XHostV] in
/-- The cut's frame over the entry, while nothing is freed. -/
theorem _root_.X86.Pilot.StackOpenCuts.Body.cfm {K : Nat} {m : MachineData} {st : MachineState} (h : Body K m st)
    (hk : Kept m.dmem st.data.dmem) :
    CallFrame m (B m) (svWs m) st.data := h.cf.ofE hk

/-- **A part of the stack** in the erased entry. -/
theorem stackPartE {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 5464 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped (mE m).dmem b n ∧ NoWrap b n ∧ Apart b n base size := by
  obtain ⟨hm, hn, ha⟩ := stackPart hpre h1 h2
  refine ⟨mapped_mE hm fun i hi hx => ?_, hn, ha⟩
  have := hpre.stkX _ (stack_in hpre h1 h2 (inRange_add hn hi))
  exact hx.elim this.1 this.2

/-- The prover state's bytes in the erased entry. -/
theorem psME {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) : Mapped (mE m).dmem (psP m) 280 :=
  mapped_mE hpre.psM fun i hi hx => by
    have := hpre.psX _ (inRange_add hpre.psN hi)
    exact hx.elim this.1 this.2

/-! ## What a step's writes keep -/

/-- **A byte a step may write**: in the stack, in the registry, or not data memory before the step (a fresh block). -/
def Cls (K : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ d.get? q = none

/-- The stack is data memory at the entry. -/
theorem stack_some {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64}
    (h : InRange (Stack K m).1 (Stack K m).2 q) : (m.dmem.get? q).isSome := by
  have hs := hpre.stk
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  have hm := hs.wMap
  have hn := hs.wNw
  have e : (Stack K m).1 = W (FR + 48 + K) m := rfl
  have e2 : (Stack K m).2 = stack + (FR + 48 + K) + 8 := by unfold Stack; omega
  rw [e, e2] at h
  have := hm ((q - W (FR + 48 + K) m).toNat) h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [XHostV] in
/-- `Body.fr`'s frame from a step's. -/
theorem cls_wr {K : Nat} {m : MachineData} {d : DataMem} (hk : Kept m.dmem d) {q : BitVec 64} (h : Cls K m d q) :
    Wr K m q := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (WdcKit.none_of_kept hk h))))

omit [XHostV] in
/-- `Body.fr`'s frame from a step's, over the erased entry. -/
theorem cls_wrE {K : Nat} {m : MachineData} {d : DataMem} (hk : Kept (mE m).dmem d) {q : BitVec 64}
    (h : Cls K m d q) : Wr K m q := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · rcases none_mE hk h with h | h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))

/-- **A byte a step may write, for the blocks fresh since the entry**: in the registry, not data memory before the
step, or data memory at the entry (the stack, the prover state). -/
def Wb (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange base size q ∨ d.get? q = none ∨ (m.dmem.get? q).isSome

theorem cls_wb {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d : DataMem} {q : BitVec 64}
    (h : Cls K m d q) : Wb m d q := by
  rcases h with h | h | h
  · exact .inr (.inr (stack_some hpre h))
  · exact .inl h
  · exact .inr (.inl h)

omit [XHostV] in
/-- **A block fresh since the entry** keeps its words through a step. -/
theorem blk_word {m : MachineData} {d d' : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d p c)
    (hf : SameOutside d d' (Wb m d)) {o : Nat} (ho : o + 8 ≤ c * 8) : word d' (at' p o) = word d (at' p o) := by
  refine hf.word fun i hi => ?_
  rw [at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 := hb.fr (o + i) (by omega)
  have h1 := hb.map (o + i) (by omega)
  rintro (h | h | h)
  · exact not_inRange_of_apart hb.ag hb.nw base_nw (by omega) h
  · rw [h] at h1; exact absurd h1 (by decide)
  · rw [h0] at h; exact absurd h (by decide)

omit [XHostV] in
/-- **A block fresh since the entry** stays one through a step that keeps data memory and its registry entry. -/
theorem blk_keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d p c)
    (hk : Kept d d') (hl : live d' p = live d p) : WdcModel.Blk m d' p c :=
  ⟨hb.nz, hl.trans hb.live, hb.map.of_kept hk, hb.nw, hb.ag, hb.fr⟩

omit [XHostV] in
/-- A block's first byte is not a fresh block's. -/
theorem blk_ne {m : MachineData} {d d1 : DataMem} {p p' : BitVec 64} {c n : Nat} (hb : WdcModel.Blk m d p c)
    (hc : 0 < c) (hF : Fresh d d1 p' n) (hn : 0 < n) : p ≠ p' := by
  rintro rfl
  have h1 := hb.map 0 (by omega)
  have h2 := hF.2.1 0 hn
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- **The bytes of the prover state `Pre` reads** are not written by a step that keeps them as at the entry. -/
theorem ps_cls {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d : DataMem}
    (hps : ∀ q, PsBytes m.dmem (psP m) q → d.get? q = m.dmem.get? q) {q : BitVec 64}
    (hq : PsBytes m.dmem (psP m) q) : ¬Cls K m d q := by
  obtain ⟨hs, hnS, hnG⟩ := hpre.psR q hq
  rintro (h | h | h)
  · exact hnS h
  · exact hnG h
  · rw [hps q hq] at h; rw [h] at hs; exact absurd hs (by decide)


omit [XHostV] in
/-- A byte of a fresh block was not data memory. -/
theorem fresh_none {d d' : DataMem} {p q : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (h : InRange p n q) :
    d.get? q = none := by
  have := hF.2.1 (q - p).toNat h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [XHostV] in
/-- A block's first byte is data memory. -/
theorem blk0 {m : MachineData} {d : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d p c) (hc : 0 < c) :
    (d.get? p).isSome := by
  have := hb.map 0 (by omega)
  rwa [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at this

/-- **The config through a step** whose writes are `Wb`, its words moved. -/
theorem CfgAt.move {m : MachineData} {d d' : DataMem}
    {rc rp rl fc fp fl qp ql rc' rp' rl' fc' fp' fl' qp' ql' : BitVec 64} (h : CfgAt m d rc rp rl fc fp fl qp ql)
    (hf : SameOutside d d' (Wb m d)) (hk : Kept d d') (hl : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (e1 : word d' rc' = word d rc) (e2 : word d' rp' = word d rp) (e3 : word d' rl' = word d rl)
    (e4 : word d' fc' = word d fc) (e5 : word d' fp' = word d fp) (e6 : word d' fl' = word d fl)
    (e7 : word d' qp' = word d qp) (e8 : word d' ql' = word d ql) : CfgAt m d' rc' rp' rl' fc' fp' fl' qp' ql' := by
  have hr0 := h.rCap
  have hf0 := h.fCap
  refine ⟨by rw [e3]; exact h.rLen, by rw [e1]; exact h.rCap,
    by rw [e2, e1]; exact blk_keep h.rBlk hk (hl _ (blk0 h.rBlk (by omega))), fun i hi => ?_,
    by rw [e6]; exact h.fLen, by rw [e4]; exact h.fCap,
    by rw [e5, e4]; exact blk_keep h.fBlk hk (hl _ (blk0 h.fBlk (by omega))), fun i hi => ?_,
    by rw [e7]; exact h.qPtr, by rw [e8]; exact h.qLen⟩
  · rw [e2, blk_word h.rBlk hf (by omega)]; exact h.rVal i hi
  · rw [e5, blk_word h.fBlk hf (by omega)]; exact h.fVal i hi

end

end

end X86.Pilot.StackOpenHead
