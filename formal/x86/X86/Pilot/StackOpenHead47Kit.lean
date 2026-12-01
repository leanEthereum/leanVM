module

public import X86.Pilot.StackOpenHead47Defs
public import X86.Pilot.StackOpenHeadKit3

/-!
# `stack_open::open`'s head, 47 to 142: what a walk writing the stack and the claims' block keeps

Before the grind nothing is freed, so the cuts keep `Kept` from the entry. A walk whose writes are stack bytes `Y`
(none of the caller's words) or bytes of a block fresh since the entry keeps `Body`, `Kept`, the prover state's bytes
and the registry (`body_blk`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A byte of a block fresh since the entry was not data memory at the entry. -/
theorem blk_none {m : MachineData} {d : DataMem} {p q : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d p c)
    (h : InRange p (c * 8) q) : m.dmem.get? q = none := by
  have := hb.fr (q - p).toNat h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- The caller's words are stack bytes. -/
theorem svWs_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) :
    ∀ pr ∈ svWs m, ∀ j < 8, InStk K m (B m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j) := fun pr hp j hj => by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 5368 ≤ pr.1 ∧ pr.1 ≤ 5416 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold InStk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB]
  omega

/-- A byte of the prover state's 280 is data memory at the entry. -/
theorem psByte_some {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64}
    (h : InRange (psP m) 280 q) : (m.dmem.get? q).isSome := by
  have := hpre.psM (q - psP m).toNat h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- **A walk writing stack bytes `Y` and a fresh block** keeps `Body`, `Kept` from the entry, the prover state's
bytes and the registry. -/
theorem body_blk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st st' : MachineState}
    (h : Body K m st) (hkp : Kept m.dmem st.data.dmem) {p : BitVec 64} {c : Nat}
    (hb : WdcModel.Blk m st.data.dmem p c) {Y : BitVec 64 → Prop} (hY : ∀ q, Y q → InStk K m q)
    (hf : SameOutside st.data.dmem st'.data.dmem (fun q => Y q ∨ InRange p (c * 8) q))
    (hk : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = B m) (hdf : st'.data.df = st.data.df)
    (hsv : ∀ pr ∈ svWs m, ∀ j < 8, ¬Y (B m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j)) :
    Body K m st' ∧ Kept m.dmem st'.data.dmem ∧
      (∀ q, PsBytes m.dmem (psP m) q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, live st'.data.dmem q = live st.data.dmem q) := by
  have hbn := hb.nw
  have hbg := hb.ag
  have nb : ∀ q, (m.dmem.get? q).isSome → ¬InRange p (c * 8) q := fun q hq hr => by
    rw [blk_none hb hr] at hq; exact absurd hq (by decide)
  have hl : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hx => by
    rcases hx with hx | hx
    · exact inStk_base hpre (hY _ hx) (inRange_add base_nw hi)
    · exact not_inRange_of_apart hbg.symm base_nw hbn hi hx
  refine ⟨⟨hsp, h.cf.keep hf (fun pr hp j hj hx => ?_) hdf hk, (h.fr.trans hf).mono fun q hq => ?_,
    fun q hq h1 h2 => (hl q).trans (h.lv q hq h1 h2), psOk_keep2 h.psOk (fun q hq => hf q fun hx => ?_) hk
      fun q _ => hl q, Reg0Alloc.regInv_same h.ri hl hk, h.ood.step hf fun q hq hx => ?_⟩, hkp.trans hk,
    fun q hq => hf q fun hx => ?_, hl⟩
  · rcases hx with hx | hx
    · exact hsv pr hp j hj hx
    · exact nb _ (inStk_some hpre (svWs_stk hpre pr hp j hj)) hx
  · rcases hq with hq | hq | hq
    · exact hq
    · exact inStk_wr hpre (hY _ hq)
    · exact .inr (.inr (.inr (.inl (blk_none hb hq))))
  · have hq' := inR_shift (o := 232) (n := 280) hq (by decide)
    rcases hx with hx | hx
    · exact inStk_ps hpre (hY _ hx) hq'
    · exact nb _ (psByte_some hpre hq') hx
  · obtain ⟨n1, -, n3, -, -⟩ := ood_not hpre h.ood hq
    rcases hx with hx | hx
    · exact n1 (inStk_stack hpre (hY _ hx))
    · rw [h.ood q hq, blk_none hb hx] at n3; exact absurd n3 (by decide)
  · obtain ⟨hs, hnS, -⟩ := hpre.psR q hq
    rcases hx with hx | hx
    · exact hnS (inStk_stack hpre (hY _ hx))
    · exact nb _ hs hx

omit [XHostV] in
/-- A block's word through writes that miss the block. -/
theorem blk_wordX {m : MachineData} {d d' : DataMem} {p : BitVec 64} {c : Nat} (hb : WdcModel.Blk m d p c)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, InRange p (c * 8) q → ¬X q) {o : Nat}
    (ho : o + 8 ≤ c * 8) : word d' (at' p o) = word d (at' p o) := by
  refine hf.word fun i hi => ?_
  rw [at', BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hX _ (inRange_add hb.nw (by omega))

omit [XHostV] [AllocModel] in
/-- `CfgMiss` through a step keeping the config's frame words. -/
theorem CfgMiss.congr {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : CfgMiss m d p n)
    (hw : ∀ o ∈ [952, 880, 944, 280], word d' (at' (B m) o) = word d (at' (B m) o)) : CfgMiss m d' p n := by
  intro q hq
  rw [hw 952 (by simp), hw 880 (by simp), hw 944 (by simp), hw 280 (by simp)]
  exact h q hq

/-- **The config through a step** whose writes miss its blocks, its frame words kept. -/
theorem CfgF.keepX {m : MachineData} {d d' : DataMem} (h : CfgF m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hk : Kept d d') (hl : ∀ q, live d' q = live d q)
    (hX : ∀ q, X q → ¬InRange (word d (at' (B m) 880)) ((word d (at' (B m) 952)).toNat * 8) q ∧
      ¬InRange (word d (at' (B m) 280)) ((word d (at' (B m) 944)).toNat * 8) q)
    (hw : ∀ o ∈ [952, 880, 960, 944, 280, 288, 968, 976], word d' (at' (B m) o) = word d (at' (B m) o)) :
    CfgF m d' := by
  have hr0 := h.rCap
  have hf0 := h.fCap
  have e1 := hw 952 (by simp)
  have e2 := hw 880 (by simp)
  have e3 := hw 960 (by simp)
  have e4 := hw 944 (by simp)
  have e5 := hw 280 (by simp)
  have e6 := hw 288 (by simp)
  have e7 := hw 968 (by simp)
  have e8 := hw 976 (by simp)
  refine ⟨by rw [e3]; exact h.rLen, by rw [e1]; exact h.rCap,
    by rw [e2, e1]; exact blk_keep h.rBlk hk (hl _), fun i hi => ?_,
    by rw [e6]; exact h.fLen, by rw [e4]; exact h.fCap,
    by rw [e5, e4]; exact blk_keep h.fBlk hk (hl _), fun i hi => ?_,
    by rw [e7]; exact h.qPtr, by rw [e8]; exact h.qLen⟩
  · rw [e2, blk_wordX h.rBlk hf (fun q hq hx => (hX q hx).1 hq) (by omega)]; exact h.rVal i hi
  · rw [e5, blk_wordX h.fBlk hf (fun q hq hx => (hX q hx).2 hq) (by omega)]; exact h.fVal i hi

/-- A stack byte misses the config's blocks. -/
theorem cfgMiss_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d : DataMem} (h : CfgF m d)
    {q : BitVec 64} (hq : InStk K m q) :
    ¬InRange (word d (at' (B m) 880)) ((word d (at' (B m) 952)).toNat * 8) q ∧
      ¬InRange (word d (at' (B m) 280)) ((word d (at' (B m) 944)).toNat * 8) q := by
  have hs := inStk_some hpre hq
  exact ⟨fun hr => by rw [blk_none h.rBlk hr] at hs; exact absurd hs (by decide),
    fun hr => by rw [blk_none h.fBlk hr] at hs; exact absurd hs (by decide)⟩

end

end

end X86.Pilot.StackOpenHead
