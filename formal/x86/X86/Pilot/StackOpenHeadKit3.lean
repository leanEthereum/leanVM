module

public import X86.Pilot.StackOpenHeadPs2
public import X86.Pilot.Reg0Inv

/-!
# `stack_open::open`'s head: the prover state's vectors by their headers, challenges in the frame

`psOk_keep2`: the prover state's vectors well formed through a change keeping their headers (bytes 232 to 280), data
memory and the registry's entries at data bytes, as `sample` and `grind` do while writing the first 232 bytes.
`esAt_succ`, `esAt_congr`: a run of `E` values in memory, one more, or through a change keeping its words.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs

@[expose] public section

section
variable [AllocModel]

/-- A vector through a change keeping its header's 24 bytes, data memory and the registry at data bytes. -/
theorem vecAt_keep24 {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (he : 0 < e)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q) (hk : Kept d d')
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) : VecAt d' v e := by
  obtain ⟨hp, hlen⟩ := hdr_in (a := v) (o := 0) (by decide) h24
  have hw := word_in (a := v) (o := 0) (by decide) h24
  rw [show at' v 0 = v from BitVec.add_zero _] at hp hlen hw
  refine vecAt_keep h hw hp hlen (fun h0 => ?_) hk
  obtain ⟨-, -, o3, -, -, -⟩ := h.own h0
  have := o3 0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) he)
  rw [show ptrAt d v + BitVec.ofNat 64 0 = ptrAt d v from BitVec.add_zero _] at this
  exact hl _ this

/-- **The prover state's vectors** through a change keeping their headers. -/
theorem psOk_keep2 {d d' : DataMem} {p : BitVec 64} (h : PSOk d p)
    (h48 : ∀ q, InRange (at' p 232) 48 q → d'.get? q = d.get? q) (hk : Kept d d')
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) : PSOk d' p := by
  have h1 : ∀ q, InRange (at' p 232) 24 q → d'.get? q = d.get? q := fun q hq =>
    h48 q (inR_shift (o := 0) (m := 24) (by rwa [show at' p 232 + BitVec.ofNat 64 0 = at' p 232 from
      BitVec.add_zero _]) (by decide))
  have h2 : ∀ q, InRange (at' p 256) 24 q → d'.get? q = d.get? q := fun q hq =>
    h48 q (inR_shift (o := 24) (m := 24) (by rwa [show at' p 232 + BitVec.ofNat 64 24 = at' p 256 by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]) (by decide))
  exact ⟨vecAt_keep24 h.stream (by decide) h1 hk hl, vecAt_keep24 h.merkle (by decide) h2 hk hl⟩
end

/-- One more `E` value. -/
theorem esAt_succ (d : DataMem) (p : BitVec 64) (n : Nat) : esAt d p (n + 1) = esAt d p n ++ [eAt d p n] := by
  simp only [esAt, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- `E` values through a change keeping their words. -/
theorem esAt_congr {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ o, o + 8 ≤ 16 * n → word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o)) :
    esAt d' p n = esAt d p n := by
  unfold esAt
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  unfold eAt
  rw [h (16 * j + 8) (by omega), h (16 * j) (by omega)]

/-- `E` values moved: their words at `p'` in `d'` those at `p` in `d`. -/
theorem esAt_move {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ o, o + 8 ≤ 16 * n → word d' (p' + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o)) :
    esAt d' p' n = esAt d p n := by
  unfold esAt
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  unfold eAt
  rw [h (16 * j + 8) (by omega), h (16 * j) (by omega)]

/-! ## Frames in the stack, as numbers -/

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **The claims' `Vec`** through a step whose writes are `Wb`, its three frame words kept. -/
theorem ClV.keep {m : MachineData} {d d' : DataMem} (h : ClV m d) (hf : SameOutside d d' (Wb m d)) (hk : Kept d d')
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (e1 : word d' (at' (B m) 296) = word d (at' (B m) 296)) (e2 : word d' (at' (B m) 936) = word d (at' (B m) 936))
    (e3 : word d' (at' (B m) 168) = word d (at' (B m) 168)) : ClV m d' := by
  refine ⟨by rw [e1]; exact blk_keep h.blk hk (hl _ (blk0 h.blk (by omega))), by rw [e2]; exact h.cap,
    by rw [e3]; exact h.len, fun j hj => ?_, ?_⟩
  · rw [e1, blk_word h.blk hf (by omega)]; exact h.el j hj
  · rw [e1, blk_word h.blk hf (by omega)]; exact h.ood

/-- A byte of the precondition's stack, as numbers. -/
def InStk (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  (rspOf m).toNat - (stack + 5464 + K) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8

theorem inStk_stack {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64} (h : InStk K m q) :
    InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨h1, h2⟩ := h
  rw [inRange_iff (by rw [hS1, hS2]; omega), hS1, hS2]
  omega

theorem inStk_of {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64}
    (h : InRange (Stack K m).1 (Stack K m).2 q) : InStk K m q := by
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  rw [inRange_iff (by rw [hS1, hS2]; omega), hS1, hS2] at h
  exact ⟨by omega, by omega⟩

theorem inStk_base {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64} (h : InStk K m q) :
    ¬InRange base size q := by
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  have gS := hpre.stk.wG
  have bN := (base_nw : NoWrap base size)
  unfold NoWrap at bN
  have e1 : (W (FR + 48 + K) m).toNat = (rspOf m).toNat - (stack + 5464 + K) := hS1
  unfold Apart at gS
  rw [e1] at gS
  unfold FR at gS
  obtain ⟨h1, h2⟩ := h
  intro hb
  rw [inRange_iff bN] at hb
  omega

theorem inStk_ps {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64} (h : InStk K m q) :
    ¬InRange (psP m) 280 q := by
  have hpS := hpre.psS
  have hpN := hpre.psN
  obtain ⟨-, -, hS1, hS2, h0, h8⟩ := geo hpre
  unfold Apart at hpS
  unfold NoWrap at hpN
  rw [hS1, hS2] at hpS
  obtain ⟨h1, h2⟩ := h
  rw [inRange_iff hpN]
  omega

theorem inStk_some {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64} (h : InStk K m q) :
    (m.dmem.get? q).isSome := stack_some hpre (inStk_stack hpre h)

theorem inStk_wr {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {q : BitVec 64} (h : InStk K m q) :
    Wr K m q := .inr (.inl (inStk_stack hpre h))

theorem inStk_wb {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d : DataMem} {q : BitVec 64}
    (h : InStk K m q) : Wb m d q := .inr (.inr (inStk_some hpre h))

/-- The registry through a step writing only the stack. -/
theorem live_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d d' : DataMem}
    (hf : SameOutside d d' (InStk K m)) : ∀ q, live d' q = live d q :=
  live_eq hf fun _ hi h => inStk_base hpre h (inRange_add base_nw hi)

/-- The prover state's vectors through a step writing only the stack. -/
theorem psOk_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {d d' : DataMem}
    (hf : SameOutside d d' (InStk K m)) (hk : Kept d d') (h : PSOk d (psP m)) : PSOk d' (psP m) :=
  psOk_keep2 h (fun q hq => hf q fun hs => inStk_ps hpre hs (inR_shift (o := 232) hq (by decide)))
    hk fun q _ => live_stk hpre hf q

/-- `Body` through a step writing only the stack, the frame's words kept. -/
theorem body_stk {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st st' : MachineState}
    (h : Body K m st) (hf : SameOutside st.data.dmem st'.data.dmem (InStk K m)) (hk : Kept st.data.dmem st'.data.dmem)
    (hsp : rspOf st'.data = B m) (hcf : CallFrame (mE m) (B m) (svWs m) st'.data) : Body K m st' :=
  ⟨hsp, hcf, (h.fr.trans hf).mono fun _ h' => h'.elim id (inStk_wr hpre),
    fun q hq h1 h2 => (live_stk hpre hf q).trans (h.lv q hq h1 h2), psOk_stk hpre hf hk h.psOk,
    Reg0Alloc.regInv_same h.ri (live_stk hpre hf) hk, OodK.stepW hpre h.ood hf fun _ h' => .inl (inStk_stack hpre h')⟩

end

end

end X86.Pilot.StackOpenHead
