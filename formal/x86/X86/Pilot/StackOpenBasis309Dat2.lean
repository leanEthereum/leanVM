module

public import X86.Pilot.StackOpenBasis309Dat

/-!
# `stack_open::open`'s basis: `DAt` at the claim blocks' `dispatch` (`dat309`)
-/

namespace X86.Pilot.StackOpenBasis309

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis X86.Pilot.DispatchKit

@[expose] public section

section
variable [XHostV] [AllocModel] {C : Callees} {K k : Nat} {m : MachineData} {phi : List V} {lam : V}
  {st s0 : MachineState} {d : MachineData}

/-- A read-only byte is not a stack byte. -/
theorem roNS (hpre : Pre C K m) {a : BitVec 64} {n : Nat} (hro : RO K m a n) {q : BitVec 64} (hq : InRange a n q) :
    ¬InStk K m q := fun hs => notIn_of_apart hro.2.2.1 hro.2.1 (stack_nw' hpre) hq (inStk_stack hpre hs)

/-- **A word of a read-only range** at the call is the entry's. -/
theorem roW (hpre : Pre C K m) (bd : Body K m st) (c : C309 K m st d) {a : BitVec 64} {n : Nat} (hro : RO K m a n)
    (hx : ∀ q, InRange a n q → ¬Freed m q ∧ ¬PsBlocks m q) {o : Nat} (ho : o + 8 ≤ n) :
    word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := word_congr fun j hj => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hq := inRange_add hro.2.1 (i := o + j) (by omega)
  exact (c.fr _ (roNS hpre hro hq)).trans (roK_get hpre bd hro hx hq)

/-- The claims' `Vec<&StackClaim>` at the call. -/
theorem el309 (hpre : Pre C K m) (a : At309 C K k m phi lam st) (c : C309 K m st d) {i : Nat}
    (hi : i < clN m + 1) :
    word d.dmem (word st.data.dmem (at' (B m) 296) + BitVec.ofNat 64 (8 * i)) = clA m i := by
  have hb := a.fx.clv.blk
  rw [word_congr (d := st.data.dmem) fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.fr _ (blk_stk hpre hb (inRange_add hb.nw (by omega)))]
  unfold clA
  by_cases h : i < clN m
  · simp only [h, ite_true]; exact a.fx.clv.el i h
  · simp only [h, ite_false]
    rw [show i = clN m by omega]
    exact a.fx.clv.ood

/-- Claim `i`'s `StackClaim` words at the call: the entry's. -/
theorem clW (hpre : Pre C K m) (a : At309 C K k m phi lam st) (c : C309 K m st d) (i : Nat) {o : Nat}
    (ho8 : o = 8 ∨ o = 16 ∨ o = 24) :
    word d.dmem (clA m i + BitVec.ofNat 64 o) = word m.dmem (clE m i + BitVec.ofNat 64 o) := by
  unfold clA clE
  by_cases h : i < clN m
  · simp only [h, ite_true]
    have hro : RO K m (clP m) (32 * clN m) := hpre.ro .claims trivial
    simp only [at']
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact roW hpre a.fx.bd c hro (fun q hq => hpre.roX .claims trivial trivial q hq) (by omega)
  · simp only [h, ite_false]
    rw [show at' (B m) 1056 + BitVec.ofNat 64 o = at' (B m) (1056 + o) by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add], c.kw _ (by omega) (by omega)]
    have hw := a.fx.fw
    have e : at' (comP m) 64 + BitVec.ofNat 64 o = at' (comP m) (64 + o) := by
      simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    have hmem : ∀ x, (1056 + o, x) ∈ frameWs m → word st.data.dmem (at' (B m) (1056 + o)) = x :=
      fun x hx => hw _ hx
    rcases ho8 with rfl | rfl | rfl
    · exact hmem _ (by unfold frameWs headWs; simp)
    · exact hmem _ (by unfold frameWs headWs; simp)
    · exact hmem _ (by unfold frameWs headWs; simp)

/-- Claim `i`'s point at the call: the entry object `ptO`. -/
theorem ptD_eq (hpre : Pre C K m) (a : At309 C K k m phi lam st) (c : C309 K m st d) (i : Nat) :
    ptD m d i = (ptO m i).1 ∧ 16 * plD m d i = (ptO m i).2 := by
  unfold ptD plD
  rw [clW hpre a c i (o := 8) (by decide), clW hpre a c i (o := 16) (by decide)]
  unfold ptO clE
  by_cases h : i < clN m
  · simp only [h, ite_true, oAt, ptrAt, lenAt, at', and_self]
  · simp only [h, ite_false, oodB, ptrAt, lenAt, at', and_self]


omit [XHostV] [AllocModel] in
theorem mapped_get {dm : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped dm a n) (hq : InRange a n q) :
    (dm.get? q).isSome := by
  have := h _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [XHostV] [AllocModel] in
theorem inR_part {a q : BitVec 64} {n o k : Nat} (hn : NoWrap a n) (ho : o + k ≤ n)
    (h : InRange (a + BitVec.ofNat 64 o) k q) : InRange a n q := by
  have hk : 0 < k := by unfold InRange at h; omega
  have hN := hn
  unfold NoWrap at hN
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff hn]
  omega

omit [XHostV] in
theorem ro_part {a : BitVec 64} {n o k : Nat} (h : RO K m a n) (ho : o + k ≤ n) : RO K m (a + BitVec.ofNat 64 o) k :=
  ⟨h.1.shift ho, StackOpenBasis309.nw_sub h.2.1 ho, StackOpenBasis309.apart_sub h.2.2.1 h.2.1 ho,
    StackOpenBasis309.apart_sub h.2.2.2.1 h.2.1 ho, StackOpenBasis309.apart_sub h.2.2.2.2 h.2.1 ho⟩

/-- **`DAt` at the call.** -/
theorem dat309 (hpre : Pre C K m) (a : At309 C K k m phi lam st) (pv : Prev309 K m phi lam st s0)
    (c : C309 K m st d) : DAt m (word st.data.dmem (at' (B m) 296)) (reg st.data .rax) d := by
  have hcl := nt_le hpre
  have hsh := hpre.sh
  have hb := a.fx.clv.blk
  have hb0 := pv.fx.clv.blk
  have e296 : word st.data.dmem (at' (B m) 296) = word s0.data.dmem (at' (B m) 296) :=
    pv.kw 296 (by decide) (by decide) (by decide)
  rw [← e296] at hb0
  have hS0 : ∀ q, InStk K m q → (s0.data.dmem.get? q).isSome := fun q h => pv.fx.bd.cf.kept q (inStk_mE hpre h)
  have frP : ∀ o n, o + n ≤ 5424 → 0 < n →
      (∀ q, InRange (at' (B m) o) n q → roB m (word st.data.dmem (at' (B m) 296)) d q) →
      RoP m (word st.data.dmem (at' (B m) 296)) (reg st.data .rax) d (at' (B m) o) n := fun o n h1 h2 hr => by
    obtain ⟨fM, fN, fG⟩ := frameP hpre h1 h2
    exact rop (fM.of_kept c.cf.kept) fN fG (fun q hq => hS0 q (stkR hpre h1 hq)) pv.bn hr
  have roP : ∀ a n, RO K m a n →
      (∀ st', Body K m st' → ∀ q, InRange a n q → st'.data.dmem.get? q = m.dmem.get? q) →
      (∀ q, InRange a n q → roB m (word st.data.dmem (at' (B m) 296)) d q) →
      RoP m (word st.data.dmem (at' (B m) 296)) (reg st.data .rax) d a n := fun a0 n hro hget hr => by
    refine rop (fun i hi => ?_) hro.2.1 hro.2.2.2.1 (fun q hq => ?_) pv.bn hr
    · have hq := inRange_add hro.2.1 hi
      rw [c.fr _ (roNS hpre hro hq), hget _ a.fx.bd _ hq]; exact hro.1 i hi
    · rw [hget _ pv.fx.bd _ hq]; exact mapped_get hro.1 hq
  have hclR : RO K m (clP m) (32 * clN m) := hpre.ro .claims trivial
  have clK : ∀ st', Body K m st' → ∀ q, InRange (clP m) (32 * clN m) q → st'.data.dmem.get? q = m.dmem.get? q :=
    fun st' bd q hq => roK_get hpre bd hclR (fun q hq => hpre.roX .claims trivial trivial q hq) hq
  have eTx : ∀ q, InRange FieldMul.tableAddr 16 q → ¬Freed m q ∧ ¬PsBlocks m q :=
    fun q hq => ⟨(hpre.eTB q hq).2, (hpre.eTB q hq).1⟩
  refine ⟨?_, c.rdx, c.c8, c.c16, c.c24, c.c32, fun i hi => el309 hpre a c hi,
    (c.kw 624 (by decide) (by decide)).trans a.lm.w624, ⟨hsh.2.2.1, hsh.2.2.2⟩, by omega,
    frP 1264 40 (by decide) (by decide) fun q hq => .inl hq, ?_, frP 624 8 (by decide) (by decide)
      fun q hq => .inr (.inr (.inl hq)), fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_,
    roP _ _ hpre.eT (fun st' bd q hq => roK_get hpre bd hpre.eT eTx hq) fun q hq => .inr (.inr (.inr (.inr (.inr hq)))),
    hpre.eTa, ?_, ?_, hpre.e8, a.mp.of_kept c.kp, a.nw, a.ag⟩
  · show (reg d .rdi).toNat = _
    rw [c.rdi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  · have hM : Mapped d.dmem (word st.data.dmem (at' (B m) 296)) (8 * (clN m + 1)) := by
      rw [Nat.mul_comm]; exact hb.map.of_kept c.kp
    have hN : NoWrap (word st.data.dmem (at' (B m) 296)) (8 * (clN m + 1)) := by rw [Nat.mul_comm]; exact hb.nw
    have hG : Apart (word st.data.dmem (at' (B m) 296)) (8 * (clN m + 1)) base size := by
      rw [Nat.mul_comm]; exact hb.ag
    exact rop hM hN hG (fun q hq => mapped_get hb0.map (by rwa [Nat.mul_comm] at hq)) pv.bn
      fun q hq => .inr (.inl hq)
  · unfold clA
    by_cases h : i < clN m
    · simp only [h, ite_true]
      have ho : 32 * i + 32 ≤ 32 * clN m := by omega
      exact roP _ _ (ro_part hclR ho) (fun st' bd q hq => clK st' bd q (inR_part hclR.2.1 ho hq))
        fun q hq => .inr (.inr (.inr (.inl ⟨i, hi, by unfold clA; simp only [h, ite_true]; exact hq⟩)))
    · simp only [h, ite_false]
      exact frP 1056 32 (by decide) (by decide) fun q hq =>
        .inr (.inr (.inr (.inl ⟨i, hi, by unfold clA; simp only [h, ite_false]; exact hq⟩)))
  · obtain ⟨e1, e2⟩ := ptD_eq hpre a c i
    have hr : ∀ q, InRange (ptO m i).1 (ptO m i).2 q → roB m (word st.data.dmem (at' (B m) 296)) d q :=
      fun q hq => .inr (.inr (.inr (.inr (.inl ⟨i, hi, by rw [e1, e2]; exact hq⟩))))
    rw [e1, e2]
    exact roP _ _ (ptO_ro hpre i) (fun st' bd q hq => ptO_get hpre bd hq) hr
  · exact apart_nb (by omega) (by decide) fun q h1 h2 =>
      blk_stk hpre hb (by rwa [Nat.mul_comm] at h1) (stkR hpre (o := 624) (by decide) h2)
  · refine apart_nb (by decide) (by omega) fun q h1 h2 => ?_
    have h2' : InRange (word st.data.dmem (at' (B m) 296)) ((clN m + 1) * 8) q := by rwa [Nat.mul_comm]
    unfold clA at h1
    by_cases h : i < clN m
    · simp only [h, ite_true] at h1
      have := mapped_get hclR.1 (inR_part hclR.2.1 (show 32 * i + 32 ≤ 32 * clN m by omega) h1)
      rw [blk_none hb h2'] at this
      exact absurd this (by decide)
    · simp only [h, ite_false] at h1
      exact blk_stk hpre hb h2' (stkR hpre (o := 1056) (by decide) h1)
  · unfold clA
    by_cases h : i < clN m
    · simp only [h, ite_true]
      have ho : 32 * i + 32 ≤ 32 * clN m := by omega
      exact apart_nb (by decide) (by decide) fun q h1 h2 =>
        roNS hpre hclR (inR_part hclR.2.1 ho h1) (stkR hpre (o := 624) (by decide) h2)
    · simp only [h, ite_false]
      unfold Apart
      rw [frame_nat' hpre (by decide), frame_nat' hpre (by decide)]
      omega
  · have := roW hpre a.fx.bd c hpre.eT eTx (o := 0) (by decide)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hpre.eT0
  · rw [roW hpre a.fx.bd c hpre.eT eTx (o := 8) (by decide)]; exact hpre.eT1

end

end

end X86.Pilot.StackOpenBasis309
