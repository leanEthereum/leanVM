module

public import X86.Pilot.DropLoop

/-!
# Drop glue calling drop glue

A drop callee (`Callee`): a contract whose Post frees the callee's blocks (`CPost`: `Eff` over its blocks and its stack,
`K` bytes below its entry RSP, the callee-saved registers kept), and a precondition stable under every change outside
what it reads (`stable`: its footprint's bytes, its blocks' registry entries, the argument registers, RSP, DF, its
stack still data memory). A caller states the callee's precondition at its own entry machine with the call's RSP and
arguments (`setRegs`), and composes the callee's blocks after its own (`DropKit.Eff.trans`). `loopCallee`: every
`DropLoop` drop glue a callee.
-/

namespace X86.Pilot.DropCall

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit

@[expose] public section

/-- `m` with the registers `rs` set, the first entry for a register winning. -/
def setRegs (m : MachineData) : List (Reg64 × BitVec 64) → MachineData
  | [] => m
  | p :: rs => { setRegs m rs with regs := (setRegs m rs).regs.set64 p.1 p.2 }

theorem setRegs_dmem (m : MachineData) : ∀ rs, (setRegs m rs).dmem = m.dmem
  | [] => rfl
  | _ :: rs => setRegs_dmem m rs

theorem setRegs_df (m : MachineData) : ∀ rs, (setRegs m rs).df = m.df
  | [] => rfl
  | _ :: rs => setRegs_df m rs

theorem reg_setRegs (m : MachineData) (r : Reg64) :
    ∀ rs, reg (setRegs m rs) r = ((rs.find? fun p => decide (p.1 = r)).map Prod.snd).getD (reg m r)
  | [] => rfl
  | p :: rs => by
    show (Reg64s.set64 (setRegs m rs).regs p.1 p.2).get64 r = _
    by_cases h : p.1 = r
    · subst h
      rw [get64_set64_self]
      simp
    · rw [get64_set64_ne _ _ h]
      simp only [List.find?_cons, h, decide_false]
      exact reg_setRegs m r rs

section
variable [AllocModel]

/-- What a drop callee does: its blocks freed, its stack (`K` bytes below its entry RSP) the only other change; the
callee-saved registers kept. -/
def CPost (K : Nat) (blk : MachineData → List (BitVec 64 × Nat)) (d d' : MachineData) : Prop :=
  Eff d d' (blk d) (rspOf d - BitVec.ofNat 64 K) K ∧ ∀ r, calleeSaved r = true → reg d' r = reg d r

/-- **A drop callee**: its stack, the argument registers and the precondition it reads, its blocks, and the bytes its
precondition and blocks read; the precondition, the blocks and those bytes stable under any change outside them. -/
structure Callee where
  K : Nat
  args : List Reg64
  Q : MachineData → Prop
  blk : MachineData → List (BitVec 64 × Nat)
  foot : MachineData → List (BitVec 64 × Nat)
  stable : ∀ {d d' : MachineData}, Q d → rspOf d' = rspOf d → (∀ r ∈ args, reg d' r = reg d r) → d'.df = d.df →
    (∀ x ∈ foot d, ∀ i < x.2, d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i)) →
    (∀ b ∈ blk d, live d'.dmem b.1 = live d.dmem b.1) → Mapped d'.dmem (rspOf d - BitVec.ofNat 64 K) (K + 8) →
    Q d' ∧ blk d' = blk d ∧ foot d' = foot d

omit [AllocModel] in
/-- A contract's Post weakened. -/
theorem spec_post [XHostV] {entry : Int64} {P : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : Spec entry P Q) (hQ : ∀ m m', P m → Q m m' → Q' m m') : Spec entry P Q' :=
  fun m hm => Eventually.mono (h m hm) fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hQ _ _ hm h3⟩

/-! ## `DropLoop`'s drop glues as callees -/

section
open X86.Pilot.DropLoop (Shape offOk selfOf wOf ptrOf lenOf nOf elemOf blkAt slotF upto total blocks bsz OwnB)

/-- The registers a `DropLoop` drop glue reads: `self`, or a slice's pointer and count. -/
def loopArgs (sh : Shape) : List Reg64 :=
  match sh.outer with
  | some _ => [.rdi]
  | none => [.rdi, .rsi]

/-- What its precondition reads: `self`, the elements, the blocks. -/
def loopFoot (sh : Shape) (d : MachineData) : List (BitVec 64 × Nat) :=
  (selfOf d, sh.sz) :: (ptrOf sh d, sh.esz * nOf sh d) :: blocks sh d

omit [AllocModel] in
theorem word_in {d d' : MachineData} {a : BitVec 64} {N o : Nat}
    (h : ∀ i < N, d'.dmem.get? (a + BitVec.ofNat 64 i) = d.dmem.get? (a + BitVec.ofNat 64 i)) (ho : o + 8 ≤ N) :
    word d'.dmem (a + BitVec.ofNat 64 o) = word d.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

theorem blkAt_congr {d d' : MachineData} {b : BitVec 64} {o : Nat × Nat}
    (hc : word d'.dmem (b + BitVec.ofNat 64 o.1) = word d.dmem (b + BitVec.ofNat 64 o.1))
    (hp : word d'.dmem (b + BitVec.ofNat 64 o.2) = word d.dmem (b + BitVec.ofNat 64 o.2))
    (hl : ∀ x ∈ blkAt d b o, live d'.dmem x.1 = live d.dmem x.1) : blkAt d' b o = blkAt d b o := by
  unfold blkAt at hl ⊢
  rw [hc, hp]
  split
  · rfl
  · rename_i h0
    simp only [h0, ↓reduceIte, List.mem_singleton, forall_eq] at hl
    unfold bsz
    rw [hl]

theorem slotF_sub {sh : Shape} {d : MachineData} {j : Nat} (hj : j < total sh d) {x : BitVec 64 × Nat}
    (hx : x ∈ slotF sh d j) : x ∈ blocks sh d := by
  simp only [blocks, upto, List.mem_flatten, List.mem_map, List.mem_range]
  exact ⟨_, ⟨j, hj, rfl⟩, hx⟩

/-- `DropLoop.W` as the window below RSP. -/
theorem loop_W (sh : Shape) (m : MachineData) :
    DropLoop.W sh m = rspOf m - BitVec.ofNat 64 (stack + sh.P + 8) := by
  unfold DropLoop.W DropLoop.F
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, show sh.P + 8 + stack = stack + sh.P + 8 by omega]

omit [AllocModel] in
theorem offOk_spec {sh : Shape} (h : offOk sh = true) :
    (∀ p ∈ sh.pre, p.1 + 8 ≤ sh.sz ∧ p.2 + 8 ≤ sh.sz) ∧ (∀ p ∈ sh.evs, p.1 + 8 ≤ sh.esz ∧ p.2 + 8 ≤ sh.esz) ∧
    (∀ c p l, sh.outer = some (c, p, l) → c + 8 ≤ sh.sz ∧ p + 8 ≤ sh.sz ∧ l + 8 ≤ sh.sz) := by
  simp only [offOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  refine ⟨h1, h2, fun c p l ho => ?_⟩
  rw [ho] at h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨h3.1.1, h3.1.2, h3.2⟩

omit [AllocModel] in
theorem getD_mem {α : Type} {l : List α} {j : Nat} {a : α} (hj : j < l.length) : l.getD j a ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj

/-- **Stability of `DropLoop`'s precondition**: a change outside its footprint, keeping the blocks' entries, the
argument registers, RSP, DF and the stack data memory. -/
theorem loop_stable (sh : Shape) (hoff : offOk sh = true) {d d' : MachineData} (hq : DropLoop.Pre sh d)
    (hr : rspOf d' = rspOf d) (ha : ∀ r ∈ loopArgs sh, reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ loopFoot sh d, ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ blocks sh d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 (stack + sh.P + 8)) (stack + sh.P + 8 + 8)) :
    DropLoop.Pre sh d' ∧ blocks sh d' = blocks sh d ∧ loopFoot sh d' = loopFoot sh d := by
  obtain ⟨o1, o2, o3⟩ := offOk_spec hoff
  have hs : selfOf d' = selfOf d := ha .rdi (by unfold loopArgs; split <;> simp)
  have hself := hf _ (List.mem_cons_self ..)
  have hwO : ∀ o, o + 8 ≤ sh.sz → wOf d' o = wOf d o := fun o ho => by
    unfold wOf; rw [hs]; exact word_in hself ho
  have hp : ptrOf sh d' = ptrOf sh d := by
    unfold ptrOf
    split
    · rename_i c p l ho; exact hwO p (o3 c p l ho).2.1
    · exact hs
  have hlen : lenOf sh d' = lenOf sh d := by
    unfold lenOf
    split
    · rename_i c p l ho; exact hwO l (o3 c p l ho).2.2
    · rename_i ho; exact ha .rsi (by unfold loopArgs; rw [ho]; simp)
  have hn : nOf sh d' = nOf sh d := by unfold nOf; rw [hlen]
  have hel := hf _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only at hel
  have hW : DropLoop.W sh d' = DropLoop.W sh d := by rw [loop_W, loop_W, hr]
  have htot : total sh d' = total sh d := by unfold total; rw [hn]
  have hslot : ∀ j < total sh d, slotF sh d' j = slotF sh d j := by
    intro j hj
    have hl' : ∀ x ∈ slotF sh d j, live d'.dmem x.1 = live d.dmem x.1 := fun x hx => hl x (slotF_sub hj hx)
    unfold slotF at hl' ⊢
    rw [hn]
    split
    · rename_i hj1
      simp only [hj1, ↓reduceIte] at hl'
      have := o1 _ (getD_mem (a := ((0 : Nat), (0 : Nat))) hj1)
      rw [hs]
      exact blkAt_congr (word_in hself this.1) (word_in hself this.2) hl'
    · rename_i hj1
      simp only [hj1, ↓reduceIte] at hl'
      split
      · rename_i hj2
        simp only [hj2, ↓reduceIte] at hl'
        have hev : 0 < sh.evs.length := by
          rcases Nat.eq_zero_or_pos sh.evs.length with h0 | h0
          · rw [h0, Nat.mul_zero] at hj2; omega
          · exact h0
        have hi : (j - sh.pre.length) / sh.evs.length < nOf sh d := (Nat.div_lt_iff_lt_mul hev).mpr hj2
        have hmem := getD_mem (a := ((0 : Nat), (0 : Nat))) (Nat.mod_lt (j - sh.pre.length) hev)
        have hb := o2 _ hmem
        have hle := Nat.mul_le_mul_left sh.esz (show (j - sh.pre.length) / sh.evs.length + 1 ≤ nOf sh d by omega)
        rw [Nat.mul_succ] at hle
        have he : elemOf sh d' ((j - sh.pre.length) / sh.evs.length) =
            elemOf sh d ((j - sh.pre.length) / sh.evs.length) := by unfold elemOf; rw [hp]
        rw [he]
        unfold elemOf at hl' ⊢
        refine blkAt_congr ?_ ?_ hl'
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact word_in hel (by omega)
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact word_in hel (by omega)
      · rename_i hj2
        simp only [hj2, ↓reduceIte] at hl'
        split
        · rename_i c p l ho
          split
          · rename_i hj3
            simp only [ho, hj3, ↓reduceIte] at hl'
            rw [hs]
            exact blkAt_congr (word_in hself (o3 c p l ho).1) (word_in hself (o3 c p l ho).2.1) hl'
          · rfl
        · rfl
  have hbl : blocks sh d' = blocks sh d := by
    unfold blocks upto
    rw [htot]
    exact congrArg List.flatten (List.map_congr_left fun j hj => hslot j (List.mem_range.mp hj))
  have hinner : DropLoop.inner sh d' = DropLoop.inner sh d := by
    unfold DropLoop.inner upto
    rw [hn]
    refine congrArg List.flatten (List.map_congr_left fun j hj => hslot j ?_)
    have := List.mem_range.mp hj
    unfold total; omega
  have hbm : ∀ b ∈ blocks sh d, Mapped d'.dmem b.1 b.2 := fun b hb i hi => by
    rw [hf b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) i hi]
    exact (hq.own b hb).2.2.1 i hi
  have hwm : Mapped d'.dmem (DropLoop.W sh d') (stack + sh.P + 16) := by
    rw [loop_W, hr]; rw [show stack + sh.P + 8 + 8 = stack + sh.P + 16 by omega] at hw; exact hw
  refine ⟨⟨fun i hi => ?_, hs ▸ hq.sNw, ?_, hwm, hW ▸ hq.wNw, hW ▸ hq.wG, hs ▸ hW ▸ hq.sW, hs ▸ hq.sG,
    hdf.trans hq.df, fun i hi => ?_, hp ▸ hn ▸ hq.tNw, hp ▸ hn ▸ hW ▸ hq.tW, hp ▸ hn ▸ hq.tG,
    hp ▸ hn ▸ hs ▸ hq.tS, fun b hb => ?_, hbl ▸ hq.dist, fun b hb => ?_⟩, hbl, by unfold loopFoot; rw [hs, hp, hn, hbl]⟩
  · rw [hs, hself i hi]; exact hq.sMap i hi
  · rw [hr]; exact hq.sp
  · rw [hp, hel i (hn ▸ hi)]; exact hq.tMap i (hn ▸ hi)
  · rw [hbl] at hb
    obtain ⟨h0, hlv, -, hnw, hg, hwb, hsb⟩ := hq.own b hb
    exact ⟨h0, (hl b hb).trans hlv, hbm b hb, hnw, hg, hW ▸ hwb, hs ▸ hsb⟩
  · rw [hinner] at hb
    rw [hp, hn]
    exact hq.tB b hb

/-- **A `DropLoop` drop glue as a callee.** -/
def loopCallee (sh : Shape) (hoff : offOk sh = true) : Callee where
  K := stack + sh.P + 8
  args := loopArgs sh
  Q := DropLoop.Pre sh
  blk := blocks sh
  foot := loopFoot sh
  stable := fun hq hr ha hdf hf hl hw => loop_stable sh hoff hq hr ha hdf hf hl hw

/-- Its contract as a callee's. -/
theorem loop_spec [XHostV] (sh : Shape) (hoff : offOk sh = true) {e : Int64}
    (h : Spec e (DropLoop.Pre sh) (DropLoop.Post sh)) :
    Spec e (loopCallee sh hoff).Q (CPost (loopCallee sh hoff).K (loopCallee sh hoff).blk) :=
  spec_post h fun m _ _ ⟨he, hc⟩ => ⟨by
    show Eff m _ (blocks sh m) (rspOf m - BitVec.ofNat 64 (stack + sh.P + 8)) (stack + sh.P + 8)
    rw [← loop_W]; exact he, hc⟩

end

end

end

end X86.Pilot.DropCall
