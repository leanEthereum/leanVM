module

public import X86.Pilot.DropCallSeq
public import X86.Pilot.DropVec2

/-!
# `DropCallSeq`'s and `DropVec2`'s drop glues as callees

`seqCallee2`: a `DropCallSeq` drop glue as a `DropCall.Callee`, its footprint `self`, its blocks and its callees'
footprints; its precondition stable under any change outside them (`stable2`). `vec2C`: `DropVec2`'s drop glue,
its footprint `self` and its two buffers.
-/

namespace X86.Pilot

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall

@[expose] public section

namespace DropCallSeq

/-- The callees' arguments read `self` only. -/
def argsOff (sh : Shape) : Bool :=
  sh.steps.all fun s => match s with
    | .vec _ _ => true
    | .call _ as => as.all fun a => match a.2 with
      | .load _ o _ => decide (o + 8 ≤ sh.sz)
      | _ => true

section
variable [AllocModel] (sh : Shape) (C : Nat → Callee)

/-- Step `v`'s callee's footprint. -/
def sfoot (m : MachineData) (v : Nat) : List (BitVec 64 × Nat) :=
  match stepAt sh v with
  | .vec _ _ => []
  | .call _ as => (C v).foot (callIn sh m as)

def feet (m : MachineData) : List (BitVec 64 × Nat) := ((List.range sh.steps.length).map (sfoot sh C m)).flatten

def foot2 (m : MachineData) : List (BitVec 64 × Nat) := (selfOf m, sh.sz) :: (blocks sh C m ++ feet sh C m)

variable {sh C}

omit [AllocModel] in
theorem argsOff_spec (h : argsOff sh = true) {v : Nat} (hv : v < sh.steps.length) {l : Label}
    {as : List (Reg64 × Sym)} (hs : stepAt sh v = .call l as) {a : Reg64 × Sym} (ha : a ∈ as) {q o w : Nat}
    (he : a.2 = .load q o w) : o + 8 ≤ sh.sz := by
  simp only [argsOff, List.all_eq_true] at h
  have h1 := h _ (DropCall.getD_mem (a := Step.vec 0 0) hv)
  unfold stepAt at hs
  rw [hs] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 a ha
  rw [he] at h2
  simpa using h2

theorem W_eq (m : MachineData) : rspOf m - BitVec.ofNat 64 (stack + sh.D + sh.P + 8) = W sh m := by
  unfold W F
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, show sh.P + 8 + (stack + sh.D) = stack + sh.D + sh.P + 8 by omega]

/-- **Stability of `DropCallSeq`'s precondition**. -/
theorem stable2 (hoff : offOk sh = true) (hao : argsOff sh = true)
    (hC : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      (C v).K ≤ stack + sh.D ∧ ∀ r ∈ (C v).args, r ∈ as.map Prod.fst)
    {d d' : MachineData} (hq : Pre sh C d) (hr : rspOf d' = rspOf d)
    (ha : ∀ r ∈ [Reg64.rdi], reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ foot2 sh C d, ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ blocks sh C d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 (stack + sh.D + sh.P + 8)) (stack + sh.D + sh.P + 8 + 8)) :
    Pre sh C d' ∧ blocks sh C d' = blocks sh C d ∧ foot2 sh C d' = foot2 sh C d := by
  obtain ⟨hvo, -⟩ := offOk_spec hoff
  have hs : selfOf d' = selfOf d := ha .rdi (List.mem_singleton_self _)
  have hself := hf _ (List.mem_cons_self ..)
  simp only at hself
  have hwO : ∀ o, o + 8 ≤ sh.sz → wOf d' o = wOf d o := fun o ho => by
    unfold wOf; rw [hs]; exact DropCall.word_in hself ho
  have hF : F sh d' = F sh d := by unfold F; rw [hr]
  have hW : W sh d' = W sh d := by unfold W; rw [hF]
  have hfm : ∀ x ∈ feet sh C d, ∀ j < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 j) = d.dmem.get? (x.1 + BitVec.ofNat 64 j) := fun x hx =>
    hf x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  have hbm : ∀ x ∈ blocks sh C d, ∀ j < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 j) = d.dmem.get? (x.1 + BitVec.ofNat 64 j) := fun x hx =>
    hf x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  have hcall : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      (C v).Q (callIn sh d' as) ∧ (C v).blk (callIn sh d' as) = (C v).blk (callIn sh d as) ∧
        (C v).foot (callIn sh d' as) = (C v).foot (callIn sh d as) := by
    intro v hv l as hst
    obtain ⟨hK, hargs⟩ := hC v hv l as hst
    have hav : ∀ a ∈ as, rvVal d' a.2 = rvVal d a.2 := fun a ham => by
      obtain ⟨r, s⟩ := a
      cases s with
      | load q o w => exact hwO o (argsOff_spec hao hv hst ham rfl)
      | ptr q o => show selfOf d' + _ = selfOf d + _; rw [hs]
      | _ => rfl
    have hlist : ((Reg64.rsp, F sh d') :: as.map fun a => (a.1, rvVal d' a.2)) =
        (Reg64.rsp, F sh d) :: as.map fun a => (a.1, rvVal d a.2) := by
      rw [hF, List.map_congr_left fun a ham => by rw [hav a ham]]
    have hbl : ∀ b ∈ (C v).blk (callIn sh d as), b ∈ blocks sh C d := fun b hb => by
      obtain ⟨r, hr'⟩ := blocks_split (sh := sh) (C := C) d hv
      rw [hr']
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      unfold sblk; rw [hst]; exact hb
    have hfeet : ∀ x ∈ (C v).foot (callIn sh d as), x ∈ feet sh C d := fun x hx =>
      List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩, by unfold sfoot; rw [hst]; exact hx⟩
    obtain ⟨h1, h2, h3⟩ := (C v).stable (hq.cq v hv l as hst) (d' := callIn sh d' as)
      (by rw [rsp_callIn, rsp_callIn, hF])
      (fun r hr' => by
        unfold callIn
        rw [reg_setRegs, reg_setRegs, hlist]
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp (hargs r hr')
        have hs' : (List.find? (fun p => decide (p.1 = a.1))
            ((Reg64.rsp, F sh d) :: as.map fun a => (a.1, rvVal d a.2))).isSome :=
          List.find?_isSome.mpr ⟨(a.1, rvVal d a.2),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ham, rfl⟩), by simp⟩
        obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp hs'
        rw [hq']; rfl)
      (by unfold callIn; rw [setRegs_df, setRegs_df, hdf])
      (fun x hx j hjx => by
        unfold callIn
        rw [setRegs_dmem, setRegs_dmem]
        exact hfm x (hfeet x hx) j hjx)
      (fun b hb => by unfold callIn; rw [setRegs_dmem, setRegs_dmem]; exact hl b (hbl b hb))
      (by
        unfold callIn
        rw [setRegs_dmem]
        rw [show rspOf (setRegs d ((Reg64.rsp, F sh d) :: as.map fun a => (a.1, rvVal d a.2))) = F sh d from
          rsp_callIn d as, sub_off hq hK]
        rw [W_eq] at hw
        exact hw.shift (by omega))
    exact ⟨h1, h2, h3⟩
  have hstep : ∀ v < sh.steps.length, sblk sh C d' v = sblk sh C d v ∧ sfoot sh C d' v = sfoot sh C d v := by
    intro v hv
    unfold sblk sfoot
    cases hst : stepAt sh v with
    | vec c p =>
      dsimp only
      refine ⟨?_, rfl⟩
      have hcp := hvo _ hv c p hst
      unfold vblk
      rw [hwO c hcp.1, hwO p hcp.2]
      split
      · rfl
      · rename_i h0
        have hmem : (wOf d p, sz d (wOf d p)) ∈ blocks sh C d := by
          obtain ⟨r, hr'⟩ := blocks_split (sh := sh) (C := C) d hv
          rw [hr']
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          unfold sblk vblk; rw [hst]; simp; exact h0
        unfold sz
        rw [hl _ hmem]
    | call l as =>
      dsimp only
      obtain ⟨-, h2, h3⟩ := hcall v hv l as hst
      exact ⟨h2, h3⟩
  have hdone : ∀ n ≤ sh.steps.length, done sh C d' n = done sh C d n := fun n hn => by
    unfold done
    exact congrArg List.flatten (List.map_congr_left fun j hj =>
      (hstep j (by have := List.mem_range.mp hj; omega)).1)
  have hbl : blocks sh C d' = blocks sh C d := hdone _ (Nat.le_refl _)
  have hft : feet sh C d' = feet sh C d := by
    unfold feet
    exact congrArg List.flatten (List.map_congr_left fun j hj => (hstep j (List.mem_range.mp hj)).2)
  refine ⟨⟨fun i hi => ?_, hs ▸ hq.sNw, ?_, ?_, hW ▸ hq.wNw, hW ▸ hq.wG, hs ▸ hW ▸ hq.sW, hs ▸ hq.sG,
    hdf.trans hq.df, fun b hb => ?_, hbl ▸ hq.dist, fun v hv l as hst => (hcall v hv l as hst).1,
    fun v hv l as hst => ?_⟩, hbl, by unfold foot2; rw [hs, hbl, hft]⟩
  · rw [hs, hself i hi]; exact hq.sMap i hi
  · rw [hr]; exact hq.sp
  · rw [hW, ← W_eq]; rw [show stack + sh.D + sh.P + 8 + 8 = stack + sh.D + sh.P + 16 by omega] at hw; exact hw
  · rw [hbl] at hb
    obtain ⟨h0, hlv, hmp, hnw, hg, hwb, hsb⟩ := hq.own b hb
    refine ⟨h0, (hl b hb).trans hlv, fun j hj => ?_, hnw, hg, hW ▸ hwb, hs ▸ hsb⟩
    rw [hbm b hb j hj]; exact hmp j hj
  · rw [(hcall v hv l as hst).2.2, hdone v (Nat.le_of_lt hv), hW]
    exact hq.cfoot v hv l as hst

/-- **A `DropCallSeq` drop glue as a callee.** -/
def seqCallee2 (sh : Shape) (C : Nat → Callee) (hoff : offOk sh = true) (hao : argsOff sh = true)
    (hC : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      (C v).K ≤ stack + sh.D ∧ ∀ r ∈ (C v).args, r ∈ as.map Prod.fst) : Callee where
  K := stack + sh.D + sh.P + 8
  args := [.rdi]
  Q := Pre sh C
  blk := blocks sh C
  foot := foot2 sh C
  stable := fun hq hr ha hdf hf hl hw => stable2 hoff hao hC hq hr ha hdf hf hl hw

/-- Its contract as a callee's. -/
theorem seq_spec2 [XHostV] {sh : Shape} {C : Nat → Callee} (hoff : offOk sh = true) (hao : argsOff sh = true)
    (hC : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      (C v).K ≤ stack + sh.D ∧ ∀ r ∈ (C v).args, r ∈ as.map Prod.fst) {e : Int64}
    (h : Spec e (Pre sh C) (Post sh C)) :
    Spec e (seqCallee2 sh C hoff hao hC).Q (CPost (seqCallee2 sh C hoff hao hC).K (seqCallee2 sh C hoff hao hC).blk) :=
  spec_post h fun m _ _ ⟨he, hc⟩ => ⟨by
    show Eff m _ (blocks sh C m) (rspOf m - BitVec.ofNat 64 (stack + sh.D + sh.P + 8)) (stack + sh.D + sh.P + 8)
    rw [W_eq]; exact he, hc⟩

end

end DropCallSeq

namespace DropVec2

section
variable [AllocModel]

/-- What the precondition reads: `self` and the buffers. -/
def foot (m : MachineData) : List (BitVec 64 × Nat) := (selfOf m, 40) :: blocks m

theorem stable {d d' : MachineData} (hq : Pre d) (hr : rspOf d' = rspOf d)
    (ha : ∀ r ∈ [Reg64.rdi], reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ foot d, ∀ i < x.2, d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ blocks d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 (stack + 16)) (stack + 16 + 8)) :
    Pre d' ∧ blocks d' = blocks d ∧ foot d' = foot d := by
  have hs : selfOf d' = selfOf d := ha .rdi (List.mem_singleton_self _)
  have hself := hf _ (List.mem_cons_self ..)
  simp only at hself
  have hwO : ∀ o, o + 8 ≤ 40 → wOf d' o = wOf d o := fun o ho => by
    unfold wOf; rw [hs]; exact DropCall.word_in hself ho
  have hW : W d' = W d := by unfold W F; rw [hr]
  have hWd : rspOf d - BitVec.ofNat 64 (stack + 16) = W d := by
    unfold W F; rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
  have h1 : wOf d 0 ≠ 0 → (wOf d 8, sz d (wOf d 8)) ∈ blocks d := fun h => by
    unfold blocks; simp only [h, ↓reduceIte]; simp
  have h2 : wOf d 24 ≠ 0 → (wOf d 32, sz d (wOf d 32)) ∈ blocks d := fun h => by
    unfold blocks; simp only [h, ↓reduceIte]; simp
  have hsz1 : wOf d 0 ≠ 0 → sz d' (wOf d 8) = sz d (wOf d 8) := fun h => by unfold sz; rw [hl _ (h1 h)]
  have hsz2 : wOf d 24 ≠ 0 → sz d' (wOf d 32) = sz d (wOf d 32) := fun h => by unfold sz; rw [hl _ (h2 h)]
  have hbl : blocks d' = blocks d := by
    unfold blocks
    rw [hwO 0 (by omega), hwO 8 (by omega), hwO 24 (by omega), hwO 32 (by omega)]
    by_cases c1 : wOf d 0 = 0 <;> by_cases c2 : wOf d 24 = 0 <;>
      simp only [c1, c2, ↓reduceIte, List.append_nil, List.nil_append, hsz1, hsz2, ne_eq, not_false_eq_true]
  have hown : ∀ p, (p, sz d p) ∈ blocks d → Own d p → Own d' p := fun p hp ⟨h0, n, hln, hm, hn, hg, hwb, hsb⟩ => by
    have hsn : sz d p = n := by unfold sz; rw [hln]; rfl
    refine ⟨h0, n, (hl _ hp).trans hln, fun i hi => ?_, hn, hg, hW ▸ hwb, hs ▸ hsb⟩
    rw [hf _ (List.mem_cons_of_mem _ hp) i (by rw [hsn]; exact hi)]; exact hm i hi
  refine ⟨⟨fun i hi => ?_, hs ▸ hq.sNw, hr ▸ hq.sp, ?_, hW ▸ hq.wNw, hW ▸ hq.wG, hs ▸ hW ▸ hq.sW, hs ▸ hq.sG,
    hdf.trans hq.df, fun h => ?_, fun h => ?_, fun c1 c2 => ?_⟩, hbl, by unfold foot; rw [hs, hbl]⟩
  · rw [hs, hself i hi]; exact hq.sMap i hi
  · rw [hW, ← hWd]; exact hw
  · rw [hwO 0 (by omega)] at h; rw [hwO 8 (by omega)]; exact hown _ (h1 h) (hq.own1 h)
  · rw [hwO 24 (by omega)] at h; rw [hwO 32 (by omega)]; exact hown _ (h2 h) (hq.own2 h)
  · rw [hwO 0 (by omega)] at c1; rw [hwO 24 (by omega)] at c2
    rw [hwO 8 (by omega), hwO 32 (by omega), hsz1 c1, hsz2 c2]
    exact hq.dist c1 c2

/-- **`DropVec2`'s drop glue as a callee.** -/
def vec2C : Callee where
  K := stack + 16
  args := [.rdi]
  Q := Pre
  blk := blocks
  foot := foot
  stable := fun hq hr ha hdf hf hl hw => stable hq hr ha hdf hf hl hw

/-- Its contract as a callee's. -/
theorem vec2_spec [XHostV] {e : Int64} (h : Spec e Pre Post) : Spec e vec2C.Q (CPost vec2C.K vec2C.blk) :=
  spec_post h fun m _ _ ⟨he, hc⟩ => ⟨by
    show Eff m _ (blocks m) (rspOf m - BitVec.ofNat 64 (stack + 16)) (stack + 16)
    have : rspOf m - BitVec.ofNat 64 (stack + 16) = W m := by
      unfold W F; rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
    rw [this]; exact he, hc⟩

end

end DropVec2

end

end X86.Pilot
