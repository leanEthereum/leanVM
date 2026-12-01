module

public import X86.Pilot.DropCallLoopSpec

/-!
# `DropCallLoop`'s slice drops as callees

`loopCallee2`: a `DropCallLoop` slice drop as a `DropCall.Callee`, its footprint the elements, its blocks and its
callees' footprints; its precondition stable under any change outside them (`stable2`).
-/

namespace X86.Pilot.DropCallLoop

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.DropLoop (Ph)
open X86.Pilot.DropCallSeq (Step)

@[expose] public section

/-- The callees' arguments read the element only. -/
def argsOff (sh : Shape) : Bool :=
  sh.steps.all fun s => match s with
    | .vec _ _ => true
    | .call _ as => as.all fun a => match a.2 with
      | .load _ o _ => decide (o + 8 ≤ sh.esz)
      | _ => true

section
variable [AllocModel] (sh : Shape) (C : Nat → Callee)

/-- Step `v` of element `i`'s callee's footprint. -/
def sfoot (m : MachineData) (i v : Nat) : List (BitVec 64 × Nat) :=
  match stepAt sh v with
  | .vec _ _ => []
  | .call _ as => (C v).foot (callIn sh m i as)

def feet (m : MachineData) : List (BitVec 64 × Nat) :=
  ((List.range (nOf m * sh.steps.length)).map fun j =>
    sfoot sh C m (j / sh.steps.length) (j % sh.steps.length)).flatten

def foot2 (m : MachineData) : List (BitVec 64 × Nat) := (ptrOf m, sh.esz * nOf m) :: (blocks sh C m ++ feet sh C m)

variable {sh C}

omit [AllocModel] in
theorem callIn_dmem (m : MachineData) (i : Nat) (as : List (Reg64 × Sym)) : (callIn sh m i as).dmem = m.dmem :=
  setRegs_dmem _ _

omit [AllocModel] in
theorem callIn_df (m : MachineData) (i : Nat) (as : List (Reg64 × Sym)) : (callIn sh m i as).df = m.df :=
  setRegs_df _ _

omit [AllocModel] in
theorem argsOff_spec (h : argsOff sh = true) {v : Nat} (hv : v < sh.steps.length) {l : Label}
    {as : List (Reg64 × Sym)} (hs : stepAt sh v = .call l as) {a : Reg64 × Sym} (ha : a ∈ as) {q o w : Nat}
    (he : a.2 = .load q o w) : o + 8 ≤ sh.esz := by
  simp only [argsOff, List.all_eq_true] at h
  have h1 := h _ (DropCall.getD_mem (a := Step.vec 0 0) hv)
  unfold stepAt at hs
  rw [hs] at h1
  simp only [List.all_eq_true] at h1
  have h2 := h1 a ha
  rw [he] at h2
  simpa using h2

omit [AllocModel] in
theorem divmod_lt {L n j : Nat} (hj : j < n * L) : j / L < n ∧ j % L < L := by
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h, Nat.mul_zero] at hj; omega
    · exact h
  exact ⟨(Nat.div_lt_iff_lt_mul hL).mpr hj, Nat.mod_lt _ hL⟩

/-- **Stability of `DropCallLoop`'s precondition**. -/
theorem stable2 (hoff : offOk sh = true) (hao : argsOff sh = true)
    (hC : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      (C v).K ≤ stack + sh.D ∧ ∀ r ∈ (C v).args, r ∈ as.map Prod.fst)
    {d d' : MachineData} (hq : Pre sh C d) (hr : rspOf d' = rspOf d)
    (ha : ∀ r ∈ [Reg64.rdi, Reg64.rsi], reg d' r = reg d r) (hdf : d'.df = d.df)
    (hf : ∀ x ∈ foot2 sh C d, ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ blocks sh C d, live d'.dmem b.1 = live d.dmem b.1)
    (hw : Mapped d'.dmem (rspOf d - BitVec.ofNat 64 (stack + sh.D + sh.P + 8)) (stack + sh.D + sh.P + 8 + 8)) :
    Pre sh C d' ∧ blocks sh C d' = blocks sh C d ∧ foot2 sh C d' = foot2 sh C d := by
  obtain ⟨hvo, -⟩ := offOk_spec hoff
  have hp : ptrOf d' = ptrOf d := ha .rdi (by simp)
  have hn : nOf d' = nOf d := by unfold nOf; rw [ha .rsi (by simp)]
  have hF : F sh d' = F sh d := by unfold F; rw [hr]
  have hW : W sh d' = W sh d := by unfold W; rw [hF]
  have hel := hf _ (List.mem_cons_self ..)
  simp only at hel
  have hst : ∀ j < sh.esz * nOf d,
      d'.dmem.get? (ptrOf d + BitVec.ofNat 64 j) = d.dmem.get? (ptrOf d + BitVec.ofNat 64 j) := hel
  have hE : ∀ i, elemOf sh d' i = elemOf sh d i := fun i => by unfold elemOf; rw [hp]
  have hew : ∀ i < nOf d, ∀ o, o + 8 ≤ sh.esz → ewOf sh d' i o = ewOf sh d i o := fun i hi o ho => by
    unfold ewOf; rw [hE]
    have := ew_eq (C := C) hq hst hi ho
    unfold ewOf at this
    exact this
  have hWd : rspOf d - BitVec.ofNat 64 (stack + sh.D + sh.P + 8) = W sh d := by
    unfold W F
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, show sh.P + 8 + (stack + sh.D) = stack + sh.D + sh.P + 8 by omega]
  have hfm : ∀ x ∈ feet sh C d, ∀ j < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 j) = d.dmem.get? (x.1 + BitVec.ofNat 64 j) := fun x hx =>
    hf x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  have hbm : ∀ x ∈ blocks sh C d, ∀ j < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 j) = d.dmem.get? (x.1 + BitVec.ofNat 64 j) := fun x hx =>
    hf x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  -- One call step, at element `i`.
  have hcall : ∀ i < nOf d, ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      (C v).Q (callIn sh d' i as) ∧ (C v).blk (callIn sh d' i as) = (C v).blk (callIn sh d i as) ∧
        (C v).foot (callIn sh d' i as) = (C v).foot (callIn sh d i as) := by
    intro i hi v hv l as hs
    obtain ⟨hK, hargs⟩ := hC v hv l as hs
    have hj : i * sh.steps.length + v < nOf d * sh.steps.length := by have := slot_le hi hv; omega
    have hav : ∀ a ∈ as, argVal sh d' i a.2 = argVal sh d i a.2 := fun a ham => by
      obtain ⟨r, s⟩ := a
      cases s with
      | load q o w => exact hew i hi o (argsOff_spec hao hv hs ham rfl)
      | ptr q o => show elemOf sh d' i + _ = elemOf sh d i + _; rw [hE]
      | _ => rfl
    have hlist : ((Reg64.rsp, F sh d') :: as.map fun a => (a.1, argVal sh d' i a.2)) =
        (Reg64.rsp, F sh d) :: as.map fun a => (a.1, argVal sh d i a.2) := by
      rw [hF, List.map_congr_left fun a ham => by rw [hav a ham]]
    have hsl : (j : Nat) → j = i * sh.steps.length + v → sfoot sh C d (j / sh.steps.length) (j % sh.steps.length) =
        (C v).foot (callIn sh d i as) := fun j hjv => by
      subst hjv; unfold sfoot; rw [(divmod hv).1, (divmod hv).2, hs]
    have hbl : ∀ b ∈ (C v).blk (callIn sh d i as), b ∈ blocks sh C d := fun b hb => by
      obtain ⟨r, hr'⟩ := upto_le (sh := sh) (C := C) d (slot_le hi hv)
      unfold blocks; rw [hr', upto_step d hv]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      unfold sblk; rw [hs]; exact hb
    obtain ⟨h1, h2, h3⟩ := (C v).stable (hq.cq i hi v hv l as hs) (d' := callIn sh d' i as)
      (by rw [rsp_callIn, rsp_callIn, hF])
      (fun r hr' => by
        unfold callIn
        rw [reg_setRegs, reg_setRegs, hlist]
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp (hargs r hr')
        have hs' : (List.find? (fun p => decide (p.1 = a.1))
            ((Reg64.rsp, F sh d) :: as.map fun a => (a.1, argVal sh d i a.2))).isSome :=
          List.find?_isSome.mpr ⟨(a.1, argVal sh d i a.2),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ham, rfl⟩), by simp⟩
        obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp hs'
        rw [hq']; rfl)
      (by rw [callIn_df, callIn_df, hdf])
      (fun x hx j hjx => by
        rw [callIn_dmem, callIn_dmem]
        refine hfm x ?_ j hjx
        unfold feet
        refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i * sh.steps.length + v, List.mem_range.mpr hj, rfl⟩, ?_⟩
        rw [hsl _ rfl]; exact hx)
      (fun b hb => by rw [callIn_dmem, callIn_dmem]; exact hl b (hbl b hb))
      (by
        rw [callIn_dmem, rsp_callIn, sub_off hq hK]
        rw [hWd] at hw
        exact hw.shift (by omega))
    exact ⟨h1, h2, h3⟩
  have hslot : ∀ j < nOf d * sh.steps.length, slot sh C d' j = slot sh C d j ∧
      sfoot sh C d' (j / sh.steps.length) (j % sh.steps.length) =
        sfoot sh C d (j / sh.steps.length) (j % sh.steps.length) := by
    intro j hj
    obtain ⟨hi, hv⟩ := divmod_lt hj
    unfold slot sblk sfoot
    cases hs : stepAt sh (j % sh.steps.length) with
    | vec c p =>
      dsimp only
      refine ⟨?_, rfl⟩
      have hcp := hvo _ hv c p hs
      unfold vblk
      rw [hew _ hi c hcp.1, hew _ hi p hcp.2]
      split
      · rfl
      · rename_i h0
        have hmem : (ewOf sh d (j / sh.steps.length) p, sz d (ewOf sh d (j / sh.steps.length) p)) ∈
            blocks sh C d := by
          obtain ⟨r, hr'⟩ := upto_le (sh := sh) (C := C) d (Nat.succ_le_of_lt hj)
          unfold blocks; rw [hr', upto_succ]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          unfold slot sblk vblk; rw [hs]; simp; exact h0
        unfold sz
        rw [hl _ hmem]
    | call l as =>
      dsimp only
      obtain ⟨-, h2, h3⟩ := hcall _ hi _ hv l as hs
      exact ⟨h2, h3⟩
  have hupto : ∀ n ≤ nOf d * sh.steps.length, upto sh C d' n = upto sh C d n := fun n hn => by
    unfold upto
    exact congrArg List.flatten (List.map_congr_left fun j hj =>
      (hslot j (by have := List.mem_range.mp hj; omega)).1)
  have hbl : blocks sh C d' = blocks sh C d := by unfold blocks; rw [hn]; exact hupto _ (Nat.le_refl _)
  have hft : feet sh C d' = feet sh C d := by
    unfold feet; rw [hn]
    exact congrArg List.flatten (List.map_congr_left fun j hj => (hslot j (List.mem_range.mp hj)).2)
  refine ⟨⟨?_, ?_, hW ▸ hq.wNw, hW ▸ hq.wG, hdf.trans hq.df, hp ▸ hW ▸ hq.sW, ?_, hp ▸ hn ▸ hq.tNw,
    hp ▸ hn ▸ hW ▸ hq.tW, hp ▸ hn ▸ hq.tG, fun b hb => ?_, hbl ▸ hq.dist, fun i hi v hv l as hs => ?_,
    fun i hi v hv l as hs => ?_⟩, hbl, by unfold foot2; rw [hp, hn, hbl, hft]⟩
  · rw [hr]; exact hq.sp
  · rw [hW, ← hWd]; rw [show stack + sh.D + sh.P + 8 + 8 = stack + sh.D + sh.P + 16 by omega] at hw; exact hw
  · rw [hp, hn]; exact fun j hj => by rw [hst j hj]; exact hq.tMap j hj
  · rw [hbl] at hb
    obtain ⟨h0, hlv, hmp, hnw, hg, hwb, htb⟩ := hq.own b hb
    refine ⟨h0, (hl b hb).trans hlv, fun j hj => ?_, hnw, hg, hW ▸ hwb, hp ▸ hn ▸ htb⟩
    rw [hbm b hb j hj]; exact hmp j hj
  · rw [hn] at hi
    exact (hcall i hi v hv l as hs).1
  · rw [hn] at hi
    rw [(hcall i hi v hv l as hs).2.2, hupto _ (by have := slot_le hi hv; omega), hW]
    exact hq.cfoot i hi v hv l as hs

/-- **A `DropCallLoop` slice drop as a callee.** -/
def loopCallee2 (sh : Shape) (C : Nat → Callee) (hoff : offOk sh = true) (hao : argsOff sh = true)
    (hC : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      (C v).K ≤ stack + sh.D ∧ ∀ r ∈ (C v).args, r ∈ as.map Prod.fst) : Callee where
  K := stack + sh.D + sh.P + 8
  args := [.rdi, .rsi]
  Q := Pre sh C
  blk := blocks sh C
  foot := foot2 sh C
  stable := fun hq hr ha hdf hf hl hw => stable2 hoff hao hC hq hr ha hdf hf hl hw

/-- Its contract as a callee's. -/
theorem loop_spec2 [XHostV] {sh : Shape} {C : Nat → Callee} (hoff : offOk sh = true) (hao : argsOff sh = true)
    (hC : ∀ v < sh.steps.length, ∀ l as, stepAt sh v = .call l as →
      (C v).K ≤ stack + sh.D ∧ ∀ r ∈ (C v).args, r ∈ as.map Prod.fst) {e : Int64}
    (h : Spec e (Pre sh C) (Post sh C)) :
    Spec e (loopCallee2 sh C hoff hao hC).Q
      (CPost (loopCallee2 sh C hoff hao hC).K (loopCallee2 sh C hoff hao hC).blk) :=
  spec_post h fun m _ _ ⟨he, hc⟩ => ⟨by
    show Eff m _ (blocks sh C m) (rspOf m - BitVec.ofNat 64 (stack + sh.D + sh.P + 8)) (stack + sh.D + sh.P + 8)
    have : rspOf m - BitVec.ofNat 64 (stack + sh.D + sh.P + 8) = W sh m := by
      unfold W F
      rw [BitVec.sub_sub, ← BitVec.ofNat_add, show sh.P + 8 + (stack + sh.D) = stack + sh.D + sh.P + 8 by omega]
    rw [this]; exact he, hc⟩

end

end

end X86.Pilot.DropCallLoop
