module

public import X86.Pilot.ReadOwnA
public import X86.Pilot.StoreB

/-!
# `Mem::read` under `AtO`: the exits' frame, `cA`'s regions

`frame_post`: an exit's `AtO.exit` frame over the erased entry, its ranges classified, as the contract's `Fr`.
`ret_eq`: the return address read from the erased entry. `CA`: `cA`'s regions and the cell's places.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

theorem eq8 (x : BitVec 64) (hx : x.toNat < 256) (n : Nat) (hn : n < 256) :
    CmpOp.apply .eq .W8 x (BitVec.ofNat 64 n) = decide (x = BitVec.ofNat 64 n) := by
  by_cases h : x = BitVec.ofNat 64 n
  · subst h
    simp [CmpOp.apply]
  · simp only [CmpOp.apply, h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h2
    apply h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h2
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    omega

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : x = y
  · subst h
    simp
  · simp [h]

variable [AllocModel]

/-- The return address's bytes are in the stack range. -/
theorem inW_ret {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 8) :
    InRange (W 376 m) (stack + 384) (rspOf m + BitVec.ofNat 64 i) := by
  have h1 := hpre.stk.sp
  have h2 := hpre.stk.nat.1
  have h3 := hpre.stk.wNw
  unfold NoWrap at h3
  have e : rspOf m + BitVec.ofNat 64 i = W 376 m + BitVec.ofNat 64 (stack + 376 + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e, off_in (by omega)]
  omega

/-- The return address through the erasure. -/
theorem ret_eq {m : MachineData} (hpre : Pre m) : retOf (m0' m) = retOf m := by
  unfold retOf
  rw [show rspOf (m0' m) = rspOf m from rfl, loadInt_congr (d := m.dmem) (d' := (m0' m).dmem) fun i hi =>
    eraseM_out (notX_W hpre _ (inW_ret hpre hi))]

/-- **An exit's frame**: `AtO.exit`'s over the erased entry, its ranges in `Fr`. -/
theorem frame_post {m : MachineData} (hpre : Pre m) {d' : DataMem} {dA : DataMem} {R : BitVec 64 → Prop}
    (hE : SameOutside (m0' m).dmem d'
      (fun q => R q ∨ InOuter (allocO (m0' m) 48 328) q ∨ (m0' m).dmem.get? q = none))
    (hR : ∀ q, R q → Fr m dA q) : SameOutside m.dmem d' (Fr m dA) := by
  have h1 := hpre.stk.sp
  have h2 := hpre.stk.nat.1
  have h3 := hpre.stk.wNw
  unfold NoWrap at h3
  refine (erase_frame hE).mono fun q hq => ?_
  rcases hq with (hq | hq | hq) | hq
  · exact hR q hq
  · obtain ⟨o, ho, hin⟩ := hq
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · right; right; right; right; right; right
      dsimp only at hin
      rw [show winBase (m0' m) 48 328 = W 376 m from win_eq m] at hin
      unfold InRange at hin ⊢
      omega
    · exact .inr (.inr (.inr (.inr (.inr (.inl hin)))))
  · unfold m0' at hq
    rw [eraseM_get] at hq
    split at hq
    · rename_i hx
      exact .inr (.inr (.inr (.inl hx)))
    · exact .inr (.inr (.inr (.inr (.inl hq))))
  · exact .inr (.inr (.inr (.inl hq)))

/-! ## `cA`'s regions -/

/-- `cA`'s regions: the frame, `self`, the cell; the cell's places. -/
structure CA (m : MachineData) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  regs : cA.regions g = [(rspOf m - BitVec.ofNat 64 48, 56), (MOf m, 144), (g 18, 21)]
  cM : Mapped d (g 18) 21
  cN : NoWrap (g 18) 21
  cMA : Apart (g 18) 21 (MOf m) 144
  cF : Apart (g 18) 21 (rspOf m - BitVec.ofNat 64 48) 56
  cW : Apart (g 18) 21 (W 376 m) (stack + 328)
  cG : Apart (g 18) 21 base size

section
variable [XHostV] {k : Nat}

theorem ca_of {m : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA P g st) : CA m g st.data.dmem := by
  have h17 : g 17 = rspOf m - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = MOf m := hA.fixed.regs .rdi
  have hr : cA.regions g = [(rspOf m - BitVec.ofNat 64 48, 56), (MOf m, 144), (g 18, 21)] := by
    show [(g 17, 56), (g 5, 144), (g 18, 21)] = _
    rw [h17, h5]
  have b0 : (cA.regions g)[0]? = some (rspOf m - BitVec.ofNat 64 48, 56) := by rw [hr]; rfl
  have b1 : (cA.regions g)[1]? = some (MOf m, 144) := by rw [hr]; rfl
  have b2 : (cA.regions g)[2]? = some (g 18, 21) := by rw [hr]; rfl
  refine ⟨hr, fun i hi => hA.wf.mapped 2 _ _ b2 i hi, hA.wf.noWrap 2 _ _ b2,
    hA.wf.disjoint 2 1 _ _ _ _ (by decide) b2 b1, hA.wf.disjoint 2 0 _ _ _ _ (by decide) b2 b0, ?_,
    hA.outer 2 _ _ b2 _ (reg_memO _ _ _)⟩
  have := hA.outer 2 _ _ b2 _ (win_memO _ _ _)
  rwa [show winBase (m0' m) 48 328 = W 376 m from win_eq m] at this

end

end

end X86.Pilot.ReadOwn
