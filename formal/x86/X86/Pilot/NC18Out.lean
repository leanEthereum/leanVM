module

public import X86.Pilot.NC18Disp

/-!
# `build_leaves`' pool task: a row out

`fixNext`: row `r` written, the rows `lo..r + 1` and the frame of row `r + 1`. `retOf`: the last row out, the
postcondition. `ev_shl7`, `rowE`: the row's address. `after1Step`: the row's call's leaves into `out[r]`, to row
`r + 1`'s head or the return.
-/

namespace X86.Pilot.NC18Out

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp X86.Cfg

@[expose] public section

variable [XHostV]

/-- **Row `r` written**: the rows `lo..r + 1`, the frame of row `r + 1`. -/
theorem fixNext {m d d' : MachineData} (hpre : Pre m) {r : Nat} (hfx : Fix m r d)
    (hf : SameOutside d.dmem d'.dmem (fun q => InRange (K m) 1456 q ∨ InRange (rowP m r) 128 q))
    (hrow : ∀ e < 8, ∀ c < 2, word d'.dmem (rowA m r e c) = rowW m r e c) :
    (∀ k', loN m ≤ k' → k' < r + 1 → ∀ e < 8, ∀ c < 2, word d'.dmem (rowA m k' e c) = rowW m k' e c) ∧
      SameOutside m.dmem d'.dmem (Xk m (r + 1)) := by
  have h1 := hfx.ge
  have h2 := hfx.lt
  obtain ⟨-, rN, -, rE⟩ := mapRow hpre (Kept.refl _) h1 h2
  have o1 := hpre.oNw
  unfold NoWrap at o1 rN
  unfold outN at o1
  refine ⟨fun k' g1 g2 e he c hc => ?_, (hfx.fr.trans hf).mono fun q h => ?_⟩
  · rcases Nat.lt_or_ge k' r with hlt | hge
    · rw [hf.word fun j hj hy => ?_]
      · exact hfx.done k' g1 hlt e he c hc
      rcases hy with hy | hy
      · exact rowsK hpre g1 (by omega) he hc j hj (hy.mono (by decide))
      · obtain ⟨-, rN', -, rE'⟩ := mapRow hpre (Kept.refl _) g1 (by omega)
        unfold NoWrap at rN'
        rw [rowA_eq, BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega),
          toNat_add_ofNat _ _ (by omega)] at hy
        omega
    · obtain rfl : k' = r := by omega
      exact hrow e he c hc
  · rcases h with (h | h) | (h | h)
    · exact .inl h
    · exact .inr (h.mono (by omega))
    · exact .inl h
    · rw [inRange_iff (by omega)] at h
      refine .inr ?_
      rw [inRange_iff (by omega)]
      omega

/-- **The last row out**: the postcondition. -/
theorem post_of {m d' : MachineData}
    (hd : ∀ k', loN m ≤ k' → k' < hiN m → ∀ e < 8, ∀ c < 2, word d'.dmem (rowA m k' e c) = rowW m k' e c)
    (hf : SameOutside m.dmem d'.dmem (Xk m (hiN m))) (hs : Saved m d') : Post m d' :=
  ⟨fun k h1 h2 e he c hc => hd k h1 h2 e he c hc, hf.mono fun _ h => h.elim (fun h => .inr h)
    fun h => .inl h, hs⟩

omit [XHostV] in
theorem ev_shl7 (x : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * x) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

/-- The row's region apart from the frame. -/
theorem apRow {m : MachineData} (hpre : Pre m) {r : Nat} (h1 : loN m ≤ r) (h2 : r < hiN m) :
    Apart (B m) 360 (rowP m r) 128 := by
  obtain ⟨g1, -, -, -⟩ := geo hpre
  obtain ⟨-, -, a, -⟩ := mapRow hpre (Kept.refl _) h1 h2
  unfold Apart at a ⊢
  omega

/-- The rows' words of the row region `rr` from the words `src` of the frame. -/
theorem rowW_of {m d : MachineData} {r : Nat} {E : Env} {S : SState} (hwf : E.WF) (hm : Match E S d) {rr : Nat}
    (hr : S.regions[rr]? = some 128) (hb : E.regions[rr]? = some (rowP m r, 128)) {src : Nat → Sym}
    (hok : rowOk S rr src = true) {v : Nat → Nat → BitVec 64}
    (hsrc : ∀ e < 8, ∀ c < 2, (src (2 * e + c)).eval E = v e c) :
    ∀ e < 8, ∀ c < 2, word d.dmem (rowA m r e c) = v e c := by
  intro e he c hc
  rw [rowA_eq, show 16 * e + 8 * c = 8 * (2 * e + c) by omega, hm.word hwf hr hb (by omega)]
  have := List.all_eq_true.mp hok (2 * e + c) (List.mem_range.mpr (by omega))
  rw [beq_iff_eq.mp this]
  exact hsrc e he c hc

end

end X86.Pilot.NC18Out
