module

public import X86.Auto.RowsM

/-!
# `PackFold::rows`: the round's end and the contract
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Code.F.Rows_f717d37b X86.Pilot X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- The footprint is what `Post` lets change. -/
theorem foot_wr (hpre : Pre m) {a : BitVec 64} (h : Foot m fsz (Ow m) [(outP m, 16 * outN m)] a) : Wr m a := by
  have := r_nat hpre
  have := w_nat hpre
  rcases h with h | ⟨o, ho, h⟩ | ⟨o, ho, h⟩
  · left
    unfold fsz at h
    rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  · simp only [Ow, List.mem_singleton] at ho
    subst ho
    left
    simp only at h
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  · simp only [List.mem_singleton] at ho
    subst ho
    exact .inr h

/-- **Back from `map_sums` for half 1**: the next round's head, or the return after the last round. -/
theorem m1Step (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m fsz (Ow m) (cM 1) (IM1 m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m fsz (Ow m) cH (IH m) g' st' ∧ jv g' = jv g + 64) st := by
  have hI : IM1 m g st.data := hA.p
  obtain ⟨hargs, hctr, h26, hdone⟩ := hI
  have hj : (g 22).toNat % 64 = 0 ∧ (g 22).toNat < 1600 := hargs.2.2.2.2
  have hH := heapH (c := cM 1) rfl (k := k) (g := g) (d := st.data) hargs hpre
  refine At2H.walkAl hp hA rfl (fb_al hpre) wM1 (by walk_ret) ?_
  auto_leaves
    (auto_ret hA
     have hK := hH ▸ At2H.keepLeaf hA hm m1Off1 (writesWithin_limOf _)
     refine .inl ⟨h1, h2, ⟨fun i hi b hb => ?_, h4.mono fun a h => foot_wr hpre (hH ▸ h), h3⟩⟩
     auto_vc [jv]
     have h23 : (g 23).toNat = 0 := by rw [hc]; rfl
     have hD := done_keep hpre hdone (by omega) (by omega) fun a ha => hK _ (List.mem_singleton_self _) a ha
     rw [show (g 22).toNat + 64 = 1600 by omega] at hD
     have := hD (i / 1600) (by omega) (i % 1600) (by split <;> omega) b hb
     rwa [show 1600 * (i / 1600) + i % 1600 = i by omega] at this)
    (auto_to hA cH (IH m) [IH, Args, jv]
     have hK := hH ▸ At2H.keepLeaf hA hm m1Off0 (writesWithin_limOf _)
     have e : (g 26).toNat = (g 22).toNat + 64 := by rw [h26, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
     rw [e]
     exact done_keep hpre hdone (by omega) (by omega) fun a ha => hK _ (List.mem_singleton_self _) a ha)
    (fail "no call")

/-- **`PackFold::rows`' contract**, from `transpose_bytes`' and `map_sums`' contracts at their labels. -/
theorem spec (hp : Placed code k)
    (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post)
    (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post) : Spec (Host.addrOf k) Pre Post := fun m hpre =>
  (entry hp hpre).bind fun _ ⟨g, hH, _⟩ =>
    Sym.loop (Q := Ret m) (fun n st => ∃ g, n = 25 - jv g / 64 ∧ At2H k m fsz (Ow m) cH (IH m) g st)
      (fun _ _ ⟨g, hn, hH⟩ =>
        (hStep hp htb hpre hH).bind fun _ ⟨_, h0, e0⟩ =>
        (t0Step hp htb hpre h0).bind fun _ ⟨_, h1, e1⟩ =>
        (t1Step hp htb hpre h1).bind fun _ ⟨_, h2, e2⟩ =>
        (t2Step hp htb hpre h2).bind fun _ ⟨_, h3, e3⟩ =>
        (t3Step hp hms hpre h3).bind fun _ ⟨_, h4, e4⟩ =>
        (m0Step hp hms hpre h4).bind fun _ ⟨_, h5, e5⟩ =>
        (m1Step hp hpre h5).mono fun _ h => h.elim .inl fun ⟨g7, h7, e7⟩ => .inr ⟨_, by
          have := hH.p.1.2.2.2.2
          have := h7.p.1.2.2.2.2
          simp only [jv] at *
          omega, g7, rfl, h7⟩) ⟨g, rfl, hH⟩

end

end

end X86.Auto.Rows
