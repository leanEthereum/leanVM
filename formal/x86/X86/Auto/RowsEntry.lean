module

public import X86.Auto.RowsInv

/-!
# `PackFold::rows`: the entry
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Code.F.Rows_f717d37b X86.Pilot X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {k : Nat} {m : MachineData}

theorem fb_al (hpre : Pre m) : (rspOf m - BitVec.ofNat 64 fsz).toNat % 2 ^ 4 = 0 := by
  have := fb_nat hpre
  have := hpre.al
  have := r_nat hpre
  show (FB m).toNat % 2 ^ 4 = 0
  omega

/-- **The entry**: the round's head at `j = 0`, `out` a heap range. -/
theorem entry (hp : Placed code k) (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ g, At2H k m fsz (Ow m) cH (IH m) g st ∧ jv g = 0) ⟨m, Host.addrOf k⟩ := by
  have := r_nat hpre
  have := fb_nat hpre
  have := w_nat hpre
  have hfw : Within (FB m) 5296 (W m) 11760 := inStk hpre (by omega) (by omega)
  have hE : At2H k m fsz (Ow m) cE _ _ _ := entryO
    (Env.wf_of ⟨⟨mapped_within hfw hpre.wNw hpre.wMap, nowrap_within hfw hpre.wNw⟩, trivial⟩
      (List.pairwise_singleton _ _))
    (fun r b n hb o ho => by
      simp only [Ow, List.mem_singleton] at ho
      subst ho
      match r, hb with
      | 0, hb =>
        simp only [Cut2.entry, Cut.entry, Cut.regions, List.map, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        unfold Apart
        right
        show (W m).toNat + 6464 ≤ (FB m).toNat
        omega)
    (fun o ho => by
      simp only [Ow, List.mem_singleton] at ho
      subst ho
      show (W m).toNat + 6464 ≤ 2 ^ 64
      omega)
  refine At2H.walkAl hp hE rfl (fb_al hpre) wE (by walk_ret) ?_
  auto_leaves (fail "no return")
    (auto_add hE cH (IH m) [IH, Args, Done, jv, outH] with named
     all_goals try rw [rcx16 hpre]
     · exact hpre.oNw
     · exact hpre.oMap.of_kept (hm.kept hE.wf)
     · intro _ o ho
       simp only [Ow, List.mem_singleton] at ho
       subst ho
       exact apart_le hpre.oW (show 6464 ≤ 11760 by decide)
     · exact sep_frame rfl (by auto_vc; exact out_fb hpre)
     · intro _ _ x hx
       simp at hx)
    (fail "no call")

end

end

end X86.Auto.Rows
