module

public import X86.Pilot.ExecScalarsRowCopy3

/-!
# `cpu::execute::execute_scalars`: `tr_app`

After the copy and the length's write (`len + 3 + n`), the trace is the row appended to table `t`.
-/

namespace X86.Pilot.ExecScalarsRowCopy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsMvKeep X86.Pilot.ExecScalarsMemCall

@[expose] public section

variable [AllocModel] [XHostV]

section
variable {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S} {st0 st : MachineState}
  (hM : McAt GR k m s r st0 st) {d1 : DataMem}
  (h1 : SameOutside st.data.dmem d1 fun q => InRange (at' (Fr m) (752 + 24 * r.1)) 8 q)
include hM h1

theorem y_same : SameOutside st0.data.dmem d1 (Y m st0.data.dmem s r) := fun q hq =>
  (h1 q fun h => hq (.inr (.inr h))).trans (hM.same q fun h => hq (h.elim .inl fun h => .inr (.inl h)))

/-- **The trace after the row**: table `t` with the row appended. -/
theorem tr_app (hlen : lenAt d1 (tv (Fr m) r.1) = (s.tr.rows r.1).length + (3 + rowW r.1)) :
    trOf d1 (at' (Fr m) 736) = ⟨upd s.tr.rows r.1 (s.tr.rows r.1 ++ rowL s r), (trCounted s).bc⟩ := by
  have hC := hM.cp
  have bd := hC.bd
  have hs := bd.stk
  have hr := bd.rep
  have ht := hC.wid.1
  have hn := rowW_le r.1
  have hX := y_same hM h1
  have hT0 : trOf st0.data.dmem (at' (Fr m) 736) = trCounted s := hC.dec.2.2.2
  have fa' : ∀ o n, o + n ≤ 1744 → (o + n ≤ 752 + 24 * r.1 ∨ 760 + 24 * r.1 ≤ o) →
      Agree st0.data.dmem d1 (at' (Fr m) o) n := fun o n hon hh i hi => hX _ (notY_fr hM hon hh hi)
  have oa' : ∀ b, Other GR st0.data.dmem (Fr m) (ctx m).nops r.1 b → Agree st0.data.dmem d1 b.1 b.2 :=
    fun b hb i hi => hX _ (notY_oth hM hb hi)
  have hLen : lenAt st0.data.dmem (tv (Fr m) r.1) = (s.tr.rows r.1).length := len_dec hT0 ht
  have eR : s.tr.rows = (trOf st0.data.dmem (at' (Fr m) 736)).rows := by rw [hT0]; rfl
  have eB : (trCounted s).bc = (trOf st0.data.dmem (at' (Fr m) 736)).bc := by rw [hT0]
  rw [eR, eB]
  have hT : ∀ u, at' (at' (Fr m) 736) (24 * u) = at' (Fr m) (736 + 24 * u) := fun u => at_add _ _ _
  have h144 : at' (at' (Fr m) 736) 144 = at' (Fr m) 880 := at_add _ _ _
  have hroom := hC.room
  have hv : VecAt st0.data.dmem (tv (Fr m) r.1) 4 := hr.rows r.1 ht
  have hc0 : capAt st0.data.dmem (tv (Fr m) r.1) ≠ 0 := by omega
  obtain ⟨-, -, -, bN, -, -⟩ := hv.own hc0
  have hcap := hv.capOk
  unfold NoWrap at bN
  -- a byte of the block is not in the length word
  have nLW : ∀ j, j < capAt st0.data.dmem (tv (Fr m) r.1) * 4 →
      ¬InRange (at' (Fr m) (752 + 24 * r.1)) 8 (ptrAt st0.data.dmem (tv (Fr m) r.1) + BitVec.ofNat 64 j) :=
    fun j hj h => by
      obtain ⟨hk, he⟩ := inRange_eq h
      have h2 := win_some bd (fr_win hs (o := 752 + 24 * r.1) (n := 8) (by omega) hk)
      rw [he, blk_fresh hM hj] at h2
      exact absurd h2 (by decide)
  unfold trOf
  congr 1
  · funext u
    unfold upd
    by_cases hut : u = r.1
    · subst hut
      simp only [ht, ↓reduceIte, hT]
      have hP : ptrAt d1 (at' (Fr m) (736 + 24 * r.1)) = ptrAt st0.data.dmem (at' (Fr m) (736 + 24 * r.1)) :=
        (fa' (736 + 24 * r.1) 16 (by omega) (.inl (by omega))).atR (o := 8) (by decide)
      have hL1 : lenAt d1 (at' (Fr m) (736 + 24 * r.1)) = (s.tr.rows r.1).length + (3 + rowW r.1) := hlen
      have hL0 : lenAt st0.data.dmem (at' (Fr m) (736 + 24 * r.1)) = (s.tr.rows r.1).length := hLen
      rw [hP, hL1, hL0, u32s_add]
      congr 1
      · refine u32s_congr fun i hi => hX _ fun h => ?_
        have hi' : i < capAt st0.data.dmem (tv (Fr m) r.1) * 4 := by omega
        have hf : m.dmem.get? (ptrAt st0.data.dmem (tv (Fr m) r.1) + BitVec.ofNat 64 i) = none := blk_fresh hM hi'
        rcases h with h | h | h
        · have := win_some bd (scr_win hs (.inr h))
          rw [show ptrAt st0.data.dmem (at' (Fr m) (736 + 24 * r.1)) = ptrAt st0.data.dmem (tv (Fr m) r.1) from rfl,
            hf] at this
          exact absurd this (by decide)
        · obtain ⟨j, hj1, hj2, he⟩ := dst_blk hM h
          have := congrArg BitVec.toNat he
          rw [show ptrAt st0.data.dmem (at' (Fr m) (736 + 24 * r.1)) = ptrAt st0.data.dmem (tv (Fr m) r.1) from rfl,
            X86.Sym.toNat_add_ofNat _ _ (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)] at this
          omega
        · exact nLW i hi' h
      · apply List.ext_getElem (by simp [rowL_len, hC.wid.2])
        intro i h1' h2'
        rw [List.getElem_map, List.getElem_range]
        have hi : i < 3 + rowW r.1 := by simpa using h1'
        have e : at' (ptrAt st0.data.dmem (at' (Fr m) (736 + 24 * r.1))) (4 * ((s.tr.rows r.1).length + i)) =
            at' (dstA st0.data.dmem m r.1 (s.tr.rows r.1).length) (4 * i) := by
          unfold dstA tv; rw [at_add, Nat.mul_add]
        have hA : Agree st.data.dmem d1 (at' (dstA st0.data.dmem m r.1 (s.tr.rows r.1).length) (4 * i)) 4 :=
          fun j hj => h1 _ fun h => by
            have hin : InRange (dstA st0.data.dmem m r.1 (s.tr.rows r.1).length) (12 + 4 * rowW r.1)
                (at' (dstA st0.data.dmem m r.1 (s.tr.rows r.1).length) (4 * i) + BitVec.ofNat 64 j) := by
              unfold at' InRange
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
              omega
            obtain ⟨j', -, hj', he⟩ := dst_blk hM hin
            rw [he] at h
            exact nLW j' hj' h
        rw [e]
        unfold u32
        rw [hA.wdN (Nat.le_refl 4)]
        have hc := hM.copy i hi
        unfold u32 at hc
        rw [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some]
    · simp only [hut, ↓reduceIte]
      by_cases hu : u < 6
      · simp only [hu, ↓reduceIte, hT]
        have hA := fa' (736 + 24 * u) 24 (rows_ok u hu).1 (by
          rcases Nat.lt_or_gt_of_ne hut with h | h
          · exact .inl (by omega)
          · exact .inr (by omega))
        obtain ⟨-, hp, hl⟩ := vec_hdr hA
        rw [hp, hl]
        exact u32s_congr (agree_mono (oa' _ (.row hu hut)) (vec_part (hr.rows u hu)))
      · simp only [hu, ↓reduceIte]
  · funext i
    rw [h144]
    have hA := fa' 880 24 (by decide) (.inr (by omega))
    obtain ⟨-, hp, hl⟩ := vec_hdr hA
    rw [hp, hl]
    by_cases hi : i < lenAt st0.data.dmem (at' (Fr m) 880)
    · simp only [hi, ↓reduceIte]
      exact Agree.u4 (agree_mono (oa' _ (.bc ht)) (vec_part hr.bc)) (by omega)
    · simp only [hi, ↓reduceIte]

end

end

end X86.Pilot.ExecScalarsRowCopy
