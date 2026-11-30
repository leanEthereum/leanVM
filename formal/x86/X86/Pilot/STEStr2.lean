module

public import X86.Pilot.STEStr
public import X86.Pilot.STEModel2

/-!
# `Hints::extend`: `Hints::stream` in the hints' terms, its postcondition

`SC.post`: after `Hints::stream` the hints hold `hApp H name []` (stream `name` found, or appended empty), RAX stream
`i`'s header, with `hApp H name es = appI _ i es` for every `es`; separated with the header and `R`; every new block's
byte an old block's or not data memory; the frame; what keeps a block (`BK`).
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

theorem appI_nil (H : List Strm) (i : Nat) : appI H i [] = H := by
  unfold appI
  rw [show (fun s : Strm => (s.1, s.2 ++ ([] : List (List V)))) = id from funext fun s => by simp]
  exact List.modify_id i H

variable [AllocModel]

section
variable {m1 mS : MachineData} {H : List Strm} {R : List (BitVec 64 × Nat)}

/-- **After `Hints::stream`**, in the hints' terms. -/
theorem SC.post (c : SC m1 H R) (hq : STStream.Post m1 mS) : ∃ i,
    (∀ es, hApp H (nm1 m1) es = appI (hApp H (nm1 m1) []) i es) ∧ i < (hApp H (nm1 m1) []).length ∧
      HintsAt mS.dmem (STStream.vOf m1) (hApp H (nm1 m1) []) ∧ reg mS .rax = sA mS.dmem (STStream.vOf m1) i ∧
      Sep ((STStream.vOf m1, 24) :: hBlksOf mS.dmem (STStream.vOf m1) (hApp H (nm1 m1) []) ++ R) ∧
      (∀ r ∈ hBlksOf mS.dmem (STStream.vOf m1) (hApp H (nm1 m1) []), ∀ t < r.2,
        InAny (hBlksOf m1.dmem (STStream.vOf m1) H) (r.1 + BitVec.ofNat 64 t) ∨
          m1.dmem.get? (r.1 + BitVec.ofNat 64 t) = none) ∧
      SameOutside m1.dmem mS.dmem (fun q => InRange (STStream.vOf m1) 24 q ∨
        InAny (hBlksOf m1.dmem (STStream.vOf m1) H) q ∨ InRange base size q ∨
        InRange (STStream.W m1) (stack + 280) q ∨ m1.dmem.get? q = none) ∧
      KeptOut m1.dmem mS.dmem (InAny (hBlksOf m1.dmem (STStream.vOf m1) H)) ∧
      ∀ r : BitVec 64 × Nat, (r.2 ≠ 0 → Mapped m1.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 base size) →
        SR r (STStream.vOf m1, 24) → SR r (blkR m1.dmem (STStream.vOf m1) 48) →
        (∀ t < r.2, ¬InRange (STStream.W m1) (stack + 280) (r.1 + BitVec.ofNat 64 t)) → BK m1.dmem mS.dmem r := by
  obtain ⟨hsv, hc⟩ := hq
  have wN : NoWrap (STStream.W m1) (stack + 280) := c.stk.wNw.mono (by omega)
  have win : ∀ r ∈ (STStream.vOf m1, 24) :: hBlksOf m1.dmem (STStream.vOf m1) H, ∀ t < r.2,
      ¬InRange (STStream.W m1) (stack + 280) (r.1 + BitVec.ofNat 64 t) := fun r hr t ht => by
    have rN : NoWrap r.1 r.2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact c.vN
      · exact (blks_own c.hints r hr (by omega)).2.1
    exact not_inRange_of_apart ((c.win r hr (by omega)).mono (Nat.le_refl _) (by omega)) rN wN ht
  rcases hidx : STStream.idxOf m1 with _ | i
  · rw [hidx] at hc
    obtain ⟨q, pp⟩ := pp_iff.mp hc
    have mc : MC m1 mS H R q := ⟨c.hints, c.sep, c.vM, c.vN, c.vG, c.rOk, win, pp, by have := c.n32; omega⟩
    have hf : H.findIdx? (·.1 == nm1 m1) = none := by rw [← c.idx]; exact hidx
    have hH1 : hApp H (nm1 m1) [] = H ++ [(nm1 m1, [])] := by rw [hApp_miss hf, appI_nil]
    obtain ⟨-, hq1, -, -, -, -, -, hfr, hrax⟩ := pp
    refine ⟨H.length, fun es => by rw [hH1, hApp_miss hf], by rw [hH1]; simp, by rw [hH1]; exact mc.hints1, ?_,
      by rw [hH1]; exact mc.sep1, by rw [hH1]; exact mc.new1, fun a ha => hfr a fun h => ha ?_,
      fun a ha => hsv.2.1 a fun h => ha ⟨_, mem_blk0, h⟩, fun r hr hv hO hW => mc.bk_of hr hv hO hW⟩
    · rw [hrax, mc.len]
      unfold sA hEnt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rcases h with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨_, mem_blk0, h⟩)
      · obtain ⟨t, ht, rfl⟩ := PushSiteKit.of_inRange h
        rcases mc.newb t ht with h' | h'
        · exact .inr (.inl ⟨_, mem_blk0, h'⟩)
        · exact .inr (.inr (.inr (.inr h')))
      · by_cases hn : STStream.nOf m1 = 0
        · rw [hn] at h
          unfold InRange at h
          omega
        · refine .inr (.inr (.inr (.inr ?_)))
          rcases e : m1.dmem.get? a with _ | x
          · rfl
          · exact absurd h (STStream.notFresh (hq1 hn).1 (by rw [e]; rfl))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
  · rw [hidx] at hc
    obtain ⟨hrax, hfr, hk, hl⟩ := hc
    have hf : H.findIdx? (·.1 == nm1 m1) = some i := by rw [← c.idx]; exact hidx
    have hH1 : hApp H (nm1 m1) [] = H := by rw [hApp_hit hf, appI_nil]
    have hi : i < H.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hf).1
    have kb : ∀ {a : BitVec 64} {n : Nat}, (∀ t < n, ¬InRange (STStream.W m1) (stack + 280)
        (a + BitVec.ofNat 64 t)) → KB m1.dmem mS.dmem a n := fun hW t ht => hfr _ (hW t ht)
    have bk : ∀ r : BitVec 64 × Nat, (∀ t < r.2, ¬InRange (STStream.W m1) (stack + 280)
        (r.1 + BitVec.ofNat 64 t)) → BK m1.dmem mS.dmem r := fun r hW _ => ⟨kb hW, hl r.1⟩
    obtain ⟨-, hS⟩ := sep_cons.mp c.sep
    have hv : KB m1.dmem mS.dmem (STStream.vOf m1) 24 :=
      kb (a := STStream.vOf m1) (n := 24) fun t ht => win _ List.mem_cons_self t ht
    obtain ⟨HS, BS⟩ := hints_keep c.hints (List.pairwise_append.mp hS).1 hv
      fun r hr => bk r (win r (List.mem_cons_of_mem _ hr))
    have pv : ptrAt mS.dmem (STStream.vOf m1) = ptrAt m1.dmem (STStream.vOf m1) :=
      (hdr_at (x := STStream.vOf m1) (x' := STStream.vOf m1) hv (Nat.le_refl 24)).2.1
    refine ⟨i, fun es => by rw [hH1, hApp_hit hf], by rw [hH1]; exact hi, by rw [hH1]; exact HS, ?_,
      by rw [hH1, BS]; exact c.sep, fun r hr t ht => ?_, fun a ha => hfr a fun h => ha (.inr (.inr (.inr (.inl h)))),
      KeptOut.of_kept hk _, fun r _ _ _ hW => bk r hW⟩
    · rw [hrax]
      unfold sA hEnt STStream.ptrM
      rw [pv, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hH1, BS] at hr
      exact .inl ⟨r, hr, inRange_self ht⟩

end

end

end X86.Pilot.STE
