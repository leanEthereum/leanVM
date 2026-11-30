module

public import X86.Pilot.STHMiss4

/-!
# `Hints::push`'s postcondition: the machines around `Hints::stream`

`winK`: `Hints::push`'s and `Hints::stream`'s windows lie in the caller's (`W K m`), so a range apart from it misses
them (`notWin`). `idx_eq`: `Hints::stream`'s search is `hPush`'s `findIdx?`.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

theorem bytesAt_eq (d : DataMem) (p : BitVec 64) (n : Nat) : bytesAt d p n = bytesOf d p n := rfl

theorem bytes_beq (d : DataMem) (P nm : BitVec 64) (L n : Nat) :
    (bytesOf d P L == bytesOf d nm n) = (decide (L = n) && decide (bytesOf d P n = bytesOf d nm n)) := by
  by_cases hL : L = n
  · subst hL
    by_cases he : bytesOf d P L = bytesOf d nm L <;> simp [he]
  · have : bytesOf d P L ≠ bytesOf d nm n := fun he => hL (by simpa [bytesOf] using congrArg List.length he)
    simp [hL, this]

variable [AllocModel]

section
variable {K : Nat} {hs : List Strm} {m m1 : MachineData}

/-- The callees' windows lie in the caller's. -/
theorem winK (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) {b : BitVec 64}
    (hb : InRange (STPush.W m) (stack + 328) b ∨ InRange (STStream.W m1) (stack + 280) b) :
    (W K m).toNat ≤ b.toNat ∧ b.toNat < (W K m).toNat + (stack + K + 8) := by
  have hs' := h.stk
  obtain ⟨hWK, -⟩ := hs'.nat
  have h0 := hs'.sp
  have w0 := hs'.wNw
  unfold NoWrap at w0
  have hB : (STPush.B m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have hW3 : (STPush.W m).toNat = (rspOf m).toNat - (stack + 328) := toNat_below (by omega)
  have hW1 : (STStream.W m1).toNat = (rspOf m).toNat - 48 - (stack + 280) := by
    show (rspOf m1 - BitVec.ofNat 64 (stack + 280)).toNat = _
    rw [hA.rsp, toNat_below (by omega_only [hB, h0, hK]), hB]
  rcases hb with hb | hb
  · rw [inRange_iff (by omega_only [hW3, h0, w0, hWK, hK])] at hb
    omega_only [hb, hW3, hWK, h0, hK]
  · rw [inRange_iff (by omega_only [hW1, h0, w0, hWK, hK])] at hb
    omega_only [hb, hW1, hWK, h0, hK]

/-- A range apart from the caller's window misses the callees'. -/
theorem notWin (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) {a : BitVec 64} {n : Nat}
    (hN : NoWrap a n) (hW : Apart a n (W K m) (stack + K + 8)) {t : Nat} (ht : t < n) :
    ¬InRange (STPush.W m) (stack + 328) (a + BitVec.ofNat 64 t) ∧
      ¬InRange (STStream.W m1) (stack + 280) (a + BitVec.ofNat 64 t) := by
  have e1 : (a + BitVec.ofNat 64 t).toNat = a.toNat + t := by unfold NoWrap at hN; exact toNat_add_ofNat _ _ (by omega)
  unfold Apart at hW
  exact ⟨fun hb => by have := winK hK h hA (.inl hb); omega, fun hb => by have := winK hK h hA (.inr hb); omega⟩

/-- **`Hints::stream`'s search is `hPush`'s.** -/
theorem idx_eq (hsz : 0 < size) (hK : 328 ≤ K) (h : HPush.Pre K hs m) (hA : STPush.AtCall m m1) :
    STStream.idxOf m1 = hs.findIdx? (·.1 == HPush.nameOf m) := by
  have F := far_of hsz h
  obtain ⟨hv, hl, he⟩ := hintsAt_iff.mp h.hints
  have hrdi : STStream.vOf m1 = HPush.hOf m := hA.rdi
  have hn : STStream.nOf m1 = HPush.nlOf m := by unfold STStream.nOf HPush.nlOf; rw [hA.rdx]
  have hnm : STStream.nmOf m1 = HPush.nmOf m := hA.rsi
  obtain ⟨-, -, e16⟩ := hdr hK h F hA
  have hlen : STStream.lenM m1 = hs.length := by unfold STStream.lenM; rw [hrdi, e16, hl]
  have bat : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (W K m) (stack + K + 8) →
      bytesOf m1.dmem a n = bytesOf m.dmem a n := fun hN hW =>
    List.map_congr_left fun i hi => by rw [at_get hK h.stk hA hN hW (List.mem_range.mp hi)]
  unfold STStream.idxOf STStream.idxIn
  rw [hlen]
  refine (findIdx_eq _ hs _ fun j hj => ?_).symm
  obtain ⟨sp, sl⟩ := str hK h F hA hj
  obtain ⟨n1, nb, -⟩ := he j hj
  unfold STStream.hitAt STStream.ptrM
  rw [hrdi, sp, sl, hn, hnm]
  show _ = (hs[j].1 == bytesAt m.dmem (HPush.nmOf m) (HPush.nlOf m))
  rw [← nb, bytesAt_eq, bytesAt_eq, bytes_beq]
  by_cases hL : lenAt m.dmem (hEnt m.dmem (HPush.hOf m) j) = HPush.nlOf m
  · simp only [hL, decide_true, Bool.true_and]
    by_cases h0 : HPush.nlOf m = 0
    · rw [h0]
      rfl
    have hle := n1.le
    have hc : capAt m.dmem (hEnt m.dmem (HPush.hOf m) j) ≠ 0 := by omega
    obtain ⟨-, -, -, o4, -, -⟩ := n1.own hc
    have bW := F.bW _ (mem_blkN hj) (by rw [blk_of hc]; exact Nat.mul_ne_zero hc (by decide))
    rw [blk_of hc] at bW
    rw [bat (o4.mono (by omega)) (bW.mono (by omega) (Nat.le_refl _)), bat h.nMap.2 (F.nW h0)]
  · simp [hL]

end

end

end X86.Pilot.STHPush
