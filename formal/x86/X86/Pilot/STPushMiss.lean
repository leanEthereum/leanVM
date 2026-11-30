module

public import X86.Pilot.STPushHit

/-!
# `Hints::push`: a miss

`missP`: when `Hints::stream` pushes a new element, its vector at directive 10 is the new element's `[0, 8, 0]`, in
the grown block, which misses the window.
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem elems_len (d : DataMem) (p : BitVec 64) (w n : Nat) : (elems d p w n).length = n := by
  simp [elems]

omit [AllocModel] in
theorem elems_at {d : DataMem} {p : BitVec 64} {w n : Nat} {xs : List (List (BitVec 64))} {x : List (BitVec 64)}
    (h : elems d p w (n + 1) = xs ++ [x]) (hl : xs.length = n) : elem d p w n = x := by
  have h1 := congrArg (·[n]?) h
  simp only [elems, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self n), Option.map_some] at h1
  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self] at h1
  simpa using h1

/-- A window byte that is in a block grown by `Hints::stream`. -/
theorem win_new {m m1 mS : MachineData} (hpre : Pre m) (hA : AtCall m m1)
    (hnb : ∀ i < capAt mS.dmem (reg m .rdi) * 48, ¬InRange (STStream.ptrM m1) (STStream.blkM m1)
      (ptrAt mS.dmem (reg m .rdi) + BitVec.ofNat 64 i) →
        m1.dmem.get? (ptrAt mS.dmem (reg m .rdi) + BitVec.ofNat 64 i) = none)
    {a : BitVec 64} (hwin : ¬Off m a) (hs : (m1.dmem.get? a).isSome) :
    ¬InRange (ptrAt mS.dmem (reg m .rdi)) (capAt mS.dmem (reg m .rdi) * 48) a := fun hin => by
  obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
  rw [e] at hs hwin
  rw [hnb j hj (old_off hpre hA hwin)] at hs
  exact absurd hs (by decide)

/-- **A miss**: the facts at directive 10 for the new element's vector. -/
theorem missP {m m1 mS : MachineData} (hpre : Pre m) (hA : AtCall m m1)
    (hsv : SavedOut m1 mS (InRange (STStream.ptrM m1) (STStream.blkM m1))) (hpp : STStream.PushPost m1 mS)
    (h14 : reg m1 .r14 = word m.dmem (eOf m)) (h15 : reg m1 .r15 = word m.dmem (eOf m + BitVec.ofNat 64 8))
    (h12 : reg m1 .r12 = word m.dmem (eOf m + BitVec.ofNat 64 16)) (hbp : reg m1 .rbp = reg m .rbp)
    (hsp : rspOf mS = rspOf m1 + 8#64) (hws : WordsAt m1.dmem (B m) (ws m)) :
    P m (reg mS .rax) mS := by
  obtain ⟨hB, hW, h0, w0, wG, b0⟩ := geo hpre
  have hW1 := W1_nat hpre hA
  obtain ⟨q, -, hq1, hV, hel, hnb, -, -, hfr, hrax⟩ := hpp
  have hv : STStream.vOf m1 = reg m .rdi := hA.rdi
  rw [hv] at hV hel hnb hrax
  have hL : lenAt mS.dmem (reg m .rdi) = STStream.lenM m1 + 1 := by
    have := congrArg List.length hel
    rw [elems_len, List.length_append, STStream.xsOf, elems_len] at this
    simpa using this
  rw [hL] at hel
  have hlast := elems_at hel (elems_len _ _ _ _)
  rw [STStream.elem6] at hlast
  simp only [List.cons.injEq] at hlast
  obtain ⟨-, -, -, w24, w32, w40, -⟩ := hlast
  have hle := hV.le
  rw [hL] at hle
  have hc : capAt mS.dmem (reg m .rdi) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, o5, -⟩ := hV.own hc
  have hcap := hV.capOk
  unfold NoWrap at o4
  unfold Apart at o5
  -- the new block misses the window
  have hnw : Apart (ptrAt mS.dmem (reg m .rdi)) (capAt mS.dmem (reg m .rdi) * 48) (W m) (stack + 336) := by
    refine (apart_of_out hpre.stk.wNw (by omega) (by omega) fun t ht hin => ?_).symm
    have hin' : ¬Off m (ptrAt mS.dmem (reg m .rdi) + BitVec.ofNat 64 t) := fun h =>
      off_notW hpre (Nat.le_refl _) h hin
    obtain ⟨j, hj, e⟩ := PushSiteKit.of_inRange hin
    have hs : (m1.dmem.get? (ptrAt mS.dmem (reg m .rdi) + BitVec.ofNat 64 t)).isSome := by
      rw [e]; exact hA.kept _ (hpre.stk.wMap j hj)
    exact win_new hpre hA hnb hin' hs (inRange_add o4 ht)
  unfold Apart at hnw
  obtain ⟨r, hrdef⟩ : ∃ r, ptrAt mS.dmem (reg m .rdi) + BitVec.ofNat 64 (48 * STStream.lenM m1 + 24) = r := ⟨_, rfl⟩
  have er : r.toNat = (ptrAt mS.dmem (reg m .rdi)).toNat + (48 * STStream.lenM m1 + 24) := by
    rw [← hrdef]; exact toNat_add_ofNat _ _ (by omega)
  have hr : ∀ o, ptrAt mS.dmem (reg m .rdi) + BitVec.ofNat 64 (48 * STStream.lenM m1) + BitVec.ofNat 64 (24 + o) =
      r + BitVec.ofNat 64 o := fun o => by
    rw [← hrdef, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  have hc0 : word mS.dmem r = 0 := by have := hr 0; rw [BitVec.add_zero] at this; rw [← this]; exact w24
  have hl0 : word mS.dmem (r + BitVec.ofNat 64 16) = 0 := by rw [← hr 16]; exact w40
  have hcap0 : capAt mS.dmem r = 0 := by unfold capAt; rw [hc0]; rfl
  have hlen0 : lenAt mS.dmem r = 0 := by unfold lenAt; rw [hl0]; rfl
  rw [hrax, hrdef]
  refine P.mk' hpre hA (.inr hsv) h14 h15 h12 hbp hsp ?_ (winM hpre hA hsv)
    ⟨by rw [hcap0, hlen0]; exact Nat.le_refl 0, by rw [hcap0]; decide, fun h => absurd hcap0 h⟩
    (mapped_sub o3 (by unfold NoWrap; exact o4) (by omega_only [er]) (by omega_only [er, hle]))
    (by unfold NoWrap; omega_only [er, o4, hle]) (by unfold Apart; omega_only [er, o5, hle])
    (by unfold Apart; omega_only [er, hnw, hle]) (fun h => absurd hcap0 h) (fun _ => by rw [hcap0]; decide)
    (hrax.trans hrdef)
  refine hws.keep hfr (frame_out hpre fun a h1 h2 h => ?_)
  obtain ⟨hwin, hs⟩ := frame_win hpre hA h1 h2
  have vN : NoWrap (reg m .rdi) 24 := by
    have := (hpre.st m1 hA).vN; unfold STStream.vOf at this; rwa [hA.rdi] at this
  unfold STStream.Fr at h
  rw [hv] at h
  rcases h with h | h | h | h | h | h
  · have vW := hpre.vW
    unfold Apart at vW
    unfold Off at hwin
    rw [inRange_iff vN] at h
    omega
  · exact old_off hpre hA hwin h
  · exact win_new hpre hA hnb hwin hs h
  · by_cases hn : STStream.nOf m1 = 0
    · rw [hn] at h; unfold InRange at h; omega
    · exact STStream.notFresh (hq1 hn).1 hs h
  · unfold Off at hwin
    rw [inRange_iff b0] at h
    omega_only [h, hwin, wG]
  · rw [inRange_iff (by omega_only [hW1, hB, h0])] at h
    omega_only [h, h1, hW1, hB, h0]

end

end X86.Pilot.STPush
