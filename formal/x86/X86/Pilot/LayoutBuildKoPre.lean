module

public import X86.Pilot.LayoutBuildKoFam

/-!
# `cpu::layout::build`: the outputs' tasks' contracts

From `KoD`: the task's precondition on every range (`ko_pre`), its postcondition as its return in the family
(`ko_out`, the states' lanes in the task's view the entry's inputs), the tasks' contracts from `New_call_9`'s
(`koTasks`), and on the join every state Keccak-f[1600] of its inputs' lanes (`koJoin`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Keccak
open X86.Pilot.DispatchKit
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakOutputs (Rg)
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {V : Vals} {m d m1 : MachineData} {O : BitVec 64} {s e : Nat}

/-- A table's bytes in a task's view. -/
theorem ko_bytes (hD : KoD D V m d O) (hi : TaskIn (koF m V O) d s e m1) {a : BitVec 64} {bs : List UInt8}
    (hnw : NoWrap a bs.length) (hR : ∀ p, InRange a bs.length p → koRo p) (hb : BytesAt m.dmem a bs) :
    BytesAt m1.dmem a bs := fun j hj => by
  rw [koAg hD hi _ (hR _ (inRange_self hnw hj))]
  exact hb j hj

/-- **The task's precondition at every range's entry.** -/
theorem ko_pre (hD : KoD D V m d O) (hi : TaskIn (koF m V O) d s e m1) (hs : s < e) (he : e ≤ nOf d) :
    KeccakOutputs.Pre m1 := by
  obtain ⟨hsI, heI, hbI, hwI, hlI⟩ := ko_se hD hi hs he
  have he' := he
  rw [hD.nn] at he'
  have hn := hD.n64
  have hk := hD.kout
  have hst := hi.stack
  have knw := stack_nw hst
  obtain ⟨klo, -, kmap⟩ := hst
  have hclo : KeccakOutputs.clo m1 = dataOf d := hi.data
  have hN : 0 < nrows m := by omega
  have hr : s * 64 < min (e * 64) (nrows m) := by omega
  have onw : NoWrap (O + BitVec.ofNat 64 (200 * (s * 64))) (200 * (min (e * 64) (nrows m) - s * 64)) :=
    hD.oNw.shift (by omega) (by omega)
  have rcR : ∀ p, InRange (tbl rcL) 192 p → koRo p := fun p hp => .inl hp
  have m0R : ∀ p, InRange (tbl m0L) 32 p → koRo p := fun p hp => .inr (.inl hp)
  have m1R : ∀ p, InRange (tbl m1L) 32 p → koRo p := fun p hp => .inr (.inr hp)
  have e1 : (maskBytes 1).length = 32 := by decide
  have e7 : (maskBytes 7).length = 32 := by decide
  obtain ⟨tRc, oRc⟩ := ko_tab hD hi (by decide) rcR
  obtain ⟨tM0, oM0⟩ := ko_tab hD hi (by decide) m0R
  obtain ⟨tM1, oM1⟩ := ko_tab hD hi (by decide) m1R
  refine ⟨by rw [hclo]; exact mapped_of_agree hD.cMap hD.cNw fun p hp => hi.shared p (.inl (.inl hp)),
    by rw [hclo]; exact hD.cNw, by rw [hwI]; decide, by rw [hlI]; omega,
    fun _ => by rw [heI, hwI, hlI]; omega, fun _ => ?_, by rw [hbI, hlI]; exact hD.oNw, klo, kmap, knw, hi.df,
    fun _ => ?_, ?_, ko_bytes hD hi (by rw [rcBytes_length]; exact hk.rcNw) (by rw [rcBytes_length]; exact rcR) hk.rcAt,
    hk.rcNw, ko_bytes hD hi (by rw [e1]; exact hk.m0Nw) (by rw [e1]; exact m0R) hk.m0At, hk.m0Nw, hk.m0Al,
    ko_bytes hD hi (by rw [e7]; exact hk.m1Nw) (by rw [e7]; exact m1R) hk.m1At, hk.m1Nw, hk.m1Al,
    by rw [hbI, hlI]; exact oRc hN, by rw [hbI, hlI]; exact oM0 hN, by rw [hbI, hlI]; exact oM1 hN, tRc, tM0, tM1,
    hk.rcM0, hk.rcM1, hk.m0M1⟩
  · rw [hsI, heI, hbI, hwI, hlI]
    exact mapped_of_agree (hD.oMap.shift (by omega)) onw fun p hp => hi.shared p (.inr ⟨he, hp⟩)
  · rw [hsI, heI, hbI, hwI, hlI]
    exact (apart_of_notIn (by omega) (by omega) fun p hk' hp => hi.apart p hk' (.inr ⟨he, hp⟩)).symm
  · rw [hclo]
    exact (apart_of_notIn (by omega) (by decide) fun p hk' hp => hi.apart p hk' (.inl (.inl hp))).symm

/-- The states' lanes in a task's view: the inputs'. -/
theorem ko_lanes (hD : KoD D V m d O) (hi : TaskIn (koF m V O) d s e m1) (he : e ≤ nOf d) {t : Nat}
    (ht1 : s * 64 ≤ t) (ht2 : t < min (e * 64) (nrows m)) :
    lanesAt m1.dmem (O + BitVec.ofNat 64 (200 * t)) = stOf (V.inp t) := by
  have hn := hD.n64
  unfold lanesAt stOf
  congr 1
  funext j
  congr 1
  have hj := j.isLt
  have hw : word m1.dmem (O + BitVec.ofNat 64 (200 * t + 8 * j.val)) =
      word d.dmem (O + BitVec.ofNat 64 (200 * t + 8 * j.val)) :=
    word_congr fun i hi' => hi.shared _ (.inr ⟨he, by
      unfold Rg
      rw [addr_add]
      exact inOff (by omega) (by omega)⟩)
  rw [addr_add, hw]
  exact hD.inp t (by omega) j.val hj

/-- **The task's postcondition is its return in the family.** -/
theorem ko_out (hD : KoD D V m d O) (hi : TaskIn (koF m V O) d s e m1) (hs : s < e) (he : e ≤ nOf d)
    {m1' : MachineData} (hq : KeccakOutputs.Post m1 m1') : TaskOut (koF m V O) d s e m1 m1' := by
  obtain ⟨hsI, heI, hbI, hwI, hlI⟩ := ko_se hD hi hs he
  obtain ⟨hw, hf, hsv⟩ := hq
  refine ⟨fun t h1 h2 l hl => ?_, hf.mono fun p hp => ?_, hsv⟩
  · have := hw t (by rw [hsI, hwI]; exact h1) (by rw [heI, hwI, hlI]; exact h2) l hl
    rw [hbI, ko_lanes hD hi he h1 h2] at this
    exact this
  · rcases hp with hp | hp
    · unfold KeccakOutputs.OutR at hp
      rw [hsI, heI, hbI, hwI, hlI] at hp
      exact .inl ⟨he, hp⟩
    · exact .inr hp

/-- **`Tasks` from `New_call_9`'s contract.** -/
theorem koTasks (h9 : Spec (Labels.label X86.Code.F.New_call_b9e235f4.sym) KeccakOutputs.Pre KeccakOutputs.Post)
    (hD : KoD D V m d O) : Tasks (koF m V O) d := by
  have h' : Spec (callOf d) KeccakOutputs.Pre KeccakOutputs.Post := by rw [hD.call]; exact h9
  exact tasks_of h' (fun _ _ _ hs he hi => ko_pre hD hi hs he) fun _ _ _ _ hs he hi hq => ko_out hD hi hs he hq

/-- **Every state Keccak-f[1600] of its inputs' lanes** on the join. -/
theorem koJoin {d' : MachineData} (hD : KoD D V m d O) (hj : Joined (koF m V O) d d') :
    OutAt V m d'.dmem O := by
  have hn := hD.n64
  intro x hx
  have hc := hj.each (Res := fun i dd => ∀ t, i * 64 ≤ t → t < min ((i + 1) * 64) (nrows m) → ∀ l < 25,
      word dd (O + BitVec.ofNat 64 (200 * t + 8 * l)) = (lane (keccakF1600 (stOf (V.inp t))) l).toBitVec)
    (fun s e m1 m1' _ _ _ hout i h1 h2 t ht1 ht2 => hout.1 t (by omega) (by omega))
    (fun s e i dd dd' h1 h2 he hag hr t ht1 ht2 l hl => ?_) (x / 64) (by rw [hD.nn]; omega)
  · exact hc x (by omega) (by omega)
  · rw [← hr t ht1 ht2 l hl]
    exact word_congr fun j hj => hag _ ⟨he, by
      unfold Rg
      rw [addr_add]
      exact inOff (by omega) (by omega)⟩

end

end

end X86.Pilot.LayoutBuild
