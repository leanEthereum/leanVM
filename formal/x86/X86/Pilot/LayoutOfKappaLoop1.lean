module

public import X86.Pilot.LayoutOfKappaS318
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: the kappas' map, its entry and its facts

From back at `__rust_alloc` (327) to the map's head at column 0 (`stepK327`). A source entry's two cases
(`ent_cases`), every source below 8 (`src_lt`), the model's kappa of a column (`ks_get`), `KFix` through writes to
bytes fresh at `d0` (`KFix.fresh`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

/-- A source entry's two cases, as words. -/
theorem ent_cases {d : DataMem} {b lb : BitVec 64} {j : Nat} (h : ColKappa.entOk d b lb j) :
    (∃ s a, ColKappa.colKappaSources[j]? = some (some (s, a)) ∧ word d (b + BitVec.ofNat 64 (24 * j)) = 1 ∧
      word d (b + BitVec.ofNat 64 (24 * j + 8)) = BitVec.ofNat 64 s ∧
      word d (b + BitVec.ofNat 64 (24 * j + 16)) = ColKappa.adjV lb a) ∨
    ((∀ s a, ColKappa.colKappaSources[j]? ≠ some (some (s, a))) ∧ word d (b + BitVec.ofNat 64 (24 * j)) = 0) := by
  unfold ColKappa.entOk at h
  generalize ColKappa.colKappaSources[j]? = e at h ⊢
  rcases e with _ | _ | ⟨s, a⟩
  · exact .inr ⟨fun _ _ => nofun, h⟩
  · exact .inr ⟨fun _ _ => nofun, h⟩
  · exact .inl ⟨s, a, rfl, h⟩

theorem src_ok : ((List.range 158).all fun j => match ColKappa.colKappaSources[j]? with
    | some (some (s, _)) => decide (s < 8)
    | _ => true) = true := by decide +kernel

theorem src_lt {j s : Nat} {a : ColKappa.Adj} (hj : j < 158) (h : ColKappa.colKappaSources[j]? = some (some (s, a))) :
    s < 8 := by
  have := List.all_eq_true.mp src_ok j (List.mem_range.mpr hj)
  rw [h] at this
  simpa using this

theorem cks_len : ColKappa.colKappaSources.length = 158 := by decide +kernel

theorem ks_len (m : MachineData) : (ksOf m).length = nCols := by
  unfold ksOf kappas
  rw [List.length_map, cks_len]; rfl

theorem ks_get? (m : MachineData) {j : Nat} {e : Option (Nat × ColKappa.Adj)}
    (he : ColKappa.colKappaSources[j]? = some e) :
    (ksOf m)[j]? = some (e.map fun sa => srcVal (lmOf m) (tauOf m) sa.1 + ColKappa.adjV (lbOf m) sa.2) := by
  unfold ksOf kappas
  rw [List.getElem?_map, he]
  rfl

/-- The model's kappa of column `j`. -/
theorem ks_get (m : MachineData) {j : Nat} (hj : j < (ksOf m).length) {e : Option (Nat × ColKappa.Adj)}
    (he : ColKappa.colKappaSources[j]? = some e) :
    (ksOf m)[j] = e.map fun sa => srcVal (lmOf m) (tauOf m) sa.1 + ColKappa.adjV (lbOf m) sa.2 := by
  have := ks_get? m he
  rw [List.getElem?_eq_getElem hj] at this
  exact Option.some.inj this

theorem ws_off' (m : MachineData) : ∀ p ∈ ws m, 888 ≤ p.1 ∧ p.1 + 8 ≤ 944 := ws_off m

theorem fws_off' (m : MachineData) : ∀ p ∈ fws m, 72 ≤ p.1 ∧ p.1 + 8 ≤ 504 := fun p hp =>
  ⟨(fws_off m p hp).1, (fws_off m p hp).2.1⟩

variable [XHostV] [AllocModel]

/-- **`KFix` through writes to bytes fresh at `d0`.** -/
theorem KFix.fresh {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st' : MachineState} (h : KFix m d0 st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ a, X a → d0.get? a = none)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df)
    (hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q) : KFix m d0 st' := by
  have hw : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj hx => by
    have := frame_some hpre h.k0 (o := o) (j := j) (by omega)
    rw [hX _ hx] at this; exact absurd this (by decide)
  exact KFix.step hpre h (h.cf.keep hf (fun p hp => hw p.1 (ws_off m p hp).2) hdf hk)
    (h.fw.keep hf fun p hp => hw p.1 (by have := fws_off m p hp; omega)) hf
    (fun a ha => .inl (.inr (.inr (.inr (hX a ha))))) (fun q _ => hlv q) (h.kd.trans hk)

end

end X86.Pilot.LayoutOf
