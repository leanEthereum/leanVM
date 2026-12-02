module

public import X86Bridge.PinChildTailWhir
public import X86.Pilot.NewCall0CQv

/-!
# `derive_config`'s query table in a loaded image (`TabRel`)

`tabRel_of`: where the image is loaded, `derive_config`'s table `WHIR_QUERIES` (`NewCall0CQv.ents`, at
`WdcModel.tL`) holds `formal/`'s `Whir.queryTable`: at every admitted shape, the entry's length is the ladder's and its
slice's words are the counts (`tab_ok`, decided against the image).
-/

@[expose] public section

namespace X86Bridge.Pin

open X86 X86.Code X86.Pilot.NewCall0CQv X86.Pilot.ImageFacts

/-- Entry `t` (rate `t / 15 + 1`, size `t % 15 + 16`) against the image: its length and its slice's counts. -/
noncomputable def tabEntOk (t : ℕ) : Bool :=
  match ents[t]? with
  | some p =>
    p.2 == (qt (t / 15 + 1) (t % 15 + 16)).length && decide (8 * p.2 ≤ (image.bytesOf p.1).length) &&
      (List.range p.2).all fun l =>
        Nat.ofBytes (((image.bytesOf p.1).drop (8 * l)).take 8) == (qt (t / 15 + 1) (t % 15 + 16)).getD l 0
  | none => false

theorem tab_ok : (List.range 60).all tabEntOk = true := by decide +kernel

theorem qt_small : ∀ n, 16 ≤ n → n ≤ 30 → ∀ r, 1 ≤ r → r ≤ 4 → ∀ l, (qt r n).getD l 0 < 2 ^ 64 := by
  intro n hn1 hn2 r hr1 hr2 l
  have h : ∀ n, 16 ≤ n → n ≤ 30 → ∀ r, 1 ≤ r → r ≤ 4 → ∀ v ∈ qt r n, v ≤ 230 := by decide
  rw [List.getD_eq_getElem?_getD]
  cases e : (qt r n)[l]? with
  | none => simp
  | some v =>
    have := h n hn1 hn2 r hr1 hr2 v (List.mem_of_getElem? e)
    simp only [Option.getD_some]
    omega

/-- **`derive_config`'s table in a loaded image is `WHIR_QUERIES`.** -/
theorem tabRel_of {hV : XHostV} {m : MachineData} (h : ImageLoaded m) : TabRel hV m.dmem := by
  intro r n hr1 hr4 hn1 hn4
  have ht0 : 15 * (r - 1) + (n - 16) < 60 := by omega
  have hd := Loaded.dirsAt h tab_dirs
  have hlen : 15 * (r - 1) + (n - 16) < ents.length := by rw [ents_len]; exact ht0
  obtain ⟨hw0, hw1⟩ := tab_words (ps := ents) hd _ hlen
  have hok := List.all_eq_true.mp tab_ok _ (List.mem_range.mpr ht0)
  have hr : (15 * (r - 1) + (n - 16)) / 15 + 1 = r := by omega
  have hn : (15 * (r - 1) + (n - 16)) % 15 + 16 = n := by omega
  have e0 : 240 * (r - 1) + 16 * (n - 16) = 16 * (15 * (r - 1) + (n - 16)) := by omega
  have e8 : 240 * (r - 1) + 16 * (n - 16) + 8 = 16 * (15 * (r - 1) + (n - 16)) + 8 := by omega
  generalize 15 * (r - 1) + (n - 16) = t at hlen hw0 hw1 hok hr hn e0 e8
  unfold tabEntOk at hok
  rw [List.getElem?_eq_getElem hlen, hr, hn] at hok
  generalize ents[t]'hlen = p at hw0 hw1 hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨hl, hb⟩, hc⟩ := hok
  have hp : p.2 < 2 ^ 64 := by
    obtain ⟨hlq, -⟩ := qt_facts n hn1 hn4 r hr1 hr4
    have : X86.Pilot.WdcModel.rounds n + 1 < 2 ^ 64 := by unfold X86.Pilot.WdcModel.rounds; omega
    omega
  refine ⟨?_, fun l hl' => ?_⟩
  · rw [X86.Pilot.WdcModel.T, e8, hw1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, hl]
  · rw [X86.Pilot.WdcModel.T, e0, hw0]
    have hl2 : l < p.2 := by rw [hl]; exact hl'
    have hbl := (Loaded.bytesOf h p.1).drop (8 * l)
    have hw := word_of_bytesAt hbl (by simp; omega)
    rw [hw, BitVec.toNat_ofNat, hc l hl2, Nat.mod_eq_of_lt (qt_small n hn1 hn4 r hr1 hr4 l)]

end X86Bridge.Pin

end
