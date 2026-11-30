module

public import X86.Pilot.ExecScalarsSetupCuts
public import X86.Pilot.ExecScalarsSetupE

/-!
# `cpu::execute::execute_scalars`: the entry's cuts through changes

`sc_of_pro` (the check's end as `SC` with no block), `Own.kept`, `own_one` (a fresh block), `SC.chg` (`SC` through a
change confined to the window, the registry and bytes that were not data memory at the entry, missing frame words 24,
32, 40 and the caller's words), and the byte arithmetic of the frame against the window.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt

@[expose] public section

variable [AllocModel]

theorem Own.kept {m : MachineData} {d d' : DataMem} {L : List (BitVec 64 × Nat)} (h : Own m d L)
    (hk : Kept d d') : Own m d' L :=
  ⟨h.apart, h.fresh, fun b hb h0 => ⟨(h.own b hb h0).1.of_kept hk, (h.own b hb h0).2⟩, h.gh⟩

theorem own_nil (m : MachineData) (d : DataMem) : Own m d [] :=
  ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩

theorem own_one {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hF : Fresh m.dmem d p n) :
    Own m d [(p, n)] := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨List.pairwise_singleton _ _, fun b hb => ?_, fun b hb _ => ?_, fun b hb _ => ?_⟩ <;>
    rw [List.mem_singleton] at hb <;> subst hb
  · exact h2
  · exact ⟨h3, h1⟩
  · exact h4

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

/-- A window byte by its address. -/
theorem win_of {q : BitVec 64} (h1 : (Wn m).toNat ≤ q.toNat) (h2 : q.toNat < (rspOf m).toNat + 8) :
    InRange (Wn m) nWn q := by
  have hW := (win_facts hs).1
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  unfold NoWrap nWn at hW
  rw [X86.Sym.inRange_iff (by unfold nWn; omega)]
  unfold nWn
  omega

/-- A frame byte's address. -/
theorem fb_nat {o i : Nat} (h : o + i < 1744) :
    (at' (Fr m) o + BitVec.ofNat 64 i).toNat = (Fr m).toNat + o + i := by
  have hF := fr_nw hs
  unfold at'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame's bytes lie in the window. -/
theorem fr_win {q : BitVec 64} (h : InRange (Fr m) 1736 q) : InRange (Wn m) nWn q := by
  have hF := fr_nw hs
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  rw [X86.Sym.inRange_iff (by omega)] at h
  exact win_of hs (by omega) (by omega)

/-- The frame from its return slot lies in the window. -/
theorem f8_win {q : BitVec 64} (h : InRange (F8 m) 1752 q) : InRange (Wn m) nWn q := by
  have hF := (f8_ok hs).2
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  unfold NoWrap at hF
  rw [X86.Sym.inRange_iff hF] at h
  exact win_of hs (by omega) (by omega)

/-- **A callee's stack** at a call from `F8`. -/
theorem callStk {d1 : MachineData} (hk : Kept m.dmem d1.dmem) (hdf : d1.df = m.df) (hr : rspOf d1 = F8 m) :
    Stk (cStk - 8) d1 := by
  have hw := w_call hs hr
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, e3]; omega_only [hsp, hc]
  · rw [hw]; exact (hs.wMap.mono (by omega_only [hc])).of_kept hk
  · rw [hw]; unfold NoWrap; omega_only [hWn, hc]
  · rw [hw]; unfold Apart; omega_only [hWg, hc]
  · rw [hdf]; exact hs.df

theorem call_al {d1 : MachineData} (hal : (rspOf m).toNat % 16 = 8) (hr : rspOf d1 = F8 m) :
    (rspOf d1).toNat % 16 = 8 := by
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  rw [hr, e3]
  omega_only [hal, hsp, hc]

/-- A frame byte is data memory at the entry, outside the registry. -/
theorem fb_ok {o i : Nat} (h : o + i < 1744) :
    (m.dmem.get? (at' (Fr m) o + BitVec.ofNat 64 i)).isSome ∧
      ¬InRange base size (at' (Fr m) o + BitVec.ofNat 64 i) := by
  obtain ⟨hM, hN⟩ := fr_map hs
  have e : at' (Fr m) o + BitVec.ofNat 64 i = Fr m + BitVec.ofNat 64 (o + i) := by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hg := (win_facts hs).2
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hW := (win_facts hs).1
  unfold NoWrap nWn at hW
  unfold Apart nWn at hg
  refine ⟨e ▸ hM _ h, fun hb => ?_⟩
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  rw [X86.Sym.inRange_iff bn, fb_nat hs h] at hb
  omega

end

/-- The frame words `SC` reads besides the caller's. -/
def scW : List Nat := [24, 32, 40]

omit [AllocModel] in
theorem ws_off (m : MachineData) : ∀ p ∈ ws m, 1688 ≤ p.1 ∧ p.1 + 8 ≤ 1744 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **`SC` from the check's end**. -/
theorem sc_of_pro {m : MachineData} (hs : Stk (1736 + cStk) m) {st : MachineState} (h : Pro m st) : SC m st [] :=
  ⟨h.rsp, h.cf, fun q hw _ _ => h.same q fun hq => hw (fr_win hs hq), h.w24, h.w32, h.w40, own_nil _ _⟩

/-- **`SC` through a change** `X` confined to the window, the registry and bytes not data memory at the entry, missing
the frame words 24 to 48 and from 1688. -/
theorem SC.chg {m : MachineData} {st st' : MachineState} {L L' : List (BitVec 64 × Nat)} (h : SC m st L)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → InRange (Wn m) nWn q ∨ InRange base size q ∨ m.dmem.get? q = none)
    (hw : ∀ o, (24 ≤ o ∧ o < 48 ∨ 1688 ≤ o ∧ o < 1744) → ¬X (at' (Fr m) o))
    (hk : Kept m.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = Fr m)
    (hown : Own m st'.data.dmem L') : SC m st' L' := by
  have hw' : ∀ o, 24 ≤ o → o + 8 ≤ 48 ∨ 1688 ≤ o → o + 8 ≤ 1744 →
      Agree st.data.dmem st'.data.dmem (at' (Fr m) o) 8 := by
    intro o h1 h2 h3 i hi
    refine hf _ fun hx => hw (o + i) (by omega) ?_
    unfold at' at hx ⊢
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  refine ⟨hrsp, ⟨h.cf.words.keep hf fun p hp i hi hx => ?_, hdf.trans h.cf.df, hk⟩, fun q h1 h2 h3 => ?_,
    ((hw' 24 (by decide) (.inl (by decide)) (by decide)).wd (Nat.le_refl 8)).trans h.w24,
    ((hw' 32 (by decide) (.inl (by decide)) (by decide)).wd (Nat.le_refl 8)).trans h.w32,
    ((hw' 40 (by decide) (.inl (by decide)) (by decide)).wd (Nat.le_refl 8)).trans h.w40, hown⟩
  · obtain ⟨a1, a2⟩ := ws_off m p hp
    refine hw (p.1 + i) (.inr ⟨by omega, by omega⟩) ?_
    rwa [show at' (Fr m) (p.1 + i) = Fr m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i by
      unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  · refine (hf q fun hx => ?_).trans (h.keep q h1 h2 h3)
    rcases hX q hx with hx | hx | hx
    · exact h1 hx
    · exact h2 hx
    · rw [hx] at h3; exact absurd h3 (by decide)

end

end X86.Pilot.ExecScalarsSetup
