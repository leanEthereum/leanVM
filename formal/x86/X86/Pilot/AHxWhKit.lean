module

public import X86.Pilot.AHxWhDefs

/-!
# `apply_hint`, arm 7: the kit

The caller's words in `R 224` (`ws16`, `cf16`), the stack below the arm as numbers (`g224`), `R 224` data memory and
in the arm's window (`fr224`, `win224`), a `u32` tag's low byte (`wordN1_of_wordN4`).
-/

namespace X86.Pilot.AHxWh

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)

@[expose] public section

/-- The caller's words in `R 224`. -/
def ws16 (m : MachineData) : List (Nat × BitVec 64) :=
  [(176, reg m .rbx), (184, reg m .r12), (192, reg m .r13), (200, reg m .r14), (208, reg m .r15), (216, reg m .rbp),
    (224, word m.dmem (rspOf m))]

theorem r16 (m : MachineData) (o : Nat) : R 224 m + BitVec.ofNat 64 (o + 16) = R 208 m + BitVec.ofNat 64 o := by
  unfold R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

theorem cf16 {m d : MachineData} (h : CallFrame m (R 208 m) (ApplyHint.ws m) d) :
    CallFrame m (R 224 m) (ws16 m) d := by
  refine ⟨fun p hp => ?_, h.df, h.kept⟩
  have hw : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ApplyHint.ws m →
      word d.dmem (R 224 m + BitVec.ofNat 64 (o + 16)) = v :=
    fun hm => by rw [r16]; exact h.words (_, _) hm
  simp only [ws16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hw (by simp [ApplyHint.ws])

theorem wordN1_of_wordN4 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) {v : Nat} (hv : v < 256)
    (h : wordN d a 4 = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 v := by
  have f4 := X86.Sym.loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  have f1 := X86.Sym.loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have h' := congrArg BitVec.toNat h
  unfold wordN at h' ⊢
  rw [f4, show List.range 4 = [0, 1, 2, 3] from rfl] at h'
  rw [f1, show List.range 1 = [0] from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Nat.ofBytes, Option.getD_some,
    BitVec.ofInt_natCast, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat] at h' ⊢
  have l0 := ((d.get? (a + 0#64)).getD 0).toNat_lt
  have l1 := ((d.get? (a + 1#64)).getD 0).toNat_lt
  have l2 := ((d.get? (a + 2#64)).getD 0).toNat_lt
  have l3 := ((d.get? (a + 3#64)).getD 0).toNat_lt
  generalize ((d.get? (a + 0#64)).getD 0).toNat = b0 at l0 h' ⊢
  generalize ((d.get? (a + 1#64)).getD 0).toNat = b1 at l1 h'
  generalize ((d.get? (a + 2#64)).getD 0).toNat = b2 at l2 h'
  generalize ((d.get? (a + 3#64)).getD 0).toNat = b3 at l3 h'
  clear f4 f1 h hm
  have e2 : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))
  have e0 : (0 * 256 + b0) % 2 ^ 64 = b0 := by
    rw [Nat.zero_mul, Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.lt_trans l0 (by decide))
  have hX : (((0 * 256 + b3) * 256 + b2) * 256 + b1) * 256 + b0 < 2 ^ 32 := by omega
  rw [e2, Nat.mod_eq_of_lt (Nat.lt_trans hX (by decide))] at h'
  rw [e2, e0]
  omega

section
variable [AllocModel] {m : MachineData} {M : BitVec 64}

/-- The stack below the arm as numbers. -/
theorem g224 (h : MemAt N m M) :
    (R 224 m).toNat = (rspOf m).toNat - 224 ∧ (W N m).toNat = (rspOf m).toNat - (stack + N) ∧
      stack + N ≤ (rspOf m).toNat ∧ (W N m).toNat + (stack + N + 8) ≤ 2 ^ 64 ∧ N = 4296 := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := AHxBd.g240 h rfl
  exact ⟨toNat_below (by omega_only [g3, hc]), g2, g3, g4, hc⟩

/-- A byte of `R 224` is a byte of the arm's window. -/
theorem win224 (h : MemAt N m M) {t : Nat} (ht : t < 232) : WinN N m (R 224 m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := g224 h
  have e : (R 224 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 224 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, hc]), g1]
  unfold WinN
  rw [X86.Sym.inRange_iff g4, e]
  omega_only [g2, g3, ht, hc]

/-- `R 224`, data memory after the arm's window was kept. -/
theorem fr224 (h : MemAt N m M) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (R 224 m) 232 ∧ NoWrap (R 224 m) 232 := by
  obtain ⟨g1, g2, g3, g4, hc⟩ := g224 h
  have hm := h.stk.wMap.of_kept hk
  exact ⟨mapped_sub hm (by unfold NoWrap; omega_only [g4]) (by rw [g1, g2]; omega_only [g3, hc])
    (by rw [g1, g2]; omega_only [g3, hc]), by unfold NoWrap; rw [g1]; omega_only [g3, g4, g2, hc]⟩

end

end

end X86.Pilot.AHxWh
