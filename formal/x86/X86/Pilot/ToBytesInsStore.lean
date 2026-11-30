module

public import X86.Pilot.ToBytesInsRoom2

/-!
# `write_phase`: the insertion's store

`storeStep`: `Mid` and `distinct`'s block through a walk that writes the new length at `fa m 160` and a slot of the
block; `moveStep`: through `memmove` within the block (`Memmove.Pre` from `movePre`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

/-- `ws131` without the length. -/
def ws131l (m : MachineData) (p : Nat) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  ws102 m ++ [(184, phA m (p + 1)), (96, hW m p), (200, lW m p), (144, c), (152, q),
    (104, BitVec.ofNat 64 (phN m p)), (24, pA m p (phN m p))]

theorem ws131l_sub (m : MachineData) (p : Nat) (c q : BitVec 64) (len : Nat) :
    ∀ x ∈ ws131l m p c q, x ∈ ws131 m p c q len := by
  intro x hx
  simp only [ws131l, ws131, wsQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx <;> simp [hx]

theorem ws131l_add (m : MachineData) (p : Nat) (c q : BitVec 64) (len : Nat) :
    ∀ x ∈ ws131 m p c q len, x ∈ ws131l m p c q ++ [(160, BitVec.ofNat 64 len)] := by
  intro x hx
  simp only [ws131l, ws131, wsQ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with ((hx | hx | hx | hx | hx | hx | hx) | hx | hx) <;> simp [hx]

theorem ws131l_off (m : MachineData) (p : Nat) (c q : BitVec 64) :
    ∀ x ∈ ws131l m p c q, 16 ≤ x.1 ∧ x.1 + 8 ≤ 288 ∧ (x.1 + 8 ≤ 160 ∨ 168 ≤ x.1) := by
  intro x hx
  simp only [ws131l, ws102, wsB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((hx | hx | hx | hx | hx | hx | hx | hx) | hx) | hx | hx | hx | hx | hx | hx | hx <;> subst hx <;>
    simp

section
variable [AllocModel]

/-- **Through the store**: the new length at `fa m 160`, a slot of `distinct`'s block. -/
theorem storeStep {m d d' : MachineData} {bs : List UInt8} {p len pos : Nat} {c q : BitVec 64} (h : Win G m)
    (hM : Mid G (ws131 m p c q len) m bs d) (hb : Buf m d.dmem q (c.toNat * 8)) (hpos : pos < c.toNat)
    (hf : SameOutside d.dmem d'.dmem (fun x => ((B G m).toNat + 160 ≤ x.toNat ∧ x.toNat < (B G m).toNat + 168) ∨
      InRange (q + BitVec.ofNat 64 (8 * pos)) 8 x))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) (h160 : word d'.dmem (fa m 160) = BitVec.ofNat 64 (len + 1)) :
    Mid G (ws131 m p c q (len + 1)) m bs d' ∧ Buf m d'.dmem q (c.toNat * 8) ∧
      ∀ j, j ≠ pos → 8 * j + 8 ≤ c.toNat * 8 →
        word d'.dmem (q + BitVec.ofNat 64 (8 * j)) = word d.dmem (q + BitVec.ofNat 64 (8 * j)) := by
  obtain ⟨hB, hW, hE, -, hV⟩ := gT h
  have hv := hM.vec
  have hk0 := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT h (Kept.refl m.dmem)
  unfold Apart at fG
  unfold NoWrap at fN
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hnw := hb.nw
  unfold NoWrap at hnw
  have eS : (q + BitVec.ofNat 64 (8 * pos)).toNat = q.toNat + 8 * pos := toNat_add_ofNat _ _ (by omega)
  have sN : NoWrap (q + BitVec.ofNat 64 (8 * pos)) 8 := by unfold NoWrap; rw [eS]; omega
  have hslot : ∀ x, InRange (q + BitVec.ofNat 64 (8 * pos)) 8 x → InRange q (c.toNat * 8) x := fun x hx => by
    rw [inRange_iff sN, eS] at hx
    rw [inRange_iff hb.nw]
    omega
  have hX : ∀ x, (((B G m).toNat + 160 ≤ x.toNat ∧ x.toNat < (B G m).toNat + 168) ∨
      InRange (q + BitVec.ofNat 64 (8 * pos)) 8 x) → Xf G m x ∧ ¬InRange (V G m) 24 x ∧
      (capW d.dmem (V G m) ≠ 0 → ¬InRange (ptrW d.dmem (V G m)) (capW d.dmem (V G m)) x) := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨-, a, b, -⟩ := inWinT h (q := x) (by omega) (by omega) (by omega)
      exact ⟨xf_frame h (by omega) (by omega), b, fun _ => fresh_not hv.fresh a⟩
    · exact hb.xf h hv (hslot x hx)
  have hreg : ∀ t < size, ¬(((B G m).toNat + 160 ≤ (base + BitVec.ofNat 64 t).toNat ∧
      (base + BitVec.ofNat 64 t).toNat < (B G m).toNat + 168) ∨
      InRange (q + BitVec.ofNat 64 (8 * pos)) 8 (base + BitVec.ofNat 64 t)) := fun t ht hx => by
    rcases hx with hx | hx
    · rw [toNat_add_ofNat _ _ (by omega)] at hx; omega_only [hx, fG, ht]
    · have := hb.reg
      unfold Apart at this
      have h' := hslot _ hx
      rw [inRange_iff hb.nw, toNat_add_ofNat _ _ (by omega)] at h'
      omega_only [h', this, ht]
  have hlvE := MallocKit.live_eq hf hreg
  have hM1 := Mid.keepG (hl := fun q _ => hlvE q) (Mid.sub hM (ws131l_sub m p c q len)) hf (hk0.trans hk) hdf hX
    (fun _ => hlvE _)
    fun x hx j hj hin => by
      obtain ⟨o1, o2, o3⟩ := ws131l_off m p c q x hx
      rw [← add_ofNat_add] at hin
      have e := toNat_add_ofNat (B G m) (x.1 + j) (by omega_only [hB, hE, o2, hj])
      rcases hin with hin | hin
      · rw [e] at hin; omega_only [hin, o3, hj]
      · exact (hb.xf h hv (hslot _ hin)).1 |>.elim (fun _ => by
          have hmx : (m.dmem.get? (B G m + BitVec.ofNat 64 (x.1 + j))).isSome := fM _ (by omega)
          rw [none_of_in hb.fresh (hslot _ hin)] at hmx
          exact absurd hmx (by decide)) (fun _ => by
          have hmx : (m.dmem.get? (B G m + BitVec.ofNat 64 (x.1 + j))).isSome := fM _ (by omega)
          rw [none_of_in hb.fresh (hslot _ hin)] at hmx
          exact absurd hmx (by decide))
  have hwV : ∀ o, o + 8 ≤ 24 →
      word d'.dmem (V G m + BitVec.ofNat 64 o) = word d.dmem (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj hx => (hX _ hx).2.1 (by rw [← add_ofNat_add]; exact inRange_self (vNw h) (by omega))
  have hcw : capW d'.dmem (V G m) = capW d.dmem (V G m) := by
    have := hwV 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW; rw [this]
  have hpw : ptrW d'.dmem (V G m) = ptrW d.dmem (V G m) := hwV 8 (by decide)
  refine ⟨Mid.sub (Mid.add hM1 h160) (ws131l_add m p c q (len + 1)), ⟨hb.nz, by rw [hlvE]; exact hb.lv,
    hb.map.of_kept hk, hb.nw, hb.reg, hb.fresh, fun h1 => by rw [hcw, hpw] at *; exact hb.out h1⟩,
    fun j hj hjc => hf.word fun t ht hx => ?_⟩
  rcases hx with hx | hx
  · have := hb.fresh (8 * j + t) (by omega)
    have hm := (inWinT h (q := q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t) (by omega) (by omega)
      (by omega)).2.1
    rw [← add_ofNat_add, this] at hm
    exact absurd hm (by decide)
  · rw [inRange_iff sN, eS, ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at hx
    omega

end

end

end X86.Pilot.ToBytes
