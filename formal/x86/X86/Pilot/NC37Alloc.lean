module

public import X86.Pilot.NC37Keep
public import X86.Pilot.RustAllocNN
public import X86.Code.F.Rustc_rust_alloc_f38707ec

/-!
# `induce_basis`' tables task: `what`'s `__rust_alloc`

`w28` checks `i < queries.len()` and `log_msg_cols < 64` (traps the precondition excludes), loads `queries[i]` and
calls `__rust_alloc(8 (mu + 1), 8)` from the frame's base (`toAlloc`); `C40` is the point after it returns, `what`'s
block fresh. The call's precondition (`preAlloc`) and window (`allocW`) serve the other allocation too.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

def allocL : Label := X86.Code.F.Rustc_rust_alloc_f38707ec.sym

theorem L8_ge (m : MachineData) : 8 ≤ L8 m := by
  have := Nat.one_le_two_pow (n := lo m)
  unfold L8
  omega

theorem nH_pos (m : MachineData) : 1 ≤ nH m := Nat.one_le_two_pow

section
variable [XHostV] [AllocModel]

theorem b8 {m : MachineData} (hpre : Pre m) : (B m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 368 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
  omega_only [g0]

/-- `__rust_alloc`'s window, called from the frame's base. -/
theorem allocW_nat {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) :
    (RustAlloc.W d).toNat = (rspOf m).toNat - (stack + 400) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := b8 hpre
  unfold RustAlloc.W
  rw [hsp, toNat_below (by omega_only [e, g0]), e]
  omega_only [g0]

theorem allocW {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) {a : BitVec 64}
    (h : InRange (RustAlloc.W d) (stack + 32) a) : InRange (Wn m) (stack + 296) a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := allocW_nat hpre hsp
  exact inW_sub hpre (by omega_only []) (by omega_only [e, g0]) (by omega_only [e, g0]) h

/-- **`__rust_alloc`'s precondition** at a call from the frame's base, alignment 8. -/
theorem preAlloc {m d : MachineData} (hpre : Pre m) (hkm : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) (hdf : d.df = false) (hsi : reg d .rsi = BitVec.ofNat 64 8) :
    RustAlloc.Pre d := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := allocW_nat hpre hsp
  have e8 := b8 hpre
  obtain ⟨wm, wn⟩ := win_part hpre hkm (b := RustAlloc.W d) (n := stack + 40) (by omega_only [e, g0])
    (by omega_only [e, g0, g3])
  have wG := hpre.stk.wG
  rw [show W 664 m = Wn m from rfl] at wG
  unfold Apart at wG
  rw [g1] at wG
  refine ⟨by unfold RustAlloc.alignOf; rw [hsi]; decide, by rw [hsp, e8]; omega_only [g0], wm, wn, ?_, hdf⟩
  unfold Apart
  rw [e]
  omega_only [wG, g0]

/-- The slots' blocks through a call `Bs.call` takes. -/
theorem bk_call {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : MachineData} (hbs : Bs m b d) (hb : b ≤ eOf m)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ a, X a → d.dmem.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a) {i : Nat}
    (h1 : sOf m ≤ i) (h2 : i < b) : bk m d'.dmem i = bk m d.dmem i := by
  have hw := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at hw
  have ho : ∀ a, InRange (outE m (sOf m)) (48 * (b - sOf m)) a → ¬X a := fun a ha hx => by
    rcases hX a hx with h | h | h
    · have := mapped_at (hpre.oMap.of_kept hbs.cf.kept) (out_sub hb ha)
      rw [h] at this
      exact absurd this (by decide)
    · exact not_both hpre.oG hpre.oNw base_nw (out_sub hb ha) h
    · exact not_both hpre.oW hpre.oNw hw (out_sub hb ha) (win_wide (by omega) h)
  unfold bk capL ptrL ptrH
  rw [slot_keep0 hpre hf ho h1 h2 hb, slot_keep hpre hf ho h1 h2 hb (by decide),
    slot_keep hpre hf ho h1 h2 hb (by decide)]

omit [XHostV] in
/-- A fresh block's address is no data address of the memory it was fresh in. -/
theorem fresh_ne {d d' : DataMem} {p a : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (hn : 0 < n)
    (ha : (d.get? a).isSome) : a ≠ p := by
  rintro rfl
  have := hF.2.1 0 hn
  rw [BitVec.add_zero] at this
  rw [this] at ha
  exact absurd ha (by decide)

/-- **After `__rust_alloc`** of `n > 0` bytes from the frame's base: `Bs` kept, the block fresh since the entry, apart
from every block mapped before the call. -/
theorem afterAlloc {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : MachineData} (hbs : Bs m b d)
    (hb : b ≤ eOf m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) (hcf : CallFrame m (B m) (ws m) d')
    (hq : NonNull RustAlloc.Post d d') (hn : 0 < RustAlloc.sizeOf d) :
    Bs m b d' ∧ Blk m d'.dmem (reg d' .rax) (RustAlloc.sizeOf d) ∧
      (∀ i, sOf m ≤ i → i < b → bk m d'.dmem i = bk m d.dmem i) ∧
      ∀ {a : BitVec 64} {k : Nat}, Mapped d.dmem a k → NoWrap a k → 0 < k →
        Apart a k (reg d' .rax) (RustAlloc.sizeOf d) := by
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  have hX : ∀ a, (InRange (reg d' .rax) (RustAlloc.sizeOf d) a ∨ InRange base size a ∨
      InRange (RustAlloc.W d) (stack + 32) a) →
      d.dmem.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a := fun a h => by
    rcases h with h | h | h
    · obtain ⟨j, hj, rfl⟩ := in_rep h
      exact .inl (hF.2.1 j hj)
    · exact .inr (.inl h)
    · exact .inr (.inr (allocW hpre hsp h))
  have hkm := hbs.cf.kept
  refine ⟨hbs.call hpre hb hcf hsv.2.1 hfr hX (fun a ha => hadd.2 a (fresh_ne hF hn (hkm a ha)))
    (fun i h1 h2 x hx => hadd.2 _ (fresh_ne hF hn ?_)),
    ⟨h0, hF.1, hF.2.2.1, hF.2.2.2, fun j hj => none_back hkm (hF.2.1 j hj), hadd.1⟩,
    fun i h1 h2 => bk_call hpre hbs hb hfr hX h1 h2,
    fun hm hnw hk => apart_none hm hnw hk hn hF.2.1⟩
  have hs := hbs.done.slot i h1 h2
  simp only [bk, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have := hs.lblk.map 0 (by have := hs.lcap; have := L8_ge m; omega)
    rwa [BitVec.add_zero] at this
  · have := hs.hblk.map 0 (by have := nH_pos m; omega)
    rwa [BitVec.add_zero] at this

end

end

end X86.Pilot.NC37Model
