module

public import X86.Pilot.ExecGrowFill
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# `cpu::execute::Mem::grow`: the push's capacity test

The fill done: the page's vector moved to its slot on the stack, then `grow_one` on the pages when full (`wE`), to
the store's point `St36`: the array has room, its first `L` elements the head's, the page zero.
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
  X86.Pilot.ExecPages X86.Pilot.ExecGrowWalks X86.Code.F.Grow_f4b3744c

@[expose] public section

/-- `grow_one` for `Vec<Vec<Cell>>`. -/
def growL : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecAhj20_EE8grow_oneCs7AEUeLLfiuW_10stable_pcs"

variable [AllocModel]

/-- At the store, `h` the memory at the loop's head, `p` the page. -/
structure St36 (m : MachineData) (h : DataMem) (p : BitVec 64) (d : MachineData) : Prop where
  fx : Fx m d
  r15 : reg d .r15 = BitVec.ofNat 64 (lenAt h (MOf m))
  lt : lenAt h (MOf m) ≤ idxOf m / 65536
  hh : HdM m h
  loc : WordsAt d.dmem (F m) [(16, BitVec.ofNat 64 65536), (24, p), (32, BitVec.ofNat 64 65536)]
  vec : VecAt d.dmem (MOf m) 24
  len : lenAt d.dmem (MOf m) = lenAt h (MOf m)
  room : lenAt h (MOf m) < capAt d.dmem (MOf m)
  cap : capAt d.dmem (MOf m) ≤ 2 ^ 20
  wd : ∀ i < 24 * lenAt h (MOf m),
    d.dmem.get? (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 i) = h.get? (ptrAt h (MOf m) + BitVec.ofNat 64 i)
  arr : ∀ i < capAt d.dmem (MOf m) * 24, ¬InArr h (MOf m) (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 i) →
    h.get? (ptrAt d.dmem (MOf m) + BitVec.ofNat 64 i) = none
  aW : Apart (ptrAt d.dmem (MOf m)) (capAt d.dmem (MOf m) * 24) (W 296 m) (stack + 304)
  am : Apart (ptrAt d.dmem (MOf m)) (capAt d.dmem (MOf m) * 24) (MOf m) 144
  p0 : p ≠ 0
  nw : NoWrap p 1572864
  fresh : ∀ i < 1572864, h.get? (p + BitVec.ofNat 64 i) = none
  pG : Apart p 1572864 base size
  zero : ∀ i < 1572864, d.dmem.get? (p + BitVec.ofNat 64 i) = some 0
  lp : live d.dmem p = some 1572864
  pa : Apart p 1572864 (ptrAt d.dmem (MOf m)) (capAt d.dmem (MOf m) * 24)
  live : ∀ q n, 0 < n → live h q = some n → Mapped h q n → (∀ i < n, ¬InArr h (MOf m) (q + BitVec.ofNat 64 i)) →
    live d.dmem q = some n
  kept : KeptOut h d.dmem (InArr h (MOf m))
  ext : Ext h d.dmem fun q => InRange (MOf m) 24 q ∨ InArr h (MOf m) q ∨ InRange base size q ∨
    InRange (W 296 m) (stack + 296) q
  wM : Mapped d.dmem (W 296 m) (stack + 304)
  mM : Mapped d.dmem (MOf m) 144

omit [AllocModel] in
/-- A block that was data memory is not a fresh one. -/
theorem ne_fresh {d : DataMem} {p q : BitVec 64} {n : Nat} (hn : 0 < n) (hq : Mapped d q n)
    (hfr : ∀ i < 1572864, d.get? (p + BitVec.ofNat 64 i) = none) : q ≠ p := by
  rintro rfl
  have := hq 0 hn
  rw [hfr 0 (by decide)] at this
  exact absurd this (by decide)

/-- A vector through writes that keep its header and its block's registry entry. -/
theorem vec_keep {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hc : word d' v = word d v)
    (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v)
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) (hk : Kept d d') : VecAt d' v e := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0
  rw [hc', hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, o3.of_kept hk, o4, o5, o6⟩

omit [AllocModel] in
theorem ext_word {d d' : DataMem} {X : BitVec 64 → Prop} (h : Ext d d' X) {a : BitVec 64} (hm : Mapped d a 8)
    (hx : ∀ i < 8, ¬X (a + BitVec.ofNat 64 i)) : word d' a = word d a :=
  word_shift fun i hi => h _ (hx i hi) (hm i hi)

/-- The facts at the head every step past the fill needs, as numbers. -/
structure HdN (m : MachineData) (h : DataMem) : Prop where
  pN : capAt h (MOf m) ≠ 0 → (ptrAt h (MOf m)).toNat + capAt h (MOf m) * 24 ≤ 2 ^ 64
  aW : capAt h (MOf m) ≠ 0 → (ptrAt h (MOf m)).toNat + capAt h (MOf m) * 24 ≤ (W 296 m).toNat ∨
    (W 296 m).toNat + stack + 304 ≤ (ptrAt h (MOf m)).toNat
  am : capAt h (MOf m) ≠ 0 → (ptrAt h (MOf m)).toNat + capAt h (MOf m) * 24 ≤ (MOf m).toNat ∨
    (MOf m).toNat + 144 ≤ (ptrAt h (MOf m)).toNat
  aG : capAt h (MOf m) ≠ 0 → (ptrAt h (MOf m)).toNat + capAt h (MOf m) * 24 ≤ base.toNat ∨
    base.toNat + size ≤ (ptrAt h (MOf m)).toNat
  le : lenAt h (MOf m) ≤ capAt h (MOf m)
  cap : capAt h (MOf m) ≤ 2 ^ 20

theorem hdN {m : MachineData} {h : DataMem} (hh : HdM m h) : HdN m h := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, hh.pg.vec.le, hh.pg.cap⟩
  · obtain ⟨-, -, -, o4, -, -⟩ := hh.pg.vec.own hc; exact o4
  · have a := hh.aW hc; unfold Apart at a; exec_omega
  · have a := hh.pg.am hc; unfold Apart at a; exact a
  · obtain ⟨-, -, -, -, o5, -⟩ := hh.pg.vec.own hc; unfold Apart at o5; exact o5

/-- **No growth**: the array has room, the store's point with nothing moved. -/
theorem noGrow {m : MachineData} (hpre : Pre m) {h : DataMem} {p : BitVec 64} {d0 d : MachineData}
    (hF : Fl m h p 65536 d0) (hk : Kept d0.dmem d.dmem)
    (hf : SameOutside d0.dmem d.dmem (InRange (F m + BitVec.ofNat 64 16) (40 - 16)))
    (hcs : ∀ q, calleeSaved q = true → reg d q = reg d0 q) (hsp : rspOf d = F m + BitVec.ofNat 64 16)
    (hdf : d.df = d0.df) (hloc : WordsAt d.dmem (F m) [(16, BitVec.ofNat 64 65536), (24, p),
      (32, BitVec.ofNat 64 65536)]) (hne : lenAt h (MOf m) ≠ capAt h (MOf m)) : St36 m h p d := by
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  have hh := hF.hh
  obtain ⟨pN, aW, am, aG, hle, hcap⟩ := hdN hh
  have hc : capAt h (MOf m) ≠ 0 := by omega
  have pN' := pN hc
  have aW' := aW hc
  have am' := am hc
  have aG' := aG hc
  have hfW : ∀ q, InRange (F m + BitVec.ofNat 64 16) (40 - 16) q → InRange (W 296 m) (stack + 296) q := fun q h =>
    fInW hpre (by decide) h
  have hX : Ext h d.dmem fun q => InRange base size q ∨ InRange (W 296 m) (stack + 296) q :=
    (hF.ext.trans (Ext.of_same hf)).mono fun q h _ => by
      rcases h with h | h
      · exact h
      · exact .inr (hfW q h)
  have hkh : Kept h d.dmem := hF.kept.trans hk
  have hw : ∀ o, o + 8 ≤ 24 → word d.dmem (MOf m + BitVec.ofNat 64 o) = word h (MOf m + BitVec.ofNat 64 o) :=
    fun o ho => ext_word hX (hh.mM.shift (by omega)) fun i hi hx => by
      rcases hx with hx | hx
      · revert hx; exec_range
      · revert hx; exec_range
  have h0' : word d.dmem (MOf m) = word h (MOf m) := by simpa only [BitVec.add_zero] using hw 0 (by decide)
  have hpd : ptrAt d.dmem (MOf m) = ptrAt h (MOf m) := hw 8 (by decide)
  have hld : lenAt d.dmem (MOf m) = lenAt h (MOf m) := by unfold lenAt; rw [hw 16 (by decide)]
  have hcd : capAt d.dmem (MOf m) = capAt h (MOf m) := by unfold capAt; rw [h0']
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hh.pg.vec.own hc
  have hlv : ∀ q, live d.dmem q = live d0.dmem q := live_eq hf fun i hi hx => by revert hx; exec_range
  have hPp : ptrAt h (MOf m) ≠ p := ne_fresh (n := capAt h (MOf m) * 24) (by omega) o3 hF.fresh
  obtain ⟨hFm0, hFn⟩ := frameH hpre hh
  have pF : Apart p 1572864 (F m) 96 := apart_fresh hF.nw (by decide) (by decide) hF.fresh hFm0
  have pA : Apart p 1572864 (ptrAt h (MOf m)) (capAt h (MOf m) * 24) :=
    apart_fresh hF.nw (by decide) (by omega) hF.fresh o3
  have pnw := hF.nw
  unfold Apart at pF
  unfold NoWrap at pnw
  refine ⟨⟨by rw [hcs _ rfl]; exact hF.fx.rbx, by rw [hcs _ rfl]; exact hF.fx.r14, by rw [hcs _ rfl]; exact hF.fx.rbp,
    by rw [hcs _ rfl]; exact hF.fx.r12, by rw [hcs _ rfl]; exact hF.fx.r13, hsp, ?_, hdf.trans hF.fx.df⟩,
    by rw [hcs _ rfl]; exact hF.r15, hF.lt, hh, hloc,
    vec_keep hh.pg.vec h0' hpd hld (fun _ => by rw [hlv]; exact hF.lq _ hPp) hkh, hld, by rw [hcd]; omega,
    by rw [hcd]; exact hcap, fun i hi => ?_, fun i hi hn => ?_, by rw [hcd, hpd]; exact hh.aW hc,
    by rw [hcd, hpd]; exact hh.pg.am hc, hF.p0, hF.nw, hF.fresh, hF.pG, fun i hi => ?_, by rw [hlv]; exact hF.lp,
    by rw [hcd, hpd]; exact pA, fun q n hn hq hm _ => ?_, KeptOut.of_kept hkh _, hX.mono fun q h _ => ?_,
    hh.wM.of_kept hkh, hh.mM.of_kept hkh⟩
  · exact hF.fx.words.keep hf fun q hq i hi hx => by
      have ho : 64 ≤ q.1 ∧ q.1 ≤ 88 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> simp
      revert hx
      exec_range
  · rw [hpd]
    refine hX _ (fun hx => ?_) (o3 i (by omega))
    rcases hx with hx | hx
    · revert hx; exec_range
    · revert hx; exec_range
  · rw [hcd] at hi
    rw [hpd] at hn
    exact absurd (lt_blk hh.pg (by rw [blk_eq hc]; exact hi)) hn
  · rw [hf _ fun hx => by revert hx; exec_range]
    exact hF.zero i (by omega)
  · rw [hlv, hF.lq q (ne_fresh hn hm hF.fresh)]
    exact hq
  · rcases h with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

end

end X86.Pilot.ExecGrow
