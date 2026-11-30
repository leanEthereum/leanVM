module

public import X86.Pilot.GPowExt

/-!
# `cpu::hints::GPow::note`: the contract

`note(&mut self, k)` (`crates/stable_prover/lean_vm_core/src/cpu/hints.rs`): RDI the `GPow` at `s`, RSI `k`.
`extend(k)` when `k ≥ len` (`GPowX`), then `index.get_or_insert(pow[k], k)` as a tail jump. A trap unless `k < 2^30`
(`extend`'s). Besides `extend`'s blocks (`Fr`), the index table may be freed (`FrN`); `GlN` is what the call keeps,
`NewInN` a block made of freed bytes and bytes that were not data memory.
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX

@[expose] public section

/-- The index table. -/
def FrI (d : DataMem) (s q : BitVec 64) : Prop :=
  InRange (mP d (s + BitVec.ofNat 64 24)) (24 * mN d (s + BitVec.ofNat 64 24)) q

/-- The blocks `note` may free: `extend`'s and the index table. -/
def FrN (d : DataMem) (s q : BitVec 64) : Prop := Fr d s q ∨ FrI d s q

/-- A block made of bytes `note` may free and bytes that were not data memory. -/
def NewInN (d : DataMem) (s b : BitVec 64) (k : Nat) : Prop :=
  ∀ i < k, FrN d s (b + BitVec.ofNat 64 i) ∨ d.get? (b + BitVec.ofNat 64 i) = none

section
variable [AllocModel]

/-- What `note` may change: the headers, the blocks it may free, the registry, the window, bytes that were not data
memory. -/
def ChgN (d : DataMem) (s W : BitVec 64) (nW : Nat) (q : BitVec 64) : Prop :=
  InRange s 88 q ∨ FrN d s q ∨ InRange base size q ∨ InRange W nW q ∨ d.get? q = none

/-- What `note` keeps from `d0`: every byte outside `ChgN`; every byte of data memory outside `FrN` still data memory,
its block's registry entry kept. -/
structure GlN (d0 : DataMem) (s W : BitVec 64) (nW : Nat) (d : DataMem) : Prop where
  so : SameOutside d0 d (ChgN d0 s W nW)
  mp : ∀ q, ¬FrN d0 s q → (d0.get? q).isSome → (d.get? q).isSome
  lv : ∀ q, ¬FrN d0 s q → (d0.get? q).isSome → live d q = live d0 q

end

/-! ## The contract -/

section
variable [AllocModel]

/-- The window: `extend`'s (with its frame, called below three pushes) and the pushes, then the return address. -/
def WN (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 312)

/-- The precondition: the window data memory, not wrapping, apart from the registry; RSP `8 mod 16`; DF clear; a
`GPowOk` apart from the window; `k < 2^30` (else a trap); the coarse map's length below `2^36`, the index's below
`2^37`. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 312 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WN m) (stack + 320)
  wNw : NoWrap (WN m) (stack + 320)
  wG : Apart (WN m) (stack + 320) base size
  df : m.df = false
  gp : GPowOk m.dmem (selfOf m)
  aw : Away m.dmem (selfOf m) (WN m) (stack + 320)
  up : upOf m < 2 ^ 30
  cl : mL m.dmem (selfOf m + BitVec.ofNat 64 56) < 2 ^ 36
  il : mL m.dmem (selfOf m + BitVec.ofNat 64 24) < 2 ^ 37

/-- The postcondition: a `GPowOk`, `len = max len (k + 1)`, the powers below it the model's (`powM`), the coarse map
the model's (`crsM`), the index map one `get_or_insert(g^k, k)` on (`stepM`); the three blocks made of freed and fresh
bytes (`NewInN`); `GlN`; the callee-saved registers and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  GPowOk m'.dmem (selfOf m) ∧
    lenW m'.dmem (selfOf m) = max (lenW m.dmem (selfOf m)) (upOf m + 1) ∧
    (∀ j < max (lenW m.dmem (selfOf m)) (upOf m + 1),
      pw m'.dmem (selfOf m) j = powM (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) j) ∧
    MapIs m'.dmem (selfOf m + BitVec.ofNat 64 56) (crsM (stOf m.dmem (selfOf m + BitVec.ofNat 64 56))
      (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) (upOf m + 1 - lenW m.dmem (selfOf m))) ∧
    MapIs m'.dmem (selfOf m + BitVec.ofNat 64 24) (stepM (stOf m.dmem (selfOf m + BitVec.ofNat 64 24))
      (powM (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) (upOf m)) (BitVec.ofNat 64 (upOf m))) ∧
    NewInN m.dmem (selfOf m) (ptrW m'.dmem (selfOf m)) (capW m'.dmem (selfOf m) * 8) ∧
    NewInN m.dmem (selfOf m) (mP m'.dmem (selfOf m + BitVec.ofNat 64 56))
      (24 * mN m'.dmem (selfOf m + BitVec.ofNat 64 56)) ∧
    NewInN m.dmem (selfOf m) (mP m'.dmem (selfOf m + BitVec.ofNat 64 24))
      (24 * mN m'.dmem (selfOf m + BitVec.ofNat 64 24)) ∧
    GlN m.dmem (selfOf m) (WN m) (stack + 312) m'.dmem ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

end

/-! ## Keeping -/

section
variable [AllocModel]

/-- `extend`'s keeping is `note`'s. -/
theorem GlN.of_gl {d0 d : DataMem} {s W : BitVec 64} {nW : Nat} (h : Gl d0 s W nW d) (hs : NoWrap s 88) :
    GlN d0 s W nW d :=
  ⟨h.so.mono fun q hq => by
      rcases hq with hq | hq | hq | hq | hq | hq
      · exact .inl (hq.mono (by decide))
      · exact .inl (hq.widen (by decide) hs (by decide))
      · exact .inr (.inl (.inl hq))
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq))),
    fun q hF hq => h.mp q (fun h' => hF (.inl h')) hq, fun q hF hq => h.lv q (fun h' => hF (.inl h')) hq⟩

/-- A change within a window apart from the registry. -/
theorem GlN.of_frame {d0 d : DataMem} {s W : BitVec 64} {nW : Nat} (hf : SameOutside d0 d (InRange W nW))
    (hk : Kept d0 d) (hWn : NoWrap W nW) (hG : Apart W nW base size) : GlN d0 s W nW d := by
  have hlv : ∀ q, live d q = live d0 q := MallocKit.live_eq hf fun i hi hx =>
    not_inRange_of_apart hG.symm base_nw hWn hi hx
  exact ⟨hf.mono fun q hq => .inr (.inr (.inr (.inl hq))), fun q _ h => hk q h, fun q _ _ => hlv q⟩

/-- A wider window. -/
theorem GlN.widen {d0 d : DataMem} {s W W' : BitVec 64} {nW nW' : Nat} (h : GlN d0 s W nW d)
    (hW : ∀ q, InRange W nW q → InRange W' nW' q) : GlN d0 s W' nW' d :=
  ⟨h.so.mono fun q hq => by
      rcases hq with hq | hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl (hW q hq))))
      · exact .inr (.inr (.inr (.inr hq))), h.mp, h.lv⟩

/-- Two keepings, the second's freed blocks the first's or fresh, its window within the first's. -/
theorem GlN.trans {d0 d1 d2 : DataMem} {s W W' : BitVec 64} {nW nW' : Nat} (h1 : GlN d0 s W nW d1)
    (h2 : GlN d1 s W' nW' d2) (hF : ∀ q, FrN d1 s q → FrN d0 s q ∨ d0.get? q = none)
    (hW : ∀ q, InRange W' nW' q → InRange W nW q) : GlN d0 s W nW d2 := by
  have hnF : ∀ q, ¬FrN d0 s q → (d0.get? q).isSome → ¬FrN d1 s q := fun q h0 hm h => by
    rcases hF q h with h | h
    · exact h0 h
    · rw [h] at hm
      exact absurd hm (by simp)
  refine ⟨fun q hq => ?_, fun q h0 hm => h2.mp q (hnF q h0 hm) (h1.mp q h0 hm),
    fun q h0 hm => (h2.lv q (hnF q h0 hm) (h1.mp q h0 hm)).trans (h1.lv q h0 hm)⟩
  have e1 := h1.so q hq
  refine (h2.so q fun hc => hq ?_).trans e1
  rcases hc with hc | hc | hc | hc | hc
  · exact .inl hc
  · rcases hF q hc with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inl hc))
  · exact .inr (.inr (.inr (.inl (hW q hc))))
  · exact .inr (.inr (.inr (.inr (e1 ▸ hc))))

/-- A block of the second keeping's freed and fresh bytes is of the first's. -/
theorem NewInN.trans {d0 d1 : DataMem} {s W b : BitVec 64} {nW k : Nat} (h : NewInN d1 s b k)
    (h1 : GlN d0 s W nW d1) (hF : ∀ q, FrN d1 s q → FrN d0 s q ∨ d0.get? q = none) : NewInN d0 s b k := by
  intro i hi
  rcases h i hi with h' | h'
  · exact hF _ h'
  · by_cases hF0 : FrN d0 s (b + BitVec.ofNat 64 i)
    · exact .inl hF0
    · refine .inr ?_
      cases hq : d0.get? (b + BitVec.ofNat 64 i) with
      | none => rfl
      | some y =>
        have := h1.mp _ hF0 (by rw [hq]; rfl)
        rw [h'] at this
        exact absurd this (by simp)

end

theorem NewIn.toN {d : DataMem} {s b : BitVec 64} {k : Nat} (h : NewIn d s b k) : NewInN d s b k :=
  fun i hi => (h i hi).imp_left .inl

end

end X86.Pilot.GPowN
