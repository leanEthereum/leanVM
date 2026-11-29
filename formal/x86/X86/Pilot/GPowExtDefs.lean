module

public import X86.Pilot.GPowMap
public import X86.Pilot.SpecExtendWith2Defs
public import X86.Pilot.GPowExtWalks
public import X86.Pilot.F128Inv

/-!
# `cpu::hints::GPow::extend`: the contract

`extend(&mut self, upto)` (`crates/stable_prover/lean_vm_core/src/cpu/hints.rs`): RDI the `GPow`, RSI `upto`. The
`GPow` at `s`: the powers `pow: Vec<F64>` at `s`, the maps `index` at `s + 24` and `coarse` at `s + 56`. A trap
unless `upto < 2^30`; `pow.resize(upto + 1, 0)` (`spec_extend_with` when it grows); then for `k` from the old length
to `upto`, `pow[k] = mul_by_g(pow[k - 1])`, and `coarse.get_or_insert(pow[k], k)` when `64 ∣ k`. The model: `powM`,
`crsM`. Every block the call leaves is made of the blocks it may free (`Fr`) and bytes that were not data memory
(`NewIn`); `Gl` is what it keeps.
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit

@[expose] public section

/-- The powers after `extend` from `a`: the old ones below `a`, each next one the previous times `g` (`mul_by_g`). -/
def powM (p : Nat → BitVec 64) (a : Nat) : Nat → BitVec 64
  | 0 => p 0
  | k + 1 => if k + 1 < a then p (k + 1) else F128Inv.mulByG (powM p a k)

/-- The coarse map after the turns `a, …, a + i - 1`: `get_or_insert(pow[k], k)` at each multiple `k` of 64. -/
def crsM (s : St) (p : Nat → BitVec 64) (a : Nat) : Nat → St
  | 0 => s
  | i + 1 => if (a + i) % 64 = 0 then stepM (crsM s p a i) (powM p a (a + i)) (BitVec.ofNat 64 (a + i))
    else crsM s p a i

/-- The powers in memory. -/
def pw (d : DataMem) (s : BitVec 64) (j : Nat) : BitVec 64 := word d (ptrW d s + BitVec.ofNat 64 (8 * j))

section
variable [AllocModel]

/-- **A `GPow` at `s`**: the three headers (88 bytes) not wrapping, apart from the registry, the powers' header data
memory; `1 ≤ len ≤ cap`, `8 cap < 2^63`; the powers' buffer nonnull, live, data memory, not wrapping, apart from the
registry and the headers; both maps `MapOk`; the three blocks apart from the headers and from each other. -/
structure GPowOk (d : DataMem) (s : BitVec 64) : Prop where
  sMap : Mapped d s 24
  sNw : NoWrap s 88
  sG : Apart s 88 base size
  len1 : 1 ≤ lenW d s
  lenle : lenW d s ≤ capW d s
  capOk : capW d s * 8 < 2 ^ 63
  pNz : ptrW d s ≠ 0
  pLive : live d (ptrW d s) = some (capW d s * 8)
  pMap : Mapped d (ptrW d s) (capW d s * 8)
  pNw : NoWrap (ptrW d s) (capW d s * 8)
  pG : Apart (ptrW d s) (capW d s * 8) base size
  pS : Apart (ptrW d s) (capW d s * 8) s 88
  idx : MapOk d (s + BitVec.ofNat 64 24)
  crs : MapOk d (s + BitVec.ofNat 64 56)
  iS : mN d (s + BitVec.ofNat 64 24) ≠ 0 →
    Apart (mP d (s + BitVec.ofNat 64 24)) (24 * mN d (s + BitVec.ofNat 64 24)) s 88
  cS : mN d (s + BitVec.ofNat 64 56) ≠ 0 →
    Apart (mP d (s + BitVec.ofNat 64 56)) (24 * mN d (s + BitVec.ofNat 64 56)) s 88
  pI : mN d (s + BitVec.ofNat 64 24) ≠ 0 →
    Apart (ptrW d s) (capW d s * 8) (mP d (s + BitVec.ofNat 64 24)) (24 * mN d (s + BitVec.ofNat 64 24))
  pC : mN d (s + BitVec.ofNat 64 56) ≠ 0 →
    Apart (ptrW d s) (capW d s * 8) (mP d (s + BitVec.ofNat 64 56)) (24 * mN d (s + BitVec.ofNat 64 56))
  iC : mN d (s + BitVec.ofNat 64 24) ≠ 0 → mN d (s + BitVec.ofNat 64 56) ≠ 0 →
    Apart (mP d (s + BitVec.ofNat 64 24)) (24 * mN d (s + BitVec.ofNat 64 24)) (mP d (s + BitVec.ofNat 64 56))
      (24 * mN d (s + BitVec.ofNat 64 56))

/-- The `GPow`'s headers and blocks apart from a window. -/
structure Away (d : DataMem) (s W : BitVec 64) (nW : Nat) : Prop where
  hs : Apart s 88 W nW
  hp : Apart (ptrW d s) (capW d s * 8) W nW
  hi : mN d (s + BitVec.ofNat 64 24) ≠ 0 →
    Apart (mP d (s + BitVec.ofNat 64 24)) (24 * mN d (s + BitVec.ofNat 64 24)) W nW
  hc : mN d (s + BitVec.ofNat 64 56) ≠ 0 →
    Apart (mP d (s + BitVec.ofNat 64 56)) (24 * mN d (s + BitVec.ofNat 64 56)) W nW

end

/-- The blocks `extend` may free: the powers' buffer and the coarse table. -/
def Fr (d : DataMem) (s q : BitVec 64) : Prop :=
  InRange (ptrW d s) (capW d s * 8) q ∨ InRange (mP d (s + BitVec.ofNat 64 56)) (24 * mN d (s + BitVec.ofNat 64 56)) q

/-- A block made of bytes `extend` may free and bytes that were not data memory. -/
def NewIn (d : DataMem) (s b : BitVec 64) (k : Nat) : Prop :=
  ∀ i < k, Fr d s (b + BitVec.ofNat 64 i) ∨ d.get? (b + BitVec.ofNat 64 i) = none

section
variable [AllocModel]

/-- What `extend` may change: the powers' and the coarse map's headers, the blocks it may free, the registry, the
window below the return address, and bytes that were not data memory. -/
def Chg (d : DataMem) (s W : BitVec 64) (nW : Nat) (q : BitVec 64) : Prop :=
  InRange s 24 q ∨ InRange (s + BitVec.ofNat 64 56) 32 q ∨ Fr d s q ∨ InRange base size q ∨ InRange W nW q ∨
    d.get? q = none

/-- What `extend` keeps from `d0`: every byte outside `Chg`; every byte of data memory outside `Fr` still data memory,
its block's registry entry kept. -/
structure Gl (d0 : DataMem) (s W : BitVec 64) (nW : Nat) (d : DataMem) : Prop where
  so : SameOutside d0 d (Chg d0 s W nW)
  mp : ∀ q, ¬Fr d0 s q → (d0.get? q).isSome → (d.get? q).isSome
  lv : ∀ q, ¬Fr d0 s q → (d0.get? q).isSome → live d q = live d0 q

end

/-! ## The contract -/

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def upOf (m : MachineData) : Nat := (reg m .rsi).toNat
/-- The frame: the callees' return slot, five pushes, the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .rbx), (16, reg m .r12), (24, reg m .r13), (32, reg m .r14), (40, reg m .r15),
    (48, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The window: the callees' (`get_or_insert`'s, `spec_extend_with`'s) and the frame, `stack + 280` bytes below RSP,
then the return address. -/
def WE (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 280)

/-- The precondition: the window data memory, not wrapping, apart from the registry; RSP `8 mod 16`; DF clear; a
`GPowOk` apart from the window; `upto < 2^30` (else a trap); the coarse map's length below `2^36`. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 280 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WE m) (stack + 288)
  wNw : NoWrap (WE m) (stack + 288)
  wG : Apart (WE m) (stack + 288) base size
  df : m.df = false
  gp : GPowOk m.dmem (selfOf m)
  aw : Away m.dmem (selfOf m) (WE m) (stack + 288)
  up : upOf m < 2 ^ 30
  cl : mL m.dmem (selfOf m + BitVec.ofNat 64 56) < 2 ^ 36

/-- The postcondition: a `GPowOk`, `len = upto + 1`, the powers up to `upto` the model's (`powM`), the coarse map the
model's (`crsM`); the powers' buffer and the coarse table made of freed bytes and fresh ones (`NewIn`); `Gl`; the
callee-saved registers and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  GPowOk m'.dmem (selfOf m) ∧ lenW m'.dmem (selfOf m) = upOf m + 1 ∧
    (∀ j ≤ upOf m, pw m'.dmem (selfOf m) j = powM (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) j) ∧
    MapIs m'.dmem (selfOf m + BitVec.ofNat 64 56) (crsM (stOf m.dmem (selfOf m + BitVec.ofNat 64 56))
      (pw m.dmem (selfOf m)) (lenW m.dmem (selfOf m)) (upOf m + 1 - lenW m.dmem (selfOf m))) ∧
    NewIn m.dmem (selfOf m) (ptrW m'.dmem (selfOf m)) (capW m'.dmem (selfOf m) * 8) ∧
    NewIn m.dmem (selfOf m) (mP m'.dmem (selfOf m + BitVec.ofNat 64 56))
      (24 * mN m'.dmem (selfOf m + BitVec.ofNat 64 56)) ∧
    Gl m.dmem (selfOf m) (WE m) (stack + 280) m'.dmem ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

/-- The return's postcondition. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-! ## Ranges -/

/-- A byte in a range is one of its bytes. -/
theorem inRange_at {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    q = a + BitVec.ofNat 64 (q - a).toNat ∧ (q - a).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Two ranges are apart when no byte of one lies in the other. -/
theorem apart_of_out {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ i < k, ¬InRange a n (b + BitVec.ofNat 64 i)) : Apart b k a n := by
  unfold Apart
  have := a.isLt
  have := b.isLt
  unfold NoWrap at ha
  rcases Nat.lt_or_ge (b.toNat + k) (a.toNat + 1) with h1 | h1
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (a.toNat + n) (b.toNat + 1) with h2 | h2
  · exact .inr (by omega)
  exfalso
  rcases Nat.lt_or_ge b.toNat a.toNat with h3 | h3
  · refine h (a.toNat - b.toNat) (by omega) ?_
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 hk ?_
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega

/-- A block of freed and fresh bytes is apart from a range of data memory outside the freed blocks. -/
theorem NewIn.apart {d : DataMem} {s b a : BitVec 64} {k n : Nat} (h : NewIn d s b k) (hk : 0 < k)
    (hm : Mapped d a n) (ha : NoWrap a n) (hn : 0 < n) (hF : ∀ i < n, ¬Fr d s (a + BitVec.ofNat 64 i)) :
    Apart b k a n := by
  refine apart_of_out ha hn hk fun i hi hx => ?_
  obtain ⟨e, hlt⟩ := inRange_at hx
  rcases h i hi with h1 | h1
  · rw [e] at h1
    exact hF _ hlt h1
  · have h2 := hm _ hlt
    rw [← e, h1] at h2
    exact absurd h2 (by simp)

section
variable [AllocModel]

/-- Bytes not data memory after a run that keeps `Gl` are made of freed and fresh ones. -/
theorem Gl.newIn {d0 d : DataMem} {s W : BitVec 64} {nW : Nat} (hg : Gl d0 s W nW d) {b : BitVec 64} {k : Nat}
    (h : ∀ i < k, d.get? (b + BitVec.ofNat 64 i) = none) : NewIn d0 s b k := by
  intro i hi
  by_cases hF : Fr d0 s (b + BitVec.ofNat 64 i)
  · exact .inl hF
  · refine .inr ?_
    cases hq : d0.get? (b + BitVec.ofNat 64 i) with
    | none => rfl
    | some y =>
      have h1 := hg.mp _ hF (by rw [hq]; rfl)
      rw [h i hi] at h1
      exact absurd h1 (by simp)

theorem Gl.refl (d : DataMem) (s W : BitVec 64) (nW : Nat) : Gl d s W nW d :=
  ⟨SameOutside.refl _ _, fun _ _ h => h, fun _ _ _ => rfl⟩

/-- A freed or fresh byte may change. -/
theorem NewIn.chg {d : DataMem} {s b W : BitVec 64} {k nW : Nat} (h : NewIn d s b k) {i : Nat} (hi : i < k) :
    Chg d s W nW (b + BitVec.ofNat 64 i) := by
  rcases h i hi with h1 | h1
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr (.inr (.inr h1))))

end

end

end X86.Pilot.GPowX
