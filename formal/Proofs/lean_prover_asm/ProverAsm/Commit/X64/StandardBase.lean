module

public import ProverAsm.Commit.X64.StandardStatement
public import Elf.X64.Sym
public import Elf.X64.Sym.Cfg.RtPost
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverX64V3Clmul.Runtime.Common

/-!
# `standard`'s run against the runtime

`standard` calls the allocator (`malloc` three times, `free` once at its tail) and `memcpy`, `memset` and
`F64::inv`, and writes its own frame, the three heap blocks it allocates and the result's 48 bytes. `Traj`
is what holds of memory and the runtime at each point of the run, from the entry `m0` with the runtime at
`σ0`: the runtime's invariant and its blocks apart and mapped (`RtAt`), every byte of `m0` still mapped,
memory changed only where `StandardPost`'s `RtPost` allows it (the runtime's memory at `σ0`, the stack,
the result, what was unmapped), the runtime owning only what it owned or what was unmapped, and the live
blocks kept.

- `traj_entry`: at the entry, from `RtPre`;
- `traj_rt`: across a call into the runtime (`RtPost` with nothing given) whose stack is inside the entry's;
- `traj_write`: across the function's own writes, to the stack, a live block or the result;
- `rtPre_call`: `RtPre` at a call whose stack is inside the entry's.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- What the run allows to change, from `m0` with the runtime at `σ0` and `S` bytes of stack: the runtime's
memory, the stack, the result's 48 bytes, what was unmapped. -/
def Allowed (σ0 : RtState) (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  σ0.own p ∨ scratch m0 S p ∨ InRange (reg m0 .rdi) nttBytes p ∨ (m0.dmem.get? p).isNone

/-- **The run so far**, from `m0` with the runtime at `σ0`, to memory `d` with the runtime at `σ`. -/
structure Traj (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : DataMem) :
    Prop where
  inv : rt.Inv σ d
  live : LiveApart σ d
  got : GotSlots σ d
  kept : KeptOff σ0.own m0.dmem d
  same : SameOutside m0.dmem d (Allowed σ0 S m0)
  own : ∀ p, σ.own p → σ0.own p ∨ (m0.dmem.get? p).isNone
  keeps : KeepsLive σ0 σ
  hole : ∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone
  threads : SameThreads σ0 σ

/-- The entry's stack and runtime: `RtPre` at `m0`, the result's 48 bytes off the stack, not the runtime's and
apart from the GOT slots. -/
structure Entry (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  pre : RtPre rt S σ0 m0
  out : OffStack m0 S (reg m0 .rdi) nttBytes ∧ (∀ i < nttBytes, ¬ σ0.own (off (reg m0 .rdi) i)) ∧
    GotApart (reg m0 .rdi) nttBytes
  outMapped : Mapped m0.dmem (reg m0 .rdi) nttBytes

end

/-! ## Arithmetic of the stack -/

theorem toNat_sub_of_le {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  have : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

/-- The `k'` bytes from `n'` below `a` are among the `k` bytes from `n ≥ n'` below `a`, when they end below
the latter's end. -/
theorem inRange_sub_mono {a p : BitVec 64} {n n' k k' : Nat} (h1 : n' ≤ n)
    (h2 : n - n' + k' ≤ k) (hk : k ≤ 2 ^ 64) (h : InRange (a - BitVec.ofNat 64 n') k' p) :
    InRange (a - BitVec.ofNat 64 n) k p := by
  unfold InRange at h ⊢
  have ha := a.isLt
  have e : p - (a - BitVec.ofNat 64 n) = (p - (a - BitVec.ofNat 64 n')) + BitVec.ofNat 64 (n - n') := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n - n' < 2 ^ 64 by omega)]
  omega

/-- The `S'` bytes of stack below `r` and its return address, `c ≥ 8` bytes under the entry's RSP, are in the
entry's stack. -/
theorem scratchRet_sub {m0 m : MachineData} {S S' c : Nat} (hS : 8 + c + S' ≤ S) (hc : 8 ≤ c)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 c) (h0 : S ≤ (rspOf m0).toNat) {p : BitVec 64}
    (hp : scratchRet m S' p) : scratch m0 S p := by
  unfold scratchRet at hp
  unfold scratch
  rw [hr, show rspOf m0 - BitVec.ofNat 64 c - BitVec.ofNat 64 S' = rspOf m0 - BitVec.ofNat 64 (c + S') by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m0).isLt
    omega] at hp
  exact inRange_sub_mono (by omega) (by omega) (by have := (rspOf m0).isLt; omega) hp

theorem scratch_scratchRet {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h; unfold scratchRet InRange; omega

/-- The stack of a callee `c ≥ 8` bytes under the entry's RSP is in the entry's. -/
theorem scratch_sub {m0 m : MachineData} {S S' c : Nat} (hS : 8 + c + S' ≤ S) (hc : 8 ≤ c)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 c) (h0 : S ≤ (rspOf m0).toNat) {p : BitVec 64}
    (hp : scratch m S' p) : scratch m0 S p :=
  scratchRet_sub hS hc hr h0 (scratch_scratchRet hp)

/-! ## The run -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {m0 : MachineData}

omit [Kraken.Labels] in
/-- What is not data memory along the run was the runtime's at the entry or no data memory then. -/
theorem own_or_unmapped {d : DataMem} (hk : KeptOff σ0.own m0.dmem d) {p : BitVec 64} (h : (d.get? p).isNone) :
    σ0.own p ∨ (m0.dmem.get? p).isNone :=
  ProverX64V3Clmul.Runtime.isNone_of_keptOff hk h

omit [Kraken.Labels] in
theorem allowed_of_unmapped {d : DataMem} (hk : KeptOff σ0.own m0.dmem d) {p : BitVec 64} (h : (d.get? p).isNone) :
    Allowed σ0 S m0 p :=
  (own_or_unmapped hk h).elim .inl fun h => .inr (.inr (.inr h))

/-- **At the entry.** -/
theorem traj_entry (h : RtPre rt S σ0 m0) : Traj rt S σ0 m0 σ0 m0.dmem where
  inv := h.2.1
  live := h.2.2.1
  got := h.2.2.2.2.1
  kept := fun _ _ h => h
  same := fun _ _ => rfl
  own := fun _ hp => .inl hp
  keeps := fun _ hb => hb
  hole := fun _ _ h => h
  threads := ⟨rfl, rfl⟩

/-- The entry's stack is not the runtime's at any point of the run. -/
theorem Traj.not_own_scratch {d : DataMem} (ht : Traj rt S σ0 m0 σ d) (he : Entry rt S σ0 m0) {p : BitVec 64}
    (hp : scratch m0 S p) : ¬ σ.own p := by
  intro ho
  have hS := he.pre.1
  rcases ht.own p ho with h | h
  · exact he.pre.2.2.2.1 p (scratch_scratchRet hp) h
  · unfold scratch at hp
    obtain ⟨i, hi, rfl⟩ : ∃ i < S, p = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i :=
      ⟨_, hp, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
    have := hS.2.2 i (by omega)
    simp_all

/-- **`RtPre` at a call** `c ≥ 8` bytes under the entry's RSP with `S'` bytes of stack. -/
theorem rtPre_call {d : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem) (he : Entry rt S σ0 m0) {S' c : Nat}
    (hS : 8 + c + S' ≤ S) (hc : 8 ≤ c) (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 c) : RtPre rt S' σ d := by
  have hS0 := he.pre.1
  have h1 := hS0.1
  have h2 := hS0.2.1
  have hrc : (rspOf d).toNat = (rspOf m0).toNat - c := by rw [hr, toNat_sub_of_le (by omega)]
  refine ⟨⟨by rw [hrc]; omega, by rw [hrc]; omega, fun i hi => ?_⟩, ht.inv, ht.live,
    fun p hp => ht.not_own_scratch he (scratchRet_sub hS hc hr h1 hp), ht.got, fun l hl i hi hp => ?_⟩
  · refine ht.kept _ (he.pre.2.2.2.1 _ (scratch_scratchRet (scratchRet_sub hS hc hr h1
      (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi)))) ?_
    have := hS0.2.2 (S - (c + S') + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - (c + S') + i) =
      rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i by
        rw [hr]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := (rspOf m0).isLt
        omega] at this
  · exact he.pre.2.2.2.2.2 l hl i hi (scratch_scratchRet (scratchRet_sub hS hc hr h1 hp))

/-- **Across a call into the runtime** `c ≥ 8` bytes under the entry's RSP, with nothing given. -/
theorem traj_rt {d d' : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem) (he : Entry rt S σ0 m0) {S' c : Nat}
    (hS : 8 + c + S' ≤ S) (hc : 8 ≤ c) (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 c)
    (hp : RtPost rt S' σ σ' (fun _ ↦ False) d d') (hk : KeepsLive σ σ') (hh : HoleKept d d') :
    Traj rt S σ0 m0 σ' d'.dmem where
  inv := hp.2.1
  live := hp.2.2.1
  got := hp.got
  kept := ht.kept.step hp.keepOff ht.own
  same := by
    intro p hp'
    rw [hp.2.2.2.1 p fun h => ?_]
    · exact ht.same p hp'
    rcases h with h | h | h | h
    · rcases ht.own p h with h | h
      · exact hp' (.inl h)
      · exact hp' (.inr (.inr (.inr h)))
    · exact hp' (.inr (.inl (scratch_sub hS hc hr he.pre.1.1 h)))
    · exact h
    · exact hp' (allowed_of_unmapped ht.kept h)
  own := by
    intro p h
    rcases hp.2.2.2.2.1 p h with h | h | h
    · exact ht.own p h
    · exact own_or_unmapped ht.kept h
    · exact h.elim
  keeps := fun b hb => hk b (ht.keeps b hb)
  hole := fun p hp hn => hh p hp (ht.hole p hp hn)
  threads := ⟨hp.threads.1.trans ht.threads.1, hp.threads.2.trans ht.threads.2⟩

omit [Kraken.Labels] in
theorem addr_of_inRange {b p : BitVec 64} {n : Nat} (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i :=
  ⟨(p - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

/-- **Across the function's own writes** to `W`: the entry's stack, the result's 48 bytes, and fresh bytes
(the runtime's at the entry, or unmapped) of the live blocks; mapped memory that is not the runtime's stays mapped. -/
theorem traj_write {W : BitVec 64 → Prop} {d d' : DataMem} (ht : Traj rt S σ0 m0 σ d) (he : Entry rt S σ0 m0)
    (hs : SameOutside d d' W) (hk : Kept d d')
    (hW : ∀ p, W p → scratch m0 S p ∨ InRange (reg m0 .rdi) nttBytes p ∨
      ((σ0.own p ∨ (m0.dmem.get? p).isNone) ∧ ∃ b ∈ σ.live, InRange b.1 b.2 p)) :
    Traj rt S σ0 m0 σ d' := by
  have hnot : ∀ p, W p → ¬ σ.own p := by
    intro p hp ho
    rcases hW p hp with h | h | ⟨-, b, hb, h⟩
    · exact ht.not_own_scratch he h ho
    · obtain ⟨i, hi, rfl⟩ := addr_of_inRange h
      rcases ht.own _ ho with h' | h'
      · exact he.out.2.1 i hi h'
      · have := he.outMapped i hi
        simp_all
    · obtain ⟨i, hi, rfl⟩ := addr_of_inRange h
      exact ht.live.1 b hb i hi ho
  have hS0 := he.pre.1
  refine ⟨rt.inv_frame σ d d' ht.inv fun p ho => hs p fun h => hnot p h ho,
    ⟨ht.live.1, ht.live.2.1, fun b hb => ⟨fun i hi => hk _ ((ht.live.2.2 b hb).1 i hi),
      (ht.live.2.2 b hb).2⟩⟩, ⟨fun l hl => ?_, ht.got.2.1, ht.got.2.2⟩, ht.kept.trans_kept hk, ?_, ht.own,
      ht.keeps, ?_, ht.threads⟩
  · obtain ⟨⟨hm, hv⟩, hnw, hno⟩ := ht.got.1 l hl
    have hb : ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i) := by
      intro i hi
      refine hs _ fun hw => ?_
      rcases hW _ hw with h | h | ⟨-, b, hb, h⟩
      · exact he.pre.2.2.2.2.2 l hl i hi (scratch_scratchRet h)
      · exact he.out.2.2 l hl i hi h
      · exact ht.got.2.1 b hb l hl i hi h
    refine ⟨⟨fun i hi => by rw [hb i hi]; exact hm i hi, ?_⟩, hnw, hno⟩
    rw [← hv]
    unfold wordOf
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [hb i (by simpa using hi)]
  · intro p hp
    rw [hs p fun hw => hp ?_]
    · exact ht.same p hp
    rcases hW p hw with h | h | ⟨h, -⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
  · -- The writes are to data memory: the entry's stack, the result, live blocks.
    intro p hp hn
    have hd := ht.hole p hp hn
    rw [hs p fun hw => ?_]
    · exact hd
    rcases hW p hw with h | h | ⟨-, b, hb, h⟩
    · obtain ⟨i, hi, rfl⟩ : ∃ i < S, p = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i :=
        ⟨_, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
      have := hS0.2.2 i (by omega)
      simp_all
    · obtain ⟨i, hi, rfl⟩ := addr_of_inRange h
      have := he.outMapped i hi
      simp_all
    · obtain ⟨i, hi, rfl⟩ := addr_of_inRange h
      have := (ht.live.2.2 b hb).1 i hi
      simp_all

end

/-! ## Bytes and intervals -/

/-- Two intervals that do not wrap around and share no byte are apart. -/
theorem apart_of_not_inRange {a b : BitVec 64} {n k : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + k ≤ 2 ^ 64)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ i < k, ¬ InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold Apart
  by_cases h1 : a.toNat + n ≤ b.toNat
  · exact .inl h1
  by_cases h2 : b.toNat + k ≤ a.toNat
  · exact .inr h2
  exfalso
  have hi : (if a.toNat ≤ b.toNat then 0 else a.toNat - b.toNat) < k := by split <;> omega
  refine h _ hi ?_
  rw [inRange_iff ha, Sym.toNat_add_ofNat _ _ (by omega)]
  split <;> omega

/-- The bytes `x` of a mapped 8-byte word whose little-endian number is `x`. -/
theorem bytes_of_wordOf {d : DataMem} {a x : BitVec 64} (hm : Mapped d a 8) (hw : wordOf d a 8 = x.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i) := by
  have hc : ∀ j < 8, ∃ b : UInt8, d.get? (a + BitVec.ofNat 64 j) = some b := fun j hj => by
    have := hm j hj
    cases h : d.get? (a + BitVec.ofNat 64 j) with
    | none => rw [h] at this; cases this
    | some b => exact ⟨b, rfl⟩
  obtain ⟨b0, h0⟩ := hc 0 (by decide)
  obtain ⟨b1, h1⟩ := hc 1 (by decide)
  obtain ⟨b2, h2⟩ := hc 2 (by decide)
  obtain ⟨b3, h3⟩ := hc 3 (by decide)
  obtain ⟨b4, h4⟩ := hc 4 (by decide)
  obtain ⟨b5, h5⟩ := hc 5 (by decide)
  obtain ⟨b6, h6⟩ := hc 6 (by decide)
  obtain ⟨b7, h7⟩ := hc 7 (by decide)
  simp only [wordOf, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7,
    Option.getD_some] at hw
  have l0 := b0.toNat_lt; have l1 := b1.toNat_lt; have l2 := b2.toNat_lt; have l3 := b3.toNat_lt
  have l4 := b4.toNat_lt; have l5 := b5.toNat_lt; have l6 := b6.toNat_lt; have l7 := b7.toNat_lt
  intro i hi
  have e : ∀ (b : UInt8), b.toNat = x.toNat / 2 ^ (8 * i) % 256 → some b = some (byteOf x i) := by
    intro b hb
    congr 1
    apply UInt8.toNat_inj.mp
    rw [byteOf, UInt8.toNat_ofNat', hb]
  match i, hi with
  | 0, _ => rw [h0]; exact e _ (by simp only [Nat.reduceMul, Nat.reducePow]; omega)
  | 1, _ => rw [h1]; exact e _ (by simp only [Nat.reduceMul, Nat.reducePow]; omega)
  | 2, _ => rw [h2]; exact e _ (by simp only [Nat.reduceMul, Nat.reducePow]; omega)
  | 3, _ => rw [h3]; exact e _ (by simp only [Nat.reduceMul, Nat.reducePow]; omega)
  | 4, _ => rw [h4]; exact e _ (by simp only [Nat.reduceMul, Nat.reducePow]; omega)
  | 5, _ => rw [h5]; exact e _ (by simp only [Nat.reduceMul, Nat.reducePow]; omega)
  | 6, _ => rw [h6]; exact e _ (by simp only [Nat.reduceMul, Nat.reducePow]; omega)
  | 7, _ => rw [h7]; exact e _ (by simp only [Nat.reduceMul, Nat.reducePow]; omega)

/-! ## Blocks -/

/-- `exec_then_ro` from a machine state at the block's address. -/
theorem exec_at_ro [Host] {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit}
    {st : MachineState} {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k)
    (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact exec_then_ro hk hx hwf hret hm cont

end

end ProverAsm.Commit.X64.Standard
