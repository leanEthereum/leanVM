module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.NativeRustcProverX64.Transcript.Code.Bcmp
public meta import Bridge.NativeRustcProverX64.Transcript.Code.Bcmp

/-!
# A cut proof over slices of runtime length: `bcmp(a, b, n)`

`bcmp` of the pinned x86-64 assembly (`transcript-x86_64.s`) with the length `n` in RDX a ghost, not
a literal: the loop reads `a[i]` and `b[i]` until a byte differs or `i = n`. The slices `a` and `b`
may be the same bytes (both read-only), and are apart from the frame, and that is all the proof is
given.

A cut's regions have literal sizes, so a slice of runtime length is not a region. Its *element* at
the loop's index is: the head cut has the frame (region 0, writable) and the two bytes `a + i` and
`b + i` (regions 1 and 2, read-only, base ghosts 20 and 21). The executor resolves the loads
`(%rdi,%rax)` to those regions through the cut's aliases `rdi + rax = base 1`, `rsi + rax = base 2`.
Each iteration, the cut's edge makes the next elements new regions (`Fresh2`): mapped and apart
from the frame, from the slices' facts and `i + 1 < n`; the two bytes need not be apart from each
other (`Cut2.ro`, `Env.WFRo`).

- `wEntry`, `wHead`: the walks, their leaves checked by the kernel;
- `head_step`: from the head, the machine reaches the exit, or the head again with `n - i` smaller;
- `bcmp_slice_spec`: from the entry, with a nonempty mapped slice pair, it reaches the exit with
  RAX 0 or 1, memory as it was (`SameOutside` the bytes that were not data memory).
-/

namespace NativeRustcX64.Sym.Cfg.Test.Slice

open NativeRustcProverX64.Transcript.Bcmp

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The entry: the return address only (region 0). -/
def entry : Cut2 := Cut2.entry 0 [] [] []

/-- The callee-saved registers, as at the entry. -/
def keep : List (Reg64 × Sym) := [.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r => (r, .var r.idx)

/-- The loop head: RAX the index (ghost 18), RDX the length (3), RDI `a` (5), RSI `b` (4); regions 1
and 2 the bytes `a + i` and `b + i` (base ghosts 20 and 21), read-only, reached by the aliases. -/
def head : Cut2 where
  i := 5
  rs := [(17, 8), (20, 1), (21, 1)]
  regs := ([(.rsp, .ptr 0 0), (.rax, .var 18), (.rdx, .var 3), (.rdi, .var 5), (.rsi, .var 4),
    (.r8, .var 8), (.r9, .var 9), (.r10, .var 10), (.r11, .var 11)] : List (Reg64 × Sym)) ++ keep
  words := [⟨0, 0, 8, .var 16⟩]
  aliases := [(.bin .add .W64 (.var 5) (.var 18), 1, 0), (.bin .add .W64 (.var 4) (.var 18), 2, 0)]
  ro := [1, 2]

sym_walk wEntry := run code (jumpTable code) [5] entry.i entry.S

sym_walk wHead := run code (jumpTable code) [5] head.i head.S

/-! ## The facts -/

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The slices `a` (ghost 5) and `b` (ghost 4) of `n` bytes (ghost 3) are data memory at the entry, do
not wrap and are apart from the frame (ghost 17, 8 bytes). They are not given apart from each
other. -/
structure Slice (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  mapA : Mapped m0.dmem (g 5) (g 3).toNat
  mapB : Mapped m0.dmem (g 4) (g 3).toNat
  nwA : NoWrap (g 5) (g 3).toNat
  nwB : NoWrap (g 4) (g 3).toNat
  apA : Apart (g 17) 8 (g 5) (g 3).toNat
  apB : Apart (g 17) 8 (g 4) (g 3).toNat

/-- At the entry: the slices, nonempty. -/
def Pe (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => Slice m0 g ∧ 0 < (g 3).toNat

/-- At the head: the slices, the index below the length, the elements' bases. -/
def Ph (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => Slice m0 g ∧ (g 18).toNat < (g 3).toNat ∧ g 20 = g 5 + g 18 ∧ g 21 = g 4 + g 18

/-- **An element of a slice**: the byte at `i < len` is data memory, does not wrap and is apart from
the frame. -/
theorem elem_ok {m0 d : MachineData} {base g17 : BitVec 64} {len i : Nat}
    (hm : Mapped m0.dmem base len) (hk : Kept m0.dmem d.dmem) (nw : NoWrap base len)
    (ap : Apart g17 8 base len) (hi : i < len) :
    Mapped d.dmem (base + BitVec.ofNat 64 i) 1 ∧ NoWrap (base + BitVec.ofNat 64 i) 1 ∧
      Apart (base + BitVec.ofNat 64 i) 1 g17 8 := by
  refine ⟨(hm.shift (o := i) (n' := 1) (by omega)).of_kept hk,
    NoWrap.shift nw (by omega) (by omega), ?_⟩
  unfold Apart at ap ⊢
  unfold NoWrap at nw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The next elements are new regions.** -/
theorem fresh_elems {m0 d : MachineData} {g' : Nat → BitVec 64} (hs : Slice m0 g')
    (hk : Kept m0.dmem d.dmem) (hlt : (g' 18).toNat < (g' 3).toNat)
    (h20 : g' 20 = g' 5 + g' 18) (h21 : g' 21 = g' 4 + g' 18) :
    Fresh2 m0 d NoOut head g' 1 := by
  have hb18 : BitVec.ofNat 64 (g' 18).toNat = g' 18 := by simp
  intro r hr b n hb
  match r, hr, hb with
  | 1, _, hb =>
    have : (some (g' 20, 1) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨hm, hn, ha⟩ := elem_ok hs.mapA hk hs.nwA hs.apA hlt
    rw [hb18, ← h20] at hm hn ha
    refine ⟨hm, hn, fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi h => h, fun h => by simp [head] at h⟩
    match r2, hb2 with
    | 0, hb2 =>
      have : (some (g' 17, 8) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ha
    | 1, _ => exact absurd rfl hne
    | 2, _ =>
      exfalso
      rcases hro with h | h <;> exact h (by simp [head])
  | 2, _, hb =>
    have : (some (g' 21, 1) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨hm, hn, ha⟩ := elem_ok hs.mapB hk hs.nwB hs.apB hlt
    rw [hb18, ← h21] at hm hn ha
    refine ⟨hm, hn, fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi h => h, fun h => by simp [head] at h⟩
    match r2, hb2 with
    | 0, hb2 =>
      have : (some (g' 17, 8) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ha
    | 1, _ =>
      exfalso
      rcases hro with h | h <;> exact h (by simp [head])
    | 2, _ => exact absurd rfl hne
  | r + 3, _, hb => exact absurd hb (by simp [Cut.regions, head])

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- The exit: the return address, RSP past it, the callee-saved registers and mapped bytes kept,
memory as it was where it was data memory, RAX 0 or 1. -/
def Done (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    SameOutside m0.dmem st.data.dmem (Unm m0) ∧
    (st.data.regs.get64 .rax = 0 ∨ st.data.regs.get64 .rax = 1)

/-- An exit leaf: `At2.exit`, RAX the literal `v`. -/
theorem done_of {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {a : Sym} {v : Nat}
    (hA : At2 k m0 0 NoOut NoH head P g st) (hm : Match (head.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (head.envAt k g st.data)))
    (hok : exitOk 0 head.toCut S a [] = true) (hrax : S.reg .rax = some (.lit v))
    (hv : v = 0 ∨ v = 1) : Done m0 st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) hok
  refine ⟨h1, h2, h3, h4.mono fun q h => ?_, ?_⟩
  · exact h.elim (fun h => (not_inLim_nil h).elim) fun h => h.elim False.elim fun h => h.elim False.elim id
  · rw [hm.regs .rax _ hrax]
    rcases hv with rfl | rfl <;> simp [Sym.eval]

/-- The back edge: the index one more, the elements' bases moved. -/
def σ1 : List (Nat × Sym) :=
  [(18, .bin .add .W64 (.var 18) (.lit 1)),
   (20, .bin .add .W64 (.var 5) (.bin .add .W64 (.var 18) (.lit 1))),
   (21, .bin .add .W64 (.var 4) (.bin .add .W64 (.var 18) (.lit 1)))]

/-- The entry edge: the index 0, the elements at the slices' starts. -/
def σ0 : List (Nat × Sym) := [(18, .lit 0), (20, .var 5), (21, .var 4)]

theorem g1_18 {g : Nat → BitVec 64} {d : MachineData} {k : Nat} :
    gOf σ1 (head.envAt k g d) 18 = g 18 + 1 := by
  simp only [gOf, sv, σ1, List.lookup_cons]
  rfl

theorem g1_20 {g : Nat → BitVec 64} {d : MachineData} {k : Nat} :
    gOf σ1 (head.envAt k g d) 20 = g 5 + (g 18 + 1) := by
  simp only [gOf, sv, σ1, List.lookup_cons]
  rfl

theorem g1_21 {g : Nat → BitVec 64} {d : MachineData} {k : Nat} :
    gOf σ1 (head.envAt k g d) 21 = g 4 + (g 18 + 1) := by
  simp only [gOf, sv, σ1, List.lookup_cons]
  rfl

/-- **The loop head**: from the head, the machine reaches the exit, or the head again with `n - i`
smaller. -/
theorem head_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 0 NoOut NoH head (Ph m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done m0 st' ∨ ∃ g',
      At2 k m0 0 NoOut NoH head (Ph m0) g' st' ∧
        (g' 3).toNat - (g' 18).toNat < (g 3).toNat - (g 18).toNat) st := by
  obtain ⟨hs, hlt, h20, h21⟩ := hA.p
  refine At2.walk hp hA (cuts := [5]) (jt := jumpTable code) wHead ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inl (done_of hA hm hpc (by decide +kernel) rfl (.inr rfl)))
  · intro st' ⟨hm, hc, hpc⟩
    have hc1 : (!low .W64 (g 3) == low .W64 (ext .W64 (low .W64 (g 18) + low .W64 1#64))) = true :=
      hc.1
    have hne : g 3 ≠ g 18 + 1 := by simpa [low, ext] using hc1
    have hlt3 : (g 3).toNat < 2 ^ 64 := (g 3).isLt
    have hn1 : (g 18 + 1).toNat = (g 18).toNat + 1 := by bv_omega
    have hlt' : (g 18 + 1).toNat < (g 3).toNat := by
      have : (g 18 + 1).toNat ≠ (g 3).toNat := fun h => hne (BitVec.eq_of_toNat_eq h.symm)
      omega
    have hk := hA.kept.trans (hm.kept_ro hA.wf)
    have hs' : Slice m0 (gOf σ1 (head.envAt k g st.data)) :=
      ⟨hs.mapA, hs.mapB, hs.nwA, hs.nwB, hs.apA, hs.apB⟩
    have hP : Ph m0 (gOf σ1 (head.envAt k g st.data)) st'.data :=
      ⟨hs', by rw [g1_18]; exact hlt', by rw [g1_20, g1_18]; rfl, by rw [g1_21, g1_18]; rfl⟩
    have hnext := hA.next (B := head) hm hpc (σ := σ1) (p := 1) (lim := [])
      (by decide +kernel)
      (fresh_elems hs' hk (by rw [g1_18]; exact hlt') (by rw [g1_20, g1_18]; rfl)
        (by rw [g1_21, g1_18]; rfl))
      (fun q hq => by
        simp only [head, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · show gOf σ1 (head.envAt k g st.data) 5 + gOf σ1 (head.envAt k g st.data) 18 =
            gOf σ1 (head.envAt k g st.data) 20 + BitVec.ofInt 64 0
          rw [g1_18, g1_20]
          show g 5 + (g 18 + 1) = _
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · show gOf σ1 (head.envAt k g st.data) 4 + gOf σ1 (head.envAt k g st.data) 18 =
            gOf σ1 (head.envAt k g st.data) 21 + BitVec.ofInt 64 0
          rw [g1_18, g1_21]
          show g 4 + (g 18 + 1) = _
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      (H' := NoH) (P' := Ph m0) hP
    refine .done _ (.inr ⟨_, hnext, ?_⟩)
    show (g 3).toNat - (gOf σ1 (head.envAt k g st.data) 18).toNat < _
    rw [g1_18]
    omega
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inl (done_of hA hm hpc (by decide +kernel) rfl (.inl rfl)))

theorem g0_18 {g : Nat → BitVec 64} {d : MachineData} {k : Nat} :
    gOf σ0 (entry.envAt k g d) 18 = 0#64 := rfl

/-- The slices' facts at the entry, from the registers: `a` is RDI, `b` RSI, `n` RDX, the frame at RSP. -/
theorem slice_entry (m0 : MachineData)
    (mapA : Mapped m0.dmem (m0.regs.get64 .rdi) (m0.regs.get64 .rdx).toNat)
    (mapB : Mapped m0.dmem (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat)
    (nwA : NoWrap (m0.regs.get64 .rdi) (m0.regs.get64 .rdx).toNat)
    (nwB : NoWrap (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat)
    (apA : Apart (rspOf m0) 8 (m0.regs.get64 .rdi) (m0.regs.get64 .rdx).toNat)
    (apB : Apart (rspOf m0) 8 (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat) :
    Slice m0 (entryG m0 0 []) := by
  have h3 : entryG m0 0 [] 3 = m0.regs.get64 .rdx :=
    (entryG_low (by decide)).trans (fixedG_reg m0 0 .rdx)
  have h4 : entryG m0 0 [] 4 = m0.regs.get64 .rsi :=
    (entryG_low (by decide)).trans (fixedG_reg m0 0 .rsi)
  have h5 : entryG m0 0 [] 5 = m0.regs.get64 .rdi :=
    (entryG_low (by decide)).trans (fixedG_reg m0 0 .rdi)
  have h17 : entryG m0 0 [] 17 = rspOf m0 := by
    rw [entryG_low (by decide)]
    show rspOf m0 - BitVec.ofNat 64 0 = _
    exact BitVec.sub_zero _
  exact ⟨by rw [h5, h3]; exact mapA, by rw [h4, h3]; exact mapB, by rw [h5, h3]; exact nwA,
    by rw [h4, h3]; exact nwB, by rw [h17, h5, h3]; exact apA, by rw [h17, h4, h3]; exact apB⟩

/-- **`bcmp` over slices of runtime length**: from the entry, with two nonempty slices that are data
memory, do not wrap and are apart from the frame (not from each other), the machine reaches the
exit. -/
theorem bcmp_slice_spec (hp : Placed code k) (hwf : (entry.envAt k (entryG m0 0 []) m0).WFRo)
    (hs : Slice m0 (entryG m0 0 [])) (hn : 0 < (m0.regs.get64 .rdx).toNat) :
    Eventually (step1 Host.exe) (Done m0) ⟨m0, Host.addrOf k⟩ := by
  have h3 : entryG m0 0 [] 3 = m0.regs.get64 .rdx :=
    (entryG_low (by decide)).trans (fixedG_reg m0 0 .rdx)
  have hA := At2.entry2 (Out := NoOut) (H := NoH) (P := Pe m0) (rest := []) (labs := [])
    (lw := []) (ret := 0) hwf (fun w hw => by cases hw) (fun r b n hr i hi h => h)
    ⟨hs, by rw [h3]; exact hn⟩
  refine At2.walk hp hA (cuts := [5]) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply] at hc
    have hz : (entryG m0 0 [] 3) = 0#64 := by
      have := hc.1
      simp [low, ext] at this
      exact this
    rw [h3] at hz
    rw [hz] at hn
    simp at hn
  · intro st' ⟨hm, hc, hpc⟩
    have hk := hA.kept.trans (hm.kept_ro hA.wf)
    have hs' : Slice m0 (gOf σ0 (entry.envAt k (entryG m0 0 []) m0)) :=
      ⟨hs.mapA, hs.mapB, hs.nwA, hs.nwB, hs.apA, hs.apB⟩
    have hlt : (gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 18).toNat <
        (gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 3).toNat := by
      rw [g0_18]
      show 0 < (entryG m0 0 [] 3).toNat
      rw [h3]
      exact hn
    have h20 : gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 20 =
        gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 5 +
          gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 18 := by
      rw [g0_18]
      show entryG m0 0 [] 5 = entryG m0 0 [] 5 + 0#64
      rw [BitVec.add_zero]
    have h21 : gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 21 =
        gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 4 +
          gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 18 := by
      rw [g0_18]
      show entryG m0 0 [] 4 = entryG m0 0 [] 4 + 0#64
      rw [BitVec.add_zero]
    have hnext := hA.next (B := head) hm hpc (σ := σ0) (p := 1) (lim := [])
      (by decide +kernel) (fresh_elems hs' hk hlt h20 h21)
      (fun q hq => by
        simp only [head, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · show _ + _ = gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 20 + BitVec.ofInt 64 0
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact h20.symm
        · show _ + _ = gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 21 + BitVec.ofInt 64 0
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact h21.symm)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      (H' := NoH) (P' := Ph m0) ⟨hs', hlt, h20, h21⟩
    exact Cfg.spec2 (fun _ => head) (fun _ => NoH) (fun _ => Ph m0)
      (fun _ g _ => (g 3).toNat - (g 18).toNat) (j := 0)
      (fun _ _ _ h => Eventually.mono (head_step hp h) fun st' h' =>
        h'.imp id fun ⟨g', hA', hlt⟩ => ⟨0, g', hA', hlt⟩) hnext

end

/-- info: 'NativeRustcX64.Sym.Cfg.Test.Slice.bcmp_slice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bcmp_slice_spec

end

end NativeRustcX64.Sym.Cfg.Test.Slice
