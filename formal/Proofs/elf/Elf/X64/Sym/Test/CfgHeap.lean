module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.NativeRustcProverX64.Transcript.Code.Memset
public meta import Bridge.NativeRustcProverX64.Transcript.Code.Memset

/-!
# A cut proof that writes a slice of runtime length: `memset`'s byte loop

`memset(d, c, n)` of the pinned x86-64 assembly (`transcript-x86_64.s`), on the path of its byte loop
(`.LMemset_3`: `(d | n) & 7 ≠ 0`, the other path is a loop of 8-byte stores). The length `n` is a ghost.

The destination `d..d+n` is not a region (regions have literal sizes). The head cut has the frame
(region 0) and the byte `d + i` about to be written (region 1, base ghost 20, writable), reached
by the alias `d + i = base 1`. What the loop has written, `d..d+i`, is the cut's heap part `H`
(`At2`'s frame predicate): at each edge the byte just written is added to it, `hcov`.

- `wEntry`, `wHead`: the walks, their leaves checked by the kernel;
- `head_step`: from the head, the machine reaches the exit, or the head again with `n - i` smaller;
- `memset_byte_spec`: from the entry, for a destination that is data memory, does not wrap and is
  apart from the frame, with `(d | n) & 7 ≠ 0`, it reaches the exit, RAX `d`, memory as it was but
  `d..d+n` and what was not data memory.
-/

namespace NativeRustcX64.Sym.Cfg.Test.Heap

open NativeRustcProverX64.Transcript.Memset

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The entry: the return address only (region 0). -/
def entry : Cut2 := Cut2.entry 0 [] [] []

/-- The callee-saved registers, as at the entry. -/
def keep : List (Reg64 × Sym) := [.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r => (r, .var r.idx)

/-- The byte loop's head: RCX the index (ghost 18), RAX and RDI the destination (5), RSI the byte (4),
RDX the length (3); region 1 the byte `d + i` (base ghost 20), reached by the alias. -/
def head : Cut2 where
  i := 10
  rs := [(17, 8), (20, 1)]
  regs := ([(.rsp, .ptr 0 0), (.rax, .var 5), (.rcx, .var 18), (.rdx, .var 3), (.rdi, .var 5),
    (.rsi, .var 4), (.r8, .var 8), (.r9, .var 9), (.r10, .var 10), (.r11, .var 11)] :
      List (Reg64 × Sym)) ++ keep
  words := [⟨0, 0, 8, .var 16⟩]
  aliases := [(.bin .add .W64 (.var 5) (.var 18), 1, 0)]

sym_walk wEntry := run code (jumpTable code) [10, 24] entry.i entry.S

sym_walk wHead := run code (jumpTable code) [10, 24] head.i head.S

/-! ## The facts -/

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The destination `d` (ghost 5, RDI) of `n` bytes (ghost 3, RDX) is data memory at the entry, does
not wrap and is apart from the frame (ghost 17, 8 bytes). -/
structure Dst (m0 : MachineData) (g : Nat → BitVec 64) : Prop where
  a_eq : g 5 = m0.regs.get64 .rdi
  n_eq : g 3 = m0.regs.get64 .rdx
  map : Mapped m0.dmem (g 5) (g 3).toNat
  nw : NoWrap (g 5) (g 3).toNat
  ap : Apart (g 17) 8 (g 5) (g 3).toNat

/-- What the loop has written at the head: `d..d+i`. -/
def Hh (g : Nat → BitVec 64) (a : BitVec 64) : Prop := InRange (g 5) (g 18).toNat a

/-- At the entry: the destination. -/
def Pe (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop := fun g _ => Dst m0 g

/-- At the head: the destination, the index below the length, the element's base. -/
def Ph (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => Dst m0 g ∧ (g 18).toNat < (g 3).toNat ∧ g 20 = g 5 + g 18

theorem fresh_elem {m0 d : MachineData} {g' : Nat → BitVec 64} (hs : Dst m0 g')
    (hk : Kept m0.dmem d.dmem) (hlt : (g' 18).toNat < (g' 3).toNat)
    (h20 : g' 20 = g' 5 + g' 18) : Fresh2 m0 d NoOut head g' 1 := by
  have hb18 : BitVec.ofNat 64 (g' 18).toNat = g' 18 := by simp
  intro r hr b n hb
  match r, hr, hb with
  | 1, _, hb =>
    have : (some (g' 20, 1) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨hm, hn, ha⟩ := elem_ok hs.map hk hs.nw hs.ap hlt
    rw [hb18, ← h20] at hm hn ha
    refine ⟨hm, hn, fun r2 b2 n2 hne hb2 _ => ?_, fun _ i hi h => h, fun h => by simp [head] at h⟩
    match r2, hb2 with
    | 0, hb2 =>
      have : (some (g' 17, 8) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ha
    | 1, _ => exact absurd rfl hne
  | r + 2, _, hb => exact absurd hb (by simp [Cut.regions, head])

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- The exit: the return address, RSP past it, the callee-saved registers and mapped bytes kept,
memory as it was but `d..d+n` and what was not data memory, RAX the destination. -/
def Done (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧
    SameOutside m0.dmem st.data.dmem
      (fun a => InRange (m0.regs.get64 .rdi) (m0.regs.get64 .rdx).toNat a ∨ Unm m0 a) ∧
    st.data.regs.get64 .rax = m0.regs.get64 .rdi

/-- The back edge: the index one more, the element's base moved. -/
def σ1 : List (Nat × Sym) :=
  [(18, .bin .add .W64 (.var 18) (.lit 1)),
   (20, .bin .add .W64 (.var 5) (.bin .add .W64 (.var 18) (.lit 1)))]

/-- The entry edge: the index 0, the element at the destination. -/
def σ0 : List (Nat × Sym) := [(18, .lit 0), (20, .var 5)]

theorem g0_18 {g : Nat → BitVec 64} {d : MachineData} {k : Nat} :
    gOf σ0 (entry.envAt k g d) 18 = 0#64 := rfl

theorem g1_18 {g : Nat → BitVec 64} {d : MachineData} {k : Nat} :
    gOf σ1 (head.envAt k g d) 18 = g 18 + 1 := by
  simp only [gOf, sv, σ1, List.lookup_cons]
  rfl

theorem g1_20 {g : Nat → BitVec 64} {d : MachineData} {k : Nat} :
    gOf σ1 (head.envAt k g d) 20 = g 5 + (g 18 + 1) := by
  simp only [gOf, sv, σ1, List.lookup_cons]
  rfl

/-- **The loop's exit leaf**: the last byte written, `d..d+n` are all. -/
theorem head_exit {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {a : Sym}
    (hA : At2 k m0 0 NoOut Hh head (Ph m0) g st) (hm : Match (head.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (head.envAt k g st.data)))
    (hok : exitOk 0 head.toCut S a [(1, 0, 1)] = true) (hrax : S.reg .rax = some (.var 5))
    (hlast : (g 3).toNat = (g 18).toNat + 1) : Done m0 st' := by
  obtain ⟨hd, hlt, h20⟩ := hA.p
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 1)]) hok
  have hnw := hd.nw
  unfold NoWrap at hnw
  have hn1 : (g 5 + g 18).toNat = (g 5).toNat + (g 18).toNat := by bv_omega
  refine ⟨h1, h2, h3, h4.mono fun q h => ?_, ?_⟩
  · rw [← hd.a_eq, ← hd.n_eq]
    rcases h with ⟨q', hq', b, sz, hb, hb1, hb2⟩ | h | h | h
    · have hq'' : q' = (1, 0, 1) := by simpa [head] using hq'
      subst hq''
      have hb' : b = g 20 := by
        have : (some (g 20, 1) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact this.1.symm
      subst hb'
      rw [h20] at hb1 hb2
      refine .inl ?_
      rw [inRange_iff hnw]
      simp only at hb1 hb2
      omega
    · refine .inl ?_
      unfold Hh at h
      rw [inRange_iff (by omega)] at h
      rw [inRange_iff hnw]
      omega
    · exact h.elim
    · exact .inr h
  · rw [hm.regs .rax _ hrax]
    exact hd.a_eq

/-- **The loop head**: from the head, the machine reaches the exit, or the head again with `n - i`
smaller. -/
theorem head_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 0 NoOut Hh head (Ph m0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done m0 st' ∨ ∃ g',
      At2 k m0 0 NoOut Hh head (Ph m0) g' st' ∧
        (g' 3).toNat - (g' 18).toNat < (g 3).toNat - (g 18).toNat) st := by
  obtain ⟨hd, hlt, h20⟩ := hA.p
  refine At2.walk hp hA (cuts := [10, 24]) (jt := jumpTable code) wHead
    ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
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
    have hs' : Dst m0 (gOf σ1 (head.envAt k g st.data)) :=
      ⟨hd.a_eq, hd.n_eq, hd.map, hd.nw, hd.ap⟩
    have hP : Ph m0 (gOf σ1 (head.envAt k g st.data)) st'.data :=
      ⟨hs', by rw [g1_18]; exact hlt', by rw [g1_20, g1_18]; rfl⟩
    have hnw := hd.nw
    unfold NoWrap at hnw
    have hnext := hA.next (B := head) hm hpc (σ := σ1) (p := 1) (lim := [(1, 0, 1)])
      (by decide +kernel)
      (fresh_elem hs' hk (by rw [g1_18]; exact hlt') (by rw [g1_20, g1_18]; rfl))
      (fun q hq => by
        simp only [head, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        show gOf σ1 (head.envAt k g st.data) 5 + gOf σ1 (head.envAt k g st.data) 18 =
          gOf σ1 (head.envAt k g st.data) 20 + BitVec.ofInt 64 0
        rw [g1_18, g1_20]
        show g 5 + (g 18 + 1) = _
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      (fun q hq => by cases hq)
      (fun a h => .inr (by
        show InRange (gOf σ1 (head.envAt k g st.data) 5)
          (gOf σ1 (head.envAt k g st.data) 18).toNat a
        rw [g1_18]
        show InRange (g 5) (g 18 + 1).toNat a
        rw [hn1, inRange_iff (by omega)]
        rcases h with ⟨q', hq', b, sz, hb, hb1, hb2⟩ | h
        · have hq'' : q' = (1, 0, 1) := by simpa [head] using hq'
          subst hq''
          have hb' : b = g 20 := by
            have : (some (g 20, 1) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
            simp only [Option.some.injEq, Prod.mk.injEq] at this
            exact this.1.symm
          subst hb'
          rw [h20] at hb1 hb2
          have hn2 : (g 5 + g 18).toNat = (g 5).toNat + (g 18).toNat := by bv_omega
          simp only at hb1 hb2
          omega
        · unfold Hh at h
          rw [inRange_iff (by omega)] at h
          omega))
      (H' := Hh) (P' := Ph m0) hP
    refine .done _ (.inr ⟨_, hnext, ?_⟩)
    show (g 3).toNat - (gOf σ1 (head.envAt k g st.data) 18).toNat < _
    rw [g1_18]
    omega
  · intro st' ⟨hm, hc, hpc⟩
    have hc1 : (!low .W64 (g 3) == low .W64 (ext .W64 (low .W64 (g 18) + low .W64 1#64))) = false :=
      hc.1
    have hne : g 3 = g 18 + 1 := by simpa [low, ext] using hc1
    have hlt3 : (g 3).toNat < 2 ^ 64 := (g 3).isLt
    have hn1 : (g 18 + 1).toNat = (g 18).toNat + 1 := by bv_omega
    refine .done _ (.inl (head_exit hA hm hpc (by decide +kernel) rfl ?_))
    rw [hne, hn1]

omit [Host] in
/-- The path of the 8-byte loop is excluded by `(d | n) & 7 ≠ 0`: its branch condition. -/
theorem no_byte_path (x y : BitVec 64)
    (hmod : (BitVec.setWidth 8 x ||| BitVec.setWidth 8 y) &&& 7#8 ≠ 0#8)
    (h : (low .W8 (ext .W8 (low .W8 (ext .W32 (low .W32 (ext .W32 (low .W32 x)) ||| low .W32 y)) &&&
      low .W8 7#64)) == low .W8 0#64) = true) : False := by
  simp [low, ext, Width.bits] at h
  exact hmod h

/-- **An exit leaf of the entry**: nothing to write, `n = 0`. -/
theorem entry_exit {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {a : Sym}
    (hA : At2 k m0 0 NoOut NoH entry (Pe m0) g st)
    (hm : Match (entry.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (entry.envAt k g st.data)))
    (hok : exitOk 0 entry.toCut S a [] = true) (hrax : S.reg .rax = some (.var 5)) :
    Done m0 st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) hok
  refine ⟨h1, h2, h3, h4.mono fun q h => ?_, ?_⟩
  · exact .inr (h.elim (fun h => (not_inLim_nil h).elim) fun h => h.elim False.elim fun h =>
      h.elim False.elim id)
  · rw [hm.regs .rax _ hrax]
    exact hA.p.a_eq

/-- **`memset`'s byte loop**: from the entry, for a destination that is data memory, does not wrap
and is apart from the frame, with `(d | n) & 7 ≠ 0` (the low 3 bits of the two, as 8-bit words), the machine reaches the exit. -/
theorem memset_byte_spec (hp : Placed code k) (hwf : (entry.envAt k (entryG m0 0 []) m0).WFRo)
    (hd : Dst m0 (entryG m0 0 []))
    (hmod : (BitVec.setWidth 8 (m0.regs.get64 .rdx) ||| BitVec.setWidth 8 (m0.regs.get64 .rdi)) &&&
      7#8 ≠ 0#8) :
    Eventually (step1 Host.exe) (Done m0) ⟨m0, Host.addrOf k⟩ := by
  have hA := At2.entry2 (Out := NoOut) (H := NoH) (P := Pe m0) (rest := []) (labs := [])
    (lw := []) (ret := 0) hwf (fun w hw => by cases hw) (fun r b n hr i hi h => h) hd
  refine At2.walk hp hA (cuts := [10, 24]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (entry_exit hA hm hpc (by decide +kernel) rfl)
  · intro st' ⟨hm, hc, hpc⟩
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, UnOp.apply] at hc
    obtain ⟨-, h2, -⟩ := hc
    have e3 : ((Cut2.entry 0 [] [] []).envAt k (entryG m0 0 []) m0).vars 3 = m0.regs.get64 .rdx :=
      hd.n_eq
    have e5 : ((Cut2.entry 0 [] [] []).envAt k (entryG m0 0 []) m0).vars 5 = m0.regs.get64 .rdi :=
      hd.a_eq
    rw [e3, e5] at h2
    exact no_byte_path _ _ hmod h2
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (entry_exit hA hm hpc (by decide +kernel) rfl)
  · intro st' ⟨hm, hc, hpc⟩
    have hk := hA.kept.trans (hm.kept_ro hA.wf)
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply] at hc
    have hn0 : entryG m0 0 [] 3 ≠ 0#64 := by
      have := hc.1
      simp [low, ext] at this
      exact this
    have hlt : (gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 18).toNat <
        (gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 3).toNat := by
      rw [g0_18]
      show 0 < (entryG m0 0 [] 3).toNat
      exact Nat.pos_of_ne_zero fun h => hn0 (BitVec.eq_of_toNat_eq h)
    have h20 : gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 20 =
        gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 5 +
          gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 18 := by
      rw [g0_18]
      show entryG m0 0 [] 5 = entryG m0 0 [] 5 + 0#64
      rw [BitVec.add_zero]
    have hs' : Dst m0 (gOf σ0 (entry.envAt k (entryG m0 0 []) m0)) :=
      ⟨hd.a_eq, hd.n_eq, hd.map, hd.nw, hd.ap⟩
    have hnext := hA.next (B := head) hm hpc (σ := σ0) (p := 1) (lim := [])
      (by decide +kernel) (fresh_elem hs' hk hlt h20)
      (fun q hq => by
        simp only [head, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        show _ + _ = gOf σ0 (entry.envAt k (entryG m0 0 []) m0) 20 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact h20.symm)
      (fun q hq => by cases hq)
      (fun a h => (h.elim (fun h => not_inLim_nil h) id).elim)
      (H' := Hh) (P' := Ph m0) ⟨hs', hlt, h20⟩
    exact Cfg.spec2 (fun _ => head) (fun _ => Hh) (fun _ => Ph m0)
      (fun _ g _ => (g 3).toNat - (g 18).toNat) (j := 0)
      (fun _ _ _ h => Eventually.mono (head_step hp h) fun st' h' =>
        h'.imp id fun ⟨g', hA', hlt⟩ => ⟨0, g', hA', hlt⟩) hnext

end

/-- info: 'NativeRustcX64.Sym.Cfg.Test.Heap.memset_byte_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memset_byte_spec

end

end NativeRustcX64.Sym.Cfg.Test.Heap
