module

public import ProverAsm.Transcript.X64Tier.SampleVec.Head

/-!
# `sample_vec`'s loop

The loop's head `hC` (element `i = n - RBX` next, the tag of the sponge after `i` challenges in
RAX), and `dC` (after `duplex`, the challenge in the frame at `40`). The heap the loop has written
is `Hh`: the first `i` elements.

- `edgeS`: from the setup to the head, `i = 0`.
- `edgeH`: from the head, a waiting challenge copied (to the head, or the return), or `duplex`
  called (to `dC`).
- `edgeD`: from `dC`, the challenge copied, to the head or the return.
- `loop_spec`: the loop returns with `sample_vec`'s postcondition.
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Transcript.ProverStateSampleVec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit.X64 (sampledN)

set_option Elab.async false

@[expose] public section

/-- The challenge `i`: the one the sponge draws after the first `i`. -/
def chal (sp : Sponge) (i : Nat) : E := (sampled (sampledN sp i).2).1

/-- The first `c` elements at `buf` are the first `c` challenges. -/
def Elems (sp : Sponge) (d : DataMem) (buf : BitVec 64) (c : Nat) : Prop :=
  ∀ j < c, BytesAt d (buf + BitVec.ofNat 64 (24 * j)) (chal sp j).toBytes

/-- The index of the next element: `n - RBX`. -/
abbrev idx (m0 : MachineData) (g : Nat → BitVec 64) : Nat := nOf m0 - (g 28).toNat

/-- The loop's ghosts: RBX (ghost 28) the elements left, at least one; the next element's offset
(29) and address (30); the elements before it written. -/
structure Iter (sp : Sponge) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pos : 0 < (g 28).toNat
  le : (g 28).toNat ≤ nOf m0
  off : g 29 = BitVec.ofNat 64 (24 * idx m0 g)
  base : g 30 = g 21 + BitVec.ofNat 64 (24 * idx m0 g)
  elems : Elems sp d.dmem (g 21) (idx m0 g)

/-- The elements written: the first `i`. -/
def Hh (m0 : MachineData) (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  InRange (g 21) (24 * idx m0 g) a

/-- At the head: the sponge after `i` challenges in the transcript, its tag in RAX (ghost 31). -/
def PH [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt Sm N σ m0 (g 21) d ∧ g 21 ≠ 0 ∧ Iter sp m0 g d ∧
    g 31 = tagOf (sampledN sp (idx m0 g)).2 ∧ FsAt d.dmem (reg m0 .rsi) (sampledN sp (idx m0 g)).2

/-- After `duplex`: no challenge was waiting, the transcript's sponge the one `sample` leaves, the
challenge in the frame at `40`. -/
def PD [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt Sm N σ m0 (g 21) d ∧ g 21 ≠ 0 ∧ Iter sp m0 g d ∧
    (sampledN sp (idx m0 g)).2.ground = none ∧
    FsAt d.dmem (reg m0 .rsi) (sampled (sampledN sp (idx m0 g)).2).2 ∧
    BytesAt d.dmem (g 17 + BitVec.ofNat 64 40) (chal sp (idx m0 g)).toBytes

end

public section

/-! ## The challenges -/

/-- The `n` challenges are the challenges `j < n`. -/
theorem getElem_sampledN (sp : Sponge) {n j : Nat} (hj : j < (sampledN sp n).1.length) :
    (sampledN sp n).1[j] = chal sp j := by
  induction n with
  | zero => simp [ProverAsm.Statement.Commit.X64.sampledN] at hj
  | succ n ih =>
    have hl := length_sampledN sp n
    have hj' : j < n + 1 := by rw [length_sampledN] at hj; exact hj
    simp only [sampledN_succ]
    rcases Nat.lt_or_ge j n with h | h
    · rw [List.getElem_append_left (by rw [hl]; exact h)]
      exact ih (by rw [hl]; exact h)
    · obtain rfl : j = n := by omega
      rw [List.getElem_append_right (by rw [hl])]
      simp [hl, chal]

/-- The sponge after `i + 1` challenges. -/
theorem sampledN_snd_succ (sp : Sponge) (i : Nat) :
    (sampledN sp (i + 1)).2 = (sampled (sampledN sp i).2).2 := by
  rw [sampledN_succ]

theorem toNat_sub_one {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp

theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, v⟩ := q
    have ha : a ≠ j := h (a, v) List.mem_cons_self
    simp only [List.lookup, show (j == a) = false from beq_false_of_ne (Ne.symm ha)]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

section
variable [Kraken.Labels]

theorem gOf_keep {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) {env : Env} :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_none h, Option.getD_none, Sym.eval]

theorem gOf_given {σ : List (Nat × Sym)} {j : Nat} {v : Sym} (h : σ.lookup j = some v) {env : Env} :
    gOf σ env j = v.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

end

/-! ## Numbers -/

section
variable [Kraken.Labels] {rt : Runtime} {Sm N : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-- The block's numbers: in range, apart from the stack, `out`, the transcript, the round
constants and `malloc`'s GOT slot. -/
structure BNums (N : Nat) (m0 : MachineData) (buf : BitVec 64) [Kraken.Labels] : Prop where
  nw : buf.toNat + 24 * nOf m0 ≤ 2 ^ 64
  st : buf.toNat + 24 * nOf m0 ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ buf.toNat
  out : buf.toNat + 24 * nOf m0 ≤ (reg m0 .rdi).toNat ∨ (reg m0 .rdi).toNat + 24 ≤ buf.toNat
  ps : buf.toNat + 24 * nOf m0 ≤ (reg m0 .rsi).toNat ∨ (reg m0 .rsi).toNat + 288 ≤ buf.toNat
  got : buf.toNat + 24 * nOf m0 ≤ (gotAddr "malloc").toNat ∨ (gotAddr "malloc").toNat + 8 ≤ buf.toNat

theorem solid_stack (h : CallPre rt N σ sp pf os ph m0) :
    Solid σ m0 (rspOf m0 - BitVec.ofNat 64 N) (N + 8) := by
  have hst := Pre.stackOk h
  have hs := Pre.stack_toNat h
  refine ⟨by omega, by unfold NoWrap; rw [hs]; have := hst.1; have := hst.2.1; omega,
    fun i hi ↦ ⟨hst.2.2 i hi, (Pre.rtPre h).2.2.2.1 _ ?_⟩⟩
  unfold scratchRet
  exact ProverAsm.Commit.X64.inRange_add _ hi

theorem Mal.bnums {buf : BitVec 64} {d : MachineData} (h : CallPre rt N σ sp pf os ph m0)
    (hmal : Mal rt Sm N σ m0 buf d) (hne : buf ≠ 0) : BNums N m0 buf := by
  have hnums := Pre.nums h
  have hs := Pre.stack_toNat h
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := (Pre.rtPre h).2.2.2.2.1.1 "malloc" hm
  have a0 := buf_apart hmal hne (solid_stack h)
  have a1 := buf_apart hmal hne (a := reg m0 .rdi) (n := 24)
    ⟨by decide, by unfold NoWrap; exact hnums.outNw, fun i hi ↦ ⟨Pre.outMap h i hi,
      Pre.own_out h (ProverAsm.Commit.X64.inRange_add _ hi)⟩⟩
  have a2 := buf_apart hmal hne (a := reg m0 .rsi) (n := 288)
    ⟨by decide, by unfold NoWrap; exact hnums.psNw, fun i hi ↦ ⟨ps_mapped (Pre.ps h) i hi,
      Pre.own_ps h (ProverAsm.Commit.X64.inRange_add _ hi)⟩⟩
  have a3 := buf_apart hmal hne (a := gotAddr "malloc") (n := 8)
    ⟨by decide, hgs.2.1, fun i hi ↦ ⟨hgs.1.1 i hi, hgs.2.2 i hi⟩⟩
  have hnw := (hmal.handed hne).1
  unfold Apart at a0 a1 a2 a3
  unfold NoWrap at hnw
  rw [hs] at a0
  exact ⟨hnw, by omega, a1, a2, a3⟩


end

/-! ## The loop's regions -/

section
variable [Kraken.Labels] {rt : Runtime} {Sm N : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-- A byte a loop walk may write (the frame, `out`, the transcript's state, the element), as
numbers. -/
theorem inLim_loop {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : lim.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 112)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 240)) || (q.1 == 4 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (h : InLim (c.env g d ret) lim a) :
    ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 112) ∨
      ((g Reg64.rdi.idx).toNat ≤ a.toNat ∧ a.toNat < (g Reg64.rdi.idx).toNat + 24) ∨
      ((g Reg64.rsi.idx).toNat ≤ a.toNat ∧ a.toNat < (g Reg64.rsi.idx).toNat + 240) ∨
      ((g 30).toNat ≤ a.toNat ∧ a.toNat < (g 30).toNat + 24) := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hlim q hq
  rw [regions_loop hrs] at hb
  obtain ⟨r, lo, hi⟩ := q
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ((⟨rfl, hh⟩ | ⟨rfl, hh⟩) | ⟨rfl, hh⟩) | ⟨rfl, hh⟩ <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, -⟩ := hb <;> simp only at h1 h2
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inl ⟨by omega, by omega⟩)
  · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
  · exact .inr (.inr (.inr ⟨by omega, by omega⟩))

/-- **The loop's numbers** at a cut with the loop's ghosts. -/
structure LNums (N : Nat) (m0 : MachineData) (g : Nat → BitVec 64) [Kraken.Labels] : Prop where
  pre : Nums N m0
  b : BNums N m0 (g 21)
  f : (g 17).toNat = (rspOf m0).toNat - frameSize
  fb : (rspOf m0 - BitVec.ofNat 64 frameSize).toNat = (rspOf m0).toNat - frameSize
  s : (rspOf m0 - BitVec.ofNat 64 N).toNat = (rspOf m0).toNat - N
  fN : frameSize ≤ N
  e : (g 30).toNat = (g 21).toNat + 24 * idx m0 g
  i : idx m0 g < nOf m0
  n58 : nOf m0 < 2 ^ 58

theorem lnums (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N) {g : Nat → BitVec 64}
    {d : MachineData} (hmal : Mal rt Sm N σ m0 (g 21) d) (hne : g 21 ≠ 0)
    (hit : Iter sp m0 g d) (h17 : g 17 + BitVec.ofNat 64 frameSize = rspOf m0) :
    LNums N m0 g := by
  have hb := Mal.bnums h hmal hne
  have hf0 := frame_toNat h hN
  have hf := hf0
  have hfb : rspOf m0 - BitVec.ofNat 64 frameSize = g 17 := by rw [← h17, BitVec.add_sub_cancel]
  rw [hfb] at hf
  have hpos := hit.pos
  have hle := hit.le
  have hn := Pre.nLt h
  refine ⟨Pre.nums h, hb, hf, hf0, Pre.stack_toNat h, hN, ?_, by unfold idx; omega, hn⟩
  rw [hit.base, toNat_add_ofNat _ _ (by have := hb.nw; unfold idx; omega)]

/-- The ghosts of a cut after the loop's head inherit the regions. -/
theorem regions_hd {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (r : Nat) :
    (c.env g d ret).regions[r]? = ([(g 17, 120), (g Reg64.rdi.idx, 24), (g Reg64.rsi.idx, 240),
      (g 18, 8), (g 30, 24)] : List (BitVec 64 × Nat))[r]? := by
  rw [regions_loop hrs]

/-- The loop's alias: the next element's address is region 4's base. -/
theorem alias_loop {c : Cut2} (hrs : c.rs = baseRs ++ [(30, 24)])
    (hal : c.aliases = [(.var 30, 4, 0)]) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} :
    ∀ q ∈ c.aliases, q.1.eval (c.env g d ret) = (c.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb : (c.env g d ret).base 4 = g 30 := by simp [Env.base, regions_loop (c := c.toCut) hrs]
  intro q hq
  rw [hal, List.mem_singleton] at hq
  subst hq
  rw [hb]
  simp [Sym.eval, Cut.env, Env.ofMachine]

/-- The loop's bound: `32(%rsp)`, the frame's offset `40`, 16-aligned. -/
theorem bounds_loop (h : CallPre rt N σ sp pf os ph m0) {c : Cut2}
    (hrs : c.rs = baseRs ++ [(30, 24)]) (hbd : c.bounds = [alignFactAt 0 40 16])
    {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (hf : (g 17).toNat = (rspOf m0).toNat - frameSize) (hN : frameSize ≤ (rspOf m0).toNat) :
    ∀ q ∈ c.bounds, (q.1.eval (c.env g d ret)).toNat < q.2 := by
  have hb0 : (c.env g d ret).base 0 = g 17 := by simp [Env.base, regions_loop (c := c.toCut) hrs]
  have hs := Pre.rsp16 h
  have hr8 := (Pre.nums h).r8
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have and15 : ∀ v : BitVec 64, (v &&& BitVec.ofNat 64 15).toNat = v.toNat % 16 := fun v ↦ by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb0, BitVec.ofInt_natCast, and15,
    show (16 - 1 : Nat) = 15 from rfl]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 40) (by omega), hf, h64]
  rw [h64] at hr8
  simp only [frameSize] at *
  omega

end

/-! ## The element's region -/

section
variable [Kraken.Labels] {rt : Runtime} {Sm N : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-- **Element `j`'s region is fresh at the head**: in the block, so apart from the frame, `out`, the
transcript and the GOT slot, and the runtime's or not memory at the entry. -/
theorem elem_fresh (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N) {d : MachineData}
    {g' : Nat → BitVec 64} (hmal : Mal rt Sm N σ m0 (g' 21) d) (hne : g' 21 ≠ 0) (hlab : Labs g')
    (h17 : g' 17 + BitVec.ofNat 64 frameSize = rspOf m0) (hdi : g' Reg64.rdi.idx = reg m0 .rdi)
    (hsi : g' Reg64.rsi.idx = reg m0 .rsi) {j : Nat} (hj : j < nOf m0)
    (h30 : g' 30 = g' 21 + BitVec.ofNat 64 (24 * j)) :
    Fresh2 m0 d (Out N σ m0) hC g' 4 := by
  have hb := Mal.bnums h hmal hne
  obtain ⟨hbnw, hbmap, hborn⟩ := hmal.handed hne
  have hnums := Pre.nums h
  have hf := frame_toNat h hN
  have hfb : rspOf m0 - BitVec.ofNat 64 frameSize = g' 17 := by rw [← h17, BitVec.add_sub_cancel]
  rw [hfb] at hf
  have hn := Pre.nLt h
  have he : (g' 30).toNat = (g' 21).toNat + 24 * j := by
    have := hb.nw
    rw [h30, toNat_add_ofNat _ _ (by omega)]
  intro r hr b n hbn
  have hrs : (hC.regions g')[r]? = (hC.rs[r]?).map fun p ↦ (g' p.1, p.2) := Cut.regions_get _ _ _
  have hlen : hC.rs.length = 5 := rfl
  obtain rfl : r = 4 := by
    by_contra hne4
    rw [hrs, List.getElem?_eq_none (by omega)] at hbn
    cases hbn
  simp only [hrs, show hC.rs[4]? = some (30, 24) from rfl, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hbn
  obtain ⟨rfl, rfl⟩ := hbn
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [he]; have := hb.nw; omega,
    fun r2 b2 n2 hr2 hb2 _ ↦ ?_, fun h' ↦ absurd (by decide) h', fun _ i hi ↦ ?_⟩
  · have := hbmap (24 * j + i) (by omega)
    rwa [h30, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [Cut.regions_get] at hb2
    unfold Apart
    rw [he]
    have : r2 < 4 := by
      by_contra h4
      have : r2 = 4 ∨ 5 ≤ r2 := by omega
      rcases this with rfl | h5
      · exact hr2 rfl
      · rw [List.getElem?_eq_none (by omega)] at hb2
        cases hb2
    have hst := hb.st
    have hout := hb.out
    have hps := hb.ps
    have hgot := hb.got
    have := hnums.hN
    have := hnums.r8
    rw [← hdi] at hout
    rw [← hsi] at hps
    rw [← hlab] at hgot
    simp only [frameSize] at hf hN
    interval_cases r2 <;>
      simp only [show hC.rs = baseRs ++ [(30, 24)] from rfl, baseRs, List.cons_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2 <;> omega
  · rw [h30, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hborn (24 * j + i) (by omega)).imp_left .inl

end

/-! ## Memory across a loop walk -/

section
variable [Kraken.Labels] {rt : Runtime} {Sm N : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-- A byte a loop walk or `duplex` writes, as numbers: the stack below the entry's RSP, `out`, the
transcript's state, the next element. -/
@[expose] def LoopW (N : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  ((rspOf m0).toNat - N ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨
    ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24) ∨
    ((reg m0 .rsi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rsi).toNat + 240) ∨
    ((g 30).toNat ≤ a.toNat ∧ a.toNat < (g 30).toNat + 24)

/-- A loop walk's writes (`inLim_loop`) are `LoopW`. -/
theorem loopW_of_inLim {g : Nat → BitVec 64} (hl : LNums N m0 g)
    (hdi : g Reg64.rdi.idx = reg m0 .rdi) (hsi : g Reg64.rsi.idx = reg m0 .rsi) {a : BitVec 64}
    (h : ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 112) ∨
      ((g Reg64.rdi.idx).toNat ≤ a.toNat ∧ a.toNat < (g Reg64.rdi.idx).toNat + 24) ∨
      ((g Reg64.rsi.idx).toNat ≤ a.toNat ∧ a.toNat < (g Reg64.rsi.idx).toNat + 240) ∨
      ((g 30).toNat ≤ a.toNat ∧ a.toNat < (g 30).toNat + 24)) : LoopW N m0 g a := by
  have hf := hl.f
  have hN := hl.pre.hN
  have hfN := hl.fN
  rw [hdi, hsi] at h
  simp only [frameSize] at hf hfN
  unfold LoopW
  rcases h with h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr h

/-- **A `LoopW` byte is one the function writes** (`W`). -/
theorem W_of_loopW {g : Nat → BitVec 64} (hl : LNums N m0 g) {a : BitVec 64}
    (h : LoopW N m0 g a) : W N m0 (g 21) a := by
  have hfb := hl.fb
  have hs := hl.s
  have hr8 := hl.pre.r8
  have hN := hl.pre.hN
  have hfN := hl.fN
  have he := hl.e
  have hi := hl.i
  have hbnw := hl.b.nw
  simp only [frameSize] at hfb hfN
  rcases h with h | h | h | h
  · by_cases hlt : a.toNat < (rspOf m0).toNat - 112
    · refine .inr (.inl ?_)
      unfold Below
      rw [inRange_iff (by rw [hs]; omega), hs]
      simp only [frameSize]
      omega
    · refine .inl ?_
      unfold Frame
      rw [inRange_iff (by simp only [frameSize]; rw [hfb]; omega)]
      simp only [frameSize]
      rw [hfb]
      omega
  · exact .inr (.inr (.inl (by rw [inRange_iff hl.pre.outNw]; omega)))
  · refine .inr (.inr (.inr (.inl ?_)))
    have := hl.pre.psNw
    rw [inRange_iff (by simp only [stateSize]; omega)]
    simp only [stateSize]
    omega
  · refine .inr (.inr (.inr (.inr ?_)))
    rw [inRange_iff (by omega)]
    unfold idx at he hi
    omega

/-- **The elements before the next one stay** where memory changed only in `LoopW`. -/
theorem elems_keep {g : Nat → BitVec 64} (hl : LNums N m0 g) {d d' : DataMem} {c : Nat}
    (hc : c ≤ idx m0 g) (he : Elems sp d (g 21) c) {V : BitVec 64 → Prop}
    (hs : SameOutside d d' V) (hV : ∀ a, V a → LoopW N m0 g a) : Elems sp d' (g 21) c := by
  intro j hj
  refine BytesAt.keep (he j hj) hs fun t ht hv ↦ ?_
  rw [NativeProver.Transcript.length_toBytes] at ht
  simp only [scalarSize] at ht
  have hb := hl.b
  have hbnw := hb.nw
  have hi := hl.i
  have he := hl.e
  have hfb := hl.fb
  have hs := hl.s
  have hr8 := hl.pre.r8
  have hN := hl.pre.hN
  unfold idx at hi he hc
  have ha : (g 21 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 t).toNat = (g 21).toNat + 24 * j + t := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
  have hst := hb.st
  have hout := hb.out
  have hps := hb.ps
  rcases hV _ hv with h | h | h | h <;> rw [ha] at h <;> omega

omit [Kraken.Labels] in
/-- One element more. -/
theorem elems_snoc {d : DataMem} {buf : BitVec 64} {c : Nat} (he : Elems sp d buf c)
    (hnew : BytesAt d (buf + BitVec.ofNat 64 (24 * c)) (chal sp c).toBytes) :
    Elems sp d buf (c + 1) := fun j hj ↦ by
  rcases Nat.lt_or_ge j c with h | h
  · exact he j h
  · obtain rfl : j = c := by omega
    exact hnew

omit [Kraken.Labels] in
/-- **The ghosts one element on**: RBX one less (at least two before), the offset and the address
`24` more. -/
theorem iter_next {g g' : Nat → BitVec 64} {d d' : MachineData} (hit : Iter sp m0 g d)
    (h2 : 2 ≤ (g 28).toNat) (h21 : g' 21 = g 21) (h28 : g' 28 = g 28 - 1#64)
    (h29 : g' 29 = BitVec.ofNat 64 24 + g 29) (h30 : g' 30 = g 30 + BitVec.ofNat 64 24)
    (hel : Elems sp d'.dmem (g 21) (idx m0 g + 1)) :
    Iter sp m0 g' d' ∧ idx m0 g' = idx m0 g + 1 := by
  have hpos := hit.pos
  have hle := hit.le
  have h28' : (g' 28).toNat = (g 28).toNat - 1 := by rw [h28, toNat_sub_one hpos]
  have hidx : idx m0 g' = idx m0 g + 1 := by unfold idx; rw [h28']; omega
  refine ⟨⟨by omega, by omega, ?_, ?_, ?_⟩, hidx⟩
  · rw [h29, hit.off, hidx, ← BitVec.ofNat_add, show 24 + 24 * idx m0 g = 24 * (idx m0 g + 1) by ring]
  · rw [h30, hit.base, h21, hidx, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 24 * idx m0 g + 24 = 24 * (idx m0 g + 1) by ring]
  · rw [h21, hidx]
    exact hel

/-- The heap one element on: the elements written and the next. -/
theorem hh_next {g g' : Nat → BitVec 64} (hl : LNums N m0 g) (h21 : g' 21 = g 21)
    (hidx : idx m0 g' = idx m0 g + 1) {a : BitVec 64}
    (h : Hh m0 g a ∨ ((g 30).toNat ≤ a.toNat ∧ a.toNat < (g 30).toNat + 24)) : Hh m0 g' a := by
  have hbnw := hl.b.nw
  have hi := hl.i
  have he := hl.e
  unfold Hh at h ⊢
  rw [h21, hidx]
  rcases h with h | h
  · exact InRange.mono h (by omega)
  · rw [inRange_iff (by omega)]
    omega

end

end

end ProverAsm.Transcript.X64Tier.SampleVec
