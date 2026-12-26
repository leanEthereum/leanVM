module

public import ProverAsm.Transcript.X64Tier.IntoProof.Table
public meta import ProverAsm.Transcript.X64Tier.IntoProof.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof

/-!
# `into_proof`: the first loop

The first loop's steps that read the openings, each from a cut to the cuts its walk reaches:
`Ctx.fromEntry` (the prologue, to `c1` with no opening started), `Ctx.from1` (to `c3` or `c6`),
`Ctx.from3` (to `c10` or `c3b`) and `Ctx.from3b` (to `c3` or `c6`). The steps that append a byte
are in `Grow.lean`.
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript.ProverStateIntoProof

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w1 := run code (jumpTable code) cuts c1.i c1.S
sym_walk w3 := run code (jumpTable code) cuts c3.i c3.S
sym_walk w3b := run code (jumpTable code) cuts c3b.i c3b.S

/-- RBP after the prologue: the openings' end. -/
def rbpE : Sym :=
  .bin .add .W64 (.load 1 272 8)
    (.bin .mul .W64 (.bin .add .W64 (.load 1 280 8) (.bin .mul .W64 (.load 1 280 8) (.lit 2)))
      (.lit 8))

/-- The prologue's edge to `c1`. -/
def σE : List (Nat × Sym) := [(20, .load 1 272 8), (21, rbpE), (22, .lit 0), (23, .var 15)]

theorem pushed_length (O : List (List UInt8)) : pushed O O.length = [] := by
  simp [pushed]

/-- `ps`'s proof header is in `ps`. -/
theorem hdr_in_ps {ps p : BitVec 64} (h : InRange (ps + BitVec.ofNat 64 proofOff) 24 p) :
    InRange ps psSize p := by
  unfold InRange at h ⊢
  simp only [proofOff, psSize] at h ⊢
  bv_omega


/-- The fixed ghosts at a cut. -/
theorem ghosts_of [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H c P g st rel) :
    g 17 = rspOf m0 - BitVec.ofNat 64 80 ∧ g 4 = reg m0 .rsi ∧ g 5 = reg m0 .rdi := by
  refine ⟨?_, hA.fixed.regs .rsi, hA.fixed.regs .rdi⟩
  have := hA.fixed.base
  rw [← this]
  simp

/-- A walk that writes nothing keeps memory. -/
theorem same_nil [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WFRo) (h : writesWithin S [] = true) {R : BitVec 64 → Prop} :
    SameOutside env.mem0 m.dmem R :=
  (hm.sameOutside_within hwf h).mono fun _ ⟨_, hq, _⟩ => by cases hq


/-- Region 4's base is its ghost. -/
theorem base4 [Host] {c : Cut} {v sz : Nat} (hc : c.rs = rs0 ++ [(v, sz)]) {k : Nat}
    {g : Nat → BitVec 64} {d : MachineData} : (c.envAt k g d).base 4 = g v := by
  show ((c.regions g)[4]?.map (·.1)).getD 0 = _
  rw [Cut.regions_get, hc]
  rfl

/-- `c3`'s edge to `c3b`: the header below the cursor. -/
def σ3 : List (Nat × Sym) := [(27, .bin .sub .W64 (.var 21) (.lit 24))]

/-- `c3b`'s edge to `c3`: the cursor down. -/
def σ3e : List (Nat × Sym) := [(21, .bin .add .W64 (.lit 18446744073709551592) (.var 21))]

/-- `c3b`'s edge to `c6`: the cursor down, the opening's first byte and end. -/
def σ3b : List (Nat × Sym) :=
  [(21, .bin .add .W64 (.lit 18446744073709551592) (.var 21)), (22, .load 4 8 8), (23, .bin .add .W64 (.load 4 8 8) (.load 4 16 8))]

theorem addL (x : BitVec 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) x = x - BitVec.ofNat 64 24 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]

theorem hdrAt_pred (h : PsHeap) {c : Nat} (hc : 0 < c) :
    hdrAt h c - BitVec.ofNat 64 24 = hdrAt h (c - 1) := by
  unfold hdrAt
  rw [show 24 * c = 24 * (c - 1) + 24 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]


/-! ## The edges' checks, one theorem each -/

theorem wr3 : writesWithin w3.S0 [] = true := by decide +kernel
theorem chk3_10 : edgeOk2 [] c3 c10 4 w3.S0 [] = true := by decide +kernel
theorem cov3_10 : (c3.dirty ++ []).all (covered [] [] c3 c10) = true := by decide +kernel
theorem chk3_3b : edgeOk2 σ3 c3 c3b 4 w3.S0 [] = true := by decide +kernel
theorem cov3_3b : (c3.dirty ++ []).all (covered σ3 [] c3 c3b) = true := by decide +kernel

theorem wr3b : writesWithin w3b.S0 [] = true := by decide +kernel
theorem wr3b1 : writesWithin w3b.S1 [] = true := by decide +kernel
theorem chk3b_3 : edgeOk2 σ3e c3b c3 4 w3b.S0 [] = true := by decide +kernel
theorem cov3b_3 : (c3b.dirty ++ []).all (covered σ3e [] c3b c3) = true := by decide +kernel
theorem chk3b_6 : edgeOk2 σ3b c3b c6 4 w3b.S1 [] = true := by decide +kernel
theorem cov3b_6 : (c3b.dirty ++ []).all (covered σ3b [] c3b c6) = true := by decide +kernel

theorem ofNat_eq_zero {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0) : n = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  exact this

theorem lenAt_pushed {O : List (List UInt8)} {c : Nat} (hc : c < O.length) (h0 : lenAt O c = 0) :
    pushed O c = pushed O (c + 1) := by
  rw [pushed_succ hc]
  have : O.getD c [] = [] := List.eq_nil_of_length_eq_zero h0
  rw [this, List.append_nil]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- **The prologue**: from the entry, the machine reaches `c1` with no opening started. -/
theorem Ctx.fromEntry {k : Nat} (hp : Placed code k) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c1 (F1 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)))
      ⟨m0, Host.addrOf k⟩ := by
  have hA := (hc.at_entry (k := k)).toRel (rel := rtRel (RtR σ0 h))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hwr := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
  have hs : SameOutside m0.dmem st'.data.dmem (Frame m0) :=
    hwr.mono fun a ha => hc.frame_writes (c := entry) rfl g0_17 (by omega) ha
  have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨-, l272, l280⟩ := hc.psTail (d := m0.dmem) (fun _ _ => rfl)
  have hb1 : (entry.envAt k (g0 m0) m0).base 1 = reg m0 .rsi :=
    (base1 (c := entry.toCut) rfl).trans (g0_reg .rsi)
  have e272 : (entry.envAt k (g0 m0) m0).load 1 272 8 = h.openings.ptr := by
    rw [load_eq (v := h.openings.ptr.toNat) (by rw [hb1]; exact l272)]
    simp
  have e280 : (entry.envAt k (g0 m0) m0).load 1 280 8 = BitVec.ofNat 64 O.length :=
    load_eq (by rw [hb1]; exact l280)
  refine .done _ ⟨_, hA.next (B := c1) hm hpc (σ := σE) (p := 4) (lim := [(0, 0, 80)])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (covered_cov (ex := []) (fun _ _ => rfl) (by decide +kernel) fun _ h => h) ?_⟩
  refine ⟨⟨g0_18 (m0 := m0), e272, (hm.df.trans rfl).trans hc.df⟩,
    hc.rd_frame (d := m0) (fun _ _ => rfl) hs, O.length, le_refl _, ?_,
    .inl ⟨rfl, rfl, σ0, h.proof, ?_⟩⟩
  · show rbpE.eval (entry.envAt k (g0 m0) m0) = _
    simp only [rbpE, Sym.eval, BinOp.apply, low_W64, ext_W64, e272, e280, hdrAt]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  · rw [pushed_length, List.append_nil]
    exact hc.heap_frame (by simp) hc.heap0 (fun p hp' => .inl (hdr_in_ps hp')) hs hk

/-- The opening `c`'s byte `j` is new at the edge to a cut whose region 4 is it. -/
theorem Ctx.fresh_byte {B : Cut2} (hrs : B.rs = rs0 ++ [(22, 1)]) (hborn : 4 ∈ B.born)
    (hro : 3 ∈ B.ro ∧ 4 ∈ B.ro) {g' : Nat → BitVec 64} {d : MachineData}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 80) (h4 : g' 4 = reg m0 .rsi)
    (h5 : g' 5 = reg m0 .rdi) (hr : Rd h m0 d) {c j : Nat} (hcN : c < O.length)
    (hj : j < lenAt O c) (h22 : g' 22 = slotPtr h c + BitVec.ofNat 64 j) :
    Fresh2 m0 d (Out S σ0 h m0) B g' 4 := by
  have hin := hc.byte_in hcN hj
  obtain ⟨b, -, hb1, -, hnw, hle, -⟩ := hc.slot_byte hcN hj
  have e0 : g' 22 + BitVec.ofNat 64 0 = g' 22 := by simp
  refine hc.fresh4 hrs hborn hro.1 h17 h4 h5 (by omega) (fun i hi => ?_) ?_ (fun i hi => ?_)
    (fun hn => absurd hro.2 hn) (fun i hi => ?_)
  · obtain rfl : i = 0 := by omega
    rw [e0, h22]
    exact hc.rest_mapped hr hin
  · rw [h22, ← hb1]
    unfold NoWrap at hnw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · obtain rfl : i = 0 := by omega
    rw [e0, h22]
    exact (hc.rd_not_src hin).2.1
  · obtain rfl : i = 0 := by omega
    rw [e0, h22]
    exact .inl (.inr (.inr (hc.rd_not_src hin).2.2))

/-- The opening `c`'s header is new at the edge to a cut whose region 4 it is. -/
theorem Ctx.fresh_hdr {B : Cut2} (hrs : B.rs = rs0 ++ [(27, 24)]) (hborn : 4 ∈ B.born)
    (hro : 3 ∈ B.ro ∧ 4 ∈ B.ro) {g' : Nat → BitVec 64} {d : MachineData}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 80) (h4 : g' 4 = reg m0 .rsi)
    (h5 : g' 5 = reg m0 .rdi) {c : Nat} (hcN : c < O.length)
    (hmap : ∀ i < 24, (d.dmem.get? (hdrAt h c + BitVec.ofNat 64 i)).isSome)
    (h27 : g' 27 = hdrAt h c) : Fresh2 m0 d (Out S σ0 h m0) B g' 4 := by
  have hin := fun i (hi : i < 24) => hc.hdr_in hcN hi
  have hnw : NoWrap (hdrAt h c) 24 := (hc.hdr_toNat hcN).2
  refine hc.fresh4 hrs hborn hro.1 h17 h4 h5 (by omega) (fun i hi => ?_) (h27 ▸ hnw) (fun i hi => ?_)
    (fun hn => absurd hro.2 hn) (fun i hi => ?_)
  · rw [h27]; exact hmap i hi
  · rw [h27]; exact (hc.rd_not_src (hin i hi)).2.1
  · rw [h27]; exact .inl (.inr (.inr (hc.rd_not_src (hin i hi)).2.2))

/-- The opening `c`'s byte offset `j`, from R14 at `c1`, and its end. -/
theorem Ctx.r14_facts {c j : Nat} (hcN : c < O.length) (hj : 0 < j) (hjl : j ≤ lenAt O c) :
    ∃ n, NoWrap (slotPtr h c) n ∧ lenAt O c ≤ n ∧ slotPtr h c ≠ 0 := by
  obtain ⟨b, -, hb1, -, hnw, hle, hnz⟩ := hc.slot_byte (j := 0) hcN (by omega)
  exact ⟨b.2, hb1 ▸ hnw, hle, hb1 ▸ hnz⟩

/-- **From `c1`**: to `c3`, the opening done or none started, or to `c6`, its next byte. -/
theorem Ctx.from1 {k : Nat} (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c1 (F1 rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c3 (F3 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 1 g' st'.data < μ O h 0 g st.data) ∨
      (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c6 (F6 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 3 g' st'.data < μ O h 0 g st.data)) st := by
  obtain ⟨hbase, hrd, c, hcN, h21, hcase⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  have hcOf := hc.cOf_eq hcN h21
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w1
    ⟨trivial, trivial, trivial, trivial⟩ ?_
  have hdf : ∀ {S' : SState} {st' : MachineState}, Match (c1.envAt k g st.data) S' st'.data →
      st'.data.df = false := fun hm => hm.df.trans hbase.2.2
  -- the edge to `c3` keeps the ghosts and the memory
  have to3 : ∀ {S' : SState} {st' : MachineState}, Match (c1.envAt k g st.data) S' st'.data →
      st'.pc = Host.addrOf (k + c3.i) → edgeOk2 [] c1 c3 4 S' [] = true →
      HeapE rt σ0 proof h m0 st.data (pushed O c) →
      ∃ g', At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c3 (F3 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 1 g' st'.data < μ O h 0 g st.data := by
    intro S' st' hm hpc hok hH
    have hs : SameOutside st.data.dmem st'.data.dmem (Frame m0) :=
      same_nil hm hA.wf (by simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2)
    have hk := hm.kept_ro hA.wf
    refine ⟨_, hA.next (B := c3) hm hpc (σ := []) (p := 4) (lim := []) hok (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) (by decide +kernel) fun _ h => h) ?_, ?_⟩
    · obtain ⟨σ', hp', hH⟩ := hH
      exact ⟨⟨hbase.1, hbase.2.1, hdf hm⟩, hc.rd_frame hrd hs, c, hcN, h21,
        σ', hp', hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs hk⟩
    · show μ O h 1 g st'.data < μ O h 0 g st.data
      simp only [μ]
      omega
  refine ⟨fun st' ⟨hm, hcnd, hpc⟩ => ?_, fun st' ⟨hm, hcnd, hpc⟩ => ?_,
    fun st' ⟨hm, hcnd, hpc⟩ => ?_, trivial⟩
  · -- R14 zero: none started, or the opening's end wrapped to `0`
    have hz : g 22 = 0 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at this
      exact this
    suffices hH : HeapE rt σ0 proof h m0 st.data (pushed O c) by
      obtain ⟨g', h1⟩ := to3 hm hpc (by decide +kernel) hH
      exact .done _ ⟨g', .inl h1⟩
    rcases hcase with ⟨rfl, -, hH⟩ | ⟨hcN', j, hj0, hjl, h22, -, hH⟩
    · exact hH
    · obtain ⟨n, hnw, hle, hnz⟩ := hc.r14_facts hcN' hj0 hjl
      obtain ⟨hjn, -⟩ := eq_of_add_eq_zero hnz hnw (by omega) (h22 ▸ hz)
      rw [List.take_of_length_le (by unfold lenAt at hle hjl; omega), ← pushed_succ hcN'] at hH
      exact hH
  · -- R14 not zero and not R15: the opening's next byte
    have hnz : ¬g 22 = 0 := by
      have := hcnd.2.1
      simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at this
      exact this
    have hne : ¬g 22 = g 23 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      exact this
    rcases hcase with ⟨-, h22, -⟩ | ⟨hcN', j, hj0, hjl, h22, h23, hH⟩
    · exact absurd h22 hnz
    obtain ⟨n, hnw, hle, hnzp⟩ := hc.r14_facts hcN' hj0 hjl
    have hjlt : j < lenAt O c := by
      rcases Nat.lt_or_ge j (lenAt O c) with h1 | h1
      · exact h1
      · exact absurd (by rw [h22, h23, show j = lenAt O c by omega]) hne
    have hs : SameOutside st.data.dmem st'.data.dmem (Frame m0) := same_nil hm hA.wf (by decide +kernel)
    have hk := hm.kept_ro hA.wf
    refine .done _ ⟨_, .inr ⟨hA.next (B := c6) hm hpc (σ := []) (p := 4) (lim := [])
      (by decide +kernel) (hc.fresh_byte rfl (by decide) ⟨by decide, by decide⟩ h17 h4 h5
        (hc.rd_frame hrd hs) hcN' hjlt h22)
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) (by decide +kernel) fun _ h => h) ?_, ?_⟩⟩
    · obtain ⟨σ', hp', hH⟩ := hH
      exact ⟨⟨hbase.1, hbase.2.1, hdf hm⟩, hc.rd_frame hrd hs, c, j, hcN', hjlt, h21, h22, h23,
        σ', hp', hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs hk⟩
    · show μ O h 3 g st'.data < μ O h 0 g st.data
      simp only [μ]
      omega
  · -- R14 is R15: the opening done
    have hnz : ¬g 22 = 0 := by
      have := hcnd.2.1
      simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at this
      exact this
    have heq : g 22 = g 23 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      exact this
    suffices hH : HeapE rt σ0 proof h m0 st.data (pushed O c) by
      obtain ⟨g', h1⟩ := to3 hm hpc (by decide +kernel) hH
      exact .done _ ⟨g', .inl h1⟩
    rcases hcase with ⟨-, h22, -⟩ | ⟨hcN', j, hj0, hjl, h22, h23, hH⟩
    · exact absurd h22 hnz
    obtain ⟨n, hnw, hle, hnzp⟩ := hc.r14_facts hcN' hj0 hjl
    have hjn : j = lenAt O c := by
      rw [h22, h23] at heq
      by_cases hfull : (slotPtr h c).toNat + n < 2 ^ 64
      · exact add_inj hnw (by omega) hle (.inl hfull) heq
      · rcases Nat.lt_or_ge j (lenAt O c) with h1 | h1
        · exfalso
          rcases Nat.lt_or_ge (lenAt O c) n with h2 | h2
          · exact absurd (add_inj hnw (by omega) hle (.inr ⟨by omega, h2⟩) heq) (by omega)
          · have hpt : (slotPtr h c).toNat ≠ 0 := fun h' => hnzp (BitVec.eq_of_toNat_eq (by simpa using h'))
            unfold NoWrap at hnw
            have hw0 : slotPtr h c + BitVec.ofNat 64 (lenAt O c) = 0 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
                Nat.mod_eq_of_lt (by omega : lenAt O c < 2 ^ 64)]
              rw [show (slotPtr h c).toNat + lenAt O c = 2 ^ 64 by omega]
              rfl
            exact absurd (eq_of_add_eq_zero hnzp hnw (by omega) (heq.trans hw0)).1 (by omega)
        · omega
    rw [hjn, take_lenAt, ← pushed_succ hcN'] at hH
    exact hH


/-- **From `c3`**: to `c10`, every opening appended, or to `c3b`, the header below. -/
theorem Ctx.from3 {k : Nat} (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c3 (F3 rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c10 (F10 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 6 g' st'.data < μ O h 1 g st.data) ∨
      (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c3b (F3b rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 2 g' st'.data < μ O h 1 g st.data)) st := by
  obtain ⟨hbase, hrd, c, hcN, h21, hH⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  have hcOf := hc.cOf_eq hcN h21
  have hcnt := hc.count_lt
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w3 ⟨trivial, trivial, trivial⟩ ?_
  have hdf : ∀ {S' : SState} {st' : MachineState}, Match (c3.envAt k g st.data) S' st'.data →
      st'.data.df = false := fun hm => hm.df.trans hbase.2.2
  refine ⟨fun st' ⟨hm, hcnd, hpc⟩ => ?_, fun st' ⟨hm, hcnd, hpc⟩ => ?_, trivial⟩
  · have heq : g 21 = g 20 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      exact this
    have hc0 : c = 0 := hc.hdr_eq_ptr hcN (h21.symm.trans (heq.trans hbase.2.1))
    subst hc0
    have hs : SameOutside st.data.dmem st'.data.dmem (Frame m0) := same_nil hm hA.wf (by exact wr3)
    have hk := hm.kept_ro hA.wf
    refine .done _ ⟨_, .inl ⟨hA.next (B := c10) hm hpc (σ := []) (p := 4) (lim := [])
      (by exact chk3_10) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) (by exact cov3_10) fun _ h => h) ?_, ?_⟩⟩
    · obtain ⟨σ', hp', hH⟩ := hH
      exact ⟨⟨hbase.1, hbase.2.1, hdf hm⟩, hc.rd_frame hrd hs,
        σ', hp', hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs hk⟩
    · show μ O h 6 _ st'.data < μ O h 1 g st.data
      simp only [μ]
      omega
  · have hne : ¬g 21 = g 20 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval] at this
      exact this
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        exact absurd (show g 21 = g 20 by rw [h21, hbase.2.1]; simp [hdrAt]) hne
      · exact h0
    have hs : SameOutside st.data.dmem st'.data.dmem (Frame m0) := same_nil hm hA.wf (by exact wr3)
    have hk := hm.kept_ro hA.wf
    have hrd' := hc.rd_frame hrd hs
    have g27 : gOf σ3 (c3.envAt k g st.data) 27 = hdrAt h (c - 1) := by
      show BinOp.apply .sub .W64 (g 21) (BitVec.ofNat 64 24) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h21, hdrAt_pred h hc0]
    refine .done _ ⟨_, .inr ⟨hA.next (B := c3b) hm hpc (σ := σ3) (p := 4) (lim := [])
      (by exact chk3_3b) (hc.fresh_hdr rfl (by decide) ⟨by decide, by decide⟩ h17 h4 h5
        (by omega) (fun i hi => hc.rest_mapped hrd' (hc.hdr_in (by omega) hi)) g27)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) (by exact cov3_3b) fun _ h => h) ?_, ?_⟩⟩
    · simp only [c3b, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show g 21 = (c3b.envAt k _ st'.data).base 4 + BitVec.ofInt 64 24
        rw [base4 rfl, g27, ← hdrAt_pred h hc0, ← h21]
        simp
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (g 21) =
          (c3b.envAt k _ st'.data).base 4 + BitVec.ofInt 64 0
        rw [base4 rfl, g27, ← hdrAt_pred h hc0, ← h21, addL]
        simp
    · obtain ⟨σ', hp', hH⟩ := hH
      exact ⟨⟨hbase.1, hbase.2.1, hdf hm⟩, hrd', c, hc0, hcN, h21, g27,
        σ', hp', hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs hk⟩
    · show μ O h 2 _ st'.data < μ O h 1 g st.data
      simp only [μ]
      have : cOf h (gOf σ3 (c3.envAt k g st.data)) = c := hc.cOf_eq hcN h21
      rw [this, hcOf]
      omega

/-- **From `c3b`**: to `c3`, the opening empty, or to `c6`, its first byte. -/
theorem Ctx.from3b {k : Nat} (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c3b (F3b rt σ0 proof O h m0) g st (rtRel (RtR σ0 h))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c3 (F3 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 1 g' st'.data < μ O h 2 g st.data) ∨
      (At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c6 (F6 rt σ0 proof O h m0) g' st' (rtRel (RtR σ0 h)) ∧
        μ O h 3 g' st'.data < μ O h 2 g st.data)) st := by
  obtain ⟨hbase, hrd, c, hc0, hcN, h21, h27, hH⟩ := hA.p
  obtain ⟨h17, h4, h5⟩ := ghosts_of hA
  have hcOf := hc.cOf_eq hcN h21
  have hcN' : c - 1 < O.length := by omega
  obtain ⟨-, w8, w16⟩ := hc.hdr_words hrd hcN'
  have hb4 : (c3b.envAt k g st.data).base 4 = hdrAt h (c - 1) := (base4 rfl).trans h27
  have l16 : (c3b.envAt k g st.data).load 4 16 8 = BitVec.ofNat 64 (lenAt O (c - 1)) :=
    load_eq (by rw [hb4]; exact w16)
  have l8 : (c3b.envAt k g st.data).load 4 8 8 = slotPtr h (c - 1) := by
    rw [load_eq (v := (slotPtr h (c - 1)).toNat) (by rw [hb4]; exact w8)]
    simp
  have hlen : lenAt O (c - 1) < 2 ^ 64 := w16 ▸ wordOf_lt _ _
  have g21' : ∀ σ : List (Nat × Sym),
      σ.lookup 21 = some (.bin .add .W64 (.lit 18446744073709551592) (.var 21)) →
      gOf σ (c3b.envAt k g st.data) 21 = hdrAt h (c - 1) := by
    intro σ hσ
    simp only [gOf, sv, hσ, Option.getD_some]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (g 21) = _
    rw [addL, h21, hdrAt_pred h hc0]
  have hcc : c - 1 + 1 = c := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w3b ⟨trivial, trivial, trivial⟩ ?_
  have hdf : ∀ {S' : SState} {st' : MachineState}, Match (c3b.envAt k g st.data) S' st'.data →
      st'.data.df = false := fun hm => hm.df.trans hbase.2.2
  refine ⟨fun st' ⟨hm, hcnd, hpc⟩ => ?_, fun st' ⟨hm, hcnd, hpc⟩ => ?_, trivial⟩
  · have h0 : lenAt O (c - 1) = 0 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at this
      rw [l16] at this
      exact ofNat_eq_zero hlen this
    have hs : SameOutside st.data.dmem st'.data.dmem (Frame m0) := same_nil hm hA.wf wr3b
    have hk := hm.kept_ro hA.wf
    have e21 := g21' σ3e rfl
    refine .done _ ⟨_, .inl ⟨hA.next (B := c3) hm hpc (σ := σ3e) (p := 4) (lim := [])
      chk3b_3 (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) cov3b_3 fun _ h => h) ?_, ?_⟩⟩
    · obtain ⟨σ', hp', hH⟩ := hH
      refine ⟨⟨hbase.1, hbase.2.1, hdf hm⟩, hc.rd_frame hrd hs, c - 1, by omega, e21, σ', hp', ?_⟩
      rw [lenAt_pushed hcN' h0, hcc]
      exact hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs hk
    · show μ O h 1 _ st'.data < μ O h 2 g st.data
      have e1 : cOf h (gOf σ3e (c3b.envAt k g st.data)) = c - 1 := hc.cOf_eq (by omega) e21
      have hsum := sumTo_succ hcN'
      rw [hcc, h0] at hsum
      simp only [μ]
      rw [e1, hcOf]
      omega
  · have hn0 : lenAt O (c - 1) ≠ 0 := by
      have := hcnd.1
      simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at this
      rw [l16] at this
      exact fun h0 => this (by rw [h0])
    have hs : SameOutside st.data.dmem st'.data.dmem (Frame m0) := same_nil hm hA.wf wr3b1
    have hk := hm.kept_ro hA.wf
    have hrd' := hc.rd_frame hrd hs
    have e21 := g21' σ3b rfl
    have e22 : gOf σ3b (c3b.envAt k g st.data) 22 = slotPtr h (c - 1) + BitVec.ofNat 64 0 := by
      show (c3b.envAt k g st.data).load 4 8 8 = _
      rw [l8]; simp
    have e23 : gOf σ3b (c3b.envAt k g st.data) 23 =
        slotPtr h (c - 1) + BitVec.ofNat 64 (lenAt O (c - 1)) := by
      show BinOp.apply .add .W64 ((c3b.envAt k g st.data).load 4 8 8)
        ((c3b.envAt k g st.data).load 4 16 8) = _
      simp only [BinOp.apply, low_W64, ext_W64, l8, l16]
    refine .done _ ⟨_, .inr ⟨hA.next (B := c6) hm hpc (σ := σ3b) (p := 4) (lim := [])
      chk3b_6 (hc.fresh_byte rfl (by decide) ⟨by decide, by decide⟩ h17 h4 h5 hrd' hcN'
        (by omega) e22)
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (ex := []) (fun _ _ => rfl) cov3b_6 fun _ h => h) ?_, ?_⟩⟩
    · obtain ⟨σ', hp', hH⟩ := hH
      refine ⟨⟨hbase.1, hbase.2.1, hdf hm⟩, hrd', c - 1, 0, hcN', by omega, e21, e22, e23,
        σ', hp', ?_⟩
      rw [hcc, List.take_zero, List.append_nil]
      exact hc.heap_frame (by simp) hH (fun p hp'' => .inl (hdr_in_ps hp'')) hs hk
    · show μ O h 3 _ st'.data < μ O h 2 g st.data
      have e1 : cOf h (gOf σ3b (c3b.envAt k g st.data)) = c - 1 := hc.cOf_eq (by omega) e21
      have e2 : jOf h (gOf σ3b (c3b.envAt k g st.data)) = 0 :=
        hc.jOf_eq (by omega) e21 (by decide) e22
      have hsum := sumTo_succ hcN'
      rw [hcc] at hsum
      simp only [μ]
      rw [e1, e2, hcOf]
      omega

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
