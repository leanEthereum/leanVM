module

public import ProverX64V3Clmul.Shim.Callees.VecWith.Common
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Runtime.LibcWitness.Heap
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintGrowOne
public meta import ProverX64V3Clmul.Shim.Callees.VecWith.Common
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintGrowOne

/-!
# `RawVec<isa::RHint>::grow_one`, by its cuts

`grow_one(&mut vec.buf)` (RDI, a `RawVecInner`: capacity and pointer) for `isa::RHint`, 40 bytes aligned
to `8`: it calls the pin's `finish_grow(tmp, cap, ptr, max(2 cap, 4), 8, 40)` with `tmp` 24 bytes
of its frame (the frame is `vec_with`'s, `VecWith/Common.lean`), then writes the new capacity and
block to the `RawVecInner`, or, where `finish_grow` reports the error `1`, calls
`raw_vec::handle_error`, a stop entry. `grow_spec` proves `GrowOneSpecFor`
(`Bridge/ProverAsm/Statement/RawVec.lean`).

The cuts: the entry (the object at RDI 16 bytes), `post` after the call (R14 the new capacity,
ghost `22`; `tmp`'s first two words the ghosts `20` and `21`). The old block is outer memory
(`Out`'s `old`): `finish_grow` may give it back.
-/

namespace ProverX64V3Clmul.Shim.Callees.GrowOne.RHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (FgPre FgPost FgSpec rsp_sub add_ofNat_sub inRange_nat
  toNat_off unm_of_kept word_at)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)
open ProverX64V3Clmul.Shim.Callees.VecWith
open ProverX64V3Clmul.Isa.IsaRHintGrowOne (code)

set_option Elab.async false

@[expose] public section

/-- `RawVec<isa::RHint>::grow_one`. -/
def sym : Label := "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtCsd8h9mZOP97a_3isa5RHintE8grow_oneCs4d0hOShpCcT_17leanvm_prover_pin"

/-- The new capacity: `2 cap`, or `4` below `5`. -/
def newCap : Sym :=
  .ite (SBool.cmp .ult .W64 (.bin .add .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 5)).not
    (.bin .add .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 4)

/-- The entry: the `RawVecInner`'s 16 bytes at RDI; the call returns to directive 16. -/
abbrev entry : Cut2 := entryC 16 16

/-- After the call: RSP 8 into the frame, RBX the `RawVecInner`, R14 the new capacity (ghost 22),
the other callee-saved registers the entry's; `tmp`'s first two words the ghosts 20 and 21; the
call of `handle_error` returns to directive 29. -/
def post : Cut2 where
  i := 16
  ret := 29
  rs := [(17, 56), (Reg64.rdi.idx, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 22),
    (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx),
    (.r15, .var Reg64.r15.idx)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var Reg64.r14.idx⟩, ⟨0, 32, 8, .var Reg64.rbx.idx⟩,
    ⟨0, 8, 8, .var 20⟩, ⟨0, 16, 8, .var 21⟩]
  dirty := [(0, 0, 48)]

sym_walk wEntry := run code (jumpTable code) [16] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

end

/-! ## The precondition -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ0 : RtState} {m0 : MachineData}
  {h : VecHdr}

/-- The old block, `40 · cap` bytes, none for capacity `0`. -/
abbrev blk (h : VecHdr) : List (BitVec 64 × Nat) := h.block 40

omit [Host] in
theorem mapped_of_rawVec {d : DataMem} {a : BitVec 64} (hr : RawVecAt d a h) : Mapped d a 16 :=
  fun i hi ↦ by
    by_cases h8 : i < 8
    · exact hr.1.1 i h8
    · have := hr.2.1 (i - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add,
        show 8 + (i - 8) = i by omega] at this

/-- `grow_one`'s precondition is the frame's (`FPre`) with the 16 bytes at RDI. -/
theorem fpre_of (hp : GrowOnePreFor 40 rt S σ0 h m0) : FPre rt S σ0 16 m0 := by
  obtain ⟨hdf, hrt, hrv, -, -, ⟨hnw, hpw⟩, hno, hga⟩ := hp
  refine ⟨hdf, hrt, mapped_of_rawVec hrv, hnw _ (List.mem_cons_self ..), ?_,
    fun i hi h' ↦ hno _ ?_ h', hga⟩
  · exact (List.pairwise_cons.mp hpw).1 _ (List.mem_cons_self ..)
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    unfold InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi

/-- The old block is apart from the stack and from the `RawVecInner`. -/
theorem oldOk_of (hp : GrowOnePreFor 40 rt S σ0 h m0) : OldOk S 16 (blk h) m0 := by
  obtain ⟨-, -, -, -, -, ⟨hnw, hpw⟩, -⟩ := hp
  intro r hr
  have h1 := List.pairwise_cons.mp hpw
  have h2 := List.pairwise_cons.mp h1.2
  refine ⟨hnw r (by simp [hr]), ?_, ?_⟩
  · have := h2.1 r hr
    unfold Apart at this ⊢
    simp only [stackRegion] at this
    omega
  · have := h1.1 r (by simp [hr])
    unfold Apart at this ⊢
    simp only at this
    omega

omit [Host] in
/-- The new capacity's value: `max (2 cap) 4`. -/
theorem newCap_val (c : BitVec 64) (hc : c.toNat < 2 ^ 62) :
    (if (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 c c) (BitVec.ofNat 64 5)) = true then
      BinOp.apply .add .W64 c c else BitVec.ofNat 64 4) = BitVec.ofNat 64 (max (2 * c.toNat) 4) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  have hadd : (c + c).toNat = 2 * c.toNat := by rw [BitVec.toNat_add]; omega
  by_cases h5 : 2 * c.toNat < 5
  · have : (c + c).ult (BitVec.ofNat 64 5) = true := by
      simp [BitVec.ult, hadd]; omega
    rw [this]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    congr 1
    omega
  · have : (c + c).ult (BitVec.ofNat 64 5) = false := by
      simp [BitVec.ult, hadd]; omega
    rw [this]
    simp only [Bool.not_false, ite_true]
    apply BitVec.eq_of_toNat_eq
    rw [hadd, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega

omit [Host] in
/-- A word a leaf wrote, as `WordAt`. -/
theorem wordAt_leaf [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData}
    (hm : Match env S' m) {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (hoff : off + 8 ≤ n)
    (hw : ∀ t < 8, findWrite r (off + t) S'.mem = some (v, t)) :
    WordAt m.dmem (b + BitVec.ofNat 64 off) 8 (v.eval env).toNat :=
  wordAt_of_byteOf fun t ht ↦ by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_add, hm.mem r b n hb (off + t) (by omega)]
    unfold memByte
    rw [hw t ht]
    simp

omit [Host] in
/-- A `Handed` block stays handed out across later memory that keeps data memory. -/
theorem handed_kept {S' : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m1 m2 : MachineData}
    {q : BitVec 64} {n : Nat} (h : Handed S' σ σ' G m m1 q n) (hk : Kept m1.dmem m2.dmem) :
    Handed S' σ σ' G m m2 q n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, h.2.2⟩

omit [Host] in
/-- A byte of `n` from `a`, not wrapping around, is `a` plus an offset below `n`. -/
theorem inRange_exists' {a p : BitVec 64} {n : Nat} (hnw : NoWrap a n) (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j := by
  unfold NoWrap at hnw
  rw [inRange_nat hnw] at h
  exact addr_of_range h.1 h.2

omit [Host] in
/-- Two ranges, not wrapping and not empty, that share no byte are apart. -/
theorem apart_of_disj {x y : BitVec 64} {n n' : Nat} (hy : NoWrap y n')
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ i < n, ¬InRange y n' (x + BitVec.ofNat 64 i)) :
    Apart x n y n' := by
  refine Classical.byContradiction fun hc ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := NativeRustcX64.Sym.Cfg.common_of_not_apart hn hn' hc
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := x) (a := a) (n := n) h1 h2
  exact h i hi ((inRange_nat hy).mpr ⟨h3, h4⟩)

/-- The new capacity, `max (2 cap) 4`. -/
abbrev ncap (h : VecHdr) : Nat := max (2 * h.cap.toNat) 4

/-- After `finish_grow`: R14 (ghost 22) the new capacity; `tmp`'s first word (ghost 20) the error
`1`, or `0` and the new block (ghost 21), holding the old block's bytes. -/
def PostG (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (h : VecHdr)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 22 = BitVec.ofNat 64 (ncap h) ∧ ∃ σ1, RtAt rt σ0 m0 (blk h) σ1 d ∧
    (g 20 = 1#64 ∨ (g 20 = 0#64 ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧
      40 * ncap h + 8 ≤ 2 ^ 63 ∧
      Handed S σ0 σ1 (InRegions (blk h)) m0 d (g 21) (40 * ncap h) ∧
      BytesAt d.dmem (g 21) (NativeRustcX64.bytesOf m0.dmem h.ptr (40 * h.cap.toNat)) ∧
      σ1.live = (g 21, 40 * ncap h) :: (blk h).foldl List.erase σ0.live))

/-- The function's return or a stop, its contract's. -/
def DoneG (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (h : VecHdr)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    GrowOnePostFor 40 8 rt S σ0 h m0 st.data) ∨ AtStop st

/-- **After `finish_grow`**: the `RawVecInner` regrown, or `handle_error`. -/
theorem post_step (hp : Placed code k) (hS : 48 ≤ S) (hpre : GrowOnePreFor 40 rt S σ0 h m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 (blk h)) NoH post (PostG rt σ0 S m0 h) g st) :
    Eventually (step1 Host.exe) (DoneG rt S σ0 m0 h) st := by
  have hF := fpre_of hpre
  have hO := oldOk_of hpre
  have hreg : post.regions g = frameRs 16 m0 := by
    have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hA.fixed.base]; bv_omega
    show [(g 17, 56), (g 5, 16)] = _
    rw [h17, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
    rfl
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by
    show (post.regions g)[1]? = _
    rw [hreg]; rfl
  obtain ⟨hdf, h22, σ1, hrt, hcase⟩ := hA.p
  refine At2.walk hp hA wPost ⟨rfl, trivial, trivial⟩ ⟨fun st' ⟨_, _, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `finish_grow` failed: `handle_error`, a stop.
    exact .done _ (.inr ⟨_, by simp [stopEntries], hpc.1⟩)
  · -- `finish_grow` succeeded.
    have hc1 : CmpOp.apply .eq .W32 (UnOp.apply (.bytes 0 4) .W64 (g 20)) (BitVec.ofNat 64 1) =
        false := hc.1
    obtain ⟨-, hq, hal, hb, hH, hby, hlv⟩ : g 20 = 0#64 ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧
        40 * ncap h + 8 ≤ 2 ^ 63 ∧
        Handed S σ0 σ1 (InRegions (blk h)) m0 st.data (g 21) (40 * ncap h) ∧
        BytesAt st.data.dmem (g 21) (NativeRustcX64.bytesOf m0.dmem h.ptr (40 * h.cap.toNat)) ∧
        σ1.live = (g 21, 40 * ncap h) :: (blk h).foldl List.erase σ0.live := by
      rcases hcase with h1 | h
      · rw [h1] at hc1
        exact absurd hc1 (by decide)
      · exact h
    obtain ⟨h1, h2, hdf', hrt', hpost, hso, hk⟩ := exit_rt hF hO (by omega) hA hreg hm hpc
      (lim := [(1, 0, 16)]) (by decide +kernel) (by decide +kernel) hdf hrt
    have hw0 := wordAt_leaf hm (r := 1) (off := 0) (v := .var 22) hb1 (by decide)
      (by decide +kernel)
    have hw8 := wordAt_leaf hm (r := 1) (off := 8) (v := .var 21) hb1 (by decide)
      (by decide +kernel)
    rw [BitVec.add_zero] at hw0
    obtain ⟨-, -, hrv, hcb, hbl, ⟨hnwD, hpwD⟩, hno, -⟩ := hpre
    have hn4 : 4 ≤ ncap h := by unfold ncap; omega
    have hnlt : ncap h < 2 ^ 64 := by omega
    have hg22 : (g 22).toNat = ncap h := by
      rw [h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
    have hcap' : (⟨g 22, g 21⟩ : VecHdr).cap ≠ 0 := fun h0 ↦ by
      have h1 : (g 22).toNat = 0 := by simpa using congrArg BitVec.toNat h0
      omega
    have hblk' : (⟨g 22, g 21⟩ : VecHdr).block 40 = [(g 21, 40 * ncap h)] := by
      simp only [VecHdr.block, hcap', ↓reduceIte, hg22]
    have hnot : ∀ i < 40 * ncap h, ¬Ent σ0 S m0 (blk h) (g 21 + BitVec.ofNat 64 i) :=
      fun i hi he ↦ not_ent (hH.2.2 i hi).1 he
    have hH' : Handed S σ0 σ1 (InRegions (blk h)) m0 st'.data (g 21) (40 * ncap h) :=
      handed_kept hH hk
    have ha : NoWrap (reg m0 .rdi) 16 := hnwD (reg m0 .rdi, 16) (List.mem_cons_self ..)
    have hsr := hnwD (stackRegion m0 S) (by simp)
    have hqnw : NoWrap (g 21) (40 * ncap h) := hH.2.1
    -- a byte of the `RawVecInner` is not the new block's
    have hqa : ∀ i < 40 * ncap h, ¬InRange (reg m0 .rdi) 16 (g 21 + BitVec.ofNat 64 i) :=
      fun i hi hin ↦ by
        obtain ⟨j, hj, he⟩ := inRange_exists' ha hin
        rcases (hH.2.2 i hi).1 with h | h | ⟨r, hr, hr'⟩
        · exact hno _ ⟨_, List.mem_singleton_self _, hin⟩ h
        · rw [he] at h
          have := mapped_of_rawVec hrv j hj
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
        · obtain ⟨hnwr, -, hap⟩ := hO r hr
          rw [he] at hr'
          rw [inRange_nat hnwr] at hr'
          have := toNat_off ha hj
          unfold Apart at hap
          omega
    have hcn : 40 * h.cap.toNat ≤ 40 * ncap h :=
      Nat.mul_le_mul_left _ (by unfold ncap; omega)
    refine .done _ (.inl ⟨h1, h2, σ1, ⟨g 22, g 21⟩, hpost, ⟨hw0, hw8⟩, hg22,
      by show 40 * (g 22).toNat < 2 ^ 63; omega, hal,
      ?_, ?_, ?_, .inr ?_, ?_, ?_, hdf'⟩)
    · rw [hblk']
      intro b hb'
      rw [List.mem_singleton] at hb'
      subst hb'
      exact ⟨by rw [hlv]; exact List.mem_cons_self .., hH'.1, hqnw⟩
    · intro i hi
      have hi' : i < 40 * h.cap.toNat := by
        unfold NativeRustcX64.bytesOf at hi
        simpa using hi
      rw [hso _ (hnot i (by omega))]
      exact hby i hi
    · rw [hblk', hlv]; rfl
    · intro b hb'
      rw [hblk', List.mem_singleton] at hb'
      subst hb'
      exact hH'
    · intro p hp' hown
      obtain ⟨r, hr, hin⟩ := hp'
      rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨j, hj, rfl⟩ := inRange_exists' ha hin
      rcases hrt'.2.2.2 _ hown with h | h | ⟨r, hr, hr'⟩
      · exact hno _ ⟨_, List.mem_singleton_self _, hin⟩ h
      · have := mapped_of_rawVec hrv j hj
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · obtain ⟨hnwr, -, hap⟩ := hO r hr
        rw [inRange_nat hnwr] at hr'
        have := toNat_off ha hj
        unfold Apart at hap
        omega
    · rw [hblk']
      have hpos : 0 < 40 * ncap h := by omega
      refine ⟨?_, ?_⟩
      · intro r hr
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ha
        · exact hsr
        · exact hqnw
      · simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
        refine ⟨⟨(List.pairwise_cons.mp hpwD).1 _ (by simp), ?_⟩, ?_⟩
        · exact (apart_of_disj ha hpos (by show 0 < 16; decide) hqa).symm
        · refine (apart_of_disj hsr hpos (by simp [stackRegion]) fun i hi hin ↦ ?_).symm
          exact (hH.2.2 i hi).2.2 hin

/-- **The entry's walk**: the call of `finish_grow`. -/
theorem entry_step (hp : Placed code k) (hfg : FgSpec pinFgSym rt Sf 40) (hS : Sf + 48 ≤ S)
    (hpre : GrowOnePreFor 40 rt S σ0 h m0) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 48 (Out σ0 S m0 (blk h)) NoH post (PostG rt σ0 S m0 h) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hF := fpre_of hpre
  have hO := oldOk_of hpre
  have hA := entry_at 16 (k := k) hF hO hS48
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs 16 m0 := entry_regions 16 16 m0
  have hb0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hb1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  have hbase0 : (entry.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq (env := entry.envAt k (g0 m0) m0) hb0
  have hbase1 : (entry.envAt k (g0 m0) m0).base 1 = reg m0 .rdi :=
    Env.base_eq (env := entry.envAt k (g0 m0) m0) hb1
  obtain ⟨-, -, hrv, hcb, hbl, -, -, -⟩ := hpre
  have hcapv : (entry.envAt k (g0 m0) m0).load 1 0 8 = h.cap := by
    rw [load8, hbase1, BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf m0.dmem _ 8) = _
    rw [hrv.1.2]
    simp
  have hptrv : (entry.envAt k (g0 m0) m0).load 1 8 8 = h.ptr := by
    rw [load8, hbase1]
    show BitVec.ofNat 64 (wordOf m0.dmem _ 8) = _
    rw [show reg m0 .rdi + BitVec.ofNat 64 8 = reg m0 .rdi + 8#64 from rfl, hrv.2.2]
    simp
  have hc62 : h.cap.toNat < 2 ^ 62 := by
    have : 8 ≤ 40 := by decide
    have := Nat.mul_le_mul_right h.cap.toNat this
    omega
  have hncv : newCap.eval (entry.envAt k (g0 m0) m0) = BitVec.ofNat 64 (ncap h) := by
    show (if _ then _ else _) = _
    simp only [Sym.eval, SBool.eval, hcapv]
    exact newCap_val h.cap hc62
  obtain ⟨hS0, hS1, -⟩ := hF.2.1.1
  refine At2.walk hp hA wEntry ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [hbase0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = tmpA m0 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 8) rfl]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [hbase0]
    bv_omega
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 (ncap h) := (hm.regs .rcx newCap rfl).trans hncv
  have hrsi : reg st1.data .rsi = h.cap := (hm.regs .rsi (.load 1 0 8) rfl).trans hcapv
  have hrdx : reg st1.data .rdx = h.ptr := (hm.regs .rdx (.load 1 8 8) rfl).trans hptrv
  have hhdr : ProverAsm.Runtime.X64.FinishGrow.hdr st1.data = h := by
    unfold ProverAsm.Runtime.X64.FinishGrow.hdr
    rw [hrsi, hrdx]
  have hold : ProverAsm.Runtime.X64.FinishGrow.old 40 st1.data = blk h := by
    unfold ProverAsm.Runtime.X64.FinishGrow.old
    rw [hhdr]
  have hn' : (BitVec.ofNat 64 (ncap h)).toNat = ncap h :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ncap; omega)]
  have hnb : ProverAsm.Runtime.X64.FinishGrow.nbOf 40 st1.data = 40 * ncap h := by
    unfold ProverAsm.Runtime.X64.FinishGrow.nbOf
    rw [hrcx, hn']
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
  have hW1 : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 48)] a → Ent σ0 S m0 (blk h) a :=
    fun a h => inLim_ent hF hO hS48 hreg (by decide) h
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hF.2.1.2.1 fun a ha =>
    hso1 a fun h => (hW1 a h).2 (.inl ha)
  have hgs := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hF.2.1.2.2.2.2.1 hso1
    (inLim_not_got hF hS48 hreg (by decide))
  have hPc := rtpre_callee hF hS hrsp hk1 hinv hgs
  have h40 := rsp_sub (x := rspOf m0) (n := 40) (by omega)
  have hn4 : 4 ≤ ncap h := by unfold ncap; omega
  -- the old block apart from the stack and the `RawVecInner`
  have hOs : ∀ r ∈ blk h, NoWrap r.1 r.2 ∧ ((rspOf m0).toNat + 8 ≤ r.1.toNat ∨
      r.1.toNat + r.2 ≤ (rspOf m0).toNat - S) := fun r hr ↦ by
    obtain ⟨hnw, hap, -⟩ := hO r hr
    unfold Apart at hap
    rw [rsp_sub hS0] at hap
    exact ⟨hnw, by omega⟩
  have hFg : FgPre rt Sf 40 σ0 st1.data := by
    refine ⟨hm.df.trans hA.p, hPc,
      by rw [show reg st1.data .r8 = _ from hm.regs .r8 (.lit 8) rfl]; rfl,
      by rw [show reg st1.data .r9 = _ from hm.regs .r9 (.lit 40) rfl]; rfl, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [hnb]; omega
    · rw [hold]
      intro b hb'
      obtain ⟨hl, hmp, hnw⟩ := hbl b hb'
      exact ⟨hl, fun i hi ↦ hk1 _ (hmp i hi), hnw⟩
    · rw [hrdi]
      intro i hi
      have ht := tmp_scr hF hS48 (a := tmpA m0 + BitVec.ofNat 64 i)
        (by unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi)
      exact hk1 _ (stack_ok hF (by omega) (by omega)).1
    · rw [hrdi]; unfold NoWrap; rw [h40]; omega
    · rw [hrdi, hrsp]
      unfold Apart
      rw [h40, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
      omega
    · rw [hrdi]
      intro i hi
      have ht := tmp_scr hF hS48 (a := tmpA m0 + BitVec.ofNat 64 i)
        (by unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi)
      exact (stack_ok hF (by omega) (by omega)).2
    · rw [hold, hrdi, hrsp]
      intro r hr
      obtain ⟨-, hr'⟩ := hOs r hr
      unfold Apart
      rw [h40, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
      omega
    · rw [hrdi]
      intro l hl i hi h
      exact hF.2.1.2.2.2.2.2 l hl i hi (tmp_scr hF hS48 h).1
  have hspec := hfg σ0
  refine Eventually.mono (At2.call hA hm hpc hspec hFg rfl (B := post) (σ := [(22, newCap)])
    (res := []) (resM := [(0, 8, 20), (0, 16, 21)]) (p := 2) (lim := [(0, 0, 48)])
    (clim := [(0, 8, 32)]) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (blk h) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨hdf2, σ1, hrp, hown, hres⟩
  have hgift : ∀ a, InRange (reg st1.data .rdi) 24 a →
      InLim (entry.envAt k (g0 m0) m0) [(0, 8, 32)] a := by
    intro a h
    rw [hrdi] at h
    obtain ⟨-, h1, h2⟩ := tmp_scr hF hS48 h
    refine ⟨(0, 8, 32), List.mem_singleton_self _, _, _, hb0, ?_, ?_⟩ <;>
      simp only <;> rw [rsp_sub (by omega)] <;> omega
  refine ⟨⟨hrp.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_, hrp.1.2,
      hrp.1.1⟩, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] [(0, 8, 20), (0, 16, 21)]) (gC_gok _ _ _ _ _)
      (by decide +kernel) (h.elim id False.elim)), ?_⟩
  · rcases h with h | h | (h | h) | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hgift a h)
    · rw [hold] at h; exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (scratch_out hF hS hrsp h)
    · exact .inl (.inr (.inr h))
    · exact .inr (unm_of_kept hk1 h)
  · have he := (regions_ent hF hO hS48 hreg hr).2 i hi
    rcases h with h | h | h | h
    · exact he.2 (.inl h)
    · exact he.2 (scratch_out hF hS hrsp h)
    · exact he.2 (.inr (.inr h))
    · have := hk1 _ he.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- `PostG`
    have he8 : (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 8 = reg st1.data .rdi := by
      rw [hbase0, hrdi]; bv_omega
    have he16 : (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 16 =
        reg st1.data .rdi + 8#64 := by
      rw [hbase0, hrdi]; bv_omega
    have hrt : RtAt rt σ0 m0 (blk h) σ1 st2.data := ⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2, fun a ha ↦ by
      rcases hown a ha with h | h | h
      · exact .inl h
      · exact .inr (.inl (unm_of_kept hk1 h))
      · rw [hold] at h; exact .inr (.inr h)⟩
    have hg20 : gC [(22, newCap)] [] [(0, 8, 20), (0, 16, 21)] (entry.envAt k (g0 m0) m0)
        st2.data 20 = word st2.data.dmem (reg st1.data .rdi) := by
      show word _ (_ + BitVec.ofNat 64 8) = _
      rw [he8]
    have hg21 : gC [(22, newCap)] [] [(0, 8, 20), (0, 16, 21)] (entry.envAt k (g0 m0) m0)
        st2.data 21 = word st2.data.dmem (reg st1.data .rdi + 8#64) := by
      show word _ (_ + BitVec.ofNat 64 16) = _
      rw [he16]
    have hg22 : gC [(22, newCap)] [] [(0, 8, 20), (0, 16, 21)] (entry.envAt k (g0 m0) m0)
        st2.data 22 = BitVec.ofNat 64 (ncap h) := hncv
    refine ⟨hdf2, hg22, σ1, hrt, ?_⟩
    rw [hg20, hg21]
    rcases hres with h0 | ⟨h0, hb, hq, hal, hH, hby, hlv⟩
    · exact .inl h0
    · rw [hnb] at hb hH hby hlv
      rw [hold] at hlv
      rw [hhdr, Nat.min_eq_left (Nat.mul_le_mul_left _ (by unfold ncap; omega))] at hby
      refine .inr ⟨h0, hq, hal, hb, handed_up hF hO (G := InRegions (ProverAsm.Runtime.X64.FinishGrow.old 40 st1.data))
        (fun a h ↦ by rw [hold] at h; exact h) (fun _ h ↦ h) hk1 hH, ?_, hlv⟩
      rw [ProverAsm.Runtime.X64.FinishGrow.bytesOf_congr (d := m0.dmem) fun i hi ↦ ?_] at hby
      · exact hby
      · refine hso1 _ fun hl ↦ (hW1 _ hl).2 (.inr (.inr ⟨(h.ptr, 40 * h.cap.toNat), ?_, ?_⟩))
        · have hc0 : h.cap ≠ 0 := fun h0 ↦ by rw [h0] at hi; simp at hi
          simp only [blk, VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
        · unfold InRange
          rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
          exact hi

/-- **`RawVec<isa::RHint>::grow_one` meets its contract**, given the pin's `finish_grow`'s, whose stack is
`48` bytes less. -/
theorem grow_spec (hp : Placed code k) (hfg : FgSpec pinFgSym rt Sf 40) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor sym 40 8 rt S := by
  intro σ0 h m0 hpre
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) rfl]
  exact Eventually.bind (entry_step hp hfg hS hpre) fun st ⟨g, h'⟩ ↦
    post_step hp (by omega) hpre h'

end

end ProverX64V3Clmul.Shim.Callees.GrowOne.RHint
