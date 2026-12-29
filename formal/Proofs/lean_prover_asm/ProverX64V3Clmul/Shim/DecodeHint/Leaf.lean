module

public import ProverX64V3Clmul.Shim.StartK.DecodeHint
public import ProverX64V3Clmul.Shim.DecodeHint.Exit
public import ProverX64V3Clmul.Shim.DecodeOp.Leaf

/-!
# `decode_hint`: its end, the record's words, the result's bytes

`Done`: the contract's return. `w m0 j`: the record's word `j`; `rec_load`: a load of it at a cut.
`u32_out`, `u64_out`: the result's bytes a leaf's writes give. `err_done`: a `ret` leaf before any
allocation that writes the status `s` is `Done`, given that `decodeHint` fails with `s` consuming
no answer.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq WrIn)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt recWords)
open ProverX64V3Clmul.Shim.StartK (DecodeHintPost)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At digit_eq)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordOf_eq_ofBytes wordOf_lt wordAt_of_byteOf)

set_option Elab.async false

@[expose] public section

/-- The record's word `j` at the entry. -/
abbrev w (m0 : MachineData) (j : Nat) : Nat := fieldOf m0.dmem (reg m0 .rsi) j

theorem recWords_eq (m0 : MachineData) : recWords m0.dmem (reg m0 .rsi) = recOf (w m0) := rfl

theorem w_lt (m0 : MachineData) (j : Nat) : w m0 j < 2 ^ 64 := wordOf_lt _ _

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat}

/-- **`decode_hint`'s end.** -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (names : List String) (arms : List Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DecodeHintPost rt S σ0 names arms m0 st.data

variable {c : Cut2} {ex : List (BitVec 64 × Nat)} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- A byte of the written objects lies in an object. -/
theorem wrIn_mem {wr : List Nat} {a : BitVec 64} (h : WrIn objs wr m0 a) :
    ∃ o ∈ objAddrs objs m0, InRange o.1 o.2 a := by
  obtain ⟨j, -, o, -, ho, hin⟩ := h
  exact ⟨(reg m0 o.1, o.2), List.mem_map.mpr ⟨o, List.mem_of_getElem? ho, rfl⟩, hin⟩

/-- **A byte of a cut's dirty ranges**, those in the frame, `out` and `arm`: on the stack or in an
object. -/
theorem dirty_byte (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hd : c.dirty.all (okq frameSize objs [1, 2]) = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) :
    scratchRet m0 S a ∨ ∃ o ∈ objAddrs objs m0, InRange o.1 o.2 a :=
  (Callees.inLim_out (pre_fpre hpre) hS (env := { c.envAt k g st.data with
    regions := frameRs frameSize objs m0 }) rfl hd (inLim_frame hreg (by decide) hd h)).1.imp_right
    wrIn_mem

/-- **A record's byte at a cut is the entry's**, given that the cut's heap part misses it. -/
theorem rec_kept (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hd : c.dirty.all (okq frameSize objs [1, 2]) = true)
    (hH : ∀ a, H g a → ¬ InRange (reg m0 .rsi) 88 a) {i : Nat} (hi : i < 88) :
    st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) := by
  have hx : (reg m0 .rsi, 88) ∈ ros m0 := List.mem_cons_self ..
  have hent := ros_ent hpre hS hx hi
  refine hA.frame _ fun hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · rcases dirty_byte hpre hS hreg hd hq with h | ⟨o, ho, hin⟩
    · exact ((ros_ok hpre _ hx).2.2 i hi).2.1 h
    · exact ((ros_ok hpre _ hx).2.2 i hi).2.2 o ho hin
  · exact hH _ hq (by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi)
  · exact hent.2 hq
  · have h1 : (m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i)).isSome := hent.1
    unfold Unm at hq
    rw [Option.isNone_iff_eq_none.mp hq] at h1
    cases h1

/-- **A load of the record's word `j` at a cut** is the entry's word. -/
theorem rec_load (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hd : c.dirty.all (okq frameSize objs [1, 2]) = true)
    (hH : ∀ a, H g a → ¬ InRange (reg m0 .rsi) 88 a) {j : Nat} (hj : j < 11) :
    (Sym.load 3 (8 * j) 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 (w m0 j) := by
  show (c.envAt k g st.data).load 3 (8 * j) 8 = _
  have hb : (c.envAt k g st.data).base 3 = reg m0 .rsi := by
    refine Env.base_eq (n := 88) ?_
    rw [hreg]
    rfl
  rw [ProverX64V3Clmul.Shim.Callees.load8, hb]
  unfold w fieldOf
  congr 1
  exact ProverAsm.Runtime.wordOf_congr fun t ht ↦ by
    show st.data.dmem.get? _ = _
    rw [addr_add, rec_kept hpre hS hA hreg hd hH (by omega)]

theorem toNat_rec (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hd : c.dirty.all (okq frameSize objs [1, 2]) = true)
    (hH : ∀ a, H g a → ¬ InRange (reg m0 .rsi) 88 a) {o : Nat} (ho : o % 8 = 0) (ho' : o < 88) :
    ((Sym.load 3 o 8).eval (c.envAt k g st.data)).toNat = w m0 (o / 8) := by
  have := rec_load hpre hS hA hreg hd hH (j := o / 8) (by omega)
  rw [show 8 * (o / 8) = o by omega] at this
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w_lt _ _)]

end

/-! ## The result's bytes -/

theorem byte_find [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 40)) {o : Nat} (ho : o < 40) {v : Sym}
    {t : Nat} (hf : findWrite 1 o S.mem = some (v, t)) :
    d.dmem.get? (b + BitVec.ofNat 64 o) = some (byteOf (v.eval env) t) := by
  rw [hm.mem 1 b 40 hr o ho]
  unfold memByte
  rw [hf]

/-- **A `u32` of the result** from a write of `v` covering it, at `v`'s byte `s`. -/
theorem u32_out [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 40)) {o : Nat} (ho : o + 4 ≤ 40) {v : Sym}
    {s : Nat} (hf : ∀ i < 4, findWrite 1 (o + i) S.mem = some (v, s + i)) :
    u32At d.dmem b o = (v.eval env).toNat / 2 ^ (8 * s) % 2 ^ 32 := by
  unfold u32At
  refine (ProverAsm.Runtime.wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_).2
  rw [addr_add, byte_find hm hr (by omega) (hf i hi)]
  congr 1
  unfold byteOf
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  exact (digit_eq _ _ _ hi).symm

/-- **A `u64` of the result** from an 8-byte write of `v`. -/
theorem u64_out [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 40)) {o : Nat} (ho : o + 8 ≤ 40) {v : Sym}
    (hf : ∀ i < 8, findWrite 1 (o + i) S.mem = some (v, i)) :
    u64At d.dmem b o = (v.eval env).toNat := by
  unfold u64At
  refine (wordAt_of_byteOf fun i hi ↦ ?_).2
  simp only [List.length_map, List.length_range] at hi
  rw [addr_add, byte_find hm hr (by omega) (hf i hi)]
  simp

/-- **The error status** `0x1_FFFF_FFFF` (`movabsq $8589934591, (%rbx)`): the tag all ones and
`BAD_INPUT`. -/
theorem bad_out [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 40))
    (hf : ∀ i < 8, findWrite 1 i S.mem = some (.lit 8589934591, i)) :
    StatusRHintAt d.dmem b (.error ProverAsm.Model.Shim.badInput) := by
  refine ⟨?_, ?_⟩
  · rw [u32_out hm hr (o := 0) (s := 0) (by decide) fun i hi ↦ by
      simp only [Nat.zero_add]; exact hf i (by omega)]
    simp only [Sym.eval]
    rfl
  · rw [u32_out hm hr (o := 4) (s := 4) (by decide) fun i hi ↦ hf (4 + i) (by omega)]
    simp only [Sym.eval, ProverAsm.Model.Shim.badInput]
    rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat} {c : Cut2} {ex : List (BitVec 64 × Nat)}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **An error leaf before any allocation**: a `ret` leaf whose writes lie in the frame and `out`,
the runtime still at `σ0`, the status `s` at `out`, `decodeHint` failing with `s` on no answer. -/
theorem err_done (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex) {S' : SState}
    {lim : List (Nat × Nat × Nat)}
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all (okq frameSize objs [1]) = true)
    (hL' : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (hdf : st.data.df = false) (hrt : RtH rt σ0 m0 σ0 st.data) {s : Nat}
    (hout : StatusRHintAt st'.data.dmem (reg m0 .rdi) (.error s))
    (hdec : ProverAsm.Model.Shim.Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms)
      [] (.error s)) :
    Done rt S σ0 names arms m0 st' := by
  obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1]) (by decide) hA hreg hm hpc hok
    hL hL' hdf hrt
  have hng : NoGift σ0 σ0 m0 := fun a ha ↦ by
    rcases hrt.1.2.2.2 a ha with h | h | ⟨_, hr, _⟩
    · exact .inl h
    · exact .inr h
    · cases hr
  have hpost' : RtPost rt S σ0 σ0 (fun p ↦ InRange (reg m0 .rdi) 40 p ∨ InRange (reg m0 .r8) 16 p)
      m0 st'.data := ProverAsm.Runtime.X64.FinishGrow.rtpost_mono hpost fun a h ↦ by
    rcases h with h | h
    · exact .inl (Callees.wrIn_one.mp h)
    · exact h.elim
  exact ⟨h1, h2, hdf', σ0, hpost', hng, hrt'.2, [], Except.error s, hdec, hout, rfl⟩

end

end

end ProverX64V3Clmul.Shim.DecodeHint
