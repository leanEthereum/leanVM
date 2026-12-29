module

public import ProverX64V3Clmul.Shim.DecodeHint.Leaf
public import ProverAsm.Runtime.X64.OutFrame
public import ProverX64V3Clmul.Shim.DecodeHint.Hint
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# `decode_hint`: read-only bytes, relative jumps, the tail call of `free`

`HU m0`: the heap part of `decode_hint`'s cuts past an allocation, the bytes that were not data
memory at the entry (a callee's new block). `ros_kept`: a read-only region's bytes at a cut are the
entry's. `relJt_jump`: a jump through a relative jump table (`.LJTI18_0`, `.LJTI18_1`) lands on the
entry's label. `tail_post`: a tail-call leaf's `RtPost` over `out`; `free_done`: the tail call of
`free` on a block the function allocated and the status at `out` an error is `Done`.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq WrIn inLim_ent
  inLim_out inLim_not_got stack_ok)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverX64V3Clmul.Shim.StartK (DecodeHintPost)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept rtpost_mono)
open ProverAsm.Commit.X64.Finish (tailOk)

set_option Elab.async false

@[expose] public section

/-- The heap part of a cut past an allocation: the bytes that were not data memory at the
entry. -/
abbrev HU (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a ↦ Unm m0 a

end

public section

/-! ## `RtPost` -/

/-- **Two runtime calls in a row**, the second's gift in the first's, the entry's runtime memory or
not data memory at the entry (a gift of the function's allocations), and so is what it releases (`Gr`). -/
theorem rtPost_trans [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ1 σ2 : RtState}
    {G G' Gr : BitVec 64 → Prop} {m0 m1 m2 : MachineData} (h1 : RtPost rt S σ0 σ1 G m0 m1)
    (h2 : RtPostGive rt S' σ1 σ2 G' Gr m1 m2) (hrsp : rspOf m1 = rspOf m0) (hS : S' ≤ S)
    (hG : ∀ a, G' a → G a ∨ σ0.own a ∨ (m0.dmem.get? a).isNone) (hS0 : S ≤ (rspOf m0).toNat)
    (hng : ∀ a, σ1.own a → σ0.own a ∨ (m0.dmem.get? a).isNone)
    (hGr : ∀ a, Gr a → σ0.own a ∨ (m0.dmem.get? a).isNone) :
    RtPost rt S σ0 σ2 G m0 m2 := by
  have hunm : ∀ a, (m1.dmem.get? a).isNone → σ0.own a ∨ (m0.dmem.get? a).isNone := fun a h => h1.keep.isNoneRt h
  have hscr : ∀ a, scratch m1 S' a → scratch m0 S a := fun a h => by
    unfold scratch at h ⊢
    rw [hrsp] at h
    rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; have := (rspOf m0).isLt; omega),
      toNat_sub_ofNat (by omega)] at h ⊢
    omega
  have hown : ∀ a, σ1.own a → σ0.own a ∨ (m0.dmem.get? a).isNone ∨ G a := h1.2.2.2.2.1
  have hsv : ∀ p, ¬(σ0.own p ∨ False) → (m0.dmem.get? p).isSome → (m2.dmem.get? p).isSome := fun p hp hm =>
    h2.1.2 p (fun h => ((h.elim (hng p) (hGr p)).elim (fun h => hp (.inl h)) fun h => by
      rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm)) (h1.1.2 p hp hm)
  refine ⟨⟨fun r hr => (h2.1.1 r hr).trans (h1.1.1 r hr), hsv⟩, h2.2.1, h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1 |>.mono fun a h => ?_, fun a ha => ?_, h2.2.2.2.2.2.1,
    h2.threads.1.trans h1.threads.1, h2.threads.2.trans h1.threads.2⟩
  · rcases h with (h | h | h | h) | (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact (hown a h).elim .inl fun h => h.elim (fun h => .inr (.inr (.inr h)))
        fun h => .inr (.inr (.inl h))
    · exact .inr (.inl (hscr a h))
    · rcases hG a h with h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · exact (hunm a h).imp_right fun h => .inr (.inr h)
  · rcases h2.2.2.2.2.1 a ha with h | h | h
    · exact hown a h
    · exact (hunm a h).imp_right .inl
    · rcases hG a h with h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)

/-- `RtPost` without the gift of bytes that were not data memory. -/
theorem rtPost_unm [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' (fun a ↦ G a ∨ (m.dmem.get? a).isNone) m m') :
    RtPost rt S σ σ' G m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono fun a h ↦ by
      rcases h with h | h | (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inr h)),
    fun a ha ↦ by
      rcases h.2.2.2.2.1 a ha with h | h | (h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inr (.inl h),
    h.2.2.2.2.2⟩

/-! ## Relative jump tables -/

/-- A 4-byte load is the word `wordOf` reads. -/
theorem load4 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 4 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 4) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- **A jump through a relative jump table** at `tab` (region `r`), its entry `j` (`x`) read from
bytes the table's at the entry: the target is entry `j`'s label. -/
theorem relJt_jump [Kraken.Labels] {env : Env} {r : Nat} {tab : Label} {ts : List Label}
    {d0 : DataMem} (hjt : RelJtAt d0 tab ts) {j : Nat} (hj : j < ts.length) (hj32 : j < 2 ^ 32)
    (hb : env.base r = (Kraken.label! tab).toBitVec)
    (hkeep : ∀ i < 4, env.mem0.get? ((Kraken.label! tab).toBitVec + BitVec.ofNat 64 (4 * j) +
      BitVec.ofNat 64 i) = d0.get? ((Kraken.label! tab).toBitVec + BitVec.ofNat 64 (4 * j) +
      BitVec.ofNat 64 i))
    {x : Sym} (hx : (x.eval env).toNat = j) :
    Int64.ofBitVec ((Sym.bin .add .W64 (.label tab) (.un (.sext .W32) .W64
      (.loadx r 0 (.bin .mul .W64 x (.lit 4)) 4))).eval env) = Kraken.label! (ts.getD j "") := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  obtain ⟨-, -, hent⟩ := hjt
  obtain ⟨v, hbytes, hv⟩ := hent j hj
  have h4j : j * 4 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj32 (by decide)) (by decide)
  have hidx : ((Sym.bin .mul .W64 x (.lit 4)).eval env).toNat = 4 * j := by
    show (BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 4)).toNat = _
    rw [Nat.mul_comm 4 j]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, hx,
      Nat.mod_eq_of_lt (show (4 : Nat) < 2 ^ 64 by decide), Nat.mod_eq_of_lt h4j]
  have hword : wordOf env.mem0 ((Kraken.label! tab).toBitVec + BitVec.ofNat 64 (4 * j)) 4 =
      v.toNat := by
    have hw := wordAt_of_digits (d := d0) (a := (Kraken.label! tab).toBitVec + BitVec.ofNat 64 (4 * j))
      (n := 4) (v := v.toNat) (by simpa using v.isLt) fun i hi ↦
        (hbytes i (by simpa using hi)).trans (by
          simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
          apply UInt8.toNat.inj
          simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
          omega)
    rw [← hw.2]
    exact wordOf_congr fun i hi ↦ hkeep i hi
  have hload : (Sym.loadx r 0 (.bin .mul .W64 x (.lit 4)) 4).eval env = BitVec.ofNat 64 v.toNat := by
    show env.load r (0 + _) 4 = _
    rw [hidx, load4, hb, Nat.zero_add]
    exact congrArg _ hword
  show Int64.ofBitVec (BinOp.apply .add .W64 (Kraken.Labels.label! tab).toBitVec
    (UnOp.apply (.sext .W32) .W64 _)) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : ((BitVec.ofNat 64 v.toNat).setWidth 32).signExtend 64 = v.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  show Int64.ofBitVec ((Kraken.label! tab).toBitVec + v.signExtend 64) = _
  rw [hv]
  rfl

/-! ## Read-only bytes -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat} {c : Cut2} {ex : List (BitVec 64 × Nat)}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A read-only region's byte at a cut is the entry's**, the cut's heap part not data memory at
the entry. -/
theorem ros_kept (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hd : c.dirty.all (okq frameSize objs [1, 2]) = true)
    (hH : ∀ a, H g a → Unm m0 a) {x : BitVec 64 × Nat} (hx : x ∈ ros m0) {i : Nat} (hi : i < x.2) :
    st.data.dmem.get? (x.1 + BitVec.ofNat 64 i) = m0.dmem.get? (x.1 + BitVec.ofNat 64 i) := by
  have hent := ros_ent hpre hS hx hi
  have hunm : ¬ Unm m0 (x.1 + BitVec.ofNat 64 i) := fun hq ↦ by
    have h1 : (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome := hent.1
    unfold Unm at hq
    rw [Option.isNone_iff_eq_none.mp hq] at h1
    cases h1
  refine hA.frame _ fun hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · rcases dirty_byte hpre hS hreg hd hq with h | ⟨o, ho, hin⟩
    · exact ((ros_ok hpre _ hx).2.2 i hi).2.1 h
    · exact ((ros_ok hpre _ hx).2.2 i hi).2.2 o ho hin
  · exact hunm (hH _ hq)
  · exact hent.2 hq
  · exact hunm hq

/-! ## Off `out` -/

/-- `out`'s bytes are the function's. -/
theorem out_ent (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {a : BitVec 64}
    (h : (reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 40) :
    Ent σ0 S frameSize m0 [] a := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
  exact (regs8_ent hpre hS (reg m0 .rdi, 40) (by simp [regs8, frameRs, objAddrs])).2 i hi

/-- A block a call handed out is apart from `out`. -/
theorem blk_off_out (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {σ1 : RtState}
    {d : MachineData} {b : BitVec 64 × Nat} (hb : Handed S σ0 σ1 (fun _ ↦ False) m0 d b.1 b.2)
    {i : Nat} (hi : i < b.2) {n : Nat} (hn : n ≤ 40) :
    ¬ ((reg m0 .rdi).toNat ≤ (b.1 + BitVec.ofNat 64 i).toNat ∧
      (b.1 + BitVec.ofNat 64 i).toNat < (reg m0 .rdi).toNat + n) := fun h ↦ by
  have he := out_ent hpre hS ⟨h.1, by omega⟩
  rcases (hb.2.2 i hi).1 with h1 | h1 | h1
  · exact he.2 (.inl h1)
  · have := he.1
    rw [Option.isNone_iff_eq_none.mp h1] at this
    cases this
  · exact h1

/-- `arm`'s bytes are apart from `out`. -/
theorem arm_off_out (hpre : DecodeHintPre rt S σ0 names arms m0) {i : Nat} (hi : i < 16) :
    ¬ ((reg m0 .rdi).toNat ≤ (reg m0 .r8 + BitVec.ofNat 64 i).toNat ∧
      (reg m0 .r8 + BitVec.ofNat 64 i).toNat < (reg m0 .rdi).toNat + 40) := fun h ↦ by
  have hob := hpre.1.2.2.1 (reg m0 .r8, 16) (by simp [objAddrs])
  have hap : Apart (reg m0 .rdi) 40 (reg m0 .r8) 16 := by
    have := hpre.1.2.2.2
    simp only [objAddrs, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq] at this
    exact this.1
  have hnw : (reg m0 .r8).toNat + 16 ≤ 2 ^ 64 := hob.2.1
  unfold Apart at hap
  rw [toNat_add_ofNat _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hnw)] at h
  omega


/-- `out`'s bytes are off the stack, the return address included. -/
theorem out_not_scr (hpre : DecodeHintPre rt S σ0 names arms m0) {a : BitVec 64}
    (h : InRange (reg m0 .rdi) 40 a) : ¬ scratchRet m0 S a := fun hs ↦ by
  obtain ⟨-, hnw, hap, -⟩ := hpre.1.2.2.1 (reg m0 .rdi, 40) (by simp [objAddrs])
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [inRange_nat hnw] at h
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  rw [rsp_sub hS0] at hap
  omega

omit [Host] in
/-- An error status in memory that agrees on its 8 bytes. -/
theorem status_congr {d d' : DataMem} {o : BitVec 64} {s : Nat}
    (h : StatusRHintAt d o (.error s)) (he : Agree d d' o 8) : StatusRHintAt d' o (.error s) :=
  ⟨(he.u32 (k := 0) (by decide)).trans h.1, (he.u32 (k := 4) (by decide)).trans h.2⟩

/-! ## A tail call -/

variable {Sy : SState} {lim : List (Nat × Nat × Nat)}

/-! ## A leaf's memory -/

/-- The cut's heap part misses the record. -/
theorem hu_rec (hH : ∀ a, H g a → Unm m0 a) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) : ∀ a, H g a → ¬ InRange (reg m0 .rsi) 88 a := fun a ha hin ↦ by
  have hx : (reg m0 .rsi, 88) ∈ ros m0 := List.mem_cons_self ..
  obtain ⟨hnw, -, -⟩ := ros_ok hpre _ hx
  obtain ⟨i, hi, rfl⟩ := Callees.inRange_exists' hnw hin
  have := (ros_ent hpre hS hx hi).1
  have hu := hH _ ha
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **A byte a leaf keeps**: one off the stack and off `out`, the leaf's writes in the frame and
`out`. -/
theorem leaf_keep (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hwl : writesWithin Sy lim = true)
    (hL : lim.all (okq frameSize objs [1]) = true) {a : BitVec 64} (hs : ¬ scratchRet m0 S a)
    (ho : ¬ ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 40)) :
    st'.data.dmem.get? a = st.data.dmem.get? a := by
  have hpf := pre_fpre hpre
  have he' : ({ c.envAt k g st.data with regions := frameRs frameSize objs m0 } : Env).regions =
      frameRs frameSize objs m0 := rfl
  refine hm.sameOutside_within hA.wf hwl a fun h ↦ ?_
  rcases (inLim_out hpf hS he' hL (inLim_frame hreg (by decide) hL h)).1 with h | h
  · exact hs h
  · obtain ⟨-, hnw, -⟩ := hpf.2.2.1 (reg m0 .rdi, 40) (by simp [objAddrs])
    exact ho ((inRange_nat hnw).mp (Callees.wrIn_one.mp h))

/-- **The runtime and the hole across a leaf** whose writes lie in the frame and the objects
`wr`. -/
theorem leaf_rtW (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hwl : writesWithin Sy lim = true)
    {wr : List Nat} (hwr : ∀ j ∈ wr, j < 3) (hL : lim.all (okq frameSize objs wr) = true)
    {σ1 : RtState} (hrt : RtH rt σ0 m0 σ1 st.data) : RtH rt σ0 m0 σ1 st'.data := by
  have hpf := pre_fpre hpre
  have he' : ({ c.envAt k g st.data with regions := frameRs frameSize objs m0 } : Env).regions =
      frameRs frameSize objs m0 := rfl
  exact ⟨hrt.1.frame (hm.sameOutside_within hA.wf hwl) (hm.kept_ro hA.wf)
    (fun a h => inLim_ent hpf (Callees.oldOk_nil S objs m0) hS he' hL (inLim_frame hreg hwr hL h))
    (fun l hl i hi h ↦ inLim_not_got hpf hS he' hL l hl i hi (inLim_frame hreg hwr hL h)),
    Callees.hole_match hrt.2 hA.wf rfl hm⟩

/-- **The runtime and the hole across a leaf** whose writes lie in the frame and `out`. -/
theorem leaf_rt (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hwl : writesWithin Sy lim = true)
    (hL : lim.all (okq frameSize objs [1]) = true) {σ1 : RtState}
    (hrt : RtH rt σ0 m0 σ1 st.data) : RtH rt σ0 m0 σ1 st'.data :=
  leaf_rtW hpre hS hA hreg hm hwl (by decide) hL hrt

/-- A leaf that writes nothing keeps every byte. -/
theorem same_nil (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hwl : writesWithin Sy [] = true) (a : BitVec 64) :
    st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hwl a fun ⟨_, hq, _⟩ ↦ by cases hq

omit [Host] in
/-- **A byte of `out` or `arm`**, the objects `wr` written. -/
theorem wrIn12 {wr : List Nat} (hwr : ∀ j ∈ wr, j = 1 ∨ j = 2) {a : BitVec 64}
    (h : WrIn objs wr m0 a) : InRange (reg m0 .rdi) 40 a ∨ InRange (reg m0 .r8) 16 a := by
  obtain ⟨j, hj, o, -, ho, hin⟩ := h
  rcases hwr j hj with rfl | rfl
  · obtain rfl : o = (.rdi, 40) := by simpa using ho.symm
    exact .inl hin
  · obtain rfl : o = (.r8, 16) := by simpa using ho.symm
    exact .inr hin

/-- `exit8`'s `RtPost` over `out` and `arm`, the heap part not data memory at the entry. -/
theorem post_of {σ1 : RtState} {d : MachineData} {wr : List Nat} (hH : ∀ a, H g a → Unm m0 a)
    (h : RtPost rt S σ0 σ1 (fun a ↦ WrIn objs wr m0 a ∨ H g a) m0 d)
    (hwr : ∀ j ∈ wr, j = 1 ∨ j = 2 := by decide) :
    RtPost rt S σ0 σ1 (fun p ↦ InRange (reg m0 .rdi) 40 p ∨ InRange (reg m0 .r8) 16 p) m0 d :=
  rtPost_unm (rtpost_mono h fun a h ↦ h.elim (fun h ↦ .inl (wrIn12 hwr h)) fun h ↦ .inr (hH a h))

/-- **A tail-call leaf**: RSP and the return address the entry's, the runtime at `σ1`, `RtPost`
over `out` and `arm`. -/
theorem tail_post (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own)) (hH : ∀ a, H g a → Unm m0 a)
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hok : tailOk frameSize c.toCut Sy lim = true)
    (hL : (c.dirty ++ lim).all (okq frameSize objs [1, 2]) = true)
    (hL' : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    {σ1 : RtState} (hrt : RtH rt σ0 m0 σ1 st.data) :
    rspOf st'.data = rspOf m0 ∧ retOf st'.data = retOf m0 ∧ RtH rt σ0 m0 σ1 st'.data ∧
      RtPost rt S σ0 σ1 (fun p ↦ InRange (reg m0 .rdi) 40 p ∨ InRange (reg m0 .r8) 16 p) m0
        st'.data := by
  have hpf := pre_fpre hpre
  have hold := Callees.oldOk_nil S objs m0
  obtain ⟨e1, e2, e3, e4⟩ := ProverAsm.Commit.X64.Finish.At2.tail_rt hA hm hok
  have hwl : writesWithin Sy lim = true := by
    simp only [tailOk, Bool.and_eq_true] at hok
    exact hok.1.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all (okq frameSize objs [1, 2]) = true := by
    rw [List.all_eq_true] at hL ⊢
    exact fun q hq => hL q (List.mem_append_right _ hq)
  have he' : ({ c.envAt k g st.data with regions := frameRs frameSize objs m0 } : Env).regions =
      frameRs frameSize objs m0 := rfl
  have hrt' := hrt.1.frame hso (hm.kept_ro hA.wf)
    (fun a h => inLim_ent hpf hold hS he' hlimq (inLim_frame hreg (by decide) hlimq h))
    (fun l hl i hi h ↦ inLim_not_got hpf hS he' hlimq l hl i hi
      (inLim_frame hreg (by decide) hlimq h))
  have hS0 := hpf.2.1.1.1
  refine ⟨e1, e2, ⟨hrt', Callees.hole_match hrt.2 hA.wf rfl hm⟩, ⟨rtPost_saved e3 fun _ h => h, hrt'.1, hrt'.2.1,
    e4.mono fun a h => ?_, fun a ha => ?_, hrt'.2.2.1⟩⟩
  · rcases h with h | h | h | h
    · rcases (inLim_out hpf hS he' hL (inLim_frame hreg (by decide) hL h)).2 hL' with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (wrIn12 (by decide) h)))
    · exact .inr (.inr (.inr (hH a h)))
    · rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
      · cases h with | intro r hr => cases hr.1
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · cases h with | intro r hr => cases hr.1

/-- **The tail call of `free`** on the live block `(p, n)` the function allocated (`Handed`, the
last live), the status at `out` the error `s` and `decodeHint` failing with `s`: `Done`. -/
theorem free_done (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {Sf : Nat}
    (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own)) (hH : ∀ a, H g a → Unm m0 a)
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hok : tailOk frameSize c.toCut Sy lim = true)
    (hL : (c.dirty ++ lim).all (okq frameSize objs [1, 2]) = true)
    (hL' : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (hpc : st'.pc = Kraken.Labels.label! "free") (hdf : st'.data.df = false)
    {σ1 : RtState} (hrt : RtH rt σ0 m0 σ1 st.data) (hng : NoGift σ0 σ1 m0)
    {p : BitVec 64} {n : Nat} (hrdi : reg st'.data .rdi = p) (hp0 : p ≠ 0)
    (hlive : σ1.live = (p, n) :: σ0.live) (hh : Handed S σ0 σ1 (fun _ ↦ False) m0 st.data p n)
    {s : Nat} (hout : StatusRHintAt st'.data.dmem (reg m0 .rdi) (.error s)) {orc : List Bool}
    (hdec : ProverAsm.Model.Shim.Consumes
      (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) orc (.error s)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st' := by
  have hpf := pre_fpre hpre
  obtain ⟨hrsp, hret, hrt', hpost⟩ := tail_post hpre hS hA hH hreg hm hok hL hL' hrt
  have hrt0 := hpf.2.1
  obtain ⟨hS0, hS1, -⟩ := hrt0.1
  have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hpost.keep
  have hsr : ∀ a, scratchRet st'.data Sf a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hrsp] at ha
    rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at ha
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  have hscr_own : ∀ a, scratchRet m0 S a → ¬ σ1.own a := fun a ha ho ↦ by
    rcases hrt'.1.2.2.2 a ho with h | h | ⟨_, hr, _⟩
    · exact hrt0.2.2.2.1 a ha h
    · unfold scratchRet at ha
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at ha
      have := (stack_ok hpf (a := a) (by omega) (by omega)).1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · cases hr
  have hPc : RtPre rt Sf σ1 st'.data := by
    refine ⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi => ?_⟩, hrt'.1.1, hrt'.1.2.1,
      fun a ha => hscr_own a (hsr a ha), hrt'.1.2.2.1.1,
      fun l hl i hi ha => hrt0.2.2.2.2.2 l hl i hi (hsr _ ha)⟩
    have := hk.getRt (hrt0.2.2.2.1 _ (ProverAsm.Runtime.X64.OutFrame.scratchRet_of_lt (i := S - Sf + i) (by omega) (by omega))) (hrt0.1.2.2 (S - Sf + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - Sf + i) =
        rspOf st'.data - BitVec.ofNat 64 Sf + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hrsp, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
      omega
    rwa [he] at this
  have hkst : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hmapP : Mapped st'.data.dmem p n := fun i hi ↦ hkst _ (hh.1 i hi)
  obtain ⟨d, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine Eventually.mono (hfree σ1 n d ⟨⟨hPc, .inr ⟨by rw [hrdi, hlive]; exact List.mem_cons_self ..,
    by rw [hrdi]; exact hmapP, by rw [hrdi]; exact hh.2.1,
    fun i hi hs ↦ (hh.2.2 i hi).2.2 (hsr _ (by rwa [hrdi] at hs))⟩⟩, hdf⟩) fun st2 h => ?_
  obtain ⟨hpc2, hrsp2, ⟨σ2, hal, hhole⟩, hdf2⟩ := h
  rw [hrdi] at hal
  obtain ⟨hpost2, hlive2⟩ : RtPostFree rt Sf σ1 σ2 (InRange p n) d st2.data ∧
      σ2.live = σ1.live.erase (p, n) := by
    rcases hal with ⟨h0, -⟩ | ⟨-, hp1, hl1⟩
    · exact absurd h0 hp0
    · exact ⟨hp1, hl1⟩
  have hblk : ∀ a, InRange p n a → σ0.own a ∨ (m0.dmem.get? a).isNone := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := Callees.inRange_exists' hh.2.1 ha
    rcases (hh.2.2 i hi).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have hpost' := rtPost_trans hpost hpost2 hrsp hSf (fun a h ↦ .inr (hblk a h)) hS0
    (fun a h ↦ hng a h) hblk
  refine ⟨hpc2.trans hret, by rw [hrsp2, hrsp], hdf2, σ2,
    hpost', fun a ha ↦ ?_, hrt'.2.trans hhole, orc, .error s, hdec, ?_, ?_⟩
  · rcases hpost2.2.2.2.2.1 a ha with h | h | h
    · exact hng a h
    · exact hk.isNoneRt h
    · exact hblk a h
  · -- `out`'s bytes: none of the runtime's, the scratch stack's or the block's
    refine status_congr hout fun i hi ↦ hpost2.2.2.2.1 _ fun h ↦ ?_
    have hin : InRange (reg m0 .rdi) 40 (reg m0 .rdi + BitVec.ofNat 64 i) := by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hb : (reg m0 .rdi).toNat ≤ (reg m0 .rdi + BitVec.ofNat 64 i).toNat ∧
        (reg m0 .rdi + BitVec.ofNat 64 i).toNat < (reg m0 .rdi).toNat + 40 := by
      obtain ⟨-, hnw, -⟩ := hpf.2.2.1 (reg m0 .rdi, 40) (by simp [objAddrs])
      unfold NoWrap at hnw
      dsimp only at hnw
      rw [toNat_add_ofNat _ _ (by omega)]
      constructor <;> omega
    have he := out_ent hpre hS hb
    rcases h with h | h | h | h
    · rcases hrt'.1.2.2.2 _ h with h | h | ⟨_, hr, _⟩
      · exact he.2 (.inl h)
      · have := he.1
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · cases hr
    · refine out_not_scr hpre hin (hsr _ ?_)
      unfold scratch InRange at h
      unfold scratchRet InRange
      dsimp only at h ⊢
      omega
    · obtain ⟨j, hj, hj'⟩ := Callees.inRange_exists' hh.2.1 h
      rw [hj'] at hb
      exact blk_off_out hpre hS (b := (p, n)) hh hj (n := 40) (le_refl _) hb
    · have := hkst _ (hA.kept.getRt (fun ho ↦ he.2 (.inl ho)) he.1)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · rw [hlive2, hlive, List.erase_cons_head]

end

end

end ProverX64V3Clmul.Shim.DecodeHint
