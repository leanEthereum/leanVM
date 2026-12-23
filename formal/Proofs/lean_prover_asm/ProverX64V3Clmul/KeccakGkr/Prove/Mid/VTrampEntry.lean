module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampCtx

/-!
# `AtInstance::value`'s trampoline: the regions and the entry (x86-64)

- `regions_rs10`: a cut over `rs10` with the claim's ghosts has the regions `Cx.regs10`;
- `regs10_get`: each region is the frame, the accumulator, `WORKER_ID`'s cell or bytes the job
  reads;
- `regs10_out`, `regs10_wf`: the regions are apart from the outer memory, data memory, do not wrap
  around and are apart from each other unless both are read-only;
- `at_entry`: **the claim's entry state is at the entry cut**.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- No heap in the cuts' frames. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The accumulator's ghosts as at the entry: its tag word and qwords. -/
def VA (x : Cx) (g : Nat → BitVec 64) : Prop := ∀ j ∈ [42, 46, 35, 36, 37, 38, 39], g j = x.gE j

/-- Before `__tls_get_addr`: the kept ghosts and the accumulator's, the direction flag, memory
changed only in the frame. -/
def PE (x : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  VG x g ∧ VA x g ∧ d.df = false ∧ SameOutside x.m0.dmem d.dmem x.Fr

end

public section

variable [Host]

namespace Cx

variable {x : Cx}

omit [Host] in
theorem vG_gE : VG x x.gE := fun _ _ _ _ ↦ rfl

omit [Host] in
theorem gE_low {j : Nat} (hj : j < 18) : x.gE j = fixedG x.m0 80 j := by
  simp only [gE, hj, ↓reduceIte]

omit [Host] in
theorem fixed_gE : Fixed x.m0 80 x.gE :=
  ⟨fun r ↦ (gE_low (by cases r <;> decide)).trans (fixedG_reg x.m0 80 r),
    (gE_low (by decide)).trans (by simp [fixedG]),
    by rw [gE_low (by decide)]; simp [fixedG]⟩

variable (hx : x.Ok)
include hx

theorem S88 : 88 ≤ x.S := by have := hx.hS; omega

theorem fb_toNat : x.fb.toNat = (rspOf x.m0).toNat - 80 := by
  have h1 := hx.st.1
  have := S88 hx
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem fb_add_toNat {i : Nat} (hi : i < 88) :
    (x.fb + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 80 + i := by
  have h2 := hx.st.2.1
  have := S88 hx
  have h1 := hx.st.1
  rw [BitVec.toNat_add, fb_toNat hx, BitVec.toNat_ofNat]
  omega

/-- A byte of the frame or the return address is on the claim's stack. -/
theorem frame_scratch {i : Nat} (hi : i < 88) : scratchRet x.m0 x.S (x.fb + BitVec.ofNat 64 i) := by
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have := S88 hx
  unfold scratchRet InRange
  rw [BitVec.toNat_sub, fb_add_toNat hx hi, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte of the frame is no outer memory. -/
theorem frame_notOut {i : Nat} (hi : i < 88) : ¬ x.Out (x.fb + BitVec.ofNat 64 i) := by
  rintro (h | h)
  · exact (hx.off _ (.inr (frame_scratch hx hi))).1 h
  · have h1 := hx.st.1
    have h2 := hx.st.2.1
    have := S88 hx
    unfold InRange at h
    rw [BitVec.toNat_sub, fb_add_toNat hx hi, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
    omega

/-- A byte of the job's is no outer memory. -/
theorem job_notOut {p : BitVec 64} (hp : VJc x.E x.M x.cell p) : ¬ x.Out p := by
  rintro (h | h)
  · exact (hx.off p (.inl hp)).1 h
  · refine hx.J p ?_ hp
    unfold scratchRet InRange at *
    omega

theorem worker_lt : x.c.worker < x.M.T := hx.claim.2.2

theorem slots_noWrap : x.E.slots.toNat + 128 * x.M.T ≤ 2 ^ 64 :=
  hx.inv.noWrap.2.2.2.2.2.2.2.2.2.2

theorem slot_toNat : x.slot.toNat = x.E.slots.toNat + 128 * x.c.worker := by
  have := slots_noWrap hx
  have := worker_lt hx
  show (x.E.slots + BitVec.ofNat 64 (128 * x.c.worker)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A byte of the accumulator is in the accumulators' buffer. -/
theorem slot_buf {p : BitVec 64} (hp : InRange x.slot 56 p) : InRange x.E.slots (128 * x.M.T) p :=
  slotByte_inRange (slots_noWrap hx) (worker_lt hx) hp

theorem slot_J {p : BitVec 64} (hp : InRange x.slot 56 p) : VJc x.E x.M x.cell p :=
  .inl (.inr (slot_buf hx hp))

omit hx in
/-- **The regions**: the frame, the accumulator, `WORKER_ID`'s cell, or bytes the job reads. -/
theorem regs10_get {r : Nat} {b : BitVec 64} {n : Nat} (h : x.regs10[r]? = some (b, n)) :
    (r = 0 ∧ b = x.fb ∧ n = 88) ∨ (r = 9 ∧ b = x.slot ∧ n = 56) ∨ (r = 8 ∧ b = x.cell ∧ n = 8) ∨
      (r ≠ 0 ∧ r ≠ 8 ∧ r ≠ 9 ∧ 0 < n ∧ ∀ i < n, VRd x.E x.M (b + BitVec.ofNat 64 i)) := by
  match r, h with
  | 0, h => cases h; exact .inl ⟨rfl, rfl, rfl⟩
  | 1, h => cases h; exact .inr (.inr (.inr ⟨by decide, by decide, by decide, by decide,
      fun i hi ↦ .inl (inRange_of_lt _ hi)⟩))
  | 2, h => cases h; exact .inr (.inr (.inr ⟨by decide, by decide, by decide, by decide,
      fun i hi ↦ .inr (.inl (inRange_of_lt _ hi))⟩))
  | 3, h => cases h; exact .inr (.inr (.inr ⟨by decide, by decide, by decide, by decide,
      fun i hi ↦ .inr (.inr (.inl (inRange_of_lt _ hi)))⟩))
  | 4, h => cases h; exact .inr (.inr (.inr ⟨by decide, by decide, by decide, by decide,
      fun i hi ↦ .inr (.inr (.inr (.inl (inRange_of_lt _ hi))))⟩))
  | 5, h => cases h; exact .inr (.inr (.inr ⟨by decide, by decide, by decide, by decide,
      fun i hi ↦ .inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))⟩))
  | 6, h => cases h; exact .inr (.inr (.inr ⟨by decide, by decide, by decide, by decide,
      fun i hi ↦ .inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))⟩))
  | 7, h => cases h; exact .inr (.inr (.inr ⟨by decide, by decide, by decide, by decide,
      fun i hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))))⟩))
  | 8, h => cases h; exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  | 9, h => cases h; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  | _ + 10, h => simp [regs10] at h

/-- A byte of a region but the frame is the job's. -/
theorem regs10_J {r : Nat} {b : BitVec 64} {n : Nat} (h : x.regs10[r]? = some (b, n)) (hr : r ≠ 0)
    {i : Nat} (hi : i < n) : VJc x.E x.M x.cell (b + BitVec.ofNat 64 i) := by
  rcases regs10_get h with ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, -, -, hR⟩
  · exact absurd rfl hr
  · exact slot_J hx (inRange_of_lt _ hi)
  · exact .inr (inRange_of_lt _ hi)
  · exact .inl (.inl (hR i hi))

/-- **The regions are no outer memory.** -/
theorem regs10_out {r : Nat} {b : BitVec 64} {n : Nat} (h : x.regs10[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬ x.Out (b + BitVec.ofNat 64 i) := by
  by_cases hr : r = 0
  · subst hr; cases h; exact frame_notOut hx hi
  · exact job_notOut hx (regs10_J hx h hr hi)

end Cx

omit [Host] in
/-- The accumulator's address, as the code computes it. -/
theorem shl7 (w : Nat) : BitVec.ofNat 64 w <<< 7 = BitVec.ofNat 64 (128 * w) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 7 = BitVec.ofNat 64 128 by decide,
    BitVec.ofNat_mul, BitVec.mul_comm]

omit [Host] in
/-- `n` words from `a` are `8 n` bytes of data memory. -/
theorem mapped_of_words {d : DataMem} {a : BitVec 64} {n : Nat} {f : Nat → BitVec 64}
    (h : WordsAt d a n f) : Mapped d a (8 * n) := fun i hi ↦ by
  have := (h (i / 8) (by omega)).1 (i % 8) (by omega)
  rwa [add_add, show 8 * (i / 8) + i % 8 = i by omega] at this

omit [Host] in
/-- Bytes from `o` of a range that is data memory. -/
theorem mapped_from {d : DataMem} {a : BitVec 64} {n o m : Nat} (h : Mapped d a n)
    (hm : o + m ≤ n) : Mapped d (a + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [add_add]; exact h (o + i) (by omega)

namespace Cx

variable {x : Cx} (hx : x.Ok)
include hx

/-- **The regions of a cut over `rs10`** with the claim's ghosts. -/
theorem regions_rs10 {c : Cut2} (hrs : c.rs = rs10) {g : Nat → BitVec 64}
    (hf : Fixed x.m0 80 g) (hv : VG x g) : c.regions g = x.regs10 := by
  have h17 : g 17 = x.fb := by
    show g 17 = rspOf x.m0 - BitVec.ofNat 64 80
    rw [← hf.base, BitVec.add_sub_cancel]
  have h5 : g 5 = x.E.env := (hf.regs .rdi).trans hx.rdi
  simp only [Cut.regions, hrs, rs10, restRs, List.map_cons, List.map_nil, h17, h5,
    hv 18 (by decide) (by decide) (by decide), hv 19 (by decide) (by decide) (by decide),
    hv 20 (by decide) (by decide) (by decide), hv 21 (by decide) (by decide) (by decide),
    hv 22 (by decide) (by decide) (by decide), hv 23 (by decide) (by decide) (by decide),
    hv 24 (by decide) (by decide) (by decide), hv 25 (by decide) (by decide) (by decide)]
  rfl

theorem frame_scratch' {p : BitVec 64} (hp : InRange x.fb 88 p) : scratchRet x.m0 x.S p := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  exact frame_scratch hx hj

/-- The regions are data memory and do not wrap around. -/
theorem regs10_ok : AllOf (fun e : BitVec 64 × Nat ↦ Mapped x.m0.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    x.regs10 := by
  have hi := hx.inv
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, -, -, n11⟩ := hi.noWrap
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have := S88 hx
  have hw := worker_lt hx
  refine ⟨⟨fun i hi' ↦ ?_, ?_⟩, ⟨mapped_of_words hi.env, n1⟩, ⟨mapped_of_words hi.view, n2⟩,
    ⟨hi.run.2, n3⟩, ⟨hi.foldRef.1, n4⟩, ⟨mapped_of_words hi.fold, n5⟩, ⟨hi.chunk.1, n6⟩,
    ⟨hi.ai.2.2, n7⟩, ⟨hx.cw.1, hx.cellNW⟩, ⟨?_, ?_⟩, trivial⟩
  · have := hx.st.2.2 (x.S - 80 + i) (by omega)
    rwa [show rspOf x.m0 - BitVec.ofNat 64 x.S + BitVec.ofNat 64 (x.S - 80 + i) =
      x.fb + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [fb_add_toNat hx (by omega), BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        omega] at this
  · unfold NoWrap; rw [fb_toNat hx]; omega
  · have := mapped_from hi.slotsMapped (o := 128 * x.c.worker) (m := 56) (by omega)
    exact this
  · unfold NoWrap; rw [slot_toNat hx]; unfold NoWrap at n11; omega

/-- **The regions are apart**, unless both are read-only. -/
theorem regs10_apart {r r' : Nat} {b b' : BitVec 64} {n n' : Nat} (hr : r ∉ ro9) (hne : r ≠ r')
    (h : x.regs10[r]? = some (b, n)) (h' : x.regs10[r']? = some (b', n')) : Apart b n b' n' := by
  have hpos : 0 < n' := by
    rcases regs10_get h' with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, h0, -⟩ <;>
      first | decide | exact h0
  -- The frame is apart from every other region: those are the job's, off the stack.
  have hfr : ∀ {r' : Nat} {b' : BitVec 64} {n' : Nat}, r' ≠ 0 → x.regs10[r']? = some (b', n') →
      0 < n' → Apart x.fb 88 b' n' := fun hr' h' hp ↦
    apart_of_bytes (by decide) hp fun i hi hin ↦ hx.J _ (frame_scratch' hx hin) (regs10_J hx h' hr' hi)
  rcases regs10_get h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩ | ⟨h0, h8, h9, -, -⟩
  · exact hfr (Ne.symm hne) h' hpos
  · by_cases h0' : r' = 0
    · subst h0'; cases h'; exact Apart.symm' (hfr (by decide) (rfl : x.regs10[9]? = _) (by decide))
    · refine apart_of_bytes (by decide) hpos fun i hi hin ↦ ?_
      have hbuf := slot_buf hx hin
      rcases regs10_get h' with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, -, -, hR⟩
      · exact h0' rfl
      · exact hne rfl
      · exact hx.cellJ i hi (.inr hbuf)
      · exact hx.inv.slotsApart _ hbuf (hR i hi)
  · exact absurd (by decide) hr
  · exfalso
    have : r < 10 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      simpa [regs10] using this
    exact hr (by simp only [ro9, List.mem_cons, List.not_mem_nil, or_false]; omega)

/-- **An environment over the regions is well formed.** -/
theorem regs10_wf {env : Env} (hreg : env.regions = x.regs10) (hmem : env.mem0 = x.m0.dmem)
    (hro : env.roRegions = ro9) : env.WFRo :=
  Env.wf_of_ro (by rw [hreg, hmem]; exact regs10_ok hx)
    fun r r' b b' n n' hr hne h h' ↦ by
      rw [hreg] at h h'
      rw [hro] at hr
      exact regs10_apart hx hr hne h h'

end Cx

/-! ## The entry -/

namespace Cx

variable {x : Cx} (hx : x.Ok)

omit [Host] in
/-- The entry's ghosts past the fixed ones. -/
theorem gE_vals : x.gE 27 = x.E.slots ∧ x.gE 28 = BitVec.ofNat 64 x.M.T ∧
    x.gE 29 = BitVec.ofNat 64 x.c.worker ∧ x.gE 30 = x.E.eq ∧
    x.gE 31 = BitVec.ofNat 64 x.M.eqLen ∧ x.gE 32 = BitVec.ofNat 64 x.M.chunk ∧
    x.gE 33 = x.E.sums ∧ x.gE 34 = BitVec.ofNat 64 x.M.sumsLen ∧
    x.gE 42 = BitVec.ofNat 64 (slotTag x.m0.dmem x.slot) ∧ x.gE 46 = slotQ x.m0.dmem x.slot 0 ∧
    x.gE 35 = slotQ x.m0.dmem x.slot 1 ∧ x.gE 36 = slotQ x.m0.dmem x.slot 2 ∧
    x.gE 37 = slotQ x.m0.dmem x.slot 3 ∧ x.gE 38 = slotQ x.m0.dmem x.slot 4 ∧
    x.gE 39 = slotQ x.m0.dmem x.slot 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [Host] in
theorem entry_regs : entry.regs = allRegs.map fun r ↦
    (r, if r == .rsp then .ptr 0 80 else if r == .rdi then .ptr 1 0 else .var r.idx) := by
  decide

include hx

omit hx in
/-- The accumulator's address, as the code computes it, is region `9`'s. -/
theorem slotA_eval {env : Env} (hv : VG x env.vars) (h9 : env.regions[9]? = some (x.slot, 56)) :
    VTramp.slotA.eval env = env.base 9 + BitVec.ofInt 64 0 := by
  simp only [VTramp.slotA, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl,
    hv 27 (by decide) (by decide) (by decide), hv 29 (by decide) (by decide) (by decide),
    show x.gE 29 = BitVec.ofNat 64 x.c.worker from rfl, shl7,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq h9]
  rfl

/-- `WORKER_ID`'s address, the module's block plus `@DTPOFF`, is region `8`'s. -/
theorem cellA_eval {env : Env} (h26 : env.vars 26 = x.tb + BitVec.ofNat 64 x.dtp)
    (h8 : env.regions[8]? = some (x.cell, 8)) :
    cellA.eval env = env.base 8 + BitVec.ofInt 64 0 := by
  simp only [cellA, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [h26, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq h8, hx.cellEq]
  rfl

/-- **The claim's entry state is at the entry cut.** -/
theorem at_entry {k : Nat} :
    At2 k x.m0 80 x.Out NoH entry (PE x) x.gE ⟨x.m0, Host.addrOf k⟩ := by
  have hreg : entry.regions x.gE = x.regs10 := regions_rs10 hx rfl fixed_gE vG_gE
  let env := entry.envAt k x.gE x.m0
  have hb : ∀ r, env.base r = ((x.regs10[r]?).map (·.1)).getD 0 := fun r ↦ by
    show ((entry.regions x.gE)[r]?.map (·.1)).getD 0 = _
    rw [hreg]
  have hev : ∀ j, (Sym.var j).eval env = x.gE j := fun _ ↦ rfl
  have hptr : ∀ r, (Sym.ptr r 0).eval env = env.base r := fun r ↦ by
    show env.base r + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hlit : (Sym.lit 1).eval env = 1#64 := rfl
  have hi := hx.inv
  have hsm : Mapped x.m0.dmem x.slot 56 := (regs10_ok hx).2.2.2.2.2.2.2.2.2.1.1
  -- A word of the entry cut, from its value's word in memory.
  have key : ∀ w : Write, w.n = 8 →
      WordAt x.m0.dmem (env.base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval env).toNat →
      ∀ i < w.n, x.m0.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval env) i) := fun w hn h i hi ↦ by
    rw [← add_add]; exact wordAt_byteOf h (hn ▸ hi)
  refine
    { pc := rfl
      fixed := fixed_gE
      wf := regs10_wf hx hreg rfl rfl
      m := Cut2.match_of (fun p hp ↦ ?_) (fun w hw ↦ ?_)
        (fun p hp ↦ by simp [entry, Cut2.entry] at hp) (fun q hq ↦ ?_) (fun p hp ↦ by cases hp)
        (fun p hp ↦ by cases hp)
      kept := fun _ h ↦ h
      frame := fun _ _ ↦ rfl
      outer := fun r b n h _ i hi ↦ regs10_out hx (hreg ▸ h) hi
      born := fun r hr ↦ by cases hr
      p := ⟨vG_gE, fun _ _ ↦ rfl, hx.df, fun _ _ ↦ rfl⟩ }
  · -- The registers: RSP the frame's top, RDI the environment, the others their ghosts.
    rw [entry_regs] at hp
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hsp : r = .rsp
    · subst hsp
      show rspOf x.m0 = env.base 0 + BitVec.ofInt 64 80
      rw [hb]
      exact (BitVec.sub_add_cancel _ _).symm
    by_cases hdi : r = .rdi
    · subst hdi
      show reg x.m0 .rdi = (Sym.ptr 1 0).eval env
      rw [hptr, hb, hx.rdi]; rfl
    simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hsp,
      show (r == Reg64.rdi) = false by cases r <;> first | rfl | exact absurd rfl hdi,
      Bool.false_eq_true, ite_false]
    show x.m0.regs.get64 r = x.gE r.idx
    rw [gE_low (by cases r <;> decide)]
    exact (fixedG_reg x.m0 80 r).symm
  · -- The words: the return address, the chain's words, the accumulator's.
    simp only [entry, Cut2.entry, readWords, envWords, viewWords, foldWords, chunkWords, cellWords,
      accWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    have b0 : env.base 0 = x.fb := by rw [hb]; rfl
    have b1 : env.base 1 = x.E.env := by rw [hb]; rfl
    have b2 : env.base 2 = x.E.view := by rw [hb]; rfl
    have b3 : env.base 3 = x.E.run := by rw [hb]; rfl
    have b4 : env.base 4 = x.E.foldRef := by rw [hb]; rfl
    have b5 : env.base 5 = x.E.fold := by rw [hb]; rfl
    have b6 : env.base 6 = x.E.chunkP := by rw [hb]; rfl
    have b7 : env.base 7 = x.E.ai := by rw [hb]; rfl
    have b8 : env.base 8 = x.cell := by rw [hb]; rfl
    have b9 : env.base 9 = x.slot := by rw [hb]; rfl
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro i hi
      have hm : Mapped x.m0.dmem (rspOf x.m0) 8 := by
        have := mapped_from hx.st.2.2 (o := x.S) (m := 8) (by omega)
        rwa [BitVec.sub_add_cancel] at this
      show x.m0.dmem.get? (env.base 0 + BitVec.ofNat 64 (80 + i)) = some (Sym.byteOf (x.gE 16) i)
      rw [b0, ← add_add, show x.fb + BitVec.ofNat 64 80 = rspOf x.m0 from BitVec.sub_add_cancel _ _,
        show x.gE 16 = word x.m0.dmem (rspOf x.m0) from rfl]
      exact get?_of_word hm hi
    all_goals refine key _ ?_ ?_
    all_goals try rfl
    all_goals simp only [b1, b2, b3, b4, b5, b6, b7, b8, b9, hev, hptr, hlit, gE_vals, slotTag]
    · simpa using hi.env 0 (by decide)
    · simpa using hi.env 1 (by decide)
    · simpa using hi.view 0 (by decide)
    · simpa using hi.view 1 (by decide)
    · simpa using hi.view 2 (by decide)
    · exact hi.run.1
    · simpa using hi.foldRef
    · simpa using hi.fold 0 (by decide)
    · simpa using hi.fold 1 (by decide)
    · simpa using hi.fold 2 (by decide)
    · simpa using hi.fold 3 (by decide)
    · simpa using wordAt_ofNat hi.chunk
    · exact hi.ai.1
    · exact wordAt_ofNat hi.ai.2.1
    · simpa using wordAt_ofNat hx.cw
    · simpa using wordAt_self (mapped_from hsm (m := 8) (o := 0) (by omega))
    · simpa [slotQ] using wordAt_self (mapped_from hsm (m := 8) (o := 8) (by omega))
    · simpa [slotQ] using wordAt_self (mapped_from hsm (m := 8) (o := 16) (by omega))
    · simpa [slotQ] using wordAt_self (mapped_from hsm (m := 8) (o := 24) (by omega))
    · simpa [slotQ] using wordAt_self (mapped_from hsm (m := 8) (o := 32) (by omega))
    · simpa [slotQ] using wordAt_self (mapped_from hsm (m := 8) (o := 40) (by omega))
    · simpa [slotQ] using wordAt_self (mapped_from hsm (m := 8) (o := 48) (by omega))
  · -- The accumulator's address, `buf + (worker << 7)`.
    simp only [entry, List.mem_singleton] at hq
    subst hq
    exact slotA_eval (env := env) vG_gE (by
      show (entry.regions x.gE)[9]? = _
      rw [hreg]; rfl)

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
