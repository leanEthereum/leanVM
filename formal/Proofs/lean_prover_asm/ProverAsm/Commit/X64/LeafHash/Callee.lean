module

public import ProverAsm.Commit.X64.LeafHash.Entry

/-!
# `LeafHasher::hash`: what a callee sees

A callee entered from the frame (its RSP the frame's base, `rspOf c.m0 - fsz`) has its stack inside
the caller's: the caller's buffers are apart from it (`bufAt_callee`), its tables are still in place
(`tablesAt_callee`) and so are the GOT slots (`gotAt_callee`), while memory has changed only in
the frame and the outer memory.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak

public section

theorem InRange.toNat {b a : BitVec 64} {n : Nat} (hnw : NoWrap b n) (h : InRange b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists h
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem inRange_of_toNat {b a : BitVec 64} {n : Nat} (h1 : b.toNat ≤ a.toNat)
    (h2 : a.toNat < b.toNat + n) : InRange b n a := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := a.isLt
  omega

/-- Bytes where memory did not change. -/
theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' a n = NativeRustcX64.bytesOf d a n := by
  unfold NativeRustcX64.bytesOf
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

section
variable [Kraken.Labels] {c : Call}

/-- The frame: `fsz` bytes below the entry RSP. -/
abbrev Call.frame (c : Call) (p : BitVec 64) : Prop :=
  InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz p

/-- A byte of a buffer apart from the stack is not in the frame. -/
theorem Pre.not_frame (hp : Pre c) {a : BitVec 64} {len : Nat} (h : BufAt c.m0 c.n a len)
    {i : Nat} (hi : i < len) : ¬c.frame (a + BitVec.ofNat 64 i) := by
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  refine Apart.not_inRange (hp.apart_in h (by rw [hfb]; omega) (by rw [hfb]; omega)) h.2.1
    (by unfold NoWrap; rw [hfb]; omega) hi

/-- The callee's stack fits in the caller's, below the frame. -/
theorem Pre.callee_le (hp : Pre c) : fsz + hashManyStack c.S ≤ c.n := by
  obtain ⟨hn, hfs, -⟩ := hp.rsp
  have := Nat.le_max_left (hashManyStack c.S) c.S
  omega

/-- The lowest byte of the callee's stack. -/
theorem Pre.callee_base (hp : Pre c) {d : MachineData} (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) :
    (stackOf d (hashManyStack c.S)).toNat = (rspOf c.m0).toNat - fsz - hashManyStack c.S := by
  obtain ⟨-, -, hle, -, -, hfb⟩ := hp.rsp
  have := hp.callee_le
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - fsz := by rw [hrsp, hfb]
  unfold stackOf
  rw [toNat_sub_ofNat (by omega), hd]

/-- **A caller's buffer, for a callee**: apart from the callee's stack. -/
theorem Pre.bufAt_callee (hp : Pre c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} {len : Nat}
    (h : BufAt c.m0 c.n a len) : BufAt d (hashManyStack c.S) a len :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, callee_apart hp.stack hp.callee_le hrsp h.2.2⟩

/-- The tables, for a callee: in place and apart from its stack. -/
theorem Pre.tablesAt_callee (hp : Pre c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (hsame : ∀ p, ¬c.frame p → ¬c.Out p → d.dmem.get? p = c.m0.dmem.get? p)
    (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) : TablesAt d (hashManyStack c.S) hashManyTables := by
  intro t ht
  obtain ⟨⟨hb, hal⟩, hbuf⟩ := hp.tables t ht
  refine ⟨⟨fun i hi => ?_, hal⟩, hp.bufAt_callee hk hrsp hbuf⟩
  rw [hsame _ (hp.not_frame hbuf hi) fun hO => ?_, hb i hi]
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  rcases hO with hO | hO
  · exact Apart.not_inRange (show Apart _ _ (stackOf c.m0 c.n) (c.n - fsz) by
      have := hbuf.2.2; unfold Apart at this ⊢; omega) hbuf.2.1 (by unfold NoWrap; rw [hst]; omega)
      hi hO
  · exact Apart.not_inRange (Apart.symm (hp.apOT t ht)) hbuf.2.1 hp.bufOut.2.1 hi hO

/-- The GOT slot of `memcpy`, for a callee writing `outLen` digests' bytes at `out`. -/
theorem Pre.gotAt_callee (hp : Pre c) {d : MachineData}
    (hsame : ∀ p, ¬c.frame p → ¬c.Out p → d.dmem.get? p = c.m0.dmem.get? p)
    (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {out : BitVec 64} {outLen : Nat}
    (ho : ∀ l ∈ syms, Apart (gotAddr l) 8 out outLen) :
    GotAt d (hashManyStack c.S) [(out, outLen)] ["memcpy"] := by
  have hs := hp.callee_base hrsp
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  have hsl : ["memcpy"].Sublist syms := by simp [syms]
  refine GotAt.transport (hp.got.symbols hsl) (fun l hl i hi => ?_) (fun l hl => ?_)
    (fun l hl a ha => ?_)
  · obtain ⟨snw, -, sap, so⟩ := hp.slot (hsl.subset hl)
    refine hsame _ (Apart.not_inRange (hp.apart_in (a := gotAddr l) (len := 8)
      ⟨fun i hi => GotAt.mapped hp.got (hsl.subset hl) i hi, snw, sap⟩ (by rw [hfb]; omega)
      (by rw [hfb]; omega)) snw (by unfold NoWrap; rw [hfb]; omega) hi) fun hO => ?_
    rcases hO with hO | hO
    · exact Apart.not_inRange (show Apart _ _ (stackOf c.m0 c.n) (c.n - fsz) by
        unfold Apart at sap ⊢; omega) snw (by unfold NoWrap; rw [hst]; omega) hi hO
    · exact Apart.not_inRange so snw hp.bufOut.2.1 hi hO
  · obtain ⟨snw, -, sap, -⟩ := hp.slot (hsl.subset hl)
    have : (rspOf d - BitVec.ofNat 64 (hashManyStack c.S)).toNat =
        (rspOf c.m0).toNat - fsz - hashManyStack c.S := hs
    unfold Apart at sap ⊢
    rw [this]
    omega
  · rw [List.mem_singleton] at ha
    subst ha
    exact ho l (hsl.subset hl)

/-! ## What the run accesses -/

/-- A byte of the stack below the entry RSP or of the return address is written. -/
theorem Pre.wr_of_toNat (hp : Pre c) {q : BitVec 64} (h1 : (rspOf c.m0).toNat - c.n ≤ q.toNat)
    (h2 : q.toNat < (rspOf c.m0).toNat + 8) : c.Wr q := by
  obtain ⟨-, -, -, -, hst, -⟩ := hp.rsp
  exact .inl (show InRange (stackOf c.m0 c.n) (c.n + 8) q from
    inRange_of_toNat (by rw [hst]; omega) (by rw [hst]; omega))

/-- A byte of the frame is written. -/
theorem Pre.frame_wr (hp : Pre c) {i : Nat} (hi : i < fsz + 8) :
    c.Wr (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := by
  obtain ⟨-, hfs, hle, hlt, -, hfb⟩ := hp.rsp
  have := hp.callee_le
  have hq : (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat - fsz + i := by
    rw [toNat_add_ofNat _ _ (by omega), hfb]
  exact hp.wr_of_toNat (by rw [hq]; omega) (by rw [hq]; omega)

/-- A byte of a callee's stack or its return address, entered from the frame's base with `S'` bytes
of stack that fit below the frame, is written. -/
theorem Pre.callee_wr (hp : Pre c) {d : MachineData} (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz)
    {S' : Nat} (hS : fsz + S' ≤ c.n) {q : BitVec 64} (h : scratchRet d S' q) : c.Wr q := by
  obtain ⟨-, hfs, hle, hlt, -, hfb⟩ := hp.rsp
  have hs : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf c.m0).toNat - fsz - S' := by
    rw [hrsp, toNat_sub_ofNat (by rw [hfb]; omega), hfb]
  have := InRange.toNat (by unfold NoWrap; rw [hs]; omega) h
  rw [hs] at this
  exact hp.wr_of_toNat (by omega) (by omega)

/-- `memset`'s and `memcpy`'s stack fits below the frame. -/
theorem Pre.scratch_le (hp : Pre c) : fsz + c.S ≤ c.n := by
  obtain ⟨hn, hfs, -⟩ := hp.rsp
  have := Nat.le_max_right (hashManyStack c.S) c.S
  omega

/-- A byte of a range within the frame is written. -/
theorem Pre.wr_of_frame (hp : Pre c) {a q : BitVec 64} {len : Nat} (h : InRange a len q)
    (h1 : (rspOf c.m0).toNat - fsz ≤ a.toNat) (h2 : a.toNat + len ≤ (rspOf c.m0).toNat + 8) :
    c.Wr q := by
  obtain ⟨-, hfs, hle, hlt, -, -⟩ := hp.rsp
  have := hp.callee_le
  have := InRange.toNat (by unfold NoWrap; omega) h
  exact hp.wr_of_toNat (by omega) (by omega)

/-- A byte of a range within the rows is read. -/
theorem rd_of_rows {a q : BitVec 64} {len : Nat} (h : InRange a len q) (h1 : c.rows.toNat ≤ a.toNat)
    (h2 : a.toNat + len ≤ c.rows.toNat + c.rowsLen) : c.Rd q :=
  .inr (.inr (.inl (inRange_sub h h1 h2)))

omit [Kraken.Labels] in
/-- A byte of a range within the digests is written. -/
theorem wr_of_out {a q : BitVec 64} {len : Nat} (h : InRange a len q) (h1 : c.out.toNat ≤ a.toNat)
    (h2 : a.toNat + len ≤ c.out.toNat + 32 * c.count) : c.Wr q :=
  .inr (inRange_sub h h1 h2)

/-- A byte of a range within the hasher is read. -/
theorem rd_of_hasher {a q : BitVec 64} {len : Nat} (h : InRange a len q) (h1 : c.h.toNat ≤ a.toNat)
    (h2 : a.toNat + len ≤ c.h.toNat + 224) : c.Rd q :=
  .inr (.inl (inRange_sub h h1 h2))

omit [Kraken.Labels] in
/-- A callee's stack: its return address's bytes too. -/
theorem scratchRet_of_scratch {d : MachineData} {S' : Nat} {q : BitVec 64} (h : scratch d S' q) :
    scratchRet d S' q := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

omit [Kraken.Labels] in
/-- A byte of the digests is written. -/
theorem out_wr {q : BitVec 64} (h : InRange c.out (32 * c.count) q) : c.Wr q := .inr h

end

section
variable [Host] {k : Nat} {c : Call}

/-- **A cut of the run reads and writes within `c.Rd` and `c.Wr`**: its regions those of `entry`, the
frame (written), the hasher and the GOT slots (read-only). -/
theorem Pre.cut_in (hp : Pre c) {A : Cut2} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz Out H A P g st)
    (hrs : A.rs = entry.rs) (hro : A.ro = entry.ro) (hlab : A.labels = entry.labels) :
    A.In c.Rd c.Wr g := by
  intro r b n hb i hi
  have h' : (entry.envAt k g st.data).regions[r]? = some (b, n) := by
    show (entry.regions g)[r]? = _
    rw [Cut.regions_get, ← hrs, ← Cut.regions_get]
    exact hb
  have hlabel : ∀ (l : Label) (j : Nat), A.labels.lookup l = some j → (A.regions g)[j]? = some (b, n) →
      b = (Kraken.Labels.label! l).toBitVec := fun l j hl hj =>
    (Env.base_eq (env := A.envAt k g st.data) hj).symm.trans (hA.m.labels l j hl)
  have hro' : ∀ j, j ∈ entry.ro → j ∉ A.ro → False := fun j hj h => h (by rw [hro]; exact hj)
  rcases entry_regions h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [show g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz from BitVec.eq_sub_iff_add_eq.mpr hA.fixed.base]
    exact ⟨.inl (hp.frame_wr hi), fun _ => hp.frame_wr hi⟩
  · rw [hA.fixed.regs .rdi]
    exact ⟨.inr (.inl (inRange_base_add hi)), fun h => (hro' 1 (by decide) h).elim⟩
  · rw [hlabel (gotLabel "memset") 2 (by rw [hlab]; rfl) hb]
    exact ⟨.inr (.inr (.inr (.inr (.inl (inRange_base_add hi))))), fun h => (hro' 2 (by decide) h).elim⟩
  · rw [hlabel (gotLabel "memcpy") 3 (by rw [hlab]; rfl) hb]
    exact ⟨.inr (.inr (.inr (.inr (.inr (inRange_base_add hi))))), fun h => (hro' 3 (by decide) h).elim⟩

/-- `afterDirect`, the frame only, reads and writes within `c.Rd` and `c.Wr`. -/
theorem Pre.direct_in (hp : Pre c) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz Out H afterDirect P g st) :
    afterDirect.In c.Rd c.Wr g := by
  intro r b n hb i hi
  match r, hb with
  | 0, hb =>
    have : (some (g 17, fsz + 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [show g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz from BitVec.eq_sub_iff_add_eq.mpr hA.fixed.base]
    exact ⟨.inl (hp.frame_wr hi), fun _ => hp.frame_wr hi⟩
  | _ + 1, hb => simp [afterDirect, Cut.regions] at hb

end

end

end ProverAsm.Commit.X64.LeafHash
