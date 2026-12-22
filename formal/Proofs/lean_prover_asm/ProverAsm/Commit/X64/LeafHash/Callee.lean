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
open ProverAsm.Statement.Keccak

public section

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
  refine not_inRange_of_apart (hp.apart_in h (by rw [hfb]; omega) (by rw [hfb]; omega)) h.2.1
    (by unfold NoWrap; rw [hfb]; omega) hi

/-- The callee's stack lies in the caller's, below the frame. -/
theorem Pre.callee_stack (hp : Pre c) {d : MachineData}
    (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) :
    (stackOf d (hashManyStack c.S)).toNat = (rspOf c.m0).toNat - fsz - hashManyStack c.S ∧
      (rspOf d).toNat = (rspOf c.m0).toNat - fsz ∧
      (rspOf c.m0).toNat - c.n ≤ (rspOf c.m0).toNat - fsz - hashManyStack c.S ∧
      hashManyStack c.S ≤ (rspOf d).toNat := by
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  have hm : hashManyStack c.S ≤ max (hashManyStack c.S) c.S := Nat.le_max_left _ _
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - fsz := by rw [hrsp, hfb]
  refine ⟨?_, hd, by omega, by omega⟩
  unfold stackOf
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hd]
  have : hashManyStack c.S < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]
  omega

/-- **A caller's buffer, for a callee**: apart from the callee's stack. -/
theorem Pre.bufAt_callee (hp : Pre c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} {len : Nat}
    (h : BufAt c.m0 c.n a len) : BufAt d (hashManyStack c.S) a len := by
  obtain ⟨hs, hd, h1, -⟩ := hp.callee_stack hrsp
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  refine ⟨fun i hi => hk _ (h.1 i hi), h.2.1, hp.apart_in h (by rw [hs]; omega) ?_⟩
  rw [hs]
  omega

/-- The tables, for a callee: in place and apart from its stack. -/
theorem Pre.tablesAt_callee (hp : Pre c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (hsame : ∀ p, ¬c.frame p → ¬c.Out p → d.dmem.get? p = c.m0.dmem.get? p)
    (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) : TablesAt d (hashManyStack c.S) hashManyTables := by
  intro t ht
  obtain ⟨hb, hbuf⟩ := hp.tables t ht
  refine ⟨fun i hi => ?_, hp.bufAt_callee hk hrsp hbuf⟩
  rw [hsame _ (hp.not_frame hbuf hi) fun hO => ?_, hb i hi]
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  rcases hO with hO | hO
  · exact not_inRange_of_apart (show Apart _ _ (stackOf c.m0 c.n) (c.n - fsz) by
      have := hbuf.2.2; unfold Apart at this ⊢; omega) hbuf.2.1 (by unfold NoWrap; rw [hst]; omega)
      hi hO
  · exact not_inRange_of_apart (Apart.symm (hp.apOT t ht)) hbuf.2.1 hp.bufOut.2.1 hi hO

/-- The GOT slot of `memcpy`, for a callee writing `outLen` digests' bytes at `out`. -/
theorem Pre.gotAt_callee (hp : Pre c) {d : MachineData}
    (hsame : ∀ p, ¬c.frame p → ¬c.Out p → d.dmem.get? p = c.m0.dmem.get? p)
    (hrsp : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {out : BitVec 64} {outLen : Nat}
    (ho : ∀ l ∈ syms, Apart (gotAddr l) 8 out outLen) :
    GotAt d (hashManyStack c.S) [(out, outLen)] ["memcpy"] := by
  obtain ⟨hs, hd, h1, -⟩ := hp.callee_stack hrsp
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hp.rsp
  have hsl : ["memcpy"].Sublist syms := by simp [syms]
  refine GotAt.transport (hp.got.symbols hsl) (fun l hl i hi => ?_) (fun l hl => ?_)
    (fun l hl a ha => ?_)
  · obtain ⟨snw, -, sap, so⟩ := hp.slot (hsl.subset hl)
    refine hsame _ (not_inRange_of_apart (hp.apart_in (a := gotAddr l) (len := 8)
      ⟨fun i hi => GotAt.mapped hp.got (hsl.subset hl) i hi, snw, sap⟩ (by rw [hfb]; omega)
      (by rw [hfb]; omega)) snw (by unfold NoWrap; rw [hfb]; omega) hi) fun hO => ?_
    rcases hO with hO | hO
    · exact not_inRange_of_apart (show Apart _ _ (stackOf c.m0 c.n) (c.n - fsz) by
        unfold Apart at sap ⊢; omega) snw (by unfold NoWrap; rw [hst]; omega) hi hO
    · exact not_inRange_of_apart so snw hp.bufOut.2.1 hi hO
  · obtain ⟨snw, -, sap, -⟩ := hp.slot (hsl.subset hl)
    have : (rspOf d - BitVec.ofNat 64 (hashManyStack c.S)).toNat =
        (rspOf c.m0).toNat - fsz - hashManyStack c.S := hs
    unfold Apart at sap ⊢
    rw [this]
    omega
  · rw [List.mem_singleton] at ha
    subst ha
    exact ho l (hsl.subset hl)

end

end

end ProverAsm.Commit.X64.LeafHash
