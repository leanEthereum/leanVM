module

public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverAsm.Witness.Commit

/-!
# `transpose_lane_major`'s task: its precondition holds

`tlm_pre`: one memory and one entry state on which all of `TlmPre`'s clauses hold at once, so none of
them is vacuous, and on which the closure takes every path but the stream's: two rows of two words,
one lane (`pad = 1`), tiles of one row, the tasks `[0, 2)` (both tiles), and the thread's first use of
its scratch (state byte `1`: `register`), with no lines yet (capacity `0`: the lines grow by
`do_reserve_and_handle`).

The labels put the runtime's GOT slots at `0` (`8 j` the `j`-th of `runtimeSyms`, each holding `0`,
the runtime's labels), `SCRATCH@TLSLD` at `0x6000` and `SCRATCH@DTPOFF` at `0x100`; the runtime is one
whose invariant always holds, owning nothing, with no live block (`rt`). The
memory is the bytes of a list of apart regions (`Witness.Commit.storeAll`), one a word.
-/

namespace ProverX64V3Clmul.Ntt.Transpose.Witness

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Witness.Commit XmssAsm.Witness

/-- The runtime's GOT slots at `0`, its functions at `0x9000`, `SCRATCH`'s `tls_index` at `0x6000`, its
`@DTPOFF` `0x100`. -/
@[reducible] def labs : Kraken.Labels where
  label? l := some <| if l ∈ gotLabels then Int64.ofNat (8 * gotLabels.idxOf l)
    else if l ∈ runtimeSyms then 0x9000
    else if l = scratchSym ++ "@TLSLD" then 0x6000
    else if l = scratchSym ++ "@DTPOFF" then 0x100 else 0

attribute [local instance high] labs

set_option maxRecDepth 100000

/-- The runtime owns nothing and has no live block. -/
def σ0 : RtState := ⟨fun _ ↦ False, [], ProverAsm.Runtime.Witness.oneTls 0x7000, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The runtime with one thread, its block at `0x7000`. -/
abbrev rt : Runtime := ProverAsm.Runtime.Witness.oneRuntime 0x7000

/-- A word's eight bytes. -/
abbrev wb (w : BitVec 64) : List UInt8 := (List.range 8).map (NativeRustcX64.Sym.byteOf w)

/-- The closure: two rows of two words, one lane, tiles of one row, the output at `0x2000` and the
message, the words `5` and `7`, at `0x3000`. -/
def cW : TCapture :=
  { cl := 0x1100, fp := 0x1200, cap := 0x1400, view := 0x1300, out := 0x2000, chunk := 2, outLen := 4,
    pTileRows := 0x1500, pRowWords := 0x1508, pPad := 0x1510, pRows := 0x1518, pStream := 0x1520,
    msg := 0x3000, msgLen := 2, tileRows := 1, rowWords := 2, pad := 1, rows := 2, stream := false }

/-- RSP: the stack's `tlmStack 0 = 232` bytes below it and the return address. -/
abbrev rspW : BitVec 64 := 0x20000

/-- The regions, one a word: the GOT slots, the word at RDI, the closure, the view, the captures, the
values, the output, the message, the `tls_index`, the scratch's cell (the dispatcher's block at
`0x7000`), the stack, the dispatcher's `WORKER_ID`. -/
def ents : List Ent := [
  (0x0, 104, (List.replicate 13 (wb 0x9000)).flatten),
  (0x1000, 8, wb 0x1100),
  (0x1100, 8, wb 0x1200), (0x1108, 8, wb 0x1300),
  (0x1200, 8, wb 0x1400),
  (0x1300, 8, wb 0x2000), (0x1308, 8, wb 2), (0x1310, 8, wb 4),
  (0x1400, 8, wb 0x1500), (0x1408, 8, wb 0x1508), (0x1410, 8, wb 0x1510), (0x1418, 8, wb 0x3000),
  (0x1420, 8, wb 2), (0x1428, 8, wb 0x1518), (0x1430, 8, wb 0x1520),
  (0x1500, 8, wb 1), (0x1508, 8, wb 2), (0x1510, 8, wb 1), (0x1518, 8, wb 2), (0x1520, 1, [0]),
  (0x2000, 32, List.replicate 32 0),
  (0x3000, 16, wb 5 ++ wb 7),
  (0x6000, 16, List.replicate 16 0),
  (0x7100, 8, wb 0), (0x7108, 8, wb 0), (0x7110, 8, wb 0x40), (0x7118, 8, wb 0), (0x7120, 8, wb 1),
  (rspW - 232, 240, List.replicate 240 0), (0x7000, 8, wb 0)]

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide

/-- The memory. -/
def dW : DataMem := storeAll {} ents

theorem hold (i : Nat) (h : i < ents.length) : HoldsAt dW ents[i].1 ents[i].2.2 :=
  holdsAt_storeAll ents {} ents_len layOk _ (List.getElem_mem h)

theorem word0 (i : Nat) (hi : i < ents.length) (n : Nat) (hn : n ≤ ents[i].2.2.length) :
    wordOf dW ents[i].1 n = ((List.range n).map fun j ↦ (ents[i].2.2.getD j 0).toNat * 256 ^ j).sum :=
  wordOf_base (hold i hi) n hn

theorem rtWord (i : Nat) (hi : i < ents.length) (n v : Nat) (hn : n ≤ ents[i].2.2.length)
    (hv : ((List.range n).map fun j ↦ (ents[i].2.2.getD j 0).toNat * 256 ^ j).sum = v) :
    ProverAsm.Runtime.WordAt dW ents[i].1 n v :=
  ⟨mapped_of (hold i hi) n hn, (word0 i hi n hn).trans hv⟩

/-- The entry state: RDI the word holding the closure's address, the tasks `[0, 2)`. -/
def mW : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspW, rdi := 0x1000, rsi := 0, rdx := 2 }, dmem := dW }

theorem gotAddr_dW : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0 + 8 * runtimeSyms.idxOf l) :=
  by decide +kernel

/-- The `n` bytes from `a` hold none of the bytes from `b` of a region `k` long apart from them. -/
theorem not_inRange {a b p : BitVec 64} {n k : Nat} (hp : InRange a n p) (ha : a.toNat + n ≤ 2 ^ 64)
    (hb : b.toNat + k ≤ 2 ^ 64) (h : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) : ¬ InRange b k p := by
  intro hq
  simp only [InRange, BitVec.toNat_sub] at hp hq
  have := p.isLt
  have := a.isLt
  have := b.isLt
  omega

theorem pStream_byte : dW.get? cW.pStream = some (if cW.stream then 1 else 0) := by
  have h := hold 19 (by decide) 0 (by decide)
  rw [show ents[19].1 + BitVec.ofNat 64 0 = (0x1520 : BitVec 64) by decide] at h
  exact h

/-- A byte of a region that does not wrap around is past its start and before its end. -/
theorem toNat_of_inRange {a p : BitVec 64} {n : Nat} (hp : InRange a n p) (ha : a.toNat + n ≤ 2 ^ 64) :
    a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n := by
  simp only [InRange, BitVec.toNat_sub] at hp
  have := p.isLt
  have := a.isLt
  omega

theorem scratchAt_dW : ScratchAt dW (scratchCell 0x7000 0x100) (0x40, 0) := by
  rw [show scratchCell 0x7000 0x100 = 0x7100 by decide]
  exact ⟨rtWord 23 (by decide) 8 0 (by decide) (by decide), rtWord 24 (by decide) 8 0 (by decide) (by decide),
    rtWord 25 (by decide) 8 0x40 (by decide) (by decide),
    ⟨0, rtWord 26 (by decide) 8 0 (by decide) (by decide), le_refl _⟩,
    ⟨1, rtWord 27 (by decide) 1 1 (by decide) (by decide), Or.inr rfl⟩, by decide, noWrap_of (by decide),
    fun _ h ↦ absurd h (Nat.not_lt_zero _),
    mapped_cell fun k hk ↦ by
      interval_cases k
      · exact mapped_of (hold 23 (by decide)) 8 (by decide)
      · exact mapped_of (hold 24 (by decide)) 8 (by decide)
      · exact mapped_of (hold 25 (by decide)) 8 (by decide)
      · exact mapped_of (hold 26 (by decide)) 8 (by decide)
      · exact mapped_of (hold 27 (by decide)) 8 (by decide),
    noWrap_of (by decide)⟩

theorem tlsScratch : TlsScratch σ0 1 (fun _ ↦ 0x7000) 0x100 (fun _ ↦ (0x40, 0)) dW := by
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨scratchAt_dW, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij ↦ absurd (by omega) hij,
    fun _ _ ↦ ⟨fun h ↦ h, fun h ↦ absurd h (by simp [InRange, lineBlock])⟩, rfl, fun p hp ↦ ?_,
    fun _ _ _ hb ↦ absurd hb List.not_mem_nil⟩
  -- The dispatcher's one word, `WORKER_ID` at its block's start.
  rcases hp with hp | ⟨h0, -⟩
  · rw [show (0x7000 : BitVec 64) + addrOf workerIdDtpoffLabel = 0x7000 by decide] at hp
    refine ⟨?_, fun h ↦ h, fun j hj hc ↦ ?_⟩
    · have h := mapped_of (hold 29 (by decide)) 8 (by decide) _ hp
      rwa [show ents[29].1 = (0x7000 : BitVec 64) from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel] at h
    · rw [show scratchCell 0x7000 0x100 = 0x7100 by decide] at hc
      have h1 := toNat_of_inRange hp (by decide)
      have h2 := toNat_of_inRange hc (by decide)
      simp only [show (0x7100 : BitVec 64).toNat = 0x7100 from rfl,
        show (0x7000 : BitVec 64).toNat = 0x7000 from rfl] at h1 h2
      omega
  · exact absurd h0 (Nat.lt_irrefl 0)

theorem rtPre : RtPre rt (tlmStack 0) σ0 mW := by
  refine ⟨⟨by decide, by decide, ?_⟩, ProverAsm.Runtime.Witness.one_inv, ⟨fun _ h ↦ absurd h List.not_mem_nil,
    List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil⟩, fun _ _ h ↦ h,
    gotSlots_at (g := 0) (v := 0x9000) gotAddr_dW (by decide +kernel)
      (gotWords_of (hold 0 (by decide) : HoldsAt dW (BitVec.ofNat 64 0) (List.replicate 13 (wb 0x9000)).flatten)
        (by decide) (by decide +kernel)) (by decide) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil), ?_⟩
  · exact mapped_of (hold 28 (by decide)) 240 (by decide)
  · intro l hl i hi hs
    have := runtimeSyms_idxOf_lt l hl
    have hg := toNat_gotAddr gotAddr_dW (by decide) hl
    have hr : (rspOf mW).toNat = 131072 := by decide
    simp only [scratchRet, InRange, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hg, hr,
      tlmStack, tlmFrame] at hs
    omega

/-- **`TlmPre` holds**: the tiles `[0, 2)` of two rows of one lane, on the thread's first use of its
scratch, with no lines yet. -/
theorem tlm_pre : TlmPre rt 0 σ0 1 (fun _ ↦ 0x7000) 0x100 (fun _ ↦ (0x40, 0)) cW mW := by
  refine ⟨rfl, rtPre, Nat.one_pos, tlsScratch, ⟨mapped_of (hold 22 (by decide)) 16 (by decide),
    noWrap_of (by decide), ?_, by decide⟩,
    ⟨hold 1 (by decide), hold 2 (by decide), hold 3 (by decide), hold 4 (by decide), hold 5 (by decide),
      hold 6 (by decide), hold 7 (by decide), hold 8 (by decide), hold 9 (by decide), hold 10 (by decide),
      hold 11 (by decide), hold 12 (by decide), hold 13 (by decide), hold 14 (by decide), hold 15 (by decide),
      hold 16 (by decide), hold 17 (by decide), hold 18 (by decide), pStream_byte, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by simp [TCapture.reads, cW, mW, NoWrap]; decide⟩,
    by simp [TCapture.Geometry, cW], fun _ ↦ by decide, mapped_of (hold 20 (by decide)) 32 (by decide),
    mapped_of (hold 21 (by decide)) 16 (by decide), by simp [tlmRegions, TCapture.reads, cW, mW, NoWrap]; decide,
    by simp [tlmRegions, TCapture.reads, cW, mW, Apart]; decide, ?_, fun i hi p hp ↦ ?_, fun p hp ↦ ?_,
    by decide, by decide⟩
  · rw [show tlsIndex + 8#64 = ents[22].1 + BitVec.ofNat 64 8 by decide]
    exact ⟨mapped_at (hold 22 (by decide)) 8 8 (by decide),
      (wordOf_at (hold 22 (by decide)) 8 8 (by decide)).trans (by decide)⟩
  · intro r hr p hp
    have hb : r.1.toNat + r.2 ≤ 2 ^ 64 ∧ 104 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x20000 - 232 ∧
        (r.1.toNat + r.2 ≤ 0x7100 ∨ 0x7128 ≤ r.1.toNat) := by
      simp only [tlmRegions, TCapture.reads, cW, mW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hpr := toNat_of_inRange hp hb.1
    refine ⟨fun hs ↦ ?_, fun h ↦ h, gotApart_at gotAddr_dW (a := p) (n := 1) (by have := p.isLt; omega)
      (by decide) (Or.inl (by omega)), fun i hi hs ↦ ?_⟩
    · have hr : (rspOf mW).toNat = 131072 := by decide
      simp only [scratchRet, InRange, BitVec.toNat_sub, BitVec.toNat_ofNat, hr, tlmStack, tlmFrame] at hs
      omega
    · obtain rfl : i = 0 := by omega
      rcases hs with hs | hs
      · rw [show scratchCell 0x7000 0x100 = 0x7100 by decide] at hs
        have := toNat_of_inRange hs (by decide)
        simp only [scratchCellBytes, show (0x7100 : BitVec 64).toNat = 0x7100 from rfl] at this
        omega
      · simp [InRange, lineBlock] at hs
  · obtain rfl : i = 0 := by omega
    rcases hp with hs | hs
    · rw [show scratchCell 0x7000 0x100 = 0x7100 by decide] at hs
      have := toNat_of_inRange hs (by decide)
      simp only [scratchCellBytes, show (0x7100 : BitVec 64).toNat = 0x7100 from rfl] at this
      intro hr
      have hr' : (rspOf mW).toNat = 131072 := by decide
      simp only [scratchRet, InRange, BitVec.toNat_sub, BitVec.toNat_ofNat, hr', tlmStack, tlmFrame] at hr
      omega
    · simp [InRange, lineBlock] at hs
  · rcases hp with hs | hs
    · rw [show scratchCell 0x7000 0x100 = 0x7100 by decide] at hs
      have := toNat_of_inRange hs (by decide)
      simp only [scratchCellBytes, show (0x7100 : BitVec 64).toNat = 0x7100 from rfl] at this
      exact gotApart_at gotAddr_dW (a := p) (n := 1) (by omega) (by decide) (Or.inl (by omega))
    · simp [InRange, lineBlock] at hs

end ProverX64V3Clmul.Ntt.Transpose.Witness
