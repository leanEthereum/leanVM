module

public import ProverAsm.Heavy
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Runtime.Late

/-!
# A worker that starts late

`late_start`: from a state in which worker `1` is PENDING (its `CURRENT` is `0`) one step of `Late` leads to a state in which it has started: `CURRENT` holds
its record's address plus `16`, and its entry of the workers' array has the handle and the `Once` word `0`. The record law (`Runtime.inv_rec`) holds before,
by the start block, and after, by `CURRENT`; and `malloc` then has the start block to hand out (`Cached`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

theorem wr_word {d : DataMem} {a : BitVec 64} {f : Nat → UInt8} {N o n v : Nat} (hN : N < 2 ^ 32) (ho : o + n ≤ N) (hv : v < 256 ^ n)
    (hf : ∀ i < n, f (o + i) = UInt8.ofNat (v / 256 ^ i)) : WordAt (writeBytes d a f N) (a + BitVec.ofNat 64 o) n v :=
  wordAt_of_digits hv fun i hi => by
    have e : (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i - a).toNat = o + i := by
      rw [show a + BitVec.ofNat 64 o + BitVec.ofNat 64 i - a = BitVec.ofNat 64 (o + i) by rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat]
      omega
    rw [get?_writeBytes _ _ _ _ _ (by omega), e, ite_eq_left (by omega), hf i hi]

theorem wr_out {d : DataMem} {A N : Nat} {f : Nat → UInt8} {p : BitVec 64} (hA : A + N < 2 ^ 64) (h : ¬ (A ≤ p.toNat ∧ p.toNat < A + N)) :
    (writeBytes d (BitVec.ofNat 64 A) f N).get? p = d.get? p := by
  rw [get?_writeBytes _ _ _ _ _ (by omega)]
  exact ite_eq_right fun h' => h (rgN h' hA)

theorem wr_kept (d : DataMem) (a : BitVec 64) (f : Nat → UInt8) {N : Nat} (hN : N ≤ 2 ^ 64) : Kept d (writeBytes d a f N) := fun p hp => by
  rw [get?_writeBytes _ _ _ _ _ hN]
  split
  · rfl
  · exact hp

/-- What the start writes to the worker's entry: the handle, and the `Once` word `0`. -/
def entryBytes (v i : Nat) : UInt8 := if i < 8 then UInt8.ofNat (v / 256 ^ i) else 0

/-- **A pending worker starts**, between two dispatches or while the site waits (`Late`). -/
theorem late_start [Host] {B h v w : Nat} {σ : RtState} {d : DataMem} {tbs : Nat → BitVec 64} (hrt : RtAt (wrt B) σ d) (hi : HeapInv σ d h)
    (hv : WordAt d thrW 8 v) (hv0 : v ≠ 0) (hc : WordAt d (BitVec.ofNat 64 (v + 216)) 8 0) (hw : w < 2 ^ 63)
    (harr : (BitVec.ofNat 64 w, workerBytes * 2) ∈ σ.live) (hno : ¬ WordAt d (onceAddr (BitVec.ofNat 64 w) 1) 4 0) :
    ∃ σ' d', Late (wrt B) 2 (BitVec.ofNat 64 w) tbs σ d σ' d' ∧
      ThreadRec 0x98#64 σ d 1 ∧ ThreadRec 0x98#64 σ' d' 1 ∧
      WordAt d' (σ'.tls 1 + 0x98#64) 8 (σ'.thr 1 + 16#64).toNat ∧ WordAt d' (onceAddr (BitVec.ofNat 64 w) 1) 4 0 ∧
      threadOf d' (BitVec.ofNat 64 w) 1 = σ'.thr 1 ∧ WordAt d' (BitVec.ofNat 64 (v + 328)) 8 32 := by
  have hE : heapEnd = 0x20000000 := rfl
  have hS : heapStart = 0x10000010 := rfl
  have hhi := hi.hi
  have hwb := hi.live _ harr
  have hwN : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat]; omega
  dsimp only at hwb
  rw [hwN] at hwb
  obtain ⟨hs, xs, v', wk, hv', ⟨t1, t2, t3⟩, ho⟩ := hi.owns
  obtain rfl : v' = v := hv'.2.symm.trans hv.2
  obtain ⟨m1, m2, m3, m4, m5, c, n, w1, w2, m6, m7, m8, rfl⟩ := t3.resolve_left fun h => hv0 h.1
  obtain rfl : c = 0 := w1.2.symm.trans hc.2
  obtain ⟨rfl, w3, -⟩ := m7 rfl
  obtain ⟨m9, m10⟩ := m8 rfl
  have hown : ∀ p : BitVec 64, v' + 216 ≤ p.toNat ∧ p.toNat < v' + 224 → σ.own p := fun p hp =>
    (ho p).2 (.inr (.inr (InHdr.append.2 (.inl ((pieces_iff (by omega)).2 (.inl hp))))))
  have hoff : ∀ p : BitVec 64, w + 24 ≤ p.toNat ∧ p.toNat < w + 36 → ¬ σ.own p := fun p hp h' => by
    refine hrt.2.1.1 _ harr (p.toNat - w) (by unfold workerBytes; dsimp only; omega) ?_
    rwa [show BitVec.ofNat 64 w + BitVec.ofNat 64 (p.toNat - w) = p from BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), hwN]; omega)]
  -- The two writes.
  let d1 := writeBytes d (BitVec.ofNat 64 (v' + 216)) (fun i ↦ UInt8.ofNat ((v' + 16) / 256 ^ i)) 8
  let d2 := writeBytes d1 (BitVec.ofNat 64 (w + 24)) (entryBytes v') 12
  have o1 : ∀ p : BitVec 64, ¬ (v' + 216 ≤ p.toNat ∧ p.toNat < v' + 224) → d1.get? p = d.get? p := fun p hp => wr_out (by omega) hp
  have o2 : ∀ p : BitVec 64, ¬ (w + 24 ≤ p.toNat ∧ p.toNat < w + 36) → d2.get? p = d1.get? p := fun p hp => wr_out (by omega) hp
  have hk1 : Kept d d1 := wr_kept _ _ _ (by decide)
  have hk : Kept d d2 := fun p hp => wr_kept d1 _ _ (by decide) p (hk1 p hp)
  have hcur : WordAt d1 (BitVec.ofNat 64 (v' + 216)) 8 (v' + 16) := by
    have := wr_word (d := d) (a := BitVec.ofNat 64 (v' + 216)) (f := fun i ↦ UInt8.ofNat ((v' + 16) / 256 ^ i)) (N := 8) (o := 0) (n := 8) (v := v' + 16)
      (by decide) (by decide) (by omega) fun i _ => by rw [Nat.zero_add]
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hhd : ∀ p : BitVec 64, InHdr hs p → d1.get? p = d.get? p := fun p ⟨a, ha, hp⟩ => o1 p (by
    have := wk.bounds a ha
    have := m5 a ha
    have := rgN hp (by omega)
    omega)
  let σ' : RtState := { σ with arg := fun _ ↦ 0 }
  have hI1 : HeapInv σ' d1 h := by
    refine ⟨wnum (A := 0x10000000) hi.bump (by decide) fun p p1 p2 => o1 p (by omega), hi.lo, hi.hi, hi.al, hi.ownBump,
      fun p p1 p2 => ⟨(hi.free p p1 p2).1, hk1 _ (hi.free p p1 p2).2⟩, fun b hb => ?_, hs, pieces v' 32, v', wk.frame hhd,
      wnum (A := 0x10000008) hv (by decide) fun p p1 p2 => o1 p (by omega),
      ⟨t1, t2, .inr ⟨m1, m2, m3, m4, m5, v' + 16, 32, hcur, wnum w2 (by omega) fun p p1 p2 => o1 p (by omega), .inr rfl, fun h0 => by omega,
        fun _ => ⟨fun i hi' => hk1 _ (m9 i hi'), m10⟩, rfl⟩⟩, ho⟩
    obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb
    have hb' := m10 b hb
    refine ⟨a1, a2, a3.of_agree fun i hi' => o1 _ ?_, a4⟩
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hI : HeapInv σ' d2 h := hI1.frame fun p hp => o2 p fun h' => hoff p h' hp
  have hent : WordAt d2 (BitVec.ofNat 64 (w + 24)) 8 v' := by
    have := wr_word (d := d1) (a := BitVec.ofNat 64 (w + 24)) (f := entryBytes v') (N := 12) (o := 0) (n := 8) (v := v')
      (by decide) (by decide) (by omega) fun i hi' => by rw [Nat.zero_add, entryBytes, ite_eq_left hi']
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have eO : onceAddr (BitVec.ofNat 64 w) 1 = BitVec.ofNat 64 (w + 24) + BitVec.ofNat 64 8 := by
    rw [← BitVec.ofNat_add]; exact (BitVec.ofNat_add w 32).symm
  have eT : BitVec.ofNat 64 w + BitVec.ofNat 64 (workerBytes * 1) = BitVec.ofNat 64 (w + 24) := (BitVec.ofNat_add w 24).symm
  have honc : WordAt d2 (onceAddr (BitVec.ofNat 64 w) 1) 4 0 := by
    rw [eO]
    exact wr_word (by decide) (by decide) (by decide) fun i _ => by rw [entryBytes, ite_eq_right (by omega), Nat.zero_div]; rfl
  have hr1 : σ.thr 1 = BitVec.ofNat 64 v' := by rw [t2, wthr]; simp
  have hthr : threadOf d2 (BitVec.ofNat 64 w) 1 = σ.thr 1 := by unfold threadOf; rw [eT, hent.2, hr1]
  have ne : σ.tls 1 ≠ 0 := by
    rw [t1, wtls, ite_eq_right (by decide), ite_eq_left ⟨rfl, hv0⟩]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  have ec : σ.tls 1 + 0x98#64 = BitVec.ofNat 64 (v' + 216) := by
    rw [t1, wtls, ite_eq_right (by decide), ite_eq_left ⟨rfl, hv0⟩]
    exact (BitVec.ofNat_add (v' + 64) 152).symm
  refine ⟨σ', d2, ⟨⟨⟨h, hI⟩, LiveApart.kept hrt.2.1 hk, GotSlots.frame hrt.2.2 fun l hl i hi' => ?_⟩, rfl, ⟨rfl, rfl⟩, fun _ h' => .inl h', fun q _ hq => hk q hq,
      fun q hq => ?_, fun q hq hu => ?_, fun i h0 h2 => ?_⟩, hi.record (by decide) ne, hI.record (by decide) ne, ?_, honc, hthr, ?_⟩
  · rw [o2 _ fun h' => ?_, o1 _ fun h' => (hrt.2.2.1 l hl).2.2 i hi' (hown _ h')]
    refine hrt.2.2.2.1 _ harr l hl i hi' (rgN' (A := w) (n := workerBytes * 2) ?_ (by unfold workerBytes; omega))
    unfold workerBytes; omega
  · rw [o2 q fun h' => ?_, o1 q fun h' => hq (.inr (.inl (hown q h')))]
    refine hq (.inl (.inr ⟨1, by decide, by decide, ?_⟩))
    rw [eT]
    exact rgN' (by unfold workerBytes; omega) (by unfold workerBytes; omega)
  · have : 2 ^ 62 ≤ q.toNat := hq.1
    rw [o2 q (by omega), o1 q (by omega)]
    exact hu
  · obtain rfl : i = 1 := by omega
    exact ⟨fun h' => absurd h' hno, fun _ _ => hthr⟩
  · show WordAt d2 (σ.tls 1 + 0x98#64) 8 (σ.thr 1 + 16#64).toNat
    rw [ec, hr1, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hcur.of_agree fun i hi' => o2 _ fun h' => hoff _ h' (hown _ (rgN (inRange_ofNat hi' (by decide)) (by omega)))
  · refine wnum w2 (by omega) fun p p1 p2 => ?_
    have hop : σ.own p := (ho p).2 (.inr (.inr (InHdr.append.2 (.inr ⟨_, m4, rgN' ⟨p1, p2⟩ (by omega)⟩))))
    rw [o2 p fun h' => hoff p h' hop, o1 p (by omega)]

end

#guard_axioms late_start

end ProverAsm.Runtime.LibcWitness
