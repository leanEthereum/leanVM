module

public import X86.Pilot.ADEntry2
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: the transcript seeded, `g_pow`, the count absorbed

The rate zeroed and the state copied to 488 (`memcpy`, `step36`: the transcript is `f0`), `g_pow(npi)` (`step48`), the
count absorbed (`step50`).
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
open X86.Pilot.SampleVecModel

@[expose] public section

/-- A transcript state from its words: the lanes, the held challenge's byte even, the pending count. -/
theorem fsOf_mk {d : DataMem} {p : BitVec 64} {S : KeccakState} {n : BitVec 64}
    (hl : ∀ j < 25, word d (p + BitVec.ofNat 64 (24 + 8 * j)) = (lane S j).toBitVec)
    (hg : ((d.get? p).getD 0).toNat % 2 = 0) (hn : word d (p + BitVec.ofNat 64 224) = n) :
    fsOf d p = ⟨S, none, n⟩ := by
  refine Fs.ext ?_ ?_ hn
  · refine Vector.ext fun j hj => ?_
    show (Vector.ofFn fun j : Fin 25 => UInt64.ofBitVec (word d (p + BitVec.ofNat 64 24 +
      BitVec.ofNat 64 (8 * j.val))))[j] = S[j]
    rw [Vector.getElem_ofFn, ← lane_eq hj, BitVec.add_assoc, ← BitVec.ofNat_add, hl j hj, UInt64.ofBitVec_toBitVec]
  · show (if ((d.get? p).getD 0).toNat % 2 = 1 then _ else none) = none
    exact ite_eq_right (by omega)

theorem lane_zeroRate (s : KeccakState) {j : Nat} (hj : j < 25) :
    lane (zeroRate s) j = if j < 16 then 0 else lane s j := by
  unfold zeroRate
  rw [lane_ofFn hj]

theorem bytesOf_get0 {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hn : 0 < n) : (d'.get? a').getD 0 = (d.get? a).getD 0 := by
  have := congrArg (fun l => l[0]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.some.injEq,
    BitVec.add_zero] at this
  exact this

/-- **The transcript seeded by the copy** of the state at 256 to 488. -/
theorem fs_seed {m : MachineData} {d1 d2 : DataMem} {S : KeccakState}
    (hb : bytesOf d2 (fa m 488) 232 = bytesOf d1 (fa m 256) 232) (hM1 : Mapped d1 (fa m 256) 232)
    (hM2 : Mapped d2 (fa m 488) 232)
    (hl : ∀ j < 25, word d1 (fa m 280 + BitVec.ofNat 64 (8 * j)) = (lane S j).toBitVec)
    (hg : word d1 (fa m 256) = 0) (hn : word d1 (fa m 480) = 0) : FsAt m d2 ⟨S, none, 0⟩ := by
  have hcp : ∀ o, o + 8 ≤ 232 → word d2 (fa m 488 + BitVec.ofNat 64 o) = word d1 (fa m 256 + BitVec.ofNat 64 o) :=
    fun o ho => word_of_bytesOf hb hM1 hM2 ho
  have hf : ∀ o o', 256 + o = o' → fa m 256 + BitVec.ofNat 64 o = fa m o' := fun o o' h => by
    subst h; unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fsOf_mk (fun j hj => ?_) ?_ ?_, ?_⟩
  · rw [hcp _ (by omega)]
    have e : fa m 256 + BitVec.ofNat 64 (24 + 8 * j) = fa m 280 + BitVec.ofNat 64 (8 * j) := by
      unfold fa
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 256 + (24 + 8 * j) = 280 + 8 * j by omega]
    rw [e]
    exact hl j hj
  · rw [bytesOf_get0 hb (by decide)]
    exact SpongeModel.byte_even_of_word (hM1.mono (by decide)) hg
  · rw [hcp _ (by decide), hf 224 480 rfl]; exact hn
  · have := hcp 0 (by decide)
    rw [BitVec.add_zero, BitVec.add_zero] at this
    rw [this]; exact hg

variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-! ## The transcript seeded -/

omit [AllocModel] in
theorem inOf_h (m : MachineData) : (inOf m).h = labH m := by simp only [inOf]

omit [AllocModel] in
theorem f0_inOf (m : MachineData) : f0 (inOf m) = fsNew (labH m) fun _ => 0 := by
  rw [show f0 (inOf m) = fsNew (inOf m).h (fun _ => 0) from rfl, inOf_h]

/-- After `memcpy` (48): the transcript at 488 is `f0`. -/
structure A48 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 48)
  r13 : st.data.regs.get64 .r13 = fa m 488
  rbx : st.data.regs.get64 .rbx = fa m 488
  fs : FsAt m st.data.dmem (f0 (inOf m))

end

end X86.Pilot.ADEntry
