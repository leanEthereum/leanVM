module

public import X86.Pilot.ReplayScMem

/-!
# `transcript::replay_sumcheck`: the memory through a callee

`Mem.through`: a callee whose writes lie in the transcript's 344 bytes and the stack, inside `Y`, keeping every data
byte, carries the replay's memory to its new sponge and offset: the header, the registry and the current block miss
its writes (a current block's byte was data memory at the entry only in the entry's block, which is apart from both).
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)

@[expose] public section

variable [AllocModel] [XHostV]

theorem geo {m : MachineData} (hpre : Pre m) : (B m).toNat = (rspOf m).toNat - 64 ∧
    (W m).toNat = (rspOf m).toNat - (stack + 1128) ∧ stack + 1128 ≤ (rspOf m).toNat ∧
    (W m).toNat + (stack + 1136) ≤ 2 ^ 64 := by
  have h0 := hpre.stk.sp
  have w0 := wNw hpre.stk
  unfold NoWrap at w0
  exact ⟨toNat_below (by omega), toNat_below h0, h0, w0⟩

omit [XHostV] in
/-- A byte of the current block lies in it. -/
theorem in_cur {m : MachineData} {d : DataMem} (hv : vOf m ≠ 0) (hV : VecAt d (vOf m) 16) {i : Nat}
    (hi : i < capAt d (vOf m) * 16) : cuR m d (ptrAt d (vOf m) + BitVec.ofNat 64 i) := by
  have hc : capAt d (vOf m) ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hi; omega
  obtain ⟨-, -, -, o4, -, -⟩ := hV.own hc
  exact ⟨hv, inRange_add o4 hi⟩

omit [XHostV] in
/-- A byte of data memory at the entry outside its block is not in a current block. -/
theorem cur_not {m : MachineData} {d : DataMem} {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    (hM : Mem m s o chs d) {q : BitVec 64} (hs : (m.dmem.get? q).isSome) (ho : ¬obR m q) : ¬cuR m d q := by
  rintro ⟨hv, h⟩
  obtain ⟨j, hj, rfl⟩ := in_split h
  rw [(hM.vec hv).nb j hj fun h' => ho ⟨hv, h'⟩] at hs
  exact absurd hs (by decide)

/-- **The memory through a callee** writing in the transcript and the stack. -/
theorem Mem.through {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))}
    {d1 d2 : DataMem} (hM : Mem m s o chs d1) {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X)
    (hX : ∀ q, X q → InRange (selfOf m) 344 q ∨ InRange (W m) (stack + 1128) q) (hXy : ∀ q, X q → Y m q)
    (hk : Kept d1 d2) {s' : Sponge} {o' : Nat} (hg : word d2 (selfOf m) = 0) (hsp : spongeOf d2 (selfOf m) = s')
    (hpend : s'.pending.length ≤ 4) (hoff : word d2 (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o')
    (holt : o' < 2 ^ 64) : Mem m s' o' chs d2 := by
  have hwN := wNw hpre.stk
  have hmiss : ∀ q, X q → (m.dmem.get? q).isSome ∧ ¬obR m q := fun q hq => by
    rcases hX q hq with h | h
    · obtain ⟨i, hi, rfl⟩ := in_split h
      exact ⟨hpre.sM i hi, self_ob hpre i hi⟩
    · obtain ⟨i, hi, rfl⟩ := in_split h
      exact ⟨wMap hpre.stk i (by omega), w_ob hpre i (by omega)⟩
  have hhdr : vOf m ≠ 0 → ∀ i < 24, ¬X (vOf m + BitVec.ofNat 64 i) := fun hv i hi hq => by
    rcases hX _ hq with h | h
    · exact nin0 (hpre.vN hv) hpre.sN (hpre.vS hv) (Nat.le_refl _) hi h
    · exact nin0 (hpre.vN hv) hwN (hpre.vW hv) (by omega) hi h
  have hbase : ∀ i < size, ¬X (base + BitVec.ofNat 64 i) := fun i hi hq => by
    rcases hX _ hq with h | h
    · exact nin0 base_nw hpre.sN hpre.sG.symm (Nat.le_refl _) hi h
    · exact nin0 base_nw hwN (wG hpre.stk).symm (by omega) hi h
  have hcur : ∀ q, cuR m d1 q → ¬X q := fun q hc hq =>
    cur_not hM (hmiss q hq).1 (hmiss q hq).2 hc
  have hw : vOf m ≠ 0 → ∀ o, o + 8 ≤ 24 → word d2 (vOf m + BitVec.ofNat 64 o) = word d1 (vOf m + BitVec.ofNat 64 o) :=
    fun hv o ho => hf.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hhdr hv (o + i) (by omega)
  have hc0 : vOf m ≠ 0 → word d2 (vOf m) = word d1 (vOf m) := fun hv => hf.word fun i hi => hhdr hv i (by omega)
  have hcap : vOf m ≠ 0 → capAt d2 (vOf m) = capAt d1 (vOf m) := fun hv => by unfold capAt; rw [hc0 hv]
  have hp : vOf m ≠ 0 → ptrAt d2 (vOf m) = ptrAt d1 (vOf m) := fun hv => hw hv 8 (by decide)
  have hlen : vOf m ≠ 0 → lenAt d2 (vOf m) = lenAt d1 (vOf m) := fun hv => by
    unfold lenAt; rw [hw hv 16 (by decide)]
  have hcu : ∀ q, cuR m d2 q ↔ cuR m d1 q := fun q => by
    constructor
    · rintro ⟨hv, h⟩
      exact ⟨hv, by rw [← hp hv, ← hcap hv]; exact h⟩
    · rintro ⟨hv, h⟩
      exact ⟨hv, by rw [hp hv, hcap hv]; exact h⟩
  have hl : ∀ q, live d2 q = live d1 q := MallocKit.live_eq hf hbase
  refine ⟨hg, hsp, hpend, hoff, holt, (hM.fr.trans hf).mono fun q h => ?_, hM.ko.trans hk, fun hv => ?_,
    fun hv => ?_⟩
  · rcases h with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ((hcu q).mpr h))
    · exact .inl (hXy q h)
  · have hV := hM.vec hv
    exact hV.keep (hc0 hv) (hp hv) (by rw [hlen hv]; exact hV.vec.le) hl hk
  · have hV := hM.vec hv
    rw [hp hv, hlen hv, elems_keep hf fun i hi => hcur _ (in_cur hv hV.vec (by
      have := hV.vec.le
      have : 8 * (2 * lenAt d1 (vOf m)) ≤ capAt d1 (vOf m) * 16 := by omega
      omega))]
    exact hM.els hv

end

end X86.Pilot.ReplaySc
