module

public import X86.Pilot.ReplayScTurnB

/-!
# `transcript::replay_sumcheck`: `grow_one` at the push

At the call from the frame's base with a full vector: `grow_one`'s precondition (`growPre'`) and, back from it, the
replay's memory with the vector grown, the caller's words kept (`growMem`): every byte of data memory at the entry
outside its block, the header, the registry and `grow_one`'s window misses the growth's frame (`out_grow`).
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending)

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem ncap16 (c : Nat) : ncap 16 c * 16 ≤ 32 * c + 64 := by
  have h4 : GrowAmortized.minNZ 16 = 4 := by decide
  have : ncap 16 c ≤ 2 * c + 4 := by
    unfold ncap
    rw [h4]
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  omega

variable [XHostV]

/-- A byte of the stack: data memory at the entry, outside its block. -/
theorem w_facts {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (W m) (stack + 1136) q) :
    (m.dmem.get? q).isSome ∧ ¬obR m q := by
  obtain ⟨i, hi, rfl⟩ := in_split h
  exact ⟨wMap hpre.stk i hi, w_ob hpre i hi⟩

/-- `grow_one`'s window as a number. -/
theorem gw {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) :
    (GrowOne.W d1).toNat = (rspOf m).toNat - 64 - (stack + 216) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega), hB]

theorem gw_in {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {i : Nat} (hi : i < stack + 224) :
    InRange (W m) (stack + 1136) (GrowOne.W d1 + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hg := gw hpre hsp
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
/-- The current block is apart from a range of data memory at the entry outside its block. -/
theorem cur_apart {m : MachineData} {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))} {d : DataMem}
    (hM : Mem m s o chs d) (hv : vOf m ≠ 0) (hc : capAt d (vOf m) ≠ 0) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬obR m (a + BitVec.ofNat 64 i)) :
    Apart (ptrAt d (vOf m)) (capAt d (vOf m) * 16) a n := by
  obtain ⟨-, -, -, o4, -, -⟩ := (hM.vec hv).vec.own hc
  exact apart_of_out o4 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) hn fun i hi hin =>
    cur_not hM (h i hi).1 (h i hi).2 ⟨hv, hin⟩

/-- **`grow_one`'s precondition** at the push. -/
theorem growPre' {m d1 : MachineData} (hpre : Pre m) (hv : vOf m ≠ 0) {s : Sponge} {o : Nat}
    {chs : List (List (BitVec 64))} (hM : Mem m s o chs d1.dmem) (hdi : reg d1 .rdi = vOf m) (hsp : rspOf d1 = B m)
    (hfit : ncap 16 (capAt d1.dmem (vOf m)) * 16 ≤ 2 ^ 63 - 8) (hdf : d1.df = false) : GrowOne.PreNN 8 16 d1 := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hg := gw hpre hsp
  have hwm : Mapped d1.dmem (W m) (stack + 1136) := fun i hi => hM.ko _ (w_ob hpre i hi) (wMap hpre.stk i hi)
  obtain ⟨gM, gN⟩ := part_ok hwm (wNw hpre.stk) (Kept.refl _) (b := GrowOne.W d1) (n := stack + 224)
    (by omega) (by omega)
  have hvM : Mapped d1.dmem (vOf m) 24 := fun i hi => hM.ko _ (hdr_ob hpre hv i hi) (hpre.vM hv i hi)
  refine growPre hdi (hM.vec hv).vec hfit (by rw [hsp, hB]; omega) (al_B hpre hsp) gM gN ?_ hvM (hpre.vN hv)
    (hpre.vG hv) (apart_in (hpre.vW hv) (by omega) (by omega)) (fun hc => cur_apart hM hv hc (by omega)
      fun i hi => w_facts hpre (gw_in hpre hsp hi)) hdf
  exact apart_in (wG hpre.stk).symm (by omega) (by omega) |>.symm

omit [XHostV] in
/-- A byte of data memory at the entry outside its block, the header, the registry and `grow_one`'s window misses the
growth's frame. -/
theorem out_grow {m : MachineData} {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))} {d1 d2 : DataMem}
    (hM : Mem m s o chs d1) (hv : vOf m ≠ 0) {p2 Wg : BitVec 64} {n2 nW : Nat}
    (hMv : GrowKit.Moved d1 d2 (ptrAt d1 (vOf m)) (capAt d1 (vOf m) * 16) p2 n2 8) {q : BitVec 64}
    (hs : (m.dmem.get? q).isSome) (ho : ¬obR m q) (h1 : ¬InRange (vOf m) 16 q) (h4 : ¬InRange base size q)
    (h5 : ¬InRange Wg nW q) :
    ¬(InRange (vOf m) 16 q ∨ InRange (ptrAt d1 (vOf m)) (capAt d1 (vOf m) * 16) q ∨ InRange p2 n2 q ∨
      InRange base size q ∨ InRange Wg nW q) := by
  have h2 : ¬InRange (ptrAt d1 (vOf m)) (capAt d1 (vOf m) * 16) q := fun h => cur_not hM hs ho ⟨hv, h⟩
  rintro (h | h | h | h | h)
  · exact h1 h
  · exact h2 h
  · exact hMv.not_new (hM.ko q ho hs) h2 h
  · exact h4 h
  · exact h5 h

omit [AllocModel] [XHostV] in
/-- A byte of a range is not in one apart from it. -/
theorem apart_nin {a b q : BitVec 64} {n N k : Nat} (hA : Apart a n b N) (ha : NoWrap a n) (hb : NoWrap b N)
    (h : InRange b N q) (hk : k ≤ n) : ¬InRange a k q := fun h' => by
  unfold Apart NoWrap at *
  rw [inRange_iff hb] at h
  rw [inRange_iff (by omega)] at h'
  omega

/-- **Back from `grow_one`**: the vector grown, the replay's memory and the caller's words kept. -/
theorem growMem {m d1 d2 : MachineData} (hpre : Pre m) (hv : vOf m ≠ 0) {s : Sponge} {o : Nat}
    {chs : List (List (BitVec 64))} (hM : Mem m s o chs d1.dmem) (hw : WordsAt d1.dmem (B m) (ws m))
    (hdi : reg d1 .rdi = vOf m) (hsp : rspOf d1 = B m) (hfull : lenAt d1.dmem (vOf m) = capAt d1.dmem (vOf m))
    (hfit : ncap 16 (capAt d1.dmem (vOf m)) * 16 ≤ 2 ^ 63 - 8) (hq : GrowOne.Post 8 16 d1 d2) :
    Mem m s o chs d2.dmem ∧ lenAt d2.dmem (vOf m) = lenAt d1.dmem (vOf m) ∧
      lenAt d2.dmem (vOf m) < capAt d2.dmem (vOf m) ∧ WordsAt d2.dmem (B m) (ws m) ∧
      SavedOut d1 d2 (InRange (ptrAt d1.dmem (vOf m)) (capAt d1.dmem (vOf m) * 16)) := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have hg := gw hpre hsp
  have hwN : NoWrap (GrowOne.W d1) (stack + 224) := by unfold NoWrap; omega
  have hvM : Mapped d1.dmem (vOf m) 24 := fun i hi => hM.ko _ (hdr_ob hpre hv i hi) (hpre.vM hv i hi)
  have hvW : Apart (vOf m) 24 (GrowOne.W d1) (stack + 224) := apart_in (hpre.vW hv) (by omega) (by omega)
  have hVR := hM.vec hv
  obtain ⟨hV2, hcap2, hlen2, hel2, hMv, hF, hS⟩ := growPost (w := 2) hdi hVR.vec hfull hfit (by decide) rfl
    (by decide) hvM (hpre.vN hv) (hpre.vG hv) hvW hwN hq
  have hlt : capAt d1.dmem (vOf m) < capAt d2.dmem (vOf m) := by
    rw [hcap2]; unfold ncap; omega
  rw [blkAt_eq, ← hcap2] at hMv hF
  rw [blkAt_eq] at hS
  have hout := fun {q : BitVec 64} => out_grow hM hv hMv (q := q) (Wg := GrowOne.W d1) (nW := stack + 216)
  have hsN := hpre.sN
  have hsW : Apart (selfOf m) 344 (GrowOne.W d1) (stack + 224) := apart_in hpre.sW (by omega) (by omega)
  have hself : ∀ i < 344, d2.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      d1.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hF _ (hout (hpre.sM i hi) (self_ob hpre i hi)
    (nin0 hsN (hpre.vN hv) (hpre.vS hv).symm (by decide) hi) (nin0 hsN base_nw hpre.sG (Nat.le_refl _) hi)
    (nin0 hsN hwN hsW (by omega) hi))
  have hsw : ∀ o, o + 8 ≤ 344 → word d2.dmem (selfOf m + BitVec.ofNat 64 o) =
      word d1.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
  have hn4 : (word d1.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending, hM.sp]; exact hM.pend
  have hVR2 := hVR.grow (by decide) hV2 hlt hMv hS.2.1
  have hfr := frame_grow (Y := Y m) (Z := fun q => InRange (vOf m) 16 q ∨ InRange base size q ∨
    InRange (GrowOne.W d1) (stack + 216) q) hVR (hM.fr.mono fun q h => by
      rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)) hMv (hF.mono fun q h => by
      rcases h with h | h | h | h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr h))) fun q h => by
      rcases h with h | h | h
      · exact .inr (.inr (.inr (.inr ⟨hv, by unfold InRange at *; omega⟩)))
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr (.inl ?_)))
        rw [inRange_iff (hwN.mono (by omega_only []))] at h
        rw [inRange_iff (by omega_only [w0])]
        omega_only [h, hg, hW, h0, w0]
  have hwd : ∀ p ∈ ws m, ∀ i < 8, ¬(InRange (vOf m) 16 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (ptrAt d1.dmem (vOf m)) (capAt d1.dmem (vOf m) * 16) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (ptrAt d2.dmem (vOf m)) (capAt d2.dmem (vOf m) * 16)
        (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange base size (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
      InRange (GrowOne.W d1) (stack + 216) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) := by
    intro p hp i hi
    have hle : 8 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 64 + p.1 + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB, Nat.add_assoc]
    have hin : InRange (W m) (stack + 1136) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
      rw [inRange_iff (by omega), e]
      omega
    refine hout (w_facts hpre hin).1 (w_facts hpre hin).2
      (apart_nin (hpre.vW hv) (hpre.vN hv) (wNw hpre.stk) hin (by decide))
      (apart_nin (wG hpre.stk).symm base_nw (wNw hpre.stk) hin (Nat.le_refl _)) ?_
    rw [inRange_iff (hwN.mono (by omega)), e]
    omega
  refine ⟨⟨by rw [word_congr fun i hi => hself i (by omega)]; exact hM.ground,
    by rw [spongeOf_congr hn4 fun i hi => hself i (by omega)]; exact hM.sp, hM.pend,
    by rw [hsw 336 (by decide)]; exact hM.off, hM.olt, hfr.mono fun q h => ?_,
    fun q hq => hVR2.ko q fun h => hq ⟨hv, h⟩, fun _ => hVR2, fun _ => by rw [hlen2, hel2]; exact hM.els hv⟩,
    hlen2, by rw [hlen2, hfull]; exact hlt, hw.keep hF hwd, hS⟩
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨hv, h⟩)
  · exact .inr (.inr ⟨hv, h⟩)

end

end X86.Pilot.ReplaySc
