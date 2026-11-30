module

public import X86.Pilot.LeafBalanceRedDefs

/-!
# `prove_balance`: the reduce's cuts through its writes

`XR`'s bytes as numbers (`xr_num`): below the frame's base or in its scratch ranges 160, 672 and 1216, so every other
frame range, the saved registers' words and the owned blocks miss them. `Sh.keep`: the shared facts through writes in
`XR`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- `XR`'s bytes as numbers. -/
theorem xr_num (hpre : Pre C I K m) {q : BitVec 64} (h : XR K m q) :
    InRange (Stack K m).1 (Stack K m).2 q ∧ (q.toNat < (B m).toNat ∨
      ((B m).toNat + 160 ≤ q.toNat ∧ q.toNat < (B m).toNat + 352) ∨
      ((B m).toNat + 672 ≤ q.toNat ∧ q.toNat < (B m).toNat + 1056) ∨
      ((B m).toNat + 1216 ≤ q.toNat ∧ q.toNat < (B m).toNat + 1408)) := by
  rcases h with h | h | h | ⟨hs, hb⟩
  · rw [inF_iff hpre (by decide)] at h
    exact ⟨fr_stack hpre (by omega) (by omega), .inr (.inl (by omega))⟩
  · rw [inF_iff hpre (by decide)] at h
    exact ⟨fr_stack hpre (by omega) (by omega), .inr (.inr (.inl (by omega)))⟩
  · rw [inF_iff hpre (by decide)] at h
    exact ⟨fr_stack hpre (by omega) (by omega), .inr (.inr (.inr (by omega)))⟩
  · exact ⟨hs, .inl hb⟩

/-- A frame range missing the scratch ranges misses `XR`. -/
theorem xr_frame (hpre : Pre C I K m) {o n : Nat} (ho : o + n ≤ 2400)
    (hd : (decide (o + n ≤ 160) || decide (352 ≤ o)) && (decide (o + n ≤ 672) || decide (1056 ≤ o)) &&
      (decide (o + n ≤ 1216) || decide (1408 ≤ o)) = true) {q : BitVec 64} (hq : InRange (fa m o) n q) :
    ¬XR K m q := fun h => by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
  rw [inF_iff hpre ho] at hq
  obtain ⟨-, h⟩ := xr_num hpre h
  omega

theorem xr_sv (hpre : Pre C I K m) : ∀ p ∈ svWs m, ∀ i < 8, ¬XR K m (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) :=
  fun p hp i hi h => by
    have ho : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    obtain ⟨g1, g2, -⟩ := geo hpre
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    obtain ⟨-, h⟩ := xr_num hpre h
    rw [sa_toNat hpre (by omega)] at h
    omega

theorem xr_fix (hpre : Pre C I K m) : ∀ p ∈ fixW m, ∀ i < 8, ¬XR K m (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) :=
  fun p hp i hi h => by
    have ho : p.1 = 48 ∨ p.1 = 144 ∨ p.1 = 152 ∨ p.1 = 368 ∨ p.1 = 624 := by
      simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [b_add] at h
    obtain ⟨-, h⟩ := xr_num hpre h
    rw [fa_toNat hpre (by omega)] at h
    omega

/-- **The shared facts through writes in `XR`**, the RSP at the base, RBP and DF kept. -/
theorem Sh.keep (hpre : Pre C I K m) {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))}
    {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {Z : List (BitVec 64 × Nat)} {st st' : MachineState}
    (h : Sh C I K m al be point ls lam j r L chi Z st) {X : BitVec 64 → Prop} (hX : ∀ q, X q → XR K m q)
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hk : Kept st.data.dmem st'.data.dmem)
    (hrsp : rspOf st'.data = B m) (hrbp : reg st'.data .rbp = reg st.data .rbp) (hdf : st'.data.df = st.data.df) :
    Sh C I K m al be point ls lam j r L chi Z st' := by
  have hbd := h.rn.bd
  have hown := h.own
  have hS : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => (xr_num hpre (hX q hq)).1
  have hW : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨
      ∃ x ∈ rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z),
        InRange x.1 x.2 q := fun q hq => .inl (hS q hq)
  have hmiss := fun q hq => LeafBalanceRoot.owned_miss hpre hbd hown (hW q hq)
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => (hmiss _ hx).2.1 (inRange_add base_nw hi)
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hmiss q hx).2.2.1 hq
  have h280 : ∀ q, InRange (psR m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hmiss q hx).1 hq
  have hb : Body K m st' := LeafBalanceRoot.Body.ownedKeep hpre hbd hown hW hf hk
    (fun p hp i hi hx => xr_sv hpre p hp i hi (hX _ hx)) (fun p hp i hi hx => xr_fix hpre p hp i hi (hX _ hx))
    hrsp (hrbp.trans hbd.rbp) (hdf.trans hbd.df)
  have hag : ∀ x ∈ rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z),
      Ag st.data.dmem st'.data.dmem x.1 x.2 := fun x hx q hq => hf q fun hx' =>
    own_stack hpre hown hx hq (hS q hx')
  have hAgF : ∀ o n, o + n ≤ 2400 → ((decide (o + n ≤ 160) || decide (352 ≤ o)) &&
      (decide (o + n ≤ 672) || decide (1056 ≤ o)) && (decide (o + n ≤ 1216) || decide (1408 ≤ o))) = true →
      Ag st.data.dmem st'.data.dmem (fa m o) n :=
    fun o n ho hd q hq => hf q fun hx => xr_frame hpre ho hd hq (hX q hx)
  have hF : ∀ q, X q → ¬InRange (fa m 24) 16 q ∧ ¬InRange (fa m 64) 8 q ∧ ¬InRange (fa m 80) 40 q ∧
      ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 376) 168 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q := fun q hx =>
    ⟨fun hq => xr_frame hpre (by decide) (by decide) hq (hX q hx),
      fun hq => xr_frame hpre (by decide) (by decide) hq (hX q hx),
      fun hq => xr_frame hpre (by decide) (by decide) hq (hX q hx),
      fun hq => xr_frame hpre (by decide) (by decide) hq (hX q hx),
      fun hq => xr_frame hpre (by decide) (by decide) hq (hX q hx),
      fun hq => xr_frame hpre (by decide) (by decide) hq (hX q hx),
      fun hq => xr_frame hpre (by decide) (by decide) hq (hX q hx)⟩
  obtain ⟨hrn, hrcE, -⟩ := RN.keepAg (Z := spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z)
    h.rn hb hag (fun x _ _ => hlv x.1) hf hF (StackOpenPs.psOf_congr hpsA)
  have hQ : QAg m st.data.dmem st'.data.dmem := ⟨hAgF _ _ (by decide) (by decide), hAgF _ _ (by decide) (by decide),
    hAgF _ _ (by decide) (by decide), hAgF _ _ (by decide) (by decide), hAgF _ _ (by decide) (by decide),
    hAgF _ _ (by decide) (by decide)⟩
  have hmE : ∀ x ∈ eqBlks st.data.dmem m (eqOf point j), x ∈ rcBlks st.data.dmem m ++
      (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z) := fun x hx =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx))
  obtain ⟨hws, heq, heqB, hsp⟩ := keepQ2 hQ (fun x hx => ⟨hag x (hmE x hx), fun _ => hlv x.1⟩) hlv hk h.ws h.eq
    (fun t ht => (h.sp t ht).1)
  have hspB : spBlks st'.data.dmem m = spBlks st.data.dmem m := by
    unfold spBlks
    exact List.map_congr_left fun t ht => (hsp t (List.mem_range.mp ht)).2.2
  have hpsI := ConstraintsProvePs.psBytes_congr hpsA
  have hpcE := LeafBalanceStepKit.psCap_congr (LeafBalanceStepKit.hdr_of_280 h280)
  refine ⟨hrsp, hrn, hws, (hf _ fun hx => xr_frame hpre (o := 1408) (n := 1) (by decide) (by decide)
      (inF m (Nat.le_refl _) (by omega)) (hX _ hx)).trans h.tag, heq,
    fun t ht => ⟨(hsp t ht).1, (hsp t ht).2.1.trans (h.sp t ht).2⟩, fun x hx t ht => ?_, ?_⟩
  · have hmS : blkR st.data.dmem (fa m (544 + 24 * t)) 16 ∈ rcBlks st.data.dmem m ++
        (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j) ++ Z) :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)))
    have hh : Ag st.data.dmem st'.data.dmem (fa m (544 + 24 * t)) 24 := hAgF _ _ (by omega) (by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
    rw [(vec16_keep (h.sp t ht).1 hh (hag _ hmS) fun _ => hlv _).2.1]
    exact h.fold x hx t ht
  · rw [hrcE, hspB, heqB]
    exact LeafBalanceRoot.Own.keepK hown hlv hk (fun q hq => (hpsI q).mp hq) (fun q hq => (hpcE q).mp hq)

end

end

end X86.Pilot.LeafBalanceRound
