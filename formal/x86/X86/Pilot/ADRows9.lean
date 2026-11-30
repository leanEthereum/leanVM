module

public import X86.Pilot.ADRows8

/-!
# `aggregate_deferred_claims`'s rows: after `__rust_alloc` (`ra_gen`)

From a cut through a walk writing the return slot: the fresh block joins the extra blocks; the vectors and the frame's
bytes above the return slot kept.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`__rust_alloc(size, 8)`** from the frame. -/
theorem ra_pre (hpre : Pre K Kc m) {d : MachineData} (hwin : Mapped d.dmem (W K m) (stack + K + 8))
    (hdf : d.df = false) (hsp : rspOf d = R0 m) (hsi : reg d .rsi = BitVec.ofNat 64 8) : RustAlloc.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hW : (RustAlloc.W d).toNat = (R0 m).toNat - (stack + 32) := by
    unfold RustAlloc.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have g := hpre.stk.wG
  unfold Apart at g
  have e1 : (W K m).toNat ≤ (RustAlloc.W d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (RustAlloc.W d).toNat + (stack + 40) ≤ (rspOf m).toNat + 8 := by omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre hwin e1 e2
  refine ⟨?_, by rw [hsp]; omega_only [hr0, h1, h2, h4], hWp.1, hWp.2,
    by unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g], hdf⟩
  unfold RustAlloc.alignOf; rw [hsi]; rfl

/-- **After `__rust_alloc`** of `N` bytes (from a cut through a walk writing the return slot): the block joins the
extra blocks; the vectors and the frame's bytes above the return slot kept. -/
theorem ra_gen (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hB : Body K m st) {hs : List (BitVec 64)}
    (hhs : ∀ v ∈ hs, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256) (hH : Heap K m st.data.dmem hs [])
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hN0 : (reg st1.data .rdi).toNat ≠ 0) (hq : NonNull RustAlloc.Post st1.data st2.data) :
    Body K m st2 ∧ Heap K m st2.data.dmem hs [(reg st2.data .rax, (reg st1.data .rdi).toNat)] ∧
      reg st2.data .rax ≠ 0 ∧ Mapped st2.data.dmem (reg st2.data .rax) (reg st1.data .rdi).toNat ∧
      NoWrap (reg st2.data .rax) (reg st1.data .rdi).toNat ∧
      (∀ i < (reg st1.data .rdi).toNat, st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none) ∧
      (∀ v ∈ hs, vecV st2.data.dmem v = vecV st.data.dmem v) ∧
      (∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → st2.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ st2.data.df = st1.data.df := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  obtain ⟨⟨-, hnz, hsv2⟩, hP0⟩ := hq
  obtain ⟨hF, -, hA, hf2⟩ := hnz hP0
  generalize hP : reg st2.data .rax = P at hF hA hf2 hP0
  generalize hN : RustAlloc.sizeOf st1.data = N at hF hA hf2
  have hN' : (reg st1.data .rdi).toNat = N := hN
  rw [hN'] at hN0 ⊢
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hB.ko.trans hk1
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hW : (RustAlloc.W st1.data).toNat = (R0 m).toNat - (stack + 32) := by
    unfold RustAlloc.W; rw [hsp1, toNat_below (by omega_only [h4, hr0, h1, h2])]
  -- What `__rust_alloc` writes, as numbers.
  have hYc : ∀ q, (InRange P N q ∨ InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q) →
      InRange P N q ∨ InRange base size q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := fun q h => by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rw [inRange_iff (by omega_only [hW, hr0, h1, h2, h3]), hW] at h
      exact .inr (.inr ⟨by omega_only [h, hw, hw4, hr0, h1, h2], by omega_only [h, hr0, h1, h2]⟩)
  have hnY : ∀ q, (st1.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) →
      ¬(InRange P N q ∨ InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q) := fun q a b e h => by
    rcases hYc q h with h | h | h
    · rw [fresh_in hF.2.1 h] at a; exact absurd a (by decide)
    · exact b h
    · exact e h
  have hwY : ∀ q, (R0 m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬(InRange P N q ∨ InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q) := fun q a b => by
    obtain ⟨nb, hm1⟩ := win_ok hpre hko1 (q := q) (by omega_only [a, hw4]) b
    exact hnY q hm1 nb (by omega_only [a])
  have hYb : ∀ q, (InLim m [(0, 0, 8)] q ∨
      (InRange P N q ∨ InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q)) →
      Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none := fun q h => by
    rcases h with h | h
    · have := hlim q h; exact .inl (lo_nat hpre (by omega) (by omega))
    · rcases hYc q h with h | h | h
      · refine .inr (.inr (.inl ?_))
        cases hq : st.data.dmem.get? q with
        | none => rfl
        | some b =>
          have := hk1 q (by rw [hq]; rfl); rw [fresh_in hF.2.1 h] at this; exact absurd this (by decide)
      · exact .inr (.inl h)
      · exact .inl ⟨h.1, by omega_only [h, hs', hr0]⟩
  have hlvP : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq1 => by
    refine hA.keep q fun he => ?_
    have := hF.2.1 0 (by omega)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq1
    exact absurd hq1 (by decide)
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := fun q =>
    live_eq hf1 (fun i hi hx => win_reg hpre (by have := hlim _ hx; omega) (by have := hlim _ hx; omega) i hi rfl) q
  have hlvB : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
    (hlvP q (hk1 q hq)).trans (hlv1 q)
  have hf12 := hf1.trans hf2
  have hB2 : Body K m st2 :=
    body_alloc (pc := st2.pc) hpre hB hf12 hYb (hk1.trans hsv2.2.1) (hsv2.2.2.trans hdf1) hsp2' hlvB
  have hH1 : Heap K m st1.data.dmem hs [] := heap_lo hpre hH hf1
    (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩) (fun v hv i hi hx => by
      have := hlim _ hx
      rcases hhs v hv with rfl | ⟨o, rfl, ho⟩
      · exact sv_win hpre (q := sv m + BitVec.ofNat 64 i) ⟨by omega, by omega⟩ i hi rfl
      · rw [faI_nat hpre (by omega)] at this; omega) hk1
  have hhd : ∀ v ∈ hs, ∀ i < 24, ¬(InRange P N (v + BitVec.ofNat 64 i) ∨ InRange base size (v + BitVec.ofNat 64 i) ∨
      InRange (RustAlloc.W st1.data) (stack + 32) (v + BitVec.ofNat 64 i)) := fun v hv i hi h => by
    rcases hhs v hv with rfl | ⟨o', rfl, ho'⟩
    · have hvn := hpre.sNw
      unfold NoWrap at hvn
      have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      have hin : InRange (sv m) 24 (sv m + BitVec.ofNat 64 i) := by rw [inRange_iff hvn, e]; omega
      obtain ⟨hm0, -, hnb⟩ := sums_byte hpre (.inl hin)
      have hsm1 : (st1.data.dmem.get? (sv m + BitVec.ofNat 64 i)).isSome :=
        fix_map hpre hko1 (sv m, 24) (by simp [fixL]) (X86.Pilot.ADWt.sv_ne_base hpre) i hi
      have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      unfold Apart at aSW
      exact hnY _ hsm1 hnb (by rw [e]; omega) h
    · have e := faI_nat hpre (o := o') (i := i) (by omega)
      exact hwY _ (by rw [e]; omega) (by rw [e]; omega) h
  have hel : ∀ v ∈ hs, ∀ i < 16 * lenAt st1.data.dmem v,
      ¬(InRange P N (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange base size (ptrAt st1.data.dmem v + BitVec.ofNat 64 i) ∨
        InRange (RustAlloc.W st1.data) (stack + 32) (ptrAt st1.data.dmem v + BitVec.ofNat 64 i)) :=
    fun v hv i hi h => by
    obtain ⟨hm1, nb, hout⟩ := elem_ok hpre hH1 hv hi
    exact hnY _ hm1 nb (by omega) h
  have hhw : ∀ v ∈ hs, ∀ o, o ≤ 16 →
      word st2.data.dmem (v + BitVec.ofNat 64 o) = word st1.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
    hf2.word fun i hi hx => by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hhd v hv _ (by omega) hx
  have hold : ∀ u ∈ hs, VecAt st2.data.dmem u 16 ∧ blkR st2.data.dmem u 16 = blkR st1.data.dmem u 16 :=
    fun u hu => by
    have hu1 := hH1.vec u hu
    refine vec_keep hu1 (hhw u hu) (fun hc0 => hlvP _ ?_) hsv2.2.1
    have := (hu1.own hc0).2.2.1 0 (by have := hu1.capOk; omega)
    rwa [BitVec.add_zero] at this
  have hH2 : Heap K m st2.data.dmem hs [(P, N)] := heap_cons hpre hH1 hko1 hold (fun r hr => by simp at hr)
    (x := (P, N)) hF.2.1 hF.1 (fun _ => hF.2.2.2) (fun _ => hA.new)
  have hv1 := walk_vecs hpre hH hhs hf1
  refine ⟨hB2, hH2, hP0, hF.2.2.1, hF.1, fun i hi => ?_, fun v hv => (vecV_keep hf2 (hhd v hv) (hel v hv)).trans
    (hv1 v hv), fun q a b => (hf2 q (hwY q (by omega) b)).trans (hf1 q fun hx => by have := hlim q hx; omega),
    hsv2.1, hsv2.2.2⟩
  cases hq : st.data.dmem.get? (P + BitVec.ofNat 64 i) with
  | none => rfl
  | some b => have := hk1 _ (by rw [hq]; rfl); rw [hF.2.1 i hi] at this; exact absurd this (by decide)

end

end

end X86.Pilot.ADRows
