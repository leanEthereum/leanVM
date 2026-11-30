module

public import X86.Pilot.ADCallPre
public import X86.Pilot.ADWalks
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: the pushes and `hash_from_state`

What the entry's points keep (`EB`: what every cut keeps, the frame words, the count in R14, `sums`' vector), built at
the first return (`body_entry`, `heap_m`) and carried through writes below the saves (`eb_step`); the pushes and
`hash_from_state(label, 31, iv)` into the frame at 488 (`entry20`).
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims
open X86.Pilot.SampleVecModel

@[expose] public section

variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A byte between `R0 - 4000` and the saves is below the saves. -/
theorem lo_nat (hpre : Pre K Kc m) {q : BitVec 64} (h1 : (R0 m).toNat ≤ q.toNat + 4000)
    (h2 : q.toNat < (R0 m).toNat + 960) : Lo K m q := by
  obtain ⟨-, -, -, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, -, -, -, hs, hr, -⟩ := geo hpre
  exact ⟨by omega, by omega⟩

/-- `sums`' vector at the entry. -/
theorem heap_m (hpre : Pre K Kc m) : Heap K m m.dmem [sv m] [] := by
  refine ⟨fun v hv => ?_, ?_, ?_, fun r hr => by simp at hr⟩
  · rw [List.mem_singleton] at hv
    rw [hv]
    exact hpre.sVec
  · exact (List.Perm.pairwise_iff (fun h h1 h2 => Or.symm (h h2 h1))
      (List.perm_middle (l₁ := [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24)])
        (a := sBlk m) (l₂ := [(base, size)]))).mp hpre.wSep
  · intro r hr i hi hn
    simp only [List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hr
    subst hr
    refine absurd ?_ hn
    have hc := hpre.sVec.capOk
    have hb : (blkR m.dmem (sv m) 16).2 ≤ capAt m.dmem (sv m) * 16 := by
      show blkAt m.dmem (sv m) 16 ≤ _
      unfold blkAt
      split <;> omega
    have he : (sBlk m).2 = (blkR m.dmem (sv m) 16).2 := rfl
    show ((blkR m.dmem (sv m) 16).1 + BitVec.ofNat 64 i - (blkR m.dmem (sv m) 16).1).toNat < _
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega

/-- **What every cut keeps, at the first return**: the saves written, the frame's writes in the window. -/
theorem body_entry (hpre : Pre K Kc m) {d' : MachineData} {pc : Int64} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d'.dmem X) (hX : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat)
    (hsv : ∀ p ∈ svWs m, p.1 < 48 → word d'.dmem (SA m + BitVec.ofNat 64 p.1) = p.2)
    (hk : Kept m.dmem d'.dmem) (hdf : d'.df = m.df) (hsp : rspOf d' = G m) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, -, h3, hw, -, hs, -, h8⟩ := geo hpre
  have h16 : (rspOf m + 16#64).toNat = (rspOf m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
  refine ⟨hsp, fun p hp => ?_, ⟨?_, ?_⟩, hdf,
    hf.mono fun q hq => .inl ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩,
    KeptOut.of_kept hk _, fun q _ _ => live_eq hf (fun i hi hx => win_reg hpre (hX _ hx).1
      (by have := (hX _ hx).2; omega) i hi rfl) q⟩
  · by_cases h48 : p.1 < 48
    · exact hsv p hp h48
    · have hp' : p = (48, word m.dmem (rspOf m)) := by
        simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; simp at h48)
      subst hp'
      show word d'.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
      rw [show SA m + BitVec.ofNat 64 48 = rspOf m from BitVec.sub_add_cancel _ _]
      exact keepW hf (by omega) fun q h => .inl (by have := (hX q h).2; omega)
  · exact keepW hf (by rw [h8]; omega) fun q h => .inl (by rw [h8]; have := (hX q h).2; omega)
  · exact keepW hf (by rw [h16]; omega) fun q h => .inl (by rw [h16]; have := (hX q h).2; omega)
  · obtain ⟨a, b⟩ := hX q hq
    show InRange (W K m) (stack + K + 8) q
    rw [inRange_iff (by omega)]
    omega

/-- **What the entry's points keep.** -/
structure EB (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((16, piP m) :: wsT m)
  r14 : st.data.regs.get64 .r14 = reg m .r8
  hp : Heap K m st.data.dmem [sv m] []
  sm : SumsAt m st.data.dmem

/-- `sums`' header misses the window. -/
theorem sv_win (hpre : Pre K Kc m) {q : BitVec 64} (hq : (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) :
    ∀ i < 24, sv m + BitVec.ofNat 64 i ≠ q := by
  obtain ⟨h1, -, h3, hw, -⟩ := geo hpre
  have hA : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  have hn := hpre.sNw
  unfold Apart at hA
  unfold NoWrap at hn
  intro i hi he
  rw [← he, toNat_add_ofNat _ _ (by omega)] at hq
  omega

/-- **The entry's points, through writes below the saves** that miss the frame words. -/
theorem eb_step (hpre : Pre K Kc m) {st : MachineState} (hE : EB K m st) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hX2 : ∀ q, X q → q.toNat < (G m).toNat + 16 ∨ (G m).toNat + 176 ≤ q.toNat) (hk : Kept st.data.dmem d'.dmem)
    (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) (h14 : d'.regs.get64 .r14 = st.data.regs.get64 .r14) :
    EB K m ⟨d', pc⟩ := by
  obtain ⟨-, -, -, -, -, hs, -⟩ := geo hpre
  have hX3 : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hX q h; exact ⟨this.1, by have := this.2; omega⟩
  exact ⟨body_lo hpre hE.bd hf hX hk hdf hsp, ws_keep hpre hE.ws hf hX2 (by simp [wsT]), h14.trans hE.r14,
    heap_lo hpre hE.hp hf hX3 (fun v hv i hi hx => by
      rw [List.mem_singleton] at hv; subst hv; exact sv_win hpre (hX3 _ hx) i hi rfl) hk, sums_lo hpre hE.sm hf hX⟩

/-! ## The pushes and `hash_from_state` -/

/-- After `hash_from_state` (20): the label's hash lanes at 488. -/
structure A20 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 20)
  r13 : st.data.regs.get64 .r13 = fa m 488
  hs : ∀ j < 4, word st.data.dmem (fa m 488 + BitVec.ofNat 64 (8 * j)) = labH m j

omit [XHost] [AllocModel] in
theorem r0_fa (m : MachineData) {o o' : Nat} (h : o + 8 = o') : R0 m + BitVec.ofNat 64 o' = fa m o := by
  subst h; exact r0_add m o

theorem rsp_entry (hpre : Pre K Kc m) : rspOf m = R0 m + BitVec.ofNat 64 1008 := by
  obtain ⟨h1, -, h3, -, -, -, hr, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hr]
  have := w_le hpre
  omega

/-- **The pushes and `hash_from_state`** (0 to 20). -/
theorem entry20 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) :
    Eventually stepX (A20 k K m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨h1, -, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre (KeptOut.of_kept (Kept.refl m.dmem) _)
  let E := Env.ofMachine m [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 20)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp := rsp_entry hpre
  have hm : Match E S0 m := by match_with using [S0] [hrsp] []
  ok_split w0_ok with k0 hcx hdx hsi hdi hsp h13 h14 r0 w160 w176 w40 w24 w48 w960 w968 w976 w984 w992 w1000 hww
    hrg
  walk_open hp w0 hwf (show Host.addrOf k = Host.addrOf (k + 0) from rfl) hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem
      (InLim m [(0, 0, 8), (0, 24, 32), (0, 40, 56), (0, 160, 168), (0, 176, 184), (0, 960, 1008)]) :=
    frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 hdi).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = labA := (reg_of hm1 hsi).trans (trunc_eq (hpre.lab32 labA (by simp)))
  have hcx1 : reg st1.data .rcx = ivA := (reg_of hm1 hcx).trans (trunc_eq (hpre.lab32 ivA (by simp)))
  have hdx1 : reg st1.data .rdx = 31#64 := reg_of hm1 hdx
  have hlo1 : ∀ q, InLim m [(0, 0, 8), (0, 24, 32), (0, 40, 56), (0, 160, 168), (0, 176, 184), (0, 960, 1008)] q →
      (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 1008 := fun q ⟨p, hp, a, b⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at a b; exact ⟨by omega, by omega⟩)
  -- The run's invariants at the call: the read-only bytes kept (the walk writes the stack only).
  have hE1 : Env0 K m st1.data := ⟨fun r hr i hi => hf1 _ fun hx => by
      have := ro_lo hpre hr hi
      have := (hpre.roMap r hr).2
      have := ro_win hpre hr (by omega)
      obtain ⟨a, b⟩ := hlo1 _ hx
      unfold Apart NoWrap at *
      rw [toNat_add_ofNat _ _ (by omega)] at a b
      omega,
    hpre.stk.wMap.of_kept hk1, hm1.df.trans hpre.df⟩
  refine call_leaf hpc1 hc.hfs (hfs_pre hpre hE1 hsp1 hdi1 hsi1 hdx1 hcx1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hl2, hf2, hsv2⟩ := hq
  have hO : HashFromState.outOf st1.data = fa m 488 := hdi1
  have hF : (HashFromState.F st1.data).toNat = (R0 m).toNat - 832 := (below_r0 hpre hsp1 (by decide)).1
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := 488) (n := 32) (by decide)
  have hfr2 : ∀ q, (InRange (HashFromState.outOf st1.data) 32 q ∨ InRange (HashFromState.F st1.data) 832 q) →
      ((R0 m).toNat + 496 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 528) ∨
        ((R0 m).toNat - 832 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := by
    intro q h
    rcases h with h | h
    · rw [hO, inRange_iff (by omega), f0] at h; exact .inl ⟨by omega, by omega⟩
    · rw [inRange_iff (by omega), hF] at h; exact .inr ⟨by omega, by omega⟩
  have hf02 := hf1.trans hf2
  have hsp2' : rspOf st2.data = G m := by
    rw [hsp2, hsp1, ← r0_8]
  have hX02 : ∀ q, (InLim m [(0, 0, 8), (0, 24, 32), (0, 40, 56), (0, 160, 168), (0, 176, 184), (0, 960, 1008)] q ∨
      (InRange (HashFromState.outOf st1.data) 32 q ∨ InRange (HashFromState.F st1.data) 832 q)) →
      (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat := fun q h => by
    rcases h with h | h
    · have := hlo1 q h; omega
    · rcases hfr2 q h with h | h <;> omega
  -- A word of region 0 at offset `o` after the walk: the walk's value, kept by `hash_from_state`.
  have hw2 : ∀ o, 528 ≤ o → o + 8 ≤ 1032 → word st2.data.dmem (R0 m + BitVec.ofNat 64 o) =
      (loadSym w0.S0.mem 0 o 8).eval E := fun o ho ho' => by
    rw [keepW hf2 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q h => by
      rw [toNat_add_ofNat _ _ (by omega)]; rcases hfr2 q h with h | h <;> omega]
    exact hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl ho'
  have hwl2 : ∀ o, o + 8 ≤ 496 → word st2.data.dmem (R0 m + BitVec.ofNat 64 o) =
      (loadSym w0.S0.mem 0 o 8).eval E := fun o ho => by
    rw [keepW hf2 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q h => by
      rw [toNat_add_ofNat _ _ (by omega)]; rcases hfr2 q h with h | h <;> omega]
    exact hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl (by omega)
  have hSA : ∀ o o', 960 + o = o' → SA m + BitVec.ofNat 64 o = R0 m + BitVec.ofNat 64 o' := fun o o' ho => by
    subst ho
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hs, hr]
    omega
  refine ⟨⟨body_entry hpre hf02 hX02 (fun p hp _ => ?_) (hk1.trans hsv2.2.1) (hsv2.2.2.trans hm1.df) hsp2', ?_,
    ?_, ?_, sums_win hpre (fun _ _ => rfl) hf02 fun q h => ⟨(hX02 q h).1, by have := (hX02 q h).2; omega⟩⟩, hpc2, ?_,
    fun j hj => ?_⟩
  · simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show word _ (SA m + BitVec.ofNat 64 0) = _
      rw [hSA 0 960 rfl, hw2 960 (by decide) (by decide), w960]; rfl
    · show word _ (SA m + BitVec.ofNat 64 8) = _
      rw [hSA 8 968 rfl, hw2 968 (by decide) (by decide), w968]; rfl
    · show word _ (SA m + BitVec.ofNat 64 16) = _
      rw [hSA 16 976 rfl, hw2 976 (by decide) (by decide), w976]; rfl
    · show word _ (SA m + BitVec.ofNat 64 24) = _
      rw [hSA 24 984 rfl, hw2 984 (by decide) (by decide), w984]; rfl
    · show word _ (SA m + BitVec.ofNat 64 32) = _
      rw [hSA 32 992 rfl, hw2 992 (by decide) (by decide), w992]; rfl
    · show word _ (SA m + BitVec.ofNat 64 40) = _
      rw [hSA 40 1000 rfl, hw2 1000 (by decide) (by decide), w1000]; rfl
    · simp at *
  · intro p hp
    simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show word _ (G m + BitVec.ofNat 64 16) = _
      rw [show G m + BitVec.ofNat 64 16 = R0 m + BitVec.ofNat 64 24 from (r0_fa m rfl).symm, hwl2 24 (by decide),
        w24]; rfl
    · show word _ (G m + BitVec.ofNat 64 32) = _
      rw [show G m + BitVec.ofNat 64 32 = R0 m + BitVec.ofNat 64 40 from (r0_fa m rfl).symm, hwl2 40 (by decide),
        w40]; rfl
    · show word _ (G m + BitVec.ofNat 64 40) = _
      rw [show G m + BitVec.ofNat 64 40 = R0 m + BitVec.ofNat 64 48 from (r0_fa m rfl).symm, hwl2 48 (by decide),
        w48]; rfl
    · show word _ (G m + BitVec.ofNat 64 152) = _
      rw [show G m + BitVec.ofNat 64 152 = R0 m + BitVec.ofNat 64 160 from (r0_fa m rfl).symm, hwl2 160 (by decide),
        w160]; rfl
    · show word _ (G m + BitVec.ofNat 64 168) = _
      rw [show G m + BitVec.ofNat 64 168 = R0 m + BitVec.ofNat 64 176 from (r0_fa m rfl).symm, hwl2 176 (by decide),
        w176]; rfl
  · rw [hsv2.1 .r14 rfl, reg_of hm1 h14]; rfl
  · exact heap_lo hpre (heap_m hpre) hf02 (fun q h => by have := hX02 q h; omega)
      (fun v hv i hi hx => by
        rw [List.mem_singleton] at hv; subst hv
        exact sv_win hpre (by have := hX02 _ hx; omega) i hi rfl) (hk1.trans hsv2.2.1)
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]
    exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · rw [hO] at hl2
    rw [hl2 j hj]
    refine labH_of hsi1 hdx1 hcx1 (fun i hi => hE1.ro (labA, 31) (by simp [roL]) i hi)
      (fun i hi => hE1.ro (ivA, 200) (by simp [roL]) i hi) j

end

end X86.Pilot.ADEntry
