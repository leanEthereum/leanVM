module

public import X86.Pilot.LeafBalancePopKit

/-!
# `prove_balance`: the pop's two paths (665 to 701 or 718), the memory

`popNoFree`: the top's runs have no block, the walk writes the frame alone. `popFree`: the runs' block freed by `free`
between walk `wA` (the frame's length, the top's length and header words) and walk `wB` (the spills).
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceFree
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- The old length's word. -/
theorem lenWord {d : DataMem} {t n : Nat} (hn : lenAt d (fa m (1728 + 24 * t)) = n + 1) :
    word d (fa m (1744 + 24 * t)) = BitVec.ofNat 64 (n + 1) := by
  unfold lenAt at hn
  rw [fa_add, show 1728 + 24 * t + 16 = 1744 + 24 * t by omega] at hn
  rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [XHost] [AllocModel] in
theorem lenSub {d d' : DataMem} {t n : Nat} (hn : lenAt d (fa m (1728 + 24 * t)) = n + 1)
    (hx : word d' (fa m (1744 + 24 * t)) = word d (fa m (1744 + 24 * t)) - 1#64) (hlt : n < 2 ^ 64) :
    lenAt d' (fa m (1728 + 24 * t)) = n := by
  unfold lenAt
  rw [fa_add, show 1728 + 24 * t + 16 = 1744 + 24 * t by omega, hx, lenWord hn, BitVec.ofNat_add, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

/-- **The pop with no runs' block**: the frame written alone. -/
theorem popNoFree (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {t n : Nat} {st st1 : MachineState}
    (h : CR C I k K m al be t st) (hn : lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1)
    (hlim : limFix [(0, 40, 80), (0, 88, 96), (0, 144, 152), (0, 1776 + 24 * t, 1784 + 24 * t)] = true)
    (hf : SameOutside st.data.dmem st1.data.dmem
      (FW m [(0, 40, 80), (0, 88, 96), (0, 144, 152), (0, 1776 + 24 * t, 1784 + 24 * t)]))
    (hk : Kept st.data.dmem st1.data.dmem) (hrsp : rspOf st1.data = B m)
    (hrbp : reg st1.data .rbp = reg st.data .rbp) (hdf : st1.data.df = st.data.df)
    (wl : word st1.data.dmem (fa m (1744 + 24 * t)) = word st.data.dmem (fa m (1744 + 24 * t)) - 1#64)
    (w8 : word st1.data.dmem (fa m 8) = fa m (400 + 8 * t)) (w112 : word st1.data.dmem (fa m 112) = BitVec.ofNat 64 t)
    (w40 : word st1.data.dmem (fa m 40) = word st.data.dmem (fa m (1744 + 24 * t)))
    (w56 : word st1.data.dmem (fa m 56) = fa m (1728 + 24 * t))
    (w16 : word st1.data.dmem (fa m 16) =
      word st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)))
    (w32 : word st1.data.dmem (fa m 32) =
      ptrAt st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)))
    (w24 : word st1.data.dmem (fa m 24) =
      word st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 16)) :
    Pop C I K m al be t st1 ∧ topE st1.data.dmem m t = at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n) := by
  have ht := h.lt
  have hbd := h.bd
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨sNw, -⟩ := LeafBalanceStepKit.stack_ok hpre
  have hcO := (h.lvs t ht).1.capOk
  have hcl := (h.lvs t ht).1.le
  obtain ⟨A, B', heq, hmT, hmO, hmB, hmE, hmV, hperm⟩ := crSplit st.data.dmem m ht hn
  have hown : Own K m st.data.dmem (A ++ blkR st.data.dmem
      (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) 16 :: B') := heq ▸ h.own
  have hownS := Own.sub hown (List.Sublist.append_left (List.sublist_cons_self _ _) _)
  have hS := fun q (hq : FW m _ q) => fwF_stack hpre hK hlim hq
  have hbd' := LeafBalanceStepKit.Body.stackOnly hpre hbd hS hf hk (fwF_sv hpre hK hlim) (fwF_fix hpre hK hlim)
    hrsp (hrbp.trans hbd.rbp) (hdf.trans hbd.df)
  have hag := Own.ag hownS hf (fun q hq => .inl (hS q hq)) sNw hpre.psN
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => LeafBalanceStepKit.stack_notBase hpre (hS _ hx) (inRange_add base_nw hi)
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hbd.psS q hq).2.1 (hS q hx)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf q fun hx => LeafBalanceStepKit.stack_notPs hpre (hS q hx) (StackOpenPs.inR_shift hq (by decide))
  have hown' := Own.keep hownS (fun r _ _ => hlv _) hag (fun q h => (ConstraintsProvePs.psBytes_congr hpsA q).mp h)
    fun q h => (LeafBalanceStepKit.psCap_congr hh q).mp h
  have fAg : ∀ o w, o + w ≤ 2368 → 64 ≤ o → (o + w ≤ 112 ∨ 120 ≤ o) →
      (o + w ≤ 1744 + 24 * t ∨ 1752 + 24 * t ≤ o) → Ag st.data.dmem st1.data.dmem (fa m o) w :=
    fun o w h1 h2 h3 h4 q hq => hf q fun ⟨p, hp, l1, l2⟩ => by
      rw [inF_iff hpre (by omega)] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp only [] at l1 l2 <;> omega
  exact popOf h hn hbd' fAg (lenSub hn wl (by omega)) w8 w112 (w40.trans (lenWord hn)) w56 w16 w32 w24 hmT hmO
    hmB hmE hmV hperm hag (fun r _ _ => hlv _) hown' (StackOpenPs.psOf_congr hpsA)

/-- **The pop with a runs' block**: `free`'s precondition at the call, and after it and walk `wB`, `Pop`. -/
theorem popFree (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {t n : Nat} {st : MachineState}
    {d1 : MachineData} (h : CR C I k K m al be t st) (hn : lenAt st.data.dmem (fa m (1728 + 24 * t)) = n + 1)
    (hc : capAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) ≠ 0)
    (hlim : limFix [(0, 24, 32), (0, 56, 64), (0, 72, 80), (0, 88, 96), (0, 1776 + 24 * t, 1784 + 24 * t)] = true)
    (hf1 : SameOutside st.data.dmem d1.dmem
      (FW m [(0, 24, 32), (0, 56, 64), (0, 72, 80), (0, 88, 96), (0, 1776 + 24 * t, 1784 + 24 * t)]))
    (hk1 : Kept st.data.dmem d1.dmem) (hs1 : (rspOf d1).toNat = (B m).toNat - 8)
    (hdi : reg d1 .rdi = ptrAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24))
    (hrbp1 : reg d1 .rbp = reg st.data .rbp) (hdf1 : d1.df = st.data.df)
    (wl : word d1.dmem (fa m (1744 + 24 * t)) = word st.data.dmem (fa m (1744 + 24 * t)) - 1#64)
    (w40 : word d1.dmem (fa m 40) = word st.data.dmem (fa m (1744 + 24 * t)))
    (w56 : word d1.dmem (fa m 56) = fa m (1728 + 24 * t))
    (w24 : word d1.dmem (fa m 24) =
      word st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 16)) :
    FreePre d1 ∧ ∀ st2 : MachineState, FreePost d1 st2.data → rspOf st2.data = B m →
      (∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) ∧ Body K m st2 ∧
      ∀ st3 : MachineState,
        SameOutside st2.data.dmem st3.data.dmem (FW m [(0, 40, 56), (0, 64, 72), (0, 144, 152)]) →
        Kept st2.data.dmem st3.data.dmem → rspOf st3.data = B m → reg st3.data .rbp = reg st2.data .rbp →
        st3.data.df = st2.data.df → word st3.data.dmem (fa m 8) = fa m (400 + 8 * t) →
        word st3.data.dmem (fa m 112) = BitVec.ofNat 64 t →
        word st3.data.dmem (fa m 16) = word st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) →
        word st3.data.dmem (fa m 32) =
          ptrAt st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) →
        Pop C I K m al be t st3 ∧
          topE st3.data.dmem m t = at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n) := by
  have ht := h.lt
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨sNw, -⟩ := LeafBalanceStepKit.stack_ok hpre
  have hSb : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  have hcO := (h.lvs t ht).1.capOk
  have hcl := (h.lvs t ht).1.le
  obtain ⟨A, B', heq, hmT, hmO, hmB, hmE, hmV, hperm⟩ := crSplit st.data.dmem m ht hn
  have hrs : blkR st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) 16 =
      (ptrAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24),
        capAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) * 16) := by
    simp only [blkR, blkAt_eq]
  have hown : Own K m st.data.dmem (A ++
      (ptrAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24),
        capAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) * 16) :: B') := by
    rw [← hrs, ← heq]; exact h.own
  have hownS := Own.sub hown (List.Sublist.append_left (List.sublist_cons_self _ _) _)
  have hmem := List.mem_append_right A (List.mem_cons_self (a :=
    (ptrAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24),
      capAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) * 16)) (l := B'))
  have hn0 : capAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) * 16 ≠ 0 :=
    Nat.mul_ne_zero hc (by decide)
  have hrv := ((h.lvs t ht).2.2 n (by rw [← (h.lvs t ht).2.1, hn]; omega)).2.2.1
  obtain ⟨o1, -, -, o3, o5, -⟩ := hrv.own hc
  refine ⟨freePre hpre hK hbd hown hmem hn0 o5 hlim hf1 hk1 hs1 hdi hdf1, fun st2 hq hrsp2 => ?_⟩
  -- `free`'s frame, before `afterFree` consumes `hq`
  have hl1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fwF_stack hpre hK hlim hx) (inRange_add base_nw hi)
  obtain ⟨q1, -, -⟩ := hown.live _ hmem hn0
  have hlp : live d1.dmem (reg d1 .rdi) =
      some (capAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) * 16) := by
    rw [hdi, hl1]; exact q1
  obtain ⟨-, -, -, hfr, -⟩ := hq.2 _ hlp (by rw [hdi]; exact o1)
  rw [hdi] at hfr
  obtain ⟨hb2, hcs, hf, hl, hown2, hag2, hpsA2⟩ := afterFree hpre hK hbd hown hn0 o1 hlim hf1 hk1 hs1 hdi hrbp1
    hdf1 hq hrsp2
  refine ⟨hcs, hb2, fun st3 hf3 hk3 hrsp3 hrbp3 hdf3 w8 w112 w16 w32 => ?_⟩
  have hlimB : limFix [(0, 40, 56), (0, 64, 72), (0, 144, 152)] = true := by decide
  have hS := fun q (hq : FW m [(0, 40, 56), (0, 64, 72), (0, 144, 152)] q) => fwF_stack hpre hK hlimB hq
  have hbd3 := LeafBalanceStepKit.Body.stackOnly hpre hb2 hS hf3 hk3 (fwF_sv hpre hK hlimB)
    (fwF_fix hpre hK hlimB) hrsp3 (hrbp3.trans hb2.rbp) (hdf3.trans hb2.df)
  have hag3 := Own.ag hown2 hf3 (fun q hq => .inl (hS q hq)) sNw hpre.psN
  have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q :=
    live_eq hf3 fun i hi hx => LeafBalanceStepKit.stack_notBase hpre (hS _ hx) (inRange_add base_nw hi)
  have hpsA3 : ∀ q, PsBytes st2.data.dmem (psR m) q → st3.data.dmem.get? q = st2.data.dmem.get? q :=
    fun q hq => hf3 q fun hx => (hb2.psS q hq).2.1 (hS q hx)
  have hh3 : ∀ q, InRange (at' (psR m) 232) 48 q → st3.data.dmem.get? q = st2.data.dmem.get? q := fun q hq =>
    hf3 q fun hx => LeafBalanceStepKit.stack_notPs hpre (hS q hx) (StackOpenPs.inR_shift hq (by decide))
  have hown3 := Own.keep hown2 (fun r _ _ => hl3 _) hag3
    (fun q h => (ConstraintsProvePs.psBytes_congr hpsA3 q).mp h) fun q h => (LeafBalanceStepKit.psCap_congr hh3 q).mp h
  have hlB := liveB hl hownS hag2
  -- the frame
  have hS' : ∀ q : BitVec 64, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 2368 →
      InRange (Stack K m).1 (Stack K m).2 q := fun q l1 l2 => by rw [inStack_iff hpre, g4, g5]; omega
  have hR : ∀ q : BitVec 64, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 2368 →
      ¬InRange (ptrAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24))
        (capAt st.data.dmem (at' (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * n)) 24) * 16) q ∧
      ¬InRange base size q ∧ ¬InRange (win d1) stack q := fun q l1 l2 => by
    refine ⟨fun h1 => LeafBalanceStepKit.apart_notIn (Own.apart hown hmem hn0 (b := Stack K m) (by simp) hSb) o3 sNw
      h1 (hS' q l1 l2), LeafBalanceStepKit.stack_notBase hpre (hS' q l1 l2), fun h1 => ?_⟩
    have := (win_bw hpre hK hs1 (q := q) (by unfold InRange at h1 ⊢; omega)).2
    omega
  have fAg : ∀ o w, o + w ≤ 2368 → 64 ≤ o → (o + w ≤ 112 ∨ 120 ≤ o) →
      (o + w ≤ 1744 + 24 * t ∨ 1752 + 24 * t ≤ o) → Ag st.data.dmem st3.data.dmem (fa m o) w :=
    fun o w h1 h2 h3 h4 q hq => by
      rw [inF_iff hpre (by omega)] at hq
      have a1 : st2.data.dmem.get? q = st.data.dmem.get? q := hf q fun hx => by
        obtain ⟨r1, r2, r3⟩ := hR q (by omega) (by omega)
        rcases hx with ⟨p, hp, l1, l2⟩ | hx | hx | hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [] at l1 l2 <;> omega
        · exact r1 hx
        · exact r2 hx
        · exact r3 hx
      have a3 : st3.data.dmem.get? q = st2.data.dmem.get? q := hf3 q (by
        rintro ⟨p, hp, l1, l2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp only [] at l1 l2 <;> omega)
      exact a3.trans a1
  -- words `wA` wrote, through `free` and `wB`
  have w13 : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 8 ∨ 24 ≤ o) → (o + 8 ≤ 32 ∨ 40 ≤ o) → (o + 8 ≤ 112 ∨ 120 ≤ o) →
      word st3.data.dmem (fa m o) = word d1.dmem (fa m o) := fun o h1 h2 h3 h4 => by
    refine word_congr fun i hi => ?_
    have e : (fa m o + BitVec.ofNat 64 i).toNat = (B m).toNat + (o + i) := by
      rw [fa_add]; exact fa_toNat hpre (by omega)
    have a3 : st3.data.dmem.get? (fa m o + BitVec.ofNat 64 i) = st2.data.dmem.get? (fa m o + BitVec.ofNat 64 i) :=
      hf3 _ (by
        rintro ⟨p, hp, l1, l2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [e] at l1 l2
        rcases hp with rfl | rfl | rfl <;> simp only [] at l1 l2 <;> omega)
    have a2 : st2.data.dmem.get? (fa m o + BitVec.ofNat 64 i) = d1.dmem.get? (fa m o + BitVec.ofNat 64 i) :=
      hfr _ (by
        intro hx
        obtain ⟨r1, r2, r3⟩ := hR _ (by rw [e]; omega) (by rw [e]; omega)
        rcases hx with hx | hx | hx
        · exact r1 hx
        · exact r2 hx
        · exact r3 hx)
    exact a3.trans a2
  have wl3 := (w13 (1744 + 24 * t) (by omega) (by omega) (by omega) (by omega)).trans wl
  exact popOf h hn hbd3 fAg (lenSub hn wl3 (by omega)) w8 w112
    (((w13 40 (by omega) (by omega) (by omega) (by omega)).trans w40).trans (lenWord hn))
    ((w13 56 (by omega) (by omega) (by omega) (by omega)).trans w56) w16 w32
    ((w13 24 (by omega) (by omega) (by omega) (by omega)).trans w24) hmT hmO hmB hmE hmV hperm
    (fun r hr => (hag2 r hr).trans (hag3 r hr)) (fun r hr h0 => (hl3 _).trans (hlB r hr h0)) hown3
    ((StackOpenPs.psOf_congr hpsA3).trans (StackOpenPs.psOf_congr hpsA2))

end

end

end X86.Pilot.LeafBalanceRoot
