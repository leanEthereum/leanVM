module

public import X86.Pilot.LeafBalanceDropDefs

/-!
# `prove_balance`: the drop's pieces between walks

`stackKeep`: `Body` and `DM` through a walk writing the frame away from what `DM` reads (`limD`). `eNext`, `eBdry`:
the next tree's head, the boundary's cut (the claims' empty vector written). `freeAfter`: tree `t`'s levels' block
freed, `DM` at tree `t + 1`.
-/

namespace X86.Pilot.LeafBalanceDrop

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceFree
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt)

@[expose] public section

/-- The frame offsets (from `b0`) `DM` reads. -/
def avoidD : List (Nat × Nat) := [(48, 104), (1760, 1832), (2112, 2376)]

/-- A walk's writes missing the fixed words and what `DM` reads. -/
def limD (lim : List (Nat × Nat × Nat)) : Bool :=
  limFix lim && lim.all fun p => avoidD.all fun r => decide (p.2.2 ≤ r.1) || decide (r.2 ≤ p.2.1)

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem limD_fix {lim : List (Nat × Nat × Nat)} (h : limD lim = true) : limFix lim = true := by
  simp only [limD, Bool.and_eq_true] at h; exact h.1

theorem fwD (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limD lim = true)
    {q : BitVec 64} (hq : FW m lim q) :
    ¬(InRange (fa m 16) 56 q ∨ InRange (fa m 1728) 72 q ∨ InRange (fa m 2080) 264 q) := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  simp only [limD, Bool.and_eq_true, List.all_eq_true] at hlim
  have ha := hlim.2 p hp
  have a1 := ha (48, 104) (by simp [avoidD])
  have a2 := ha (1760, 1832) (by simp [avoidD])
  have a3 := ha (2112, 2376) (by simp [avoidD])
  simp only [Bool.or_eq_true, decide_eq_true_eq] at a1 a2 a3
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
  omega

/-- **`Body` and `DM` through a walk** writing the frame away from what they read. -/
theorem stackKeep (hpre : Pre C I K m) (hK : 32 ≤ K) {al : List V} {be : V} {zeta : List V} {t : Nat}
    {st st1 : MachineState} (hbd : Body K m st) (hdm : DM C I K m al be zeta t st.data.dmem)
    {lim : List (Nat × Nat × Nat)} (hlim : limD lim = true)
    (hf : SameOutside st.data.dmem st1.data.dmem (FW m lim)) (hk : Kept st.data.dmem st1.data.dmem)
    (hrsp : rspOf st1.data = B m) (hrbp : reg st1.data .rbp = reg st.data .rbp) (hdf : st1.data.df = st.data.df) :
    Body K m st1 ∧ DM C I K m al be zeta t st1.data.dmem := by
  have hlF := limD_fix hlim
  have hX : ∀ q, FW m lim q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => fwF_stack hpre hK hlF hq
  have hb' := LeafBalanceStepKit.Body.stackOnly hpre hbd hX hf hk (fwF_sv hpre hK hlF) (fwF_fix hpre hK hlF) hrsp
    (hrbp.trans hbd.rbp) (hdf.trans hbd.df)
  have hl : LiveK st.data.dmem st1.data.dmem := LiveK.of_eq (live_eq hf fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (hX _ hx) (inRange_add base_nw hi))
  have hag := Own.ag hdm.own hf (fun q hq => .inl (hX q hq)) (LeafBalanceStepKit.stack_ok hpre).1 hpre.psN
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hbd.psS q hq).2.1 (hX q hx)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf q fun hx => LeafBalanceStepKit.stack_notPs hpre (hX q hx) (StackOpenPs.inR_shift hq (by decide))
  have hlB := liveB hl hdm.own hag
  refine ⟨hb', DM.keep hdm (Nat.le_refl _) (fun q hq => hf q fun hx => fwD hpre hK hlim hx hq) hlB hag
    (Own.keep hdm.own hlB hag (fun q h => (ConstraintsProvePs.psBytes_congr hpsA q).mp h)
      fun q h => (LeafBalanceStepKit.psCap_congr hh q).mp h) hpsA⟩

/-- **The next tree's head** after a walk writing nothing. -/
theorem eNext (hpre : Pre C I K m) (hK : 32 ≤ K) {al : List V} {be : V} {zeta : List V} {t : Nat}
    {st st1 : MachineState} (hbd : Body K m st) (hdm : DM C I K m al be zeta t st.data.dmem) (ht : t < 3)
    (hpc : st1.pc = Host.addrOf (k + 1410)) (hf : SameOutside st.data.dmem st1.data.dmem (FW m []))
    (hk : Kept st.data.dmem st1.data.dmem) (hrsp : rspOf st1.data = B m) (hrbp : reg st1.data .rbp = reg st.data .rbp)
    (hdf : st1.data.df = st.data.df) (hr14 : reg st1.data .r14 = BitVec.ofNat 64 t) :
    CD C I k K m al be zeta t st1 :=
  have h := stackKeep hpre hK hbd hdm (by decide) hf hk hrsp hrbp hdf
  ⟨hpc, h.1, ht, hr14, h.2⟩

/-- **The boundary's cut** after the walk that writes the claims' empty vector. -/
theorem eBdry (hpre : Pre C I K m) (hK : 32 ≤ K) {al : List V} {be : V} {zeta : List V}
    {st st1 : MachineState} (hbd : Body K m st) (hdm : DM C I K m al be zeta 3 st.data.dmem)
    (hpc : st1.pc = Host.addrOf (k + 1441)) (hf : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 1440, 1464)]))
    (hk : Kept st.data.dmem st1.data.dmem) (hrsp : rspOf st1.data = B m) (hrbp : reg st1.data .rbp = reg st.data .rbp)
    (hdf : st1.data.df = st.data.df) (w0 : word st1.data.dmem (fa m 1408) = 0#64)
    (w8 : word st1.data.dmem (fa m 1416) = 8#64) (w16 : word st1.data.dmem (fa m 1424) = 0#64)
    (hrax : reg st1.data .rax = 0#64) (hrdx : reg st1.data .rdx = 0#64) (hr12 : reg st1.data .r12 = 8#64) :
    CB C I k K m al be zeta 0 [] st1 := by
  obtain ⟨hb1, hd1⟩ := stackKeep hpre hK hbd hdm (by decide) hf hk hrsp hrbp hdf
  have hcap : capAt st1.data.dmem (fa m 1408) = 0 := by unfold capAt; rw [w0]; rfl
  have hptr : ptrAt st1.data.dmem (fa m 1408) = 8#64 := by unfold ptrAt; rw [fa_add]; exact w8
  have hlen : lenAt st1.data.dmem (fa m 1408) = 0 := by unfold lenAt; rw [fa_add, w16]; rfl
  have hz : nz [blkR st1.data.dmem (fa m 1408) 16] = [] := nz_zero (by simp only [blkR, blkAt, hcap]; rfl)
  have ho := hd1.own
  rw [dropBlks_three] at ho
  refine ⟨hpc, hb1, by decide, hrax, by rw [hr12, hptr], hrdx, hd1.zt,
    ⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; decide, fun h => absurd hcap h⟩, by rw [hlen]; rfl,
      by simp only [List.length_nil, List.range_zero]; rfl⟩, hd1.tr, Own.perm ho (List.Perm.of_eq ?_), hd1.cont⟩
  rw [nz_append, nz_append, nz_cons _ [_], hz, List.append_nil]
  rfl

/-- **Tree `t`'s levels' block freed**: `free`'s precondition at the call, and after it `Body` and `DM` at tree
`t + 1`. -/
theorem freeAfter (hpre : Pre C I K m) (hK : 32 ≤ K) {al : List V} {be : V} {zeta : List V} {t : Nat}
    {st : MachineState} {d1 : MachineData} (h : CD C I k K m al be zeta t st)
    (hcap : capAt st.data.dmem (fa m (1728 + 24 * t)) ≠ 0)
    (hf1 : SameOutside st.data.dmem d1.dmem (FW m [(0, 24, 32)])) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = ptrAt st.data.dmem (fa m (1728 + 24 * t)))
    (hrbp1 : reg d1 .rbp = reg st.data .rbp) (hdf1 : d1.df = st.data.df) :
    FreePre d1 ∧ ∀ st2 : MachineState, FreePost d1 st2.data → rspOf st2.data = B m →
      Body K m st2 ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) ∧
        DM C I K m al be zeta (t + 1) st2.data.dmem := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨sNw, -⟩ := LeafBalanceStepKit.stack_ok hpre
  have hv := (h.dm.lvs t (Nat.le_refl _) h.lt).1
  obtain ⟨o1, -, -, o3, o5, -⟩ := hv.own hcap
  have hblk : blkR st.data.dmem (fa m (1728 + 24 * t)) 48 =
      (ptrAt st.data.dmem (fa m (1728 + 24 * t)), capAt st.data.dmem (fa m (1728 + 24 * t)) * 48) := by
    simp only [blkR, blkAt, hcap, ite_false]
  have e : ∀ (A B' : List (BitVec 64 × Nat)) (z x : BitVec 64 × Nat), A ++ z :: x :: B' = (A ++ [z]) ++ x :: B' :=
    fun A B' z x => by simp only [List.append_assoc, List.singleton_append]
  have e' : ∀ (A B' : List (BitVec 64 × Nat)) (z : BitVec 64 × Nat), (A ++ [z]) ++ B' = A ++ z :: B' :=
    fun A B' z => by simp only [List.append_assoc, List.singleton_append]
  have hown := h.dm.own
  rw [dropBlks_cons _ _ h.lt, hblk, e] at hown
  have hn : capAt st.data.dmem (fa m (1728 + 24 * t)) * 48 ≠ 0 := Nat.mul_ne_zero hcap (by decide)
  have hmem := List.mem_append_right (treeBlks st.data.dmem (fa m 2080) ++ [ztBlk st.data.dmem m])
    (List.mem_cons_self (a := (ptrAt st.data.dmem (fa m (1728 + 24 * t)),
      capAt st.data.dmem (fa m (1728 + 24 * t)) * 48)) (l := dropBlks st.data.dmem m (t + 1)))
  refine ⟨freePre hpre hK h.bd hown hmem hn o5 (lim := [(0, 24, 32)]) (by decide) hf1 hk1 hs1 hdi hdf1,
    fun st2 hq hrsp2 => ?_⟩
  obtain ⟨hb2, hcs, hf, hl, hownK, hag, hpsA⟩ := afterFree hpre hK h.bd hown hn o1 (lim := [(0, 24, 32)])
    (by decide) hf1 hk1 hs1 hdi hrbp1 hdf1 hq hrsp2
  rw [e'] at hownK hag
  have hown0 : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ ztBlk st.data.dmem m ::
      dropBlks st.data.dmem m (t + 1)) := by
    have ho := h.dm.own
    rw [dropBlks_cons _ _ h.lt] at ho
    exact Own.sub ho (List.Sublist.append_left (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)) _)
  refine ⟨hb2, hcs, DM.keep h.dm (Nat.le_succ t) (fun q hq => hf q fun hx => ?_) (liveB hl hown0 hag) hag hownK
    hpsA⟩
  have hq' := hq
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)] at hq'
  have hS : InRange (Stack K m).1 (Stack K m).2 q := by rw [inStack_iff hpre, g4, g5]; omega
  have hSb : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  rcases hx with h1 | h1 | h1 | h1
  · exact fwD hpre hK (by decide) h1 hq
  · exact LeafBalanceStepKit.apart_notIn (Own.apart hown hmem hn (b := Stack K m) (by simp) hSb) o3 sNw h1 hS
  · exact LeafBalanceStepKit.stack_notBase hpre hS h1
  · have := (win_bw hpre hK hs1 (q := q) (by unfold InRange at h1 ⊢; omega)).2
    omega

end

end

end X86.Pilot.LeafBalanceDrop
