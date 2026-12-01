module

public import X86.Pilot.T0FamKit
public import X86.Pilot.LeafBalanceDispDefs

/-!
# Per-family facts for thread 0's dispatch bridge, 6

`LeafBalanceRound.famP` (`gkr::Layer::pass`'s task, `New_call_48a0ed0b`): `Reads` (the closure, the captures'
chain, the views, the trees, `eq`'s header), the task's entry, the stack within a worker's, the empty dispatch's
outputs. Everything is stated at the task's view of the entry (`dv`), whose memory is the entry's.
-/

namespace X86.Pilot.T0Fam6

open Std X86 X86.End X86.Pilot.DispatchKit X86.Pilot.PoolEnd X86.Pilot.T0Bridge X86.Pilot.T0FamKit
  X86.Pilot.LeafBalanceRound X86.Pilot.NC13Model

@[expose] public section

/-- The bytes `famP` reads, at a task view `W`. -/
def K13 (W : MachineData) (p : BitVec 64) : Prop :=
  InRange (clP W) 40 p ∨ InRange (nP W) 8 p ∨ InRange (bP W) 8 p ∨ InRange (fP W) 16 p ∨ InRange (gP W) 40 p ∨
    InRange (viewsP W) 96 p ∨ InRange (treesP W) 144 p ∨ InRange (eqPP W) 8 p ∨
    (eqS W ≠ 0 ∧ InRange (eqS W) 56 p)

theorem at8_ag {W : MachineData} {d' : DataMem} {a : BitVec 64} {n o : Nat} (hn : n ≤ 2 ^ 64) (ho : o + 8 ≤ n)
    (hr : ∀ p, InRange a n p → d'.get? p = W.dmem.get? p) : at8 { W with dmem := d' } a o = at8 W a o :=
  wag hn ho hr

/-- `famP`'s inputs and outputs at a task view `W`. -/
def roP' [XHostV] (W : MachineData) (q : BitVec 64) : Prop :=
  (∃ x ∈ env0 W, InRange x.1 x.2 q) ∨
    (∃ t < 3, InRange (rowsP W t) (16 * (rowsN W t).toNat) q ∨ InRange (onesP W t) (16 * onesN W t) q) ∨
    InRange AccReduce.T 16 q ∨
    (eqS W ≠ 0 ∧ (InRange (eqS W) 56 q ∨ InRange (eqW W 8) (16 * (eqW W 16).toNat) q ∨
      InRange (eqW W 32) (16 * (eqW W 40).toNat) q))

def outP' (W : MachineData) (s e : Nat) (q : BitVec 64) : Prop :=
  InRange (outB W + BitVec.ofNat 64 (192 * s)) (192 * (e - s)) q ∨
    ∃ b task t j, s ≤ b ∧ b < e ∧ Grp W b task t j ∧ InRange (grA W t task j) 1024 q

section

variable {W : MachineData} {d' : DataMem}
  (h : ∀ p, K13 W p → d'.get? p = W.dmem.get? p)

include h

theorem cl_ag {o : Nat} (ho : o + 8 ≤ 40) : cw { W with dmem := d' } o = cw W o :=
  at8_ag (by decide) ho fun p hp ↦ h p (.inl hp)

theorem nT_ag : nT { W with dmem := d' } = nT W := by
  unfold nT
  have e : nP { W with dmem := d' } = nP W := cl_ag h (o := 8) (by decide)
  rw [e]
  exact at8_ag (by decide) (by decide) fun p hp ↦ h p (.inr (.inl hp))

theorem nBl_ag : nBl { W with dmem := d' } = nBl W := by
  unfold nBl
  have e : bP { W with dmem := d' } = bP W := cl_ag h (o := 16) (by decide)
  rw [e]
  exact at8_ag (by decide) (by decide) fun p hp ↦ h p (.inr (.inr (.inl hp)))

theorem fP_ag : fP { W with dmem := d' } = fP W := cl_ag h (o := 24) (by decide)

theorem viewsP_ag : viewsP { W with dmem := d' } = viewsP W := by
  unfold viewsP
  rw [fP_ag h]
  exact at8_ag (by decide) (by decide) fun p hp ↦ h p (.inr (.inr (.inr (.inl hp))))

theorem gP_ag : gP { W with dmem := d' } = gP W := by
  unfold gP
  rw [fP_ag h]
  exact at8_ag (by decide) (by decide) fun p hp ↦ h p (.inr (.inr (.inr (.inl hp))))

theorem gw_ag {o : Nat} (ho : o + 8 ≤ 40) : gw { W with dmem := d' } o = gw W o := by
  unfold gw
  rw [gP_ag h]
  exact at8_ag (by decide) ho fun p hp ↦ h p (.inr (.inr (.inr (.inr (.inl hp)))))

theorem vw_ag {t o : Nat} (ht : t < 3) (ho : o + 8 ≤ 32) : vw { W with dmem := d' } t o = vw W t o := by
  unfold vw
  rw [viewsP_ag h]
  exact at8_ag (by decide) (by omega) fun p hp ↦ h p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))

theorem treesP_ag : treesP { W with dmem := d' } = treesP W := gw_ag h (o := 0) (by decide)

theorem tw_ag {t o : Nat} (ht : t < 3) (ho : o + 8 ≤ 48) : tw { W with dmem := d' } t o = tw W t o := by
  unfold tw
  rw [treesP_ag h]
  exact at8_ag (by decide) (by omega) fun p hp ↦ h p (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))

theorem eqPP_ag : eqPP { W with dmem := d' } = eqPP W := gw_ag h (o := 32) (by decide)

theorem eqS_ag : eqS { W with dmem := d' } = eqS W := by
  unfold eqS
  rw [eqPP_ag h]
  exact at8_ag (by decide) (by decide) fun p hp ↦ h p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))

theorem eqW_ag {o : Nat} (hne : eqS W ≠ 0) (ho : o + 8 ≤ 56) : eqW { W with dmem := d' } o = eqW W o := by
  unfold eqW
  rw [eqS_ag h]
  exact at8_ag (by decide) ho fun p hp ↦ h p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hne, hp⟩))))))))

theorem env0_ag : env0 { W with dmem := d' } = env0 W := by
  have e0 : clP { W with dmem := d' } = clP W := rfl
  have e1 : nP { W with dmem := d' } = nP W := cl_ag h (o := 8) (by decide)
  have e2 : bP { W with dmem := d' } = bP W := cl_ag h (o := 16) (by decide)
  have e3 : chunkP { W with dmem := d' } = chunkP W := gw_ag h (o := 8) (by decide)
  have e4 : spanP { W with dmem := d' } = spanP W := gw_ag h (o := 16) (by decide)
  have e5 : rP { W with dmem := d' } = rP W := gw_ag h (o := 24) (by decide)
  unfold env0
  rw [e0, e1, e2, fP_ag h, gP_ag h, viewsP_ag h, treesP_ag h, e3, e4, e5, eqPP_ag h]


theorem ro_ag [XHostV] (q : BitVec 64) : roP' { W with dmem := d' } q = roP' W q := by
  have hex : (∃ t < 3, InRange (rowsP { W with dmem := d' } t) (16 * (rowsN { W with dmem := d' } t).toNat) q ∨
        InRange (onesP { W with dmem := d' } t) (16 * onesN { W with dmem := d' } t) q) ↔
      (∃ t < 3, InRange (rowsP W t) (16 * (rowsN W t).toNat) q ∨ InRange (onesP W t) (16 * onesN W t) q) :=
    exists_congr fun t ↦ and_congr_right fun ht ↦ by
      unfold rowsP rowsN onesP onesN
      rw [tw_ag h ht (o := 8) (by decide), tw_ag h ht (o := 16) (by decide), tw_ag h ht (o := 32) (by decide),
        tw_ag h ht (o := 40) (by decide)]
  have hq : (eqS { W with dmem := d' } ≠ 0 ∧
        (InRange (eqS { W with dmem := d' }) 56 q ∨
          InRange (eqW { W with dmem := d' } 8) (16 * (eqW { W with dmem := d' } 16).toNat) q ∨
          InRange (eqW { W with dmem := d' } 32) (16 * (eqW { W with dmem := d' } 40).toNat) q)) =
      (eqS W ≠ 0 ∧ (InRange (eqS W) 56 q ∨ InRange (eqW W 8) (16 * (eqW W 16).toNat) q ∨
        InRange (eqW W 32) (16 * (eqW W 40).toNat) q)) := by
    by_cases hz : eqS W = 0
    · rw [eqS_ag h]
      simp only [hz, ne_eq, not_true, false_and]
    · rw [eqS_ag h, eqW_ag h hz (o := 8) (by decide), eqW_ag h hz (o := 16) (by decide),
        eqW_ag h hz (o := 32) (by decide), eqW_ag h hz (o := 40) (by decide)]
  unfold roP'
  rw [env0_ag h, hex, hq]

theorem out_ag (s e : Nat) (q : BitVec 64) : outP' { W with dmem := d' } s e q = outP' W s e q := by
  have hg : ∀ b task t j, (Grp { W with dmem := d' } b task t j ∧
        InRange (grA { W with dmem := d' } t task j) 1024 q) ↔
      (Grp W b task t j ∧ InRange (grA W t task j) 1024 q) :=
    fun b task t j ↦ by
      by_cases ht : t < 3
      · have vwe : ∀ o, o + 8 ≤ 32 → vw { W with dmem := d' } t o = vw W t o := fun o ho ↦ vw_ag h ht ho
        have hb : bLo { W with dmem := d' } b = bLo W b := by unfold bLo; rw [nT_ag h, nBl_ag h]
        have hb2 : bHi { W with dmem := d' } b = bHi W b := by unfold bHi; rw [nT_ag h, nBl_ag h]
        have hn : nGr { W with dmem := d' } t task = nGr W t task := by
          unfold nGr chN chRem
          rw [vwe 8 (by decide), vwe 16 (by decide), vwe 24 (by decide)]
        have hga : grA { W with dmem := d' } t task j = grA W t task j := by
          unfold grA chP
          rw [vwe 24 (by decide), vwe 0 (by decide), vwe 8 (by decide)]
        have hs : sOf { W with dmem := d' } = sOf W := rfl
        have he : eOf { W with dmem := d' } = eOf W := rfl
        simp only [Grp, hb, hb2, hn, hga, hs, he]
      · simp only [Grp, ht, and_false, false_and]
  have hex : (∃ b task t j, s ≤ b ∧ b < e ∧ Grp { W with dmem := d' } b task t j ∧
        InRange (grA { W with dmem := d' } t task j) 1024 q) ↔
      (∃ b task t j, s ≤ b ∧ b < e ∧ Grp W b task t j ∧ InRange (grA W t task j) 1024 q) :=
    exists_congr fun b ↦ exists_congr fun task ↦ exists_congr fun t ↦ exists_congr fun j ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ hg b task t j
  unfold outP'
  rw [hex]
  have eo : outB { W with dmem := d' } = outB W := cl_ag h (o := 32) (by decide)
  rw [eo]

end

/-- **`famP` reads the closure, the captures' chain, the views, the trees and `eq`'s header.** -/
theorem reads_famP [XHostV] : Reads famP fun m p ↦ K13 (dv m) p := by
  intro c d d' h
  have h0 : ∀ p, K13 (dv { c with dmem := d }) p → d'.get? p = d.get? p := h
  generalize hW : dv { c with dmem := d } = W at h0
  have hd : W.dmem = d := by rw [← hW]; rfl
  have hW' : dv { c with dmem := d' } = { W with dmem := d' } := by rw [← hW]; rfl
  have h' : ∀ p, K13 W p → d'.get? p = W.dmem.get? p := fun p hp ↦ by rw [hd]; exact h0 p hp
  refine ⟨?_, ?_, rfl⟩
  · funext q
    show roP' (dv { c with dmem := d' }) q = roP' (dv { c with dmem := d }) q
    rw [hW, hW']
    exact ro_ag h' q
  · funext s e q
    show outP' (dv { c with dmem := d' }) s e q = outP' (dv { c with dmem := d }) s e q
    rw [hW, hW']
    exact out_ag h' s e q

theorem stack_famP [XHostV] : famP.S + 88 ≤ poolStackBytes := by
  show 8192 + 88 ≤ poolStackBytes
  decide

theorem ro0_famP [XHostV] (m : MachineData) : DispatchKit.nOf m = 0 → ∀ p, famP.out m 0 0 p → ¬ famP.ro m p :=
  fun _ _ ho ↦ by
    rcases ho with h1 | ⟨b, _, _, _, _, hb, _⟩
    · exact absurd h1 no0
    · omega

end

end X86.Pilot.T0Fam6
