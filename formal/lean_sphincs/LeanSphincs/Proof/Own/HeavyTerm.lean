module

public import LeanSphincs.Proof.LargeBudget.HeavyTerm

@[expose] public section

/-! The heavy message at the adversary's own count, term level. The signer's scan is free, so the cached
digests of a signed message are not bounded by the paid queries: the total invariant counts the cached
digests of the live messages only (`TotalInvOwn`), two at a time, against the level. A heavy message is
only ever looked for among the live messages, and there it stays unique. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
  leanSphincs.Base.Domination leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-! ### The total count of the live messages -/

section CountOwn

variable (parameter : PublicParameter) (data : PublicData)

/-- The cached digests of two live messages plus the level stay bounded: every cached digest of a message
whose signature was not requested is a paid query. -/
def TotalInvOwn (Qtot : ℕ) (L : QueryLog SigningSpec) (s : State) (y : ℕ) : Prop :=
  ∀ m m' : Message, m ≠ m' → MsgLive L m → MsgLive L m' →
    cachedCount parameter data m s + cachedCount parameter data m' s + y ≤ Qtot

variable {parameter data} {Qtot : ℕ} {L : QueryLog SigningSpec} {s : State} {y : ℕ}

theorem TotalInv.own (hT : TotalInv parameter data Qtot s y) (L : QueryLog SigningSpec) :
    TotalInvOwn parameter data Qtot L s y := by
  intro m m' hne _ _
  have := cachedCount_add_le (parameter := parameter) (data := data) hne s
  unfold TotalInv at hT
  omega

theorem totalInvOwn_mono {y' : ℕ} (hy : y' ≤ y) (hT : TotalInvOwn parameter data Qtot L s y) :
    TotalInvOwn parameter data Qtot L s y' := by
  intro m m' hne hm hm'
  have := hT m m' hne hm hm'
  omega

theorem heavy_unique (hT : TotalInvOwn parameter data Qtot L s y) {m m' : Message} (hm : MsgLive L m)
    (hm' : MsgLive L m') (h : Heavy parameter data Qtot s m) (h' : Heavy parameter data Qtot s m') : m = m' := by
  by_contra hne
  have := hT m m' hne hm hm'
  unfold Heavy at h h'
  omega

theorem heavyMsg_eq_some_iff (hT : TotalInvOwn parameter data Qtot L s y) {l : List Message}
    (hl : ∀ m ∈ l, MsgLive L m) {h : Message} :
    heavyMsg parameter data Qtot s l = some h ↔ h ∈ l ∧ Heavy parameter data Qtot s h :=
  ⟨heavyMsg_some, fun hh => heavyMsg_eq_some hh.1 hh.2 fun m hm hmH =>
    heavy_unique hT (hl m hm) (hl h hh.1) hmH hh.2⟩

/-- A step that keeps the index block of every pair keeps the invariant. -/
theorem totalInvOwn_blocks {s' : State}
    (h : ∀ q : Pair, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (hT : TotalInvOwn parameter data Qtot L s y) : TotalInvOwn parameter data Qtot L s' y := by
  intro m m' hne hm hm'
  rw [cachedCount_congr (s := s) (s' := s') (m := m) (fun ρ => h (m, ρ)),
    cachedCount_congr (s := s) (s' := s') (m := m') (fun ρ => h (m', ρ))]
  exact hT m m' hne hm hm'

/-- A paid query that creates a pair adds one cached digest and takes one unit. -/
theorem totalInvOwn_withPair (hT : TotalInvOwn parameter data Qtot L s (y + 1)) (p : Pair)
    (hp0 : s.cache (pblk parameter data p firstCall) = none) (u : DigestCall → HashOutput) :
    TotalInvOwn parameter data Qtot L (withPair parameter data s p u) y := by
  intro m m' hne hm hm'
  have h := hT m m' hne hm hm'
  have hoth : ∀ m0 : Message, m0 ≠ p.1 →
      cachedCount parameter data m0 (withPair parameter data s p u) = cachedCount parameter data m0 s :=
    fun m0 h0 => cachedCount_congr fun ρ =>
      withPair_other_pair s p (m0, ρ) (fun h => h0 (congrArg Prod.fst h)) u firstCall
  have hself := cachedCount_withPair_self s p hp0 u
  by_cases h1 : m = p.1
  · have h2 : m' ≠ p.1 := fun h2 => hne (h1.trans h2.symm)
    rw [hoth m' h2, h1, hself]
    rw [h1] at h
    omega
  · rw [hoth m h1]
    by_cases h2 : m' = p.1
    · rw [h2, hself]
      rw [h2] at h
      omega
    · rw [hoth m' h2]
      omega

/-- A signing call keeps the level: its message leaves the live ones, and the digests of the other messages are
kept. -/
theorem totalInvOwn_sign {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
    {m : Message} (hT : TotalInvOwn parameter data Qtot L s y) (budget : ℕ)
    (out : Run HashInput Coordinate (Option Signature) × State)
    (hout : out ∈ support (interp tg initial model (signCostSource parameter data m) budget s))
    (r : Option Signature) : TotalInvOwn parameter data Qtot (L ++ [⟨m, r⟩]) out.2 y := by
  intro m1 m2 hne h1 h2
  obtain ⟨h1, hn1⟩ := msgLive_append.1 h1
  obtain ⟨h2, hn2⟩ := msgLive_append.1 h2
  rw [cachedCount_congr (s := s) (s' := out.2) (m := m1)
      (fun ρ => other_message_keptS tg initial model budget s out hout (m1, ρ) hn1 firstCall),
    cachedCount_congr (s := s) (s' := out.2) (m := m2)
      (fun ρ => other_message_keptS tg initial model budget s out hout (m2, ρ) hn2 firstCall)]
  exact hT m1 m2 hne h1 h2

end CountOwn

/-! ### A new pair, one term -/

section NewPairH

variable {parameter : PublicParameter} {data : PublicData} {Qtot : ℕ} {w : ℝ≥0∞}

/-- The cases of a new pair, at the level `y + 1`: either the light and heavy messages are the same before and
after, or the message of the pair is the heavy one after (heavy before, or light while no live message is
heavy). -/
theorem newPair_cases {s : State} {Ms : List Message} (hM : MInv parameter data s Ms) {y : ℕ}
    (L : QueryLog SigningSpec) (hT : TotalInvOwn parameter data Qtot L s (y + 1)) (p : Pair)
    (hp0 : s.cache (pblk parameter data p firstCall) = none) (excl : Pair → Prop)
    (f : Multiset View → ℝ≥0∞) (d : Multiset View) (n : ℕ) :
    ((∀ u I, baseH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n I =
        valH parameter data w (withPair parameter data s p u) excl
          (lightMsgs parameter data Qtot s (live L (addMsg Ms p.1)))
          (heavyMsg parameter data Qtot s (live L (addMsg Ms p.1))) f n I d) ∧
      heavyMsg parameter data Qtot s (live L (addMsg Ms p.1)) ≠ some p.1 ∧
      (p.1 ∈ lightMsgs parameter data Qtot s (live L (addMsg Ms p.1)) ∨ p.1 ∉ live L (addMsg Ms p.1))) ∨
    (∃ rest : List Message, p.1 ∉ rest ∧
      (∀ u I, baseH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n I =
        valH parameter data w (withPair parameter data s p u) excl rest (some p.1) f n I d) ∧
      ((∀ I, valH parameter data w s excl rest (some p.1) f n I d =
          baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n I) ∨
        (∀ I, valH parameter data w s excl (p.1 :: rest) none f n I d =
          baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n I))) := by
  set Lv := live L (addMsg Ms p.1) with hLv
  have hnd : Lv.Nodup := live_nodup L (addMsg_nodup hM.nodup _)
  have hLvl : ∀ m ∈ Lv, MsgLive L m := fun m hm => (mem_live.1 hm).2
  have hoth : ∀ u m, m ≠ p.1 → (Heavy parameter data Qtot (withPair parameter data s p u) m ↔
      Heavy parameter data Qtot s m) := fun u m hm => heavy_withPair_other s p u hm
  have hself : ∀ u, Heavy parameter data Qtot (withPair parameter data s p u) p.1 ↔
      Qtot < 2 * (cachedCount parameter data p.1 s + 1) := fun u => heavy_withPair_self hp0 u
  by_cases hmem : p.1 ∈ Lv
  swap
  · -- the message is not live
    left
    have hc : ∀ u, ∀ m ∈ Lv, (Heavy parameter data Qtot (withPair parameter data s p u) m ↔
        Heavy parameter data Qtot s m) := fun u m hm => hoth u m (fun h => hmem (h ▸ hm))
    refine ⟨fun u I => ?_, fun h => hmem (heavyMsg_some h).1, Or.inr hmem⟩
    unfold baseH
    rw [lightMsgs_congr (hc u), heavyMsg_congr (hc u)]
  by_cases hH : Heavy parameter data Qtot s p.1
  · -- heavy before and after
    right
    have hsome : heavyMsg parameter data Qtot s Lv = some p.1 :=
      (heavyMsg_eq_some_iff hT hLvl).2 ⟨hmem, hH⟩
    have hA : Qtot < 2 * (cachedCount parameter data p.1 s + 1) := by unfold Heavy at hH; omega
    have hc : ∀ u, ∀ m ∈ Lv, (Heavy parameter data Qtot (withPair parameter data s p u) m ↔
        Heavy parameter data Qtot s m) := by
      intro u m hm
      by_cases hmp : m = p.1
      · rw [hmp]; exact ⟨fun _ => hH, fun _ => (hself u).2 hA⟩
      · exact hoth u m hmp
    refine ⟨lightMsgs parameter data Qtot s Lv, fun h => (mem_lightMsgs.1 h).2 hH, fun u I => ?_, Or.inl fun I => ?_⟩
    · unfold baseH
      rw [lightMsgs_congr (hc u), heavyMsg_congr (hc u), hsome]
    · unfold baseH
      rw [hsome]
  by_cases hA : Qtot < 2 * (cachedCount parameter data p.1 s + 1)
  · -- light before, heavy after: no other live message is heavy
    right
    have hlight : ∀ m ∈ Lv, m ≠ p.1 → ¬Heavy parameter data Qtot s m := by
      intro m hm hne hmH
      have := hT m p.1 hne (hLvl m hm) (hLvl p.1 hmem)
      unfold Heavy at hmH
      omega
    have hnone : heavyMsg parameter data Qtot s Lv = none := by
      refine heavyMsg_eq_none.2 fun m hm => ?_
      by_cases hmp : m = p.1
      · rw [hmp]; exact hH
      · exact hlight m hm hmp
    have hsome : ∀ u, heavyMsg parameter data Qtot (withPair parameter data s p u) Lv = some p.1 := fun u =>
      heavyMsg_eq_some hmem ((hself u).2 hA) fun m hm hm' => by
        by_contra hne
        exact hlight m hm hne ((hoth u m hne).1 hm')
    have hrest : ∀ u, lightMsgs parameter data Qtot (withPair parameter data s p u) Lv = Lv.erase p.1 := by
      intro u
      rw [hnd.erase_eq_filter]
      unfold lightMsgs
      refine List.filter_congr fun m hm => ?_
      rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨fun hnh heq => hnh (heq ▸ (hself u).2 hA), fun hne hm' => hlight m hm hne ((hoth u m hne).1 hm')⟩
    refine ⟨Lv.erase p.1, fun h => (List.Nodup.mem_erase_iff hnd).1 h |>.1 rfl, fun u I => ?_, Or.inr fun I => ?_⟩
    · unfold baseH
      rw [hrest u, hsome u]
    · unfold baseH
      rw [hnone, lightMsgs_of_none hnone]
      exact valH_perm_msgs s excl (List.perm_cons_erase hmem).symm none f n I d
  · -- light before and after
    left
    have hc : ∀ u, ∀ m ∈ Lv, (Heavy parameter data Qtot (withPair parameter data s p u) m ↔
        Heavy parameter data Qtot s m) := by
      intro u m hm
      by_cases hmp : m = p.1
      · rw [hmp]; exact ⟨fun h => absurd ((hself u).1 h) hA, fun h => absurd h hH⟩
      · exact hoth u m hmp
    refine ⟨fun u I => ?_, fun h => hH (heavyMsg_some h).2, Or.inl (mem_lightMsgs.2 ⟨hmem, hH⟩)⟩
    unfold baseH
    rw [lightMsgs_congr (hc u), heavyMsg_congr (hc u)]

theorem baseH_newPair (hw : w ≤ 1) {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) {s : State} {Ms : List Message}
    (hM : MInv parameter data s Ms) {y : ℕ} (L : QueryLog SigningSpec)
    (hT : TotalInvOwn parameter data Qtot L s (y + 1))
    (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none) (excl : Pair → Prop)
    (hrate : MsgLive L p.1 → ¬Heavy parameter data Qtot s p.1 → Rate parameter data w s p.1)
    (d : Multiset View) (n : ℕ) (I : List View) :
    pairE (fun u => baseH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n I) ≤
      (1 - landing) * baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n I +
        landing * freshAvg Finset.univ (fun v => baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n (v :: I)) := by
  have hnd : (live L (addMsg Ms p.1)).Nodup := live_nodup L (addMsg_nodup hM.nodup _)
  have hmix : ∀ B : ℝ≥0∞, B ≤ baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n I →
      B ≤ (1 - landing) * baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n I +
        landing * freshAvg Finset.univ (fun v => baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n (v :: I)) :=
    fun B hB => le_trans hB (mix_ge fun v => baseH_cons hw hf s _ L excl d n v I)
  rcases newPair_cases (w := w) hM L hT p hp0 excl f d n with ⟨hsame, hne, hor⟩ | ⟨rest, hnot, hsame, halt⟩
  · have hbl : ∀ u h, heavyMsg parameter data Qtot s (live L (addMsg Ms p.1)) = some h →
        ∀ ρ call, (withPair parameter data s p u).cache (pblk parameter data (h, ρ) call) =
          s.cache (pblk parameter data (h, ρ) call) :=
      fun u h hh ρ call => withPair_other_pair s p (h, ρ)
        (fun heq => hne (hh.trans (congrArg some (congrArg Prod.fst heq)))) u call
    rcases hor with hlight | hnotin
    ·
      obtain ⟨hmem, hnh⟩ := mem_lightMsgs.1 hlight
      have hlive : MsgLive L p.1 := (mem_live.1 hmem).2
      rw [show (fun u => baseH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n I) =
          fun u => grpAll parameter data (withPair parameter data s p u) excl
            (lightMsgs parameter data Qtot s (live L (addMsg Ms p.1)))
            (innerH parameter data w s excl (heavyMsg parameter data Qtot s (live L (addMsg Ms p.1))) f n I) d
          from funext fun u => (hsame u I).trans
            (grpAll_congr _ excl
              (fun e => innerH_blocksOn excl (fun h hh ρ => hbl u h hh ρ firstCall)
                (fun h hh ρ _ => hbl u h hh ρ) f n I e) _ d)]
      exact grpAll_probeG hw s p hp0 excl _ (lightMsgs_nodup hnd) hlight (hrate hlive hnh)
        (fun I => innerH parameter data w s excl (heavyMsg parameter data Qtot s (live L (addMsg Ms p.1))) f n I)
        (fun I => innerH_mono hf.1 s excl _ n I) (fun I e => innerH_ne_top hw hf.2 s excl _ n I e)
        (fun v I e => innerH_coin s excl _ f n v I e) I d
    ·
      have hoth : ∀ (u : DigestCall → HashOutput) m,
          m ∈ lightMsgs parameter data Qtot s (live L (addMsg Ms p.1)) → ∀ ρ call,
            (withPair parameter data s p u).cache (pblk parameter data (m, ρ) call) =
              s.cache (pblk parameter data (m, ρ) call) :=
        fun u m hm ρ call => withPair_other_pair s p (m, ρ)
          (fun heq => by
            have h1 : m = p.1 := congrArg Prod.fst heq
            have hmm := (mem_lightMsgs.1 hm).1
            rw [h1] at hmm
            exact hnotin hmm) u call
      have hpt : ∀ u, baseH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n I =
          baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n I := fun u =>
        (hsame u I).trans (valH_blocksOn excl (hoth u) (hbl u) f n I d)
      simp only [hpt, pairE_const]
      exact hmix _ le_rfl
  ·
    have hX : Monotone' (grpAll parameter data s excl rest (virtualOnce Finset.univ w f n I)) :=
      grpAll_mono s excl (virtualOnce_mono hf.1 n I) rest
    have hXfin : ∀ e, grpAll parameter data s excl rest (virtualOnce Finset.univ w f n I) e ≠ ⊤ :=
      grpAll_ne_top s excl (virtualOnce_ne_top Finset.univ_nonempty hw hf.2 n I) rest
    rw [show (fun u => baseH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n I) =
        fun u => sgnM parameter data (withPair parameter data s p u) excl p.1
          (grpAll parameter data s excl rest (virtualOnce Finset.univ w f n I)) d
        from funext fun u => (hsame u I).trans (valH_heavy_withPair s p u excl hnot f n I d)]
    exact hmix _ (le_trans (sgnM_probe s p hp0 excl hX hXfin d) (heavy_alt_le hf.1 s excl p.1 rest n d halt I))

/-- In the mean, the forecast of a term after the block of a new pair is at most its forecast with
one more future pair, at the level `y + 1`. The rate is needed only for a live message that is not heavy. -/
theorem termH_newPair (hw : w ≤ 1) {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) {s : State} {Ms : List Message}
    (hM : MInv parameter data s Ms) {y : ℕ} (L : QueryLog SigningSpec)
    (hT : TotalInvOwn parameter data Qtot L s (y + 1))
    (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none) (excl : Pair → Prop)
    (hrate : MsgLive L p.1 → ¬Heavy parameter data Qtot s p.1 → Rate parameter data w s p.1)
    (d : Multiset View) (n k : ℕ) :
    pairE (fun u => termH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n k) ≤
      termH parameter data Qtot w s Ms L excl f d n (k + 1) := by
  rw [← termH_addMsg hM L excl p.1 f d n (k + 1)]
  unfold termH pairE
  rw [creations_tsum, ← creations_one]
  refine creations_mono (fun I => ?_) k []
  exact baseH_newPair hw hf hM L hT p hp0 excl hrate d n I

theorem termH_stop {f : Multiset View → ℝ≥0∞} (hf : MonoFin f) {s : State} {Ms : List Message}
    (hM : MInv parameter data s Ms) {y : ℕ} (L : QueryLog SigningSpec)
    (hT : TotalInvOwn parameter data Qtot L s (y + 1))
    (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (excl : Pair → Prop) (hx : excl p) (u : DigestCall → HashOutput)
    (hl : Landed (blockIndex (u firstCall))) (d : Multiset View) (n k : ℕ) :
    termH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n k ≤
      termH parameter data Qtot w s Ms L excl f d n k := by
  rw [← termH_addMsg hM L excl p.1 f d n k]
  have hnd : (live L (addMsg Ms p.1)).Nodup := live_nodup L (addMsg_nodup hM.nodup _)
  refine creations_mono (fun I => ?_) k []
  rcases newPair_cases (w := w) hM L hT p hp0 excl f d n with ⟨hsame, hne, hor⟩ | ⟨rest, hnot, hsame, halt⟩
  · have hbl : ∀ h, heavyMsg parameter data Qtot s (live L (addMsg Ms p.1)) = some h →
        ∀ ρ call, (withPair parameter data s p u).cache (pblk parameter data (h, ρ) call) =
          s.cache (pblk parameter data (h, ρ) call) :=
      fun h hh ρ call => withPair_other_pair s p (h, ρ)
        (fun heq => hne (hh.trans (congrArg some (congrArg Prod.fst heq)))) u call
    rcases hor with hlight | hnotin
    · set Ls := lightMsgs parameter data Qtot s (live L (addMsg Ms p.1)) with hLs
      set G := innerH parameter data w s excl (heavyMsg parameter data Qtot s (live L (addMsg Ms p.1))) f n I with hG
      have hGmono : Monotone' G := innerH_mono hf.1 s excl _ n I
      have hLnd : Ls.Nodup := lightMsgs_nodup hnd
      set rest := Ls.erase p.1 with hrest
      have hperm : Ls.Perm (p.1 :: rest) := List.perm_cons_erase hlight
      have hnot : p.1 ∉ rest := fun h => (List.Nodup.mem_erase_iff hLnd).1 h |>.1 rfl
      have hst : stOf parameter data p.1 s p.2 = .fresh := by
        have h : s.cache (blk parameter data p.1 p.2) = none := hp0
        simp [stOf, h]
      have h1 : baseH parameter data Qtot w (withPair parameter data s p u) (addMsg Ms p.1) L excl f d n I =
          grpAll parameter data (withPair parameter data s p u) excl Ls G d :=
        (hsame u I).trans (grpAll_congr _ excl
          (fun e => innerH_blocksOn excl (fun h hh ρ => hbl h hh ρ firstCall)
            (fun h hh ρ _ => hbl h hh ρ) f n I e) _ d)
      have h2 : baseH parameter data Qtot w s (addMsg Ms p.1) L excl f d n I = grpAll parameter data s excl Ls G d := rfl
      rw [h1, h2, grpAll_perm _ excl _ hperm d, grpAll_perm _ excl _ hperm d]
      simp only [grpAll]
      rw [grpM_withPair_self, ite_eq_left hl, ite_eq_left hx,
        grp_congr _ _ (fun e => grpAll_withPair_other s p u excl G rest hnot e) d]
      exact grp_stop_le landing_le_one Finset.univ_nonempty _ _ (grpAll_mono s excl hGmono rest) d p.2 hst
    · have hoth : ∀ m, m ∈ lightMsgs parameter data Qtot s (live L (addMsg Ms p.1)) → ∀ ρ call,
          (withPair parameter data s p u).cache (pblk parameter data (m, ρ) call) =
            s.cache (pblk parameter data (m, ρ) call) :=
        fun m hm ρ call => withPair_other_pair s p (m, ρ)
          (fun heq => by
            have h1 : m = p.1 := congrArg Prod.fst heq
            have hmm := (mem_lightMsgs.1 hm).1
            rw [h1] at hmm
            exact hnotin hmm) u call
      exact le_of_eq ((hsame u I).trans (valH_blocksOn excl hoth hbl f n I d))
  · have hX : Monotone' (grpAll parameter data s excl rest (virtualOnce Finset.univ w f n I)) :=
      grpAll_mono s excl (virtualOnce_mono hf.1 n I) rest
    rw [hsame u I, valH_heavy_withPair s p u excl hnot f n I d]
    exact le_trans (sgnM_stop s p excl hx u hl hX d) (heavy_alt_le hf.1 s excl p.1 rest n d halt I)

end NewPairH

end leanSphincs.Security.ForsPotential
