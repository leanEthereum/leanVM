module

public import X86.Pilot.GPowNoteDefs

/-!
# `GPow::note`: the models over alike states, the index map through `extend`

`powM` reads the old powers below the old length (`powM_congr`); `crsM` from alike states (`Eqv`: size, length, the
slots below the size) gives alike states (`crsM_congr`), so a map that is one is the other (`MapIs.of_eqv`).
`idx_keep`: `extend` keeps the index map.
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX

@[expose] public section

/-- The powers' model reads the old powers below the old length. -/
theorem powM_congr {p q : Nat → BitVec 64} {a : Nat} (ha : 0 < a) (h : ∀ j < a, p j = q j) :
    ∀ j, powM p a j = powM q a j
  | 0 => h 0 ha
  | j + 1 => by
    simp only [powM]
    split
    · exact h _ ‹_›
    · rw [powM_congr ha h j]

/-- Two states alike: size, length, the slots below the size. -/
def Eqv (s t : St) : Prop := s.2.1 = t.2.1 ∧ s.2.2 = t.2.2 ∧ ∀ j < s.2.1, s.1 j = t.1 j

/-- A state `get_or_insert` steps: its size a power of two or 0, at most `2^40`. -/
def SzOk (s : St) : Prop := (s.2.1 ≠ 0 → s.2.1 = 2 ^ s.2.1.log2) ∧ s.2.1 ≤ 2 ^ 40

theorem Eqv.step {s t : St} (h : Eqv s t) (hs : SzOk s) (key v : BitVec 64) : Eqv (stepM s key v) (stepM t key v) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨c1, c2⟩ := step_congr (len := s.2.2) hs.1 (by have := hs.2; omega) (fun j hj => (h3 j hj).symm) key v
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · show GetOrInsert.n1 s.2.1 s.2.2 = GetOrInsert.n1 t.2.1 t.2.2
    rw [h1, h2]
  · show GetOrInsert.lenOut s.1 s.2.1 s.2.2 key = GetOrInsert.lenOut t.1 t.2.1 t.2.2 key
    rw [← h1, ← h2]
    exact c1.symm
  · show GetOrInsert.tblOut s.1 s.2.1 s.2.2 key v j = GetOrInsert.tblOut t.1 t.2.1 t.2.2 key v j
    rw [← h1, ← h2]
    exact (c2 j hj).symm

theorem SzOk.step {s : St} (hs : SzOk s) (hl : s.2.2 < 2 ^ 37) (key v : BitVec 64) :
    SzOk (stepM s key v) ∧ (stepM s key v).2.2 ≤ s.2.2 + 1 :=
  ⟨⟨fun _ => (GetOrInsert.nn_ok hs.1 (by unfold GetOrInsert.magic; have := hs.2; omega)).2.1, n1_le hs.2 hl⟩,
    lenOut_le s.1 s.2.1 s.2.2 key⟩

theorem crsM_ok {s : St} {p : Nat → BitVec 64} {a : Nat} (hs : SzOk s) :
    ∀ {i}, s.2.2 + i < 2 ^ 37 → SzOk (crsM s p a i) ∧ (crsM s p a i).2.2 ≤ s.2.2 + i
  | 0, _ => ⟨hs, Nat.le_refl _⟩
  | i + 1, hl => by
    obtain ⟨h1, h2⟩ := crsM_ok (i := i) hs (by omega)
    rw [crsM]
    split
    · obtain ⟨k1, k2⟩ := h1.step (by omega) (powM p a (a + i)) (BitVec.ofNat 64 (a + i))
      exact ⟨k1, by omega⟩
    · exact ⟨h1, by omega⟩

/-- **The coarse model from alike states** (and powers alike below the old length) gives alike states. -/
theorem crsM_congr {s t : St} {p q : Nat → BitVec 64} {a : Nat} (ha : 0 < a) (hpq : ∀ j < a, p j = q j)
    (h : Eqv s t) (hs : SzOk s) : ∀ {i}, s.2.2 + i < 2 ^ 37 → Eqv (crsM s p a i) (crsM t q a i)
  | 0, _ => h
  | i + 1, hl => by
    have e := crsM_congr (i := i) ha hpq h hs (by omega)
    rw [crsM, crsM]
    by_cases hc : (a + i) % 64 = 0
    · simp only [hc, ↓reduceIte]
      rw [powM_congr ha hpq]
      exact e.step (crsM_ok hs (by omega)).1 _ _
    · simp only [hc, ↓reduceIte]
      exact e

theorem MapIs.of_eqv {d : DataMem} {h : BitVec 64} {s t : St} (hm : MapIs d h s) (e : Eqv s t) : MapIs d h t :=
  ⟨hm.1.trans e.1, hm.2.1.trans e.2.1, fun j hj => (hm.2.2 j (by rw [e.1]; exact hj)).trans (e.2.2 j (by
    rw [e.1]; exact hj))⟩

theorem MapIs.eqv {d : DataMem} {h : BitVec 64} {s : St} (hm : MapIs d h s) : Eqv (stOf d h) s :=
  ⟨hm.1, hm.2.1, fun j hj => hm.2.2 j (hm.1 ▸ hj)⟩

section
variable [AllocModel]

/-- **`extend` keeps the index map**: its header and table miss what `extend` changes. -/
theorem idx_keep {d0 d : DataMem} {s W : BitVec 64} {nW : Nat} (gp : GPowOk d0 s) (aw : Away d0 s W nW)
    (hWn : NoWrap W nW) (hg : Gl d0 s W nW d) :
    MapOk d (s + BitVec.ofNat 64 24) ∧ MapIs d (s + BitVec.ofNat 64 24) (stOf d0 (s + BitVec.ofNat 64 24)) ∧
      mP d (s + BitVec.ofNat 64 24) = mP d0 (s + BitVec.ofNat 64 24) := by
  have sn := gp.sNw
  have sn' : s.toNat + 88 ≤ 2 ^ 64 := sn
  have i1 : Apart (s + BitVec.ofNat 64 24) 32 s 24 := by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have i2 : Apart (s + BitVec.ofNat 64 24) 32 (s + BitVec.ofNat 64 56) 32 := by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have iH : ∀ q, InRange (s + BitVec.ofNat 64 24) 32 q → ¬Chg d0 s W nW q :=
    notChg (sn.shift (by omega) (by omega)) gp.idx.hMap sn i1 i2
      (notFr (sn.shift (by omega) (by omega)) gp.pNw (apart_part gp.pS.symm sn (by omega) (by omega)) fun hn =>
        ⟨(gp.crs.tbl hn).2.1, apart_part (gp.cS hn).symm sn (by omega) (by omega)⟩)
      (apart_part gp.sG sn (by omega) (by omega)) hWn (apart_part aw.hs sn (by omega) (by omega))
  have iT : mN d0 (s + BitVec.ofNat 64 24) ≠ 0 → ∀ q,
      InRange (mP d0 (s + BitVec.ofNat 64 24)) (24 * mN d0 (s + BitVec.ofNat 64 24)) q → ¬Chg d0 s W nW q :=
    fun hn => by
      obtain ⟨t1, t2, t3, -⟩ := gp.idx.tbl hn
      have hS := gp.iS hn
      exact notChg t2 t1 sn (hS.mono (Nat.le_refl _) (by omega))
        (apart_part hS.symm sn (by omega) (by omega)).symm
        (notFr t2 gp.pNw (gp.pI hn).symm fun hn' => ⟨(gp.crs.tbl hn').2.1, gp.iC hn hn'⟩) t3 hWn (aw.hi hn)
  exact gp.idx.keep hg.so (fun q hq => ⟨fun h => iH q h hq, fun hn h => iT hn q h hq⟩) fun hn => by
    obtain ⟨t1, t2, -⟩ := gp.idx.tbl hn
    have h0 := t1 0 (by omega)
    rw [BitVec.add_zero] at h0
    refine hg.lv _ ?_ h0
    have h := notFr t2 gp.pNw (gp.pI hn).symm (fun hn' => ⟨(gp.crs.tbl hn').2.1, gp.iC hn hn'⟩) 0 (by omega)
    rwa [BitVec.add_zero] at h

end

end

end X86.Pilot.GPowN
