module

public import X86.Pilot.SOCS60b
public import X86.Pilot.StackOpenHeadKit3

/-!
# `stack_open::commit`: `eq_sums`' writes (`S60`)

`X60`: `eq_sums`' frame without its new block, whose bytes were not data memory (`fr60`); with the walk's, stack
bytes below frame word 24, at the output (64 to 88) or the column header (160 to 176), the registry, or bytes that
were not data memory (`cls60`). Vectors and stack words through writes that keep their bytes (`vecE_keep`,
`wsAt_keep`).
-/

namespace X86.Pilot.SOCS60

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE wsAt)
open X86.Pilot.LeafBalanceCallees.EqSums (outOf pOf kOf cP cN colP colN)

@[expose] public section

/-- A vector's elements through writes that keep its header and elements. -/
theorem vecE_keep {d d' : DataMem} {v : BitVec 64} (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q)
    (hb : ∀ q, InRange (ptrAt d v) (16 * lenAt d v) q → d'.get? q = d.get? q) : vecE d' v = vecE d v := by
  obtain ⟨hp, hl⟩ := hdr_in (a := v) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at hp hl
  unfold vecE
  rw [hp, hl]
  exact StackOpenHead.esAt_congr fun o ho => word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (inR (by omega))

/-- Words through writes that keep them. -/
theorem wsAt_keep {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ q, InRange p (8 * n) q → d'.get? q = d.get? q) : wsAt d' p n = wsAt d p n := by
  unfold wsAt
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  exact word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (inR (by omega))

section
variable [XHostV] [AllocModel]

/-- `eq_sums`' frame without its new block. -/
def X60 (KE : Nat) (d : MachineData) (q : BitVec 64) : Prop :=
  InRange (outOf d) 24 q ∨ InRange base size q ∨ InRange (W KE d) (stack + KE) q ∨ d.dmem.get? q = none

omit [XHostV] in
theorem fr60 {KE : Nat} {d d' : MachineData} (hq : LeafBalanceCallees.EqSums.Post KE d d') :
    SameOutside d.dmem d'.dmem (X60 KE d) := by
  obtain ⟨-, -, ⟨hF, -⟩, hfr, -⟩ := hq
  refine hfr.mono fun q h => ?_
  rcases h with h | h | h | h
  · exact .inl h
  · refine .inr (.inr (.inr ?_))
    have e := add_sub_q (ptrAt d'.dmem (outOf d)) q
    have := hF.2.1 _ h
    rwa [e] at this
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- The stack bytes the step writes, as numbers. -/
def Lo60 (m : MachineData) (q : BitVec 64) : Prop :=
  q.toNat < (rspOf m).toNat - 200 ∨ ((rspOf m).toNat - 160 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 136) ∨
    ((rspOf m).toNat - 64 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 48)

/-- **`eq_sums`' writes and the walk's.** -/
theorem cls60 {K KE : Nat} {m : MachineData} (hpre : Pre K m) (hKE : KE ≤ K + 16) {st : MachineState}
    {d : MachineData} (c : C60 m st d) {q : BitVec 64}
    (h : (InRange (B m + BitVec.ofNat 64 16) 8 q ∨ InRange (B m + BitVec.ofNat 64 160) 16 q) ∨ X60 KE d q) :
    (InRange (Stack K m).1 (stack + 224 + K) q ∧ Lo60 m q) ∨ InRange base size q ∨ st.data.dmem.get? q = none := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨hW, hW1, hW2⟩ := lowR hpre hKE c.rsp
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have low : ∀ {b : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat → (∀ x, b.toNat ≤ x → x < b.toNat + n → Lo60 m (BitVec.ofNat 64 x)) →
      InRange b n q → (InRange (Stack K m).1 (stack + 224 + K) q ∧ Lo60 m q) ∨ InRange base size q ∨
        st.data.dmem.get? q = none :=
    fun {b} {n} h1 h2 hl hq => by
      obtain ⟨-, hn, -⟩ := stackPart hpre (b := b) (n := n) h1 (by omega)
      have hs := stack_wr hpre (b := b) (n := n) h1 h2 hq
      rw [inRange_iff hn] at hq
      have := hl q.toNat hq.1 hq.2
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact .inl ⟨hs, this⟩
  rcases h with (h | h) | h | h | h | h
  · exact low (by rw [eB 16 (by decide)]; omega) (by rw [eB 16 (by decide)]; omega)
      (fun x h1 h2 => by unfold Lo60; rw [eB 16 (by decide)] at h1 h2; rw [BitVec.toNat_ofNat]; omega) h
  · exact low (by rw [eB 160 (by decide)]; omega) (by rw [eB 160 (by decide)]; omega)
      (fun x h1 h2 => by unfold Lo60; rw [eB 160 (by decide)] at h1 h2; rw [BitVec.toNat_ofNat]; omega) h
  · rw [show outOf d = B m + BitVec.ofNat 64 64 from c.rdi] at h
    exact low (by rw [eB 64 (by decide)]; omega) (by rw [eB 64 (by decide)]; omega)
      (fun x h1 h2 => by unfold Lo60; rw [eB 64 (by decide)] at h1 h2; rw [BitVec.toNat_ofNat]; omega) h
  · exact .inr (.inl h)
  · exact low hW1 (by omega) (fun x h1 h2 => by unfold Lo60; rw [BitVec.toNat_ofNat]; omega) h
  · refine .inr (.inr ?_)
    cases e : st.data.dmem.get? q with
    | none => rfl
    | some v =>
      have := c.cf.kept q (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)

/-- `cls60`'s classes in `Body.keep`'s terms. -/
theorem shape60 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {q : BitVec 64}
    (h : (InRange (Stack K m).1 (stack + 224 + K) q ∧ Lo60 m q) ∨ InRange base size q ∨
      st.data.dmem.get? q = none) :
    (InRange (Stack K m).1 (stack + 224 + K) q ∧ ¬InRange (at' (B m) 32) 8 q ∧ ¬InRange (at' (B m) 96) 64 q) ∨
      InRange base size q ∨ st.data.dmem.get? q = none := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (at' (B m) o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  rcases h with ⟨h1, h2⟩ | h | h
  · refine .inl ⟨h1, fun h' => ?_, fun h' => ?_⟩
    · rw [inRange_iff (by rw [eB 32 (by decide)]; omega), eB 32 (by decide)] at h'
      unfold Lo60 at h2; omega
    · rw [inRange_iff (by rw [eB 96 (by decide)]; omega), eB 96 (by decide)] at h'
      unfold Lo60 at h2; omega
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- A frame byte from offset `o`, `n` long, outside `Lo60`'s. -/
theorem notLo {K : Nat} {m : MachineData} (hpre : Pre K m) {o n : Nat} (ho : o + n ≤ 232) (hn : 0 < n)
    (h : 24 ≤ o ∧ o + n ≤ 64 ∨ 88 ≤ o ∧ o + n ≤ 160 ∨ 176 ≤ o) {q : BitVec 64} (hq : InRange (at' (B m) o) n q)
    (hl : Lo60 m q) : False := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have e : (at' (B m) o).toNat = (rspOf m).toNat - 224 + o := by
    show (B m + BitVec.ofNat 64 o).toNat = _
    rw [toNat_add_ofNat _ _ (by omega), hB]
  rw [inRange_iff (by rw [e]; omega), e] at hq
  unfold Lo60 at hl
  omega

end

end

end X86.Pilot.SOCS60
