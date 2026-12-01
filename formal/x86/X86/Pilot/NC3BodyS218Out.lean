module

public import X86.Pilot.NC3BodyS218Kit

/-!
# `New_call_3`'s pack turn: what a leaf of `pB` gives

`out_of`: from pack `q`'s head (`H218`), the state at 241 (`P241`) and a leaf of `pB` whose decided facts hold
(`comB`, `okB`), the body's invariant (`Bk`), the frame words outside the turn's writes, the sums, the bits with pack
`q` stored, the constants (`Out`).
-/

namespace X86.Pilot.NC3BodyS218Out

open X86.Sym X86.Cfg X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Kit X86.Pilot.NC3Entry
open X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit
open X86.Pilot.NC3BodyS218Defs X86.Pilot.NC3BodyS218Ln X86.Pilot.NC3BodyS218A X86.Pilot.NC3BodyS218Kit

@[expose] public section

/-- The store's address: pack `q` of run `40 r + 5 z + x`'s bits. -/
def cA (bp : BitVec 64) (r z x q : Nat) : BitVec 64 :=
  bp + BitVec.ofNat 64 (1536 * chunkOf (40 * r + 5 * z + x) + 48 * q)

/-- The turn's frame writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 320, 384), (0, 480, 608), (0, 672, 736)]

variable [AllocModel] [XHostV]

/-- **What a leaf of `pB` gives**, against pack `q`'s head `st`. -/
structure Out (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64) (r z x q : Nat)
    (st st2 : MachineState) : Prop where
  bk : Bk c m i j d0 sp bp st2
  fwk : ∀ o, o + 8 ≤ 320 ∨ (384 ≤ o ∧ o + 8 ≤ 480) ∨ (608 ≤ o ∧ o + 8 ≤ 672) ∨ (736 ≤ o ∧ o + 8 ≤ 35584) →
    fw m st2.data.dmem o = fw m st.data.dmem o
  acc : Acc c m i (j - loN m i) st2.data.dmem sp
  bits : BitsT m j st2.data.dmem bp (40 * r + 5 * z + x) (q + 1)
  vr : VRegs m st2

theorem out_of {k : Nat} {c : Cf} {m : MachineData} (hpre : Pre m) (hT : Tab m) {i j : Nat} {d0 : DataMem}
    {sp bp : BitVec 64} {r z x q : Nat} {st st1 : MachineState} (hH : H218 k c m i j d0 sp bp r z x q st)
    (hP : P241 k m j r z x q st st1) {S : SState} {st2 : MachineState}
    (hm : Match (Env.ofMachine st1.data [(F m, 35584), (SA m, 56), (cA bp r z x q, 48)] (fun _ => 0) 0) S st2.data)
    (hwf : (Env.ofMachine st1.data [(F m, 35584), (SA m, 56), (cA bp r z x q, 48)] (fun _ => 0) 0).WF)
    (hc : comB S = true) (hb : okB S 0 48 = true) : Out c m i j d0 sp bp r z x q st st2 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hH.kz.kr.kt.bk
  have hI := hB.it
  have hba := bits_apart hpre hB
  have hbn := hB.bnb.nw
  have bsp := hB.bsp
  have hlr := hH.kz.lr
  have hlz := hH.kz.lz
  have hlx := hH.lx
  have hq := hH.lq
  have hct := chunkOf_lt (40 * r + 5 * z + x) (by omega)
  unfold Apart KN at hba
  unfold Apart at bsp
  unfold NoWrap at hbn
  have hcA : (cA bp r z x q).toNat = bp.toNat + (1536 * chunkOf (40 * r + 5 * z + x) + 48 * q) :=
    toNat_add_ofNat _ _ (by omega)
  have hcin : ∀ p, InRange (cA bp r z x q) 48 p →
      bp.toNat + (1536 * chunkOf (40 * r + 5 * z + x) + 48 * q) ≤ p.toNat ∧
        p.toNat < bp.toNat + (1536 * chunkOf (40 * r + 5 * z + x) + 48 * q) + 48 := fun p hs => by
    rw [inRange_iff (by omega), hcA] at hs
    exact hs
  unfold comB at hc
  ok_split hc with hfr hbx h13 h14 hkp hvk hww hrg
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  unfold vkOk at hvk
  ok_split hvk with v8 v9 v10 v11 v12
  have hX0 : SameOutside st1.data.dmem st2.data.dmem
      fun p => limF m lim0 p ∨ InRange (cA bp r z x q) 48 p :=
    (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [limB, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
      · exact .inl ⟨(0, 320, 384), by simp [lim0], h1, h2⟩
      · exact .inl ⟨(0, 480, 608), by simp [lim0], h1, h2⟩
      · exact .inl ⟨(0, 672, 736), by simp [lim0], h1, h2⟩
      · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hf : SameOutside st.data.dmem st2.data.dmem fun p => limF m lim0 p ∨ InRange (cA bp r z x q) 48 p :=
    (hP.fr.trans hX0).mono fun _ h => h.elim False.elim id
  have hk : Kept st.data.dmem st2.data.dmem := hP.kd.trans (hm.kept hwf)
  have hL0 : ∀ p, limF m lim0 p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA0 := av_lim (m := m) (lim := lim0) (by decide) (by decide) (by decide)
  have hin : ∀ p, limF m lim0 p → ((F m).toNat + 320 ≤ p.toNat ∧ p.toNat < (F m).toNat + 384) ∨
      ((F m).toNat + 480 ≤ p.toNat ∧ p.toNat < (F m).toNat + 608) ∨
      ((F m).toNat + 672 ≤ p.toNat ∧ p.toNat < (F m).toNat + 736) := by
    rintro p ⟨q', hq', a, b⟩
    simp only [lim0, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact .inl ⟨a, b⟩
    · exact .inr (.inl ⟨a, b⟩)
    · exact .inr (.inr ⟨a, b⟩)
  have hZ : ∀ p, (limF m lim0 p ∨ InRange (cA bp r z x q) 48 p) → Z m d0 p := fun p h => h.elim
    (fun h => .inl (hL0 p h)) fun hs => .inr (.inr (by
      obtain ⟨b, hb, rfl⟩ := in_off hs
      rw [cA, ← add_ofNat_add]
      exact hB.bnb.fresh _ (by omega)))
  have hav : ∀ p, (limF m lim0 p ∨ InRange (cA bp r z x q) 48 p) → Lo m p → Av m p := fun p h hl => h.elim
    (fun h => hA0 p h) fun hs => by
      have := hcin p hs
      unfold Lo at hl
      omega
  have hbk := bk_keep hpre hB hf hZ hav ((reg_of hm hsp).trans (eval_ptr rfl 32))
    ((reg_of hm hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
    ((reg_of hm hbx).trans ((eval_ptr rfl 480).trans hI.fx.rbx.symm))
    ((reg_of hm h13).trans ((eval_ptr rfl 544).trans hI.fx.r13.symm))
    ((reg_of hm h14).trans ((eval_ptr rfl 512).trans hI.fx.r14.symm)) (hm.df.trans hP.df) hk
  have hmap : Mapped st2.data.dmem (cA bp r z x q) 48 :=
    mapped_sub (hB.bnb.map.of_kept hk) hB.bnb.nw (by rw [hcA]; omega) (by rw [hcA]; omega)
  refine ⟨hbk, fun o ho => fw_keep hpre hf (by omega) fun p hp => hp.elim (fun h => ?_) (fun h => ?_),
    acc_keep hH.kz.kr.acc hB.snb.nw hf fun p h => h.elim (fun h hs => ?_) (fun h hs => ?_),
    bitsT_step hH.bits (by omega) hq hB.bnb.nw hf (fun p h => h.elim (fun h => .inr fun hs => ?_) .inl)
      (fun k' hk' => chunk_word hlz hlx rfl hm hwf (by rw [hrg]; rfl) hb hP.chi hmap hk'), ?_⟩
  · have := hin p h
    omega
  · have := hcin p h
    omega
  · obtain ⟨b, hb, rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hL0 _ h).1 (hB.snb.fresh b hb)
  · have := hcin p h
    rw [inRange_iff (by have := hB.snb.nw; unfold NoWrap at this; omega)] at hs
    omega
  · have := hin p h
    rw [inRange_iff hbn] at hs
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hm.vregs .mm8 _ v8]
      exact ((hP.vk .mm8 (by simp)).trans hH.vr.y8)
    · rw [hm.vregs .mm9 _ v9]
      exact (vk_eval hT _).1.symm
    · rw [hm.vregs .mm10 _ v10]
      exact (vk_eval hT _).2.1.symm
    · rw [hm.vregs .mm11 _ v11]
      exact (vk_eval hT _).2.2.1.symm
    · rw [hm.vregs .mm12 _ v12]
      exact (vk_eval hT _).2.2.2.symm

end

end X86.Pilot.NC3BodyS218Out
