module

public import X86.Pilot.NC3BodyCuts
public import X86.Pilot.NC3Done

/-!
# `product::polynomial`'s pool task (`New_call_3`): what the body's steps keep

`Av`: a frame byte missing `Bk`'s words (56 to 88, 96, 144). `bk_keep`: `Bk` through writes in `Z` missing them;
`acc_keep`: the sums through writes missing their block; `av_lim`: a walk's ranges missing `Bk`'s words.
-/

namespace X86.Pilot.NC3BodyKit

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC3Model X86.Pilot.NC3BodyCuts X86.Pilot.NC3Kit
open X86.Pilot.NC3Entry X86.Pilot.NC3Item

@[expose] public section

variable [AllocModel] [XHostV]

/-- A byte missing `Bk`'s frame words: 56 to 88 (the bits, `i`, the sums), 96 (`j`), 144 (the block's end). -/
def Av (m : MachineData) (p : BitVec 64) : Prop :=
  p.toNat < (F m).toNat + 56 ∨ ((F m).toNat + 88 ≤ p.toNat ∧ p.toNat < (F m).toNat + 96) ∨
    ((F m).toNat + 104 ≤ p.toNat ∧ p.toNat < (F m).toNat + 144) ∨ (F m).toNat + 152 ≤ p.toNat

omit [AllocModel] [XHostV] in
theorem av_lim {m : MachineData} {lim : List (Nat × Nat × Nat)} (h1 : limAv lim 56 88 = true)
    (h2 : limAv lim 96 104 = true) (h3 : limAv lim 144 152 = true) : ∀ p, limF m lim p → Av m p := by
  intro p hp
  have c1 := limF_av h1 p hp
  have c2 := limF_av h2 p hp
  have c3 := limF_av h3 p hp
  unfold Av
  omega

omit [AllocModel] [XHostV] in
/-- **The sums**, through writes missing their block. -/
theorem acc_keep {c : Cf} {m : MachineData} {i n : Nat} {d d' : DataMem} {sp : BitVec 64} (h : Acc c m i n d sp)
    (hnw : NoWrap sp 49152) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → ¬InRange sp 49152 p) : Acc c m i n d' sp :=
  fun w hw => (hf.word fun j hj hx => hX _ hx (in_word hnw (by omega) hj)).trans (h w hw)

/-- **What every point of the body keeps**, through writes in `Z` (relative to the item's head) missing `Bk`'s
words. -/
theorem bk_keep {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
    {st st' : MachineState} (hB : Bk c m i j d0 sp bp st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → Z m d0 p) (hav : ∀ p, X p → Lo m p → Av m p)
    (hrsp : rspOf st'.data = F m + BitVec.ofNat 64 32)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hr14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Bk c m i j d0 sp bp st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have hI := hB.it
  have hlo : ∀ p, X p → (T0 m).toNat ≤ p.toNat → p.toNat < (T0 m).toNat + stack + 43864 → Av m p := by
    intro p hp a b
    have hs := stk_out hpre hI.k0 ⟨a, b⟩
    rcases hX p hp with ⟨hl, -⟩ | hx | hx
    · exact hav p hp hl
    · exact absurd hx hs.1
    · exact absurd hx hs.2
  have kw : ∀ o, (56 ≤ o ∧ o + 8 ≤ 88) ∨ o = 96 ∨ o = 144 → fw m st'.data.dmem o = fw m st.data.dmem o := by
    intro o ho
    refine fw_keep hpre hf (by omega) fun p hp => ?_
    by_cases hin : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864
    · have := hlo p hp hin.1 hin.2
      unfold Av at this
      omega
    · omega
  refine ⟨it_keep hpre hI hf hX (fun p hp hl => ?_) hrsp hrbp hrbx hr13 hr14 hdf hk, hB.ge, hB.lt,
    (kw 56 (.inl (by decide))).trans hB.w56, (kw 64 (.inl (by decide))).trans hB.w64,
    (kw 80 (.inl (by decide))).trans hB.w80, (kw 96 (.inr (.inl rfl))).trans hB.w96,
    (kw 144 (.inr (.inr rfl))).trans hB.w144, nb_kept hB.snb hk, hB.sal, nb_kept hB.bnb hk, hB.bsp⟩
  have := hav p hp hl
  unfold Av at this
  omega

end

end X86.Pilot.NC3BodyKit
