module

public import X86.Pilot.SOCTKit

/-!
# `stack_open::commit`: `Body` through a step that frees a block

A step (the sums' `free`) whose writes are in the stack outside frame words 32 to 40 and 96 to 160, in the registry,
or in a block `F` whose bytes were not data memory at the entry or in the stream's block there, apart from the stream's
block and the `ProverData`'s at the cut, keeps `Body` (`Body.keepF`); data bytes outside `F` stay data memory and keep
their registry entries.
-/

namespace X86.Pilot.SOCFree

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCImg X86.Pilot.SOCFresh X86.Pilot.SOCBody X86.Pilot.SOCT
  X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`Body` through a step that frees a block `F`.** -/
theorem Body.keepF {K : Nat} {m : MachineData} (hpre : Pre K m) {st st' : MachineState} (bd : Body K m st)
    {F X : BitVec 64 → Prop}
    (hF : ∀ q, F q → (m.dmem.get? q = none ∨ PsBlk m q) ∧ ¬SB m st.data.dmem q ∧
      ¬PDB (argsOf m) st.data.dmem (at' (B m) 96) q)
    (hcf : CallFrameOut st.data (B m) (ws m) F st'.data)
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → (InRange (Stack K m).1 (stack + 224 + K) q ∧ ¬InRange (at' (B m) 32) 8 q ∧
      ¬InRange (at' (B m) 96) 64 q) ∨ InRange base size q ∨ F q)
    (hlv : ∀ q, ¬F q → live st'.data.dmem q = live st.data.dmem q)
    (h12 : reg st'.data .r12 = reg st.data .r12) (h14 : reg st'.data .r14 = reg st.data .r14)
    (h15 : reg st'.data .r15 = reg st.data .r15) (hbx : reg st'.data .rbx = reg st.data .rbx) : Body K m st' := by
  have nF : ∀ q, (m.dmem.get? q).isSome → ¬PsBlk m q → ¬F q := fun q h1 h2 hq => by
    rcases (hF q hq).1 with h | h
    · rw [h] at h1; exact absurd h1 (by decide)
    · exact h2 h
  -- a byte of the entry's data outside the stream's block there, the stack and the registry is kept
  have kE : ∀ q, (m.dmem.get? q).isSome → ¬PsBlk m q → ¬InRange (Stack K m).1 (Stack K m).2 q →
      ¬InRange base size q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 h3 h4 => hf q fun hx => by
    rcases hX q hx with h | h | h
    · exact h3 (sw h.1)
    · exact h4 h
    · exact nF q h1 h2 h
  have fr : SameOutside m.dmem st'.data.dmem (Wr K m) := (bd.fr.trans hf).mono fun q h => by
    rcases h with h | h
    · exact h
    · rcases hX q h with h | h | h
      · exact .inr (.inr (.inl h.1))
      · exact .inr (.inr (.inr (.inl h)))
      · rcases (hF q h).1 with h | h
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr h))))
  have h280 : ∀ q, InRange (psA m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kE q (hpre.psR q (.inl hq)).1 (ps_notB hpre hq) (hpre.psR q (.inl hq)).2.1 (hpre.psR q (.inl hq)).2.2.1
  have hdr := hdr_in (a := strV m) (o := 0) (by decide) fun q hq => h280 q (strV_in hq)
  have hc := word_in (a := strV m) (o := 0) (by decide) fun q hq => h280 q (strV_in hq)
  simp only [at', BitVec.add_zero] at hdr hc
  have hcap : capAt st'.data.dmem (strV m) = capAt st.data.dmem (strV m) := by unfold capAt; rw [hc]
  have hSB : ∀ q, SB m st'.data.dmem q ↔ SB m st.data.dmem q := fun q => by unfold SB blkAt; rw [hdr.1, hcap]
  have hpos : 0 < (argsOf m).cwLen := by
    show 0 < stN m * 2 ^ rtOf m
    have := hpre.lanes; have := hpre.nl1
    exact Nat.mul_pos (by rw [hpre.lanes]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have pdk := PDAt.keep bd.pd hpos hf
    (fun q hx hq => by
      have hs := frame_stk hpre (by decide) (by decide) hq
      rcases hX q hx with h | h | h
      · exact h.2.2 hq
      · exact stk_notG hpre hs h
      · exact nF q (stk_m hpre hs) (stk_notB hpre hs) h)
    (fun q hx hq => by
      obtain ⟨hn, hs, hg⟩ := pdb_byte bd.pd hq
      rcases hX q hx with h | h | h
      · have := stk_m hpre (sw h.1)
        rw [hn] at this
        exact absurd this (by decide)
      · exact hg h
      · exact (hF q h).2.2 hq)
    (fun q hq => hlv q fun h => (hF q h).2.2 hq) (fun q hq hs => hcf.kept q (fun h => (hF q h).2.2 hq) hs)
  have mkK : ∀ q, MkBytes m.dmem (psA m) q → st'.data.dmem.get? q = m.dmem.get? q := fun q hq => by
    obtain ⟨hs, hnS, hnG, -⟩ := hpre.psR q (mk_sub hq)
    exact (kE q hs (hpre.mkB q hq) hnS hnG).trans (bd.mkE q hq)
  have vK : ∀ {v : BitVec 64} {e : Nat}, 0 < e → VecAt st.data.dmem v e →
      (∀ q, InRange v 24 q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, InRange (ptrAt st.data.dmem v) (capAt st.data.dmem v * e) q → ¬F q) → VecAt st'.data.dmem v e :=
    fun he hv h24 hn => SOCT.vecAt_keepR hv h24 (fun h0 => by
      obtain ⟨-, -, o3, -, -, -⟩ := hv.own h0
      exact hlv _ (hn _ (inR0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) he)))) fun h0 i hi => by
      obtain ⟨-, -, o3, -, -, -⟩ := hv.own h0
      exact hcf.kept _ (hn _ (inR hi)) (o3 i hi)
  have ps' : PSOk st'.data.dmem (psA m) := by
    refine ⟨vK (by decide) bd.psOk.stream (fun q hq => h280 q (strV_in hq)) fun q hq => fun h => (hF q h).2.1 ?_,
      vK (by decide) bd.psOk.merkle (fun q hq => (mkK q (.inl hq)).trans (bd.mkE q (.inl hq)).symm)
        fun q hq => ?_⟩
    · have h0 : capAt st.data.dmem (strV m) ≠ 0 := fun h0 => by
        rw [show at' (psA m) 232 = strV m from rfl, h0] at hq; unfold InRange at hq; omega
      unfold SB blkAt; simp only [h0, ite_false]; exact hq
    · obtain ⟨h1, h2⟩ := mk_blk hpre bd hq
      exact nF q h1 h2
  refine ⟨⟨hcf.words, hcf.df.trans bd.cf.df, fun q hb hm => hcf.kept q (nF q hm hb) (bd.cf.kept q hb hm)⟩, fr,
    fun q hq hb => (hlv q (nF q hq hb)).trans (bd.lv q hq hb), img_keep hpre fr,
    h12.trans bd.r12, h14.trans bd.r14, h15.trans bd.r15, hbx.trans bd.rbx, ?_, pdk.1, ps',
    fun q hq => bd.sOld q ((hSB q).mp hq), mkK, by rw [hdr.2]; exact bd.len,
    fun q hq hb => bd.sPD q ((hSB q).mp hq) ((pdk.2 q).mp hb)⟩
  refine (hf.word fun j hj hx => ?_).trans bd.w32
  have hq : InRange (at' (B m) 32) 8 (at' (B m) 32 + BitVec.ofNat 64 j) := inR hj
  have hs := frame_stk hpre (by decide) (by decide) hq
  rcases hX _ hx with h | h | h
  · exact h.2.1 hq
  · exact stk_notG hpre hs h
  · exact nF _ (stk_m hpre hs) (stk_notB hpre hs) h

end

end

end X86.Pilot.SOCFree
