module

public import X86.Auto.FindFirstCall
public import X86.Auto.ViewLoad

/-!
# `find_first`: the head (`step1`: the exit at `i = n`, or `first_nonce` on batch `w + i`)
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Find_first_c2cd4347
open X86.Pilot.FoldReduce (predV firstIn Enc stV enV bbV firstIn_empty firstIn_cons)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The call leaf's arguments (`max(64 b, from)`, `(64 b).saturating_add(64)`, `(1 << bits) - 1`) and memory. -/
theorem callF (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 2928 [] c1 (Inv1 m) g st)
    {st1 : MachineState} (hm : Match (c1.envAt k g st.data) w1.S1 st1.data) :
    Wr m st1.data.dmem ∧ FirstNonce.tplOf st1.data = tplP m ∧ FirstNonce.atOf st1.data = lane m ∧
      rspOf st1.data = W m + BitVec.ofNat 64 2832 ∧ FirstNonce.sOf st1.data = (stV (wOf m) (frm m) (iN g)).toNat ∧
      FirstNonce.eOf st1.data = (enV (wOf m) (iN g)).toNat ∧
      FirstNonce.maskOf st1.data = (1 <<< bits m) - 1 := by
  obtain ⟨hK, hW, -, -⟩ := id hA.p
  have hS := hpre.sep.kept hA.kept
  have hw := words hpre hW
  have ld : ∀ {r j n : Nat} {x : BitVec 64}, c1.rs[r]? = some (j, n) → (x, n) ∈ own m ++ ro m → g j = x →
      (c1.envAt k g st.data).load r 0 n = wordN st.data.dmem x n := fun hr hc hg => by
    rw [V.ld_cell (hS.map _ hc) hr (off := 0) (by rw [hg, BitVec.add_zero]) (by dsimp only; omega) (o := 0) (by omega),
      BitVec.add_zero]
  have hf : (c1.envAt k g st.data).load 1 0 8 = frm m := (ld rfl (by simp [own]) hK.2.1).trans hw.1
  have hl : (c1.envAt k g st.data).load 2 0 8 = word m.dmem (laneP m) := (ld rfl (by simp [own]) hK.2.2.1).trans hw.2.1
  have hb : ((c1.envAt k g st.data).load 3 0 1).toNat = bits m := by
    rw [ld rfl (by simp [own]) hK.2.2.2.1, hw.2.2.1]
    rfl
  have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
  reg_of hm .rsi as hsi
  reg_of hm .rdx as hdx
  reg_of hm .rcx as hcx
  reg_of hm .r8 as hr8
  have hb6 : (g 24 + g 23) <<< 6 = bbV (wOf m) (iN g) := by rw [← hK.2.2.2.2.2]; simp [bbV, iN]
  refine ⟨hW.step hfr,
    (At2H.argV hm .rdi 22 (by decide +kernel)).trans hK.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold FirstNonce.atOf lane
    simp only [hsi, hl]
  · rw [show rspOf st1.data = _ from At2H.argP hm (r := 0) (j := 17) (sz := 2936) rfl .rsp 2832 (by decide +kernel),
      At2H.frameBase hA]
    rfl
  · unfold FirstNonce.sOf stV
    simp only [hdx, hf, hb6]
  · unfold FirstNonce.eOf enV
    simp only [hcx, hb6, Nat.add_comm _ 64]
    rw [BitVec.add_comm]
    rfl
  · unfold FirstNonce.maskOf
    simp only [hr8, hb, Nat.mod_eq_of_lt hpre.bits64, not_shl_allOnes _ hpre.bits64]

/-- **The head**: the exit at `i = n`, or `first_nonce` on batch `w + i`. -/
theorem step1 (hp : Placed code k) (hpre : PreV m)
    (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 2928 [] c1 (Inv1 m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨
      ∃ g', At2H k m 2928 [] c2 (fun g' d => Inv2 m g' d ∧ iN g' = iN g) g' st') st := by
  obtain ⟨hK, hW, hle, hres⟩ := id hA.p
  refine hA.walk hp w1 (by walk_ret) ?_
  auto_leaves ret (
    auto_ret hA
    conds hc [hK.1]
    reg_of hm .rax as hax
    refine .inl ⟨h1, h2, ⟨hW.step (At2H.leafFr hA rfl hm (by decide +kernel)), h3⟩, ?_⟩
    rw [hres, firstIn_empty _ (by unfold iN nOf; omega)]
    simp [Enc, hax, hK.1, BitVec.toNat_eq.mpr hc]) call (
    intro st1 hl
    have hz := hl.2.1.1
    conds hz [hK.1]
    refine (At2H.callStack hA (fnS hfn) ok12 rfl (P' := fun g' d => Inv2 m g' d ∧ iN g' = iN g)
      (fun st1 hm hk _ hdf _ _ _ => ?_) (fun st1 st2 hm _ hq _ => ?_) st1 hl).mono fun _ h => .inr ⟨_, h⟩
    · obtain ⟨hw1, ht, ha, hr, -, -, -⟩ := callF hpre hA hm
      exact fnPre hpre hk hw1 ht ha hr (hdf.trans hpre.df)
    · obtain ⟨hw1, ht, ha, hr, hs, he', hmk⟩ := callF hpre hA hm
      have hw2 : Wr m st2.data.dmem := hw1.call (by
        have := hq.2.1
        unfold FirstNonce.TOf at this
        rwa [hr, BitVec.add_sub_cancel] at this)
      have hlt : iN g < nOf m := by unfold iN nOf at *; omega
      refine ⟨⟨⟨?_, hw2, ?_, ?_⟩, hlt, ?_⟩, ?_⟩
      all_goals (try simp only [Keep, iN]); (try auto_ghosts)
      exact hK
      exact hle
      exact hres
      exact fnTag hpre hw1 ht ha hs he' hmk hq)

end

end

end X86.Auto.FindFirst
