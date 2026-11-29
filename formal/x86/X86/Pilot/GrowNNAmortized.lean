module

public import X86.Pilot.GrowNNFinish
public import X86.Pilot.GrowAmortized
public meta import X86.Sym

/-!
# Pilot: `grow_amortized` from allocators that succeed

`GrowAmortized.spec` again from `finish_grow`'s `FinishGrow.PostNN`: when `len + additional` does not overflow and the
new layout is valid (`PreNN`), the growth succeeds (`PostNN`: RAX `usize::MAX`). The walks are `GrowAmortized`'s.
-/

namespace X86.Pilot.GrowAmortized

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit
open X86.Pilot.FinishGrow (gt_iff pow2_le)

@[expose] public section

section
variable [AllocModel]

/-- `Pre`, `len + additional` not overflowing and the new layout valid (the callers' checks, or the trap they skip). -/
structure PreNN (m : MachineData) : Prop where
  pre : Pre m
  req : lenOf m + addOf m < 2 ^ 64
  fit : newCap m * elemOf m ≤ 2 ^ 63 - alignOf m

/-- `Post`, and `Ok`. -/
def PostNN (m m' : MachineData) : Prop := Post m m' ∧ reg m' .rax = BitVec.allOnes 64

/-- **After `finish_grow`**, which returned `Ok`: the walk back, then the postcondition. -/
theorem fromBNN [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hB : run c jt [] 32 SB = run rc rj [] 32 SB) {m d1 : MachineData} {st2 : MachineState} (hpre : Pre m)
    (hreq : lenOf m + addOf m < 2 ^ 64) (hfitm : newCap m * elemOf m ≤ 2 ^ 63 - alignOf m) (hA : AtCall m d1)
    (hQ : FinishGrow.PostNN d1 st2.data)
    (hsp2 : rspOf st2.data = rspOf d1 + 8#64) (hpc2 : st2.pc = Host.addrOf (k + 32)) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostNN m st.data) st2 := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp; have h16 := f16 hpre
  obtain ⟨hFm, hFn, hsF, hFW⟩ := frame_ok hpre
  have w0 := hpre.wNw; have g := hpre.wG; have b0 := base_nw (self := ‹AllocModel›); have s0 := hpre.sNw
  have sg := hpre.sG; have sw := hpre.sW
  unfold NoWrap at w0 b0 s0
  unfold Apart at g sg sw
  have hWd := fgW hpre hA
  obtain ⟨⟨hnf, hf, hsv⟩, htag⟩ := hQ
  rw [hA.out] at htag
  rw [hA.out, hWd] at hnf
  rw [hA.out, hWd, hA.ptr, fgOsz hA, hA.al] at hf
  rw [hA.ptr, fgOsz hA] at hsv
  have hnsz : FinishGrow.nsz d1 = newCap m * elemOf m := by
    unfold FinishGrow.nsz; rw [hA.el, hA.nc, Nat.mul_comm]
  rw [hnsz] at hf
  have hfit0 : FinishGrow.fits d1 := by unfold FinishGrow.fits; rw [hnsz, hA.al]; exact hfitm
  have e24 : F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = F m + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e24] at hnf hf
  -- What `finish_grow` keeps.
  have hd1 : ∀ q, InRange (W m) (stack + 208) q ∨ InRange (selfOf m) 16 q → (d1.dmem.get? q).isSome :=
    fun q h => hA.kept _ (win_mapped hpre h)
  have hmap2 : ∀ q, InRange (W m) (stack + 208) q ∨ InRange (selfOf m) 16 q → (st2.data.dmem.get? q).isSome :=
    fun q h => hsv.2.1 q (not_old hpre (h.elim .inl (.inr ∘ .inl))) (hd1 q h)
  have hkeep : ∀ q, InRange (F m + BitVec.ofNat 64 40) 32 q ∨ InRange (selfOf m) 16 q →
      st2.data.dmem.get? q = d1.dmem.get? q := by
    intro q hq
    have hwin : InRange (W m) (stack + 208) q ∨ InRange (selfOf m) 16 q :=
      hq.elim (fun h => .inl (by revert h; range_omega)) .inr
    have hold := not_old hpre (hwin.elim .inl (.inr ∘ .inl))
    have hout : ¬InRange (F m + BitVec.ofNat 64 16) 24 q := by rcases hq with h | h <;> revert h <;> range_omega
    have hb : ¬InRange base size q := by rcases hq with h | h <;> revert h <;> range_omega
    have hw : ¬InRange (W m) (stack + 136) q := by rcases hq with h | h <;> revert h <;> range_omega
    by_cases hfit : FinishGrow.fits d1
    · rcases (hf hfit).2 with ⟨-, -, -, hso⟩ | ⟨-, hmv, hso⟩
      · exact hso q fun h => h.elim hout fun h => h.elim hb hw
      · have hn := hmv.not_new (hd1 q hwin) hold
        exact hso q fun h => h.elim hout fun h => h.elim hold fun h => h.elim hn fun h => h.elim hb hw
    · exact (hnf hfit).2.2.2 q fun h => h.elim (fun h => hout (h.mono (by omega))) hw
  have hB2 : AtB m st2.data := by
    refine ⟨hsp2.trans (by rw [hA.sp]), (hsv.1 .rbx rfl).trans hA.bx, (hsv.1 .r15 rfl).trans hA.r15,
      (hsv.1 .rbp rfl).trans hA.bp, (hsv.1 .r12 rfl).trans hA.r12, (hsv.1 .r13 rfl).trans hA.r13, fun p hp => ?_, ?_,
      fun i hi => hmap2 _ (.inl (hFW _ (inRange_add hFn hi))), hFn,
      fun i hi => hmap2 _ (.inr (inRange_add hpre.sNw hi)), hpre.sNw, hsF⟩
    · have hp' : 40 ≤ p.2 ∧ p.2 ≤ 56 := by
        simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> decide
      rw [word_congr fun i hi => hkeep _ (.inl (by unfold NoWrap at hFn; range_omega))]
      exact hA.wds p hp
    · rw [word_congr fun i hi => hkeep _ (.inl (by unfold NoWrap at hFn; range_omega)),
        hA.fr.word fun i hi h => by unfold NoWrap at hFn; revert h; range_omega, f64]
  have hl1 : ∀ q, live d1.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by revert h; range_omega
  have hF64 : ∀ q, InRange (F m) 64 q → InRange (W m) (stack + 200) q := fun q h => by revert h; range_omega
  have hdf : st2.data.df = m.df := hsv.2.2.trans hA.df
  have hka : ∀ q, ¬InRange (ptrOf m) (osz m) q → (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q hq hs => hsv.2.1 q hq (hA.kept q hs)
  obtain ⟨-, hr⟩ := hf hfit0
  · rcases hr with ⟨h0, -, -, -⟩ | ⟨h0, hmv, hso⟩
    · exact absurd (h0.symm.trans (htag hfit0)) (by decide)
    · refine Eventually.mono (backB hp hB hB2 hpc2 (v := 0) (by decide) h0)
        fun st3 ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ => ⟨a1, a2, ?_⟩
      obtain ⟨hax, hs0, hs8⟩ := a7 rfl
      have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_of_same a6 fun i hi h => by
        revert h; range_omega
      refine ⟨⟨fun _ => ⟨hreq, hs0.trans ((hsv.1 .r14 rfl).trans hA.r14), ?_, ?_⟩, fun h => absurd hax h,
        ⟨a3, fun q hq hs => a5 q (hka q hq hs), a4.trans hdf⟩⟩, hax⟩
      · rw [hs8]
        exact (hmv.pre hA.fr (fun q h => win_mapped hpre (.inl (hFW q (h.mono (by omega))))) hA.kept hl1
          fun i hi h => not_old hpre (.inl (hFW _ (h.mono (by omega)))) (old_byte hpre hi)).post a6
          (fun q h => ⟨win_mapped hpre (.inr h), not_old hpre (.inr (.inl h))⟩)
          (fun q h => hmap2 q (.inr h)) a5 hl3
      · rw [hs8]
        refine ((hA.fr.trans hso).trans a6).mono fun q h => ?_
        rcases h with (h | h | h | h | h | h) | h
        · exact .inr (.inr (.inr (.inr (hF64 q h))))
        · exact .inr (.inr (.inr (.inr (by revert h; range_omega))))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (h.mono (by omega)))))
        · exact .inl h

/-- **The contract from allocators that succeed**: placed anywhere, a code whose walks are the reference copy's,
calling `finish_grow` at `l`, grows the vector. -/
theorem specNN [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {l : Label} (hp : Placed c k)
    (hA : run c jt [31] 0 SA = run rc rj [31] 0 SA) (hC : run c jt [] 31 SC = some [⟨[], wC.S0, .call l 32⟩])
    (hB : run c jt [] 32 SB = run rc rj [] 32 SB) (hfg : Spec (Labels.label l) FinishGrow.Pre FinishGrow.PostNN) :
    Spec (Host.addrOf k) PreNN PostNN := by
  intro m ⟨hpre, hreq, hfitm⟩
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  have hm : Match (EA m) SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(ptr0 rfl).symm, ((eval_ptr rfl 64).trans (f64 m)).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp (hA.trans wA) hwf (by walk_ret) rfl hm ⟨fun st ⟨hm0, _, hpc⟩ => ?_,
    fun st ⟨_, hc, _⟩ => ?_, trivial⟩
  · exact toCall hp hC hpre hreq hm0 hpc fun st1 hpc1 hA1 =>
      call_leaf (env := EA m) hpc1 hfg (fgPre hpre hA1) fun st2 hpc2 hsp2 hQ =>
        fromBNN hp hB hpre hreq hfitm hA1 hQ hsp2 hpc2
  · have hc1 : ncC.eval (EA m) = false := hc.1
    rw [ncC_eval.mpr hreq] at hc1
    exact absurd hc1 (by decide)

end

end

end X86.Pilot.GrowAmortized
