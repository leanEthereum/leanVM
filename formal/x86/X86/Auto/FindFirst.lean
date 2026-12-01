module

public import X86.Auto.FindFirstStep

/-!
# `Sequential::find_first` (`Find_first_c2cd4347`): the contract

The entry, then the head (`step1`: the exit, or `first_nonce` on batch `w + i`) and the return from the call
(`step2`: the hit's exit, or the next index), by one `Sym.loop` on `2 (n - i) + 1` at the head, `2 (n - i)` after the
call.
-/

namespace X86.Auto.FindFirst

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Find_first_c2cd4347
open X86.Pilot.FoldReduce (firstIn Enc firstIn_cons)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [AllocModel] in
/-- **Back from `first_nonce`**: the hit's exit, or the next index. -/
theorem step2 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 2928 [] c2 (Inv2 m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m 2928 [] c1 (Inv1 m) g' st' ∧ iN g' = iN g + 1) st := by
  obtain ⟨⟨hK, hW, hle, hres⟩, hlt, htag⟩ := id hA.p
  have hn : nOf m < 2 ^ 64 := (reg m .rdi).isLt
  have e1 : (g 24 + 1#64).toNat = iN g + 1 := toNat_succ hlt hn
  have ht1 : (g 25 == 1#64) = predB m (iN g) := by rw [htag]; cases predB m (iN g) <;> rfl
  refine hA.walk hp w2 (by walk_ret) ?_
  auto_leaves ret (
    auto_ret hA
    conds hc [ht1]
    reg_of hm .rax as hax
    reg_of hm .rdx as hdx
    refine .inl ⟨h1, h2, ⟨hW.step (At2H.leafFr hA rfl hm (by decide +kernel)), h3⟩, ?_⟩
    have hne : g 24 ≠ reg m .rdi := fun h => absurd (congrArg BitVec.toNat h) (Nat.ne_of_lt hlt)
    rw [hres, firstIn_cons _ hlt, hc]
    simp [Enc, hax, hdx, hK.1, hne, iN]) cut (
    auto_toHW hA c1 (Inv1 m) [Inv1, Keep, iN, hK, e1] with (Skel.idσ [18, 19, 20, 21, 22, 23]) pre (
      conds hc [ht1]
      have hfr := hW.step (At2H.leafFr hA rfl hm (by decide +kernel))
      have hr' : res m = firstIn (predB m) (iN g + 1) (nOf m) := by rw [hres, firstIn_cons _ hlt, hc]; rfl))

/-- **`find_first`'s contract.** -/
theorem spec (hp : Placed code k)
    (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post) :
    Spec (Host.addrOf k) PreV PostV := fun m hpre =>
  (entry hp hpre).bind fun _ ⟨g, hA⟩ =>
    Sym.loop (Q := Ret m) (fun n st => (∃ g, n = 2 * (nOf m - iN g) + 1 ∧ At2H k m 2928 [] c1 (Inv1 m) g st) ∨
      ∃ g, n = 2 * (nOf m - iN g) ∧ At2H k m 2928 [] c2 (Inv2 m) g st)
      (fun _ _ h => h.elim
        (fun ⟨g, hn, hA⟩ => (step1 hp hpre hfn hA).mono fun _ q => q.elim .inl fun ⟨g', hB⟩ =>
          .inr ⟨_, by have := hB.p.2; have := hB.p.1.2.1; omega, .inr ⟨g', rfl, { hB with p := hB.p.1 }⟩⟩)
        fun ⟨g, hn, hA⟩ => (step2 hp hA).mono fun _ q => q.elim .inl fun ⟨g', hB, e⟩ =>
          .inr ⟨_, by have := hA.p.2.1; have := hB.p.2.2.1; omega, .inl ⟨g', rfl, hB⟩⟩)
      (.inl ⟨g, rfl, hA⟩)

end

end

end X86.Auto.FindFirst
