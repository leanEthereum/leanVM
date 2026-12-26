module

public import ProverX64V3Clmul.Shim.Start.Kit

/-!
# `start`'s walk: an edge and a call, generically

- `edge_step`: a leaf of a walk at a cut `B`: `At2.next` with the leaf's writes in the frame, `res`
  or the output's words (`limOk`), `SBase` carried over (`leaf_base`);
- `call_step`: a call leaf, the callee's `Spec`, its return at `B`: `At2.call` with the callee's
  footprint a `CallEff` (`callEff_rt`), `B` with only the base regions; the caller states its facts
  at `B` from the callee's postcondition, given the runtime after it (`RtNow`) and the blocks it
  owns unchanged unless written (`TodoOk` against the memory at the call).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk Rt Ctx)

@[expose] public section

section
variable [Host] {c : SC}

/-- **A leaf at a cut**: from `A` at a leaf of its walk reaching `B` under `σs`, the leaf's writes
within `limOk` ranges, `B`'s new regions (from `p`) new (`Fresh2`), its aliases and bounds, and
`B`'s facts from `SBase` after the leaf. -/
theorem edge_step (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {todo : List HeapBlock} (hb : SBase c todo s.data) {S : SState}
    {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + B.i)) {σs : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B p S lim = true)
    (hlim : limOk A lim = true) (hcv : (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hfr : Fresh2 c.m0 s1.data c.Out B (gOf σs (A.envAt c.k g s.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data) =
      (B.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data)).toNat < q.2)
    (hP : SBase c todo s1.data →
      (∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a) →
      P' (gOf σs (A.envAt c.k g s.data)) s1.data) :
    AtS c B P' (gOf σs (A.envAt c.k g s.data)) s1 := by
  have hw : writesWithin S lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  obtain ⟨hb1, -, hsame⟩ := leaf_base h h.got hrs hA hm hw hlim hb
  refine At2.next hA hm hpc hok hfr hal hbd (fun a ha ↦ ?_) (hP hb1 hsame)
  exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcv (ha.elim id False.elim))

/-- **A call leaf, its return at `B`**: the leaf's writes within `limOk` ranges; at the call the
runtime at `σ` (from `SBase` after the leaf); the callee's `Spec` and its precondition; its
postcondition the runtime's `RtPost` writing `W`, within the call's ranges `clim` or fresh blocks
`G`, the runtime owning nothing new but what was not data memory or `G`, the blocks `todo` still
live and not written; `B`'s base regions only. The caller's facts at `B` from the post, given the
runtime after the call and the blocks `todo` as at the call. -/
theorem call_step (h : SHyp c) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c A P g s)
    (hheld : ∀ r b n, 6 ≤ r → (A.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ i < n,
      c.Held (b + BitVec.ofNat 64 i))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {l : Label}
    {i : Nat} (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call l i))
    {lim : List (Nat × Nat × Nat)}
    {todo : List HeapBlock} {σ : RtState} (hn : RtNow c.rc σ s1.data.dmem) (hth : SameThreads c.σ₀ σ)
    (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem) (hrsp : rspOf s1.data = c.base)
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.label! l) Pc Qc) (hPc : Pc s1.data) (hi : B.i = i)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {clim : List (Nat × Nat × Nat)} {G : BitVec 64 → Prop} (hG : ∀ a, G a → c.rc.Fresh a)
    (hok : callOk2 σs res resM A B 6 S lim clim [] = true) (hB6 : B.rs.length ≤ 6)
    (hBal : B.aliases = []) (hBbd : B.bounds = [])
    (hcv : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true)
    (hQ : ∀ s2 : MachineState, Qc s1.data s2.data → ∃ (σ' : RtState) (W : BitVec 64 → Prop),
      RtPost c.rt c.S σ σ' W s1.data s2.data ∧
      (∀ a, W a → InLim (A.envAt c.k g s.data) clim a ∨ G a) ∧
      (∀ a, σ'.own a → σ.own a ∨ (s1.data.dmem.get? a).isNone) ∧
      (∀ b ∈ todo, b ∈ σ'.live ∧ ∀ j < b.2, ¬ W (b.1 + BitVec.ofNat 64 j)) ∧
      (RtNow c.rc σ' s2.data.dmem → SameThreads c.σ₀ σ' → (TodoOk c.rc σ todo s1.data.dmem s1.data.dmem →
          TodoOk c.rc σ' todo s1.data.dmem s2.data.dmem) → KeptRel (rtRel c.σ₀.own) c.m0.dmem s2.data.dmem →
        P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2.data)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c B P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2) s1 := by
  refine At2.call hA hm hpc hspec hPc hi (Rc := Rc c σ G s1.data) hok fun s2 hq ↦ ?_
  obtain ⟨σ', W, hpost, hW, hown, hlive, hP'⟩ := hQ s2 hq
  have hk2 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s2.data.dmem := hk.trans_rt hpost.keep (fun _ h ↦ h) hn.2.2.2
  have hn2 : RtNow c.rc σ' s2.data.dmem := rtNow_post hpost hn.2.2.2 hk fun a ha _ hns hsome ↦ by
    rcases hown a ha with h' | h'
    · exact absurd h' hns
    · rw [Option.isNone_iff_eq_none.mp h'] at hsome
      cases hsome
  have hce : CallEff (A.envAt c.k g s.data) c.Out c.m0 B
      (gC σs res resM (A.envAt c.k g s.data) s2.data) 6 clim (Rc c σ G s1.data) s1.data s2.data
      (rtRel c.σ₀.own) :=
    callEff_rt h hrs hlab hA hpost hn.2.2.2 hk hrsp hW hG fun r b n h6 hr j hj hrc ↦ by
      have hh := hheld r b n h6 hr j hj
      rcases hrc with h' | h' | h' | h'
      · exact hh.not_fresh (hn.2.2.2 _ h')
      · exact hh.2.2.1 h'
      · exact hh.not_fresh (hG _ h')
      · have := hk.getRt hh.2.1 hh.1
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
  refine ⟨hce, fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none hB6,
    (fun q hq ↦ by rw [hBal] at hq; cases hq), (fun q hq ↦ by rw [hBbd] at hq; cases hq),
    (fun a ha ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcv (ha.elim id False.elim))),
    hP' hn2 ⟨hpost.threads.1.trans hth.1, hpost.threads.2.trans hth.2⟩
      (fun ht ↦ todo_post h hn ht (W := W) (hpost.2.2.2.1.mono fun a ha ↦ by
        rcases ha with ha | ha | ha | ha
        · exact .inl ha
        · refine .inr (.inl ?_)
          unfold scratch at ha
          rwa [hrsp] at ha
        · exact .inr (.inr (.inl ha))
        · exact .inr (.inr (.inr ha)))
      (fun b hb ↦ (hlive b hb).1) fun b hb j hj ↦ (hlive b hb).2 j hj) hk2⟩

end

end

end ProverX64V3Clmul.Shim.Start
