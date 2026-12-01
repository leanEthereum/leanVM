module

public import X86.Cfg.SimAt
public import X86.Cfg.SpecWWalk

/-!
# A function's cuts, every step's writes confined

`At.walkW`: a walk from a cut over `wstep W`, its leaves' writes in `W`; `At.callW`: a call leaf, the callee's
confined contract, its window in `W`.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

section
variable [XHostV]

/-- **A walk from a cut**, confined: its leaves from the template, their writes in `W`. -/
theorem At.walkW {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {m0 : MachineData}
    {fsz : Nat} {A : Cut} {X : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k) (hA : At k m0 fsz A X P g st) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv)
    {W : BitVec 64 → Prop} (hcov : AllOf (fun lf => ∀ a, Written (A.envAt k g st.data) lf.S a → W a) lv)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (wstep W) R st') lv) :
    Eventually (wstep W) R st :=
  walk_thenW hp hw hA.wf hret hcov hA.pc hA.m cont

variable {k : Nat} {m0 : MachineData} {fsz : Nat} {A B : Cut} {X X' : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **A call leaf**, confined: the callee's confined contract, its window in `W`, then `B` under `σ`, the results
`res` as ghosts. -/
theorem At.callW (hA : At k m0 fsz A X P g st) {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {Wc : MachineData → BitVec 64 → Prop} {W : BitVec 64 → Prop}
    (hspec : SpecW (Labels.label l) Pc Wc Qc) (hPc : Pc st1.data) (hWin : ∀ p, Wc st1.data p → W p)
    {clim : List (Nat × Nat × Nat)}
    (hQ : ∀ d2, Qc st1.data d2 → SameOutside st1.data.dmem d2.dmem (InLim (A.envAt k g st.data) clim) ∧
      Saved st1.data d2)
    (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk σ res A B p S lim clim = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      Fresh m0 B (gCall σ res (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCall σ res (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCall σ res (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ a, X g a ∨ InLim (A.envAt k g st.data) lim a ∨ InLim (A.envAt k g st.data) clim a →
        X' (gCall σ res (A.envAt k g st.data) st2.data) a) ∧
      P' (gCall σ res (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (wstep W) (fun st2 => At k m0 fsz B X' P' (gCall σ res (A.envAt k g st.data) st2.data) st2)
      st1 := by
  simp only [callOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hw⟩, hinh⟩, hlim⟩ := hok
  refine call_leafW hpc hspec hPc hWin fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hfr, hal, hX, hP⟩ := hB st2 hq
  obtain ⟨hso, hsv⟩ := hQ _ hq
  let E := A.envAt k g st.data
  let g' := gCall σ res E st2.data
  have hnone : ∀ j, (res.map (·.2)).contains j = false → res.find? (fun q => q.2 == j) = none := by
    intro j hj
    apply List.find?_eq_none.mpr
    intro q hq he
    simp only [beq_iff_eq] at he
    simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and] at hj
    exact hj q hq he
  have hv : GOk σ (res.map (·.2)) E g' := fun j hj => by
    show gCall σ res E st2.data j = _
    unfold gCall
    rw [hnone j hj]
  have hk1 := hm.kept hA.wf
  have hk := hk1.trans hsv.2.1
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_, wf_inherit hv hA.wf hk (hA.kept.trans hk) hinh hfr,
    Cut.match_of (fun q hq => ?_) (fun w hw' j hj => ?_) hal, hA.kept.trans hk,
    hsv.2.2.trans (hm.df.trans hA.df),
    ((hA.frame.trans (hm.sameOutside_within hA.wf hlim)).trans hso).mono fun a h =>
      hX a (h.elim (fun h => h.elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr h)), hP⟩
  · have h1 : (res.map (·.2)).contains j = false := by
      simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
      intro q hq he
      have := List.all_eq_true.mp hrx q hq
      simp only [decide_eq_true_eq] at this
      omega
    exact (hv j h1).trans (by rw [fixed_sv hfx hj]; rfl)
  · have hc := List.all_eq_true.mp hr q hq
    simp only [cregOk, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (hc | ⟨hcs, hc⟩) | ⟨hrsp, hc⟩
    · split at hc
      · rename_i j hj
        rw [hj]
        show st2.data.regs.get64 q.1 = gCall σ res E st2.data j
        unfold gCall
        rw [of_decide_eq_true hc]
      · cases hc
    · rw [hsv.1 q.1 hcs]
      exact regOk_eval hv hm hc
    · split at hc
      · rename_i r o r' o' hs ht
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [Reg64.eq_of_beq hrsp, tsub_eval hv ht]
        show rspOf st2.data = E.base r + BitVec.ofInt 64 (o + 8)
        rw [hsp2, show rspOf st1.data = _ from hm.regs .rsp _ hs, BitVec.ofInt_add, ← BitVec.add_assoc]
        rfl
      · cases hc
  · have hc := List.all_eq_true.mp hw w hw'
    simp only [cwordOk, Bool.and_eq_true] at hc
    obtain ⟨hc, hav⟩ := hc
    obtain ⟨r', b, nA, hA', hr', hsz, hb, hby⟩ := wordOk_bytes (d' := st2.data)
      (ret' := (Host.addrOf (k + B.ret)).toBitVec) hv hm hc
    rw [hr'] at hav
    rw [hb, ← hby j hj]
    exact hso _ (not_inLim hA.wf hA' hsz hav (by omega) (by omega))

end

end

end X86.Cfg
