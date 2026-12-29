module

public import ProverAsm.Bus.X64.Sort.Qs.Tails

/-!
# `quicksort<(usize, Placement)>`: its calls

`median3_rec` and the recursive `quicksort` are entered at the frame's base, `F` below the entry's RSP. A callee's
`RtPost` writes the runtime's memory, its stack below the frame, a part `G` of the slice and unmapped bytes; where `G`
meets a region of the cut that calls it, the region is born and the bytes are in the call's written ranges `clim`.
`call_at` takes such a call leaf to the cut after the call, whose one region is the frame (`m3`, `rq`).
-/

namespace ProverAsm.Bus.X64.Sort.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Host] {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz F : Nat} {Le : α → α → Prop}
  {rt : Runtime} {S S' L k : Nat} {σ σc : RtState} {xs : List α} {m0 : MachineData}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- A byte of a region of a cut whose regions beyond the frame are `RegOk`: none of the runtime's now, data memory,
above the stack below the frame; and when the region is not born, outside the slice. -/
theorem reg_byte (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ sz F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hregs : ∀ r, 1 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) → RegOk sz F S σ xs m0 A r b n)
    (hrt : RtNow sz rt S σ xs m0 σc st.data) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (A.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬σc.own (b + BitVec.ofNat 64 i) ∧ (st.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ((rspOf m0).toNat - F ≤ (b + BitVec.ofNat 64 i).toNat ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) ∧
      (r ∉ A.born → ¬Sl sz xs m0 (b + BitVec.ofNat 64 i)) := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hmap := hA.wf.mapped r b n hr i hi
  have hown : ∀ a, ¬σ.own a → (m0.dmem.get? a).isSome → ¬σc.own a := fun a h1 h2 ho => by
    rcases hrt.2.2.2.1 a ho with h | h
    · exact h1 h
    · revert h h2; cases m0.dmem.get? a <;> simp
  by_cases h0 : r = 0
  · subst h0
    rw [Cut.regions_get, hA0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
    rw [base_fr hA] at hmap ⊢
    have ht : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - F + i := by
      rw [toNat_add_ofNat _ _ (by omega), hF]
    have hsr : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := by
      unfold scratchRet; rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht]; omega
    obtain ⟨h1, h2⟩ := stack_byte hpre hsr
    exact ⟨hown _ h1 h2, hmap, .inl (by rw [ht]; omega), fun _ hs => (sl_byte hpre hs).2.2 hsr⟩
  · obtain ⟨-, -, hin, hout⟩ := hregs r (by omega) b n hr
    by_cases hb : r ∈ A.born
    · have hs := (hin hb).byte hpre hi
      obtain ⟨h1, h2, h3⟩ := sl_byte hpre hs
      exact ⟨hown _ h1 h2, hmap, .inr h3, fun h => absurd hb h⟩
    · obtain ⟨h1, h2, h3⟩ := hout hb i hi
      exact ⟨hown _ (fun h => h1 (.inl h)) h2, hmap, .inr h3, fun _ h => h1 (.inr (.inr h))⟩


omit [Host] in
/-- The ghosts below `18` across a call: the cut's. -/
theorem gC_low [Kraken.Labels] {σ' : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM lim clim cp : List (Nat × Nat × Nat)}
    {p : Nat} {Sy : SState} (hok : callOk2 σ' res resM A B p Sy lim clim cp = true) (E : Env) (d2 : MachineData)
    {j : Nat} (hj : j < 18) : gC σ' res resM E d2 j = E.vars j := by
  simp only [callOk2, Bool.and_eq_true] at hok
  have hfx := hok.1.1.1.1.1.1.1.1.1.1.1
  have hex := hok.1.1.1.1.1.1.1.1.1.1.2
  rw [gC_gok σ' res resM E d2 j (by
    cases hc : (exOf res resM).contains j
    · rfl
    · have := List.all_eq_true.mp hex j (List.elem_iff.mp hc)
      simp at this; omega), fixed_sv hfx hj]
  rfl

/-- **A call leaf** to `B`, whose one region is the frame: the callee, entered at the frame's base with `S' + F ≤ S`
bytes of stack, returns with `RtPost` over `G`, a part of the slice it leaves none of the runtime's, or ends at `Stp`.
Where `G` meets a born region of `A`, its bytes are in the call's written ranges `clim`, bytes of the slice. -/
theorem call_at {Stp : MachineState → Prop} (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) (hS' : S' + F ≤ S)
    (hA : AtQ sz F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F))
    (hregs : ∀ r, 1 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) → RegOk sz F S σ xs m0 A r b n)
    (hrt : RtNow sz rt S σ xs m0 σc st.data) (hB : B.rs = [(17, F + 8)]) (hBd : B.dirty = [(0, 0, F)]) (hbdB : ∀ env : Env, env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) →
      ∀ q ∈ B.bounds, (q.1.eval env).toNat < q.2)
    (hBa : B.aliases = []) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, Kraken.Labels.label! l⟩)
    (hPc : Pc st1.data) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {res : List (Reg64 × Nat)} {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' res [] A B 1 Sy lim clim [] = true) (hl : LimOk sz F xs m0 A g lim)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → Sl sz xs m0 a)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      G (b + BitVec.ofNat 64 i) → InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → Sl sz xs m0 a)
    (hQc : ∀ d2, Qc st1.data d2 → ∃ σc', RtPost rt S' σc σc' G st1.data d2 ∧ σc'.live = σc.live ∧
      (∀ a, G a → ¬σc'.own a) ∧ d2.df = false)
    (hP' : ∀ d2 σc', Qc st1.data d2 → RtNow sz rt S σ xs m0 σc' d2 → RtPost rt S' σc σc' G st1.data d2 →
      d2.df = false → P' (gC σ' res [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtQ sz F k S σ xs m0 B P' g' st2) ∨ Stp st2) st1 := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  obtain ⟨-, hk1, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm (ww_of_callOk2 hok) hl
  have hrt1 := hrtf hrt
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  set E := A.envAt k g st.data with hE
  have e17 : ∀ d2, gC σ' res [] E d2 17 = rspOf m0 - BitVec.ofNat 64 F := fun d2 =>
    (gC_low hok E d2 (by decide)).trans (base_fr hA)
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hscr : ∀ a, scratch st1.data S' a → a.toNat < (rspOf m0).toNat - F ∧ scratch m0 S a := fun a h =>
    ⟨by
      unfold scratch at h
      rw [hrsp, inRange_iff (by rw [rsp_sub (by rw [hF]; omega), hF]; omega), rsp_sub (by rw [hF]; omega), hF] at h
      omega, scratch_sub hpre hrsp hS' h⟩
  have unm : ∀ a, (st1.data.dmem.get? a).isNone → σ.own a ∨ (m0.dmem.get? a).isNone := fun a h1 =>
    hk01.isNoneRt h1
  refine Eventually.mono (At2.callS (Stp := Stp) hA hm hpc hspec hPc hi hok
    (Rc := fun a => (σc.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n, a ≠ b + BitVec.ofNat 64 i)
    (H' := H sz xs m0) (P' := P') ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 hq
  obtain ⟨σc', hpost, hlive, hno, hdf⟩ := hQc _ hq
  refine ⟨⟨fun a ha => hpost.2.2.2.1 a fun h => ?_, fun a h => ?_, fun r b n hr i hi h => h.2 r b n hr i hi rfl,
    hpost.keep.map_rt fun a ha => ⟨⟨.inl ha, fun r b n hr i hi he => ?_⟩, hrt1.2.2.2.1 a ha⟩, hpost.1.1⟩,
    fun c hc => (by cases hc), fresh2_none (by rw [hB]; simp),
    fun q hq => (by rw [hBa] at hq; cases hq), fun q hq => ?_, fun a h => ?_, hP' _ _ hq
      (hrt1.call hpre hS' hk01 hrsp hG hpost hlive hno) hpost hdf⟩
  · by_cases hin : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
        ∀ i < n, a ≠ b + BitVec.ofNat 64 i
    · exact ha (.inr (.inl ⟨h, hin⟩))
    · simp only [not_forall, Classical.not_not] at hin
      obtain ⟨r, b, n, hr, i, hi, rfl⟩ := hin
      obtain ⟨h1, h2, h3, h4⟩ := reg_byte hpre hS hA hA0 hregs hrt hr hi
      rcases h with h | h | h | h
      · exact h1 h
      · obtain ⟨hlt, hsc⟩ := hscr _ h
        rcases h3 with h3 | h3
        · omega
        · exact h3 (scratch_scratchRet' hsc)
      · by_cases hb : r ∈ A.born
        · exact ha (.inl (hcl r b n hr hb i hi h))
        · exact h4 hb (hG _ h)
      · have := hk1 _ h2
        revert h this; cases st1.data.dmem.get? (b + BitVec.ofNat 64 i) <;> simp
  · rcases h.1 with h | h | h | h
    · rcases hrt1.2.2.2.1 a h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · have hsc := (hscr a h).2
      have hlt := (hscr a h).1
      refine .inl (.inr (.inl ?_))
      unfold scratch at hsc
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hsc
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · exact .inl (.inr (.inr (hG a h)))
    · rcases unm a h with h | h
      · exact .inl (.inl h)
      · exact .inr h
  · obtain ⟨h1, -, -, -⟩ := reg_byte hpre hS hA hA0 hregs hrt hr hi
    exact h1 (he ▸ ha)
  · refine hbdB _ ?_ q hq
    show (B.regions _)[0]? = _
    rw [Cut.regions_get, hB]
    show some (gC σ' res [] E st2.data 17, F + 8) = _
    rw [e17]
  · rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · rcases lim_cov hpre hS hA hA0 hAd hl h with h | h
        · exact .inl (fr_inLim hpre hS (by rw [hB]; rfl) hBd (e17 _) h)
        · exact .inr (.inl h)
      · exact .inr (.inl (hclv a h))
    · exact .inr (.inl h)
end

end

end ProverAsm.Bus.X64.Sort.Qs
