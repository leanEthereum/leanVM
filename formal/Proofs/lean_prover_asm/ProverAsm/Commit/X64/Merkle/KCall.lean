module

public import ProverAsm.Commit.X64.Merkle.Leaf

/-!
# A call of `keccak_f` in `MerkleBuilder::new`

The zero prefix's loop calls `keccak_f` on the state at frame offset `136` from `cA` and `cK`, RSP at the
frame's base. `tab_same`: the round constants' bytes are as at the entry. `keccak_call`: the call reaches
`cK`, the state permuted, given what `cK`'s facts need of it.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Transcript (lanesBytes)

public section

variable [Host] {k : Nat} {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- The round constants' address. -/
@[expose] def tabA [Kraken.Labels] : BitVec 64 := (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec

/-- The round constants' bytes. -/
abbrev tabB : List UInt8 := ProverAsm.Statement.Keccak.rcBytes

theorem tab_facts (hpre : NewPre rt S σ0 nl rw dw lw m0) :
    BytesAt m0.dmem tabA tabB ∧ Mapped m0.dmem tabA tabB.length ∧ NoWrap tabA tabB.length ∧
      Apart tabA tabB.length (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ i < tabB.length, ¬σ0.own (tabA + BitVec.ofNat 64 i)) ∧
      Apart (reg m0 .rdi) 328 tabA tabB.length := by
  obtain ⟨hreg, hpw⟩ := NewPre.regions hpre
  obtain ⟨⟨hby, -⟩, hmap, hnw, hap⟩ := (NewPre.tables hpre) (ProverAsm.Statement.Keccak.rcLabel, tabB)
    (List.mem_singleton_self _)
  have hmemT : (tabA, tabB.length) ∈
      ProverAsm.Statement.tableRegions ProverAsm.Statement.Keccak.keccakFTables :=
    List.mem_singleton_self _
  exact ⟨hby, hmap, hnw, hap, (hreg _ (List.mem_cons_of_mem _ hmemT)).2.1, List.rel_of_pairwise_cons hpw hmemT⟩

/-- A byte of the round constants is not in the frame, the callees' stack, the runtime's memory at the
entry, nor where the entry had no data memory. -/
theorem tab_byte (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {i : Nat}
    (hi : i < tabB.length) :
    ¬Out Srt σ0 m0 (tabA + BitVec.ofNat 64 i) ∧ ¬Unm m0 (tabA + BitVec.ofNat 64 i) ∧
      ((tabA + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (tabA + BitVec.ofNat 64 i).toNat) := by
  have hpre' := hpre
  obtain ⟨hby, hmap, hnw, hap, hown, -⟩ := tab_facts hpre
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre'
  have hx : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [hx] at hap
  have ha : (tabA + BitVec.ofNat 64 i).toNat = tabA.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun ho => ho.elim (hown i hi) (notStack (by omega) (by rw [ha]; omega)), fun hu => ?_, by rw [ha]; omega⟩
  unfold Unm at hu
  have := hmap i hi
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **The round constants are as at the entry** at a leaf of a walk from `cA` or `cK`. -/
theorem tab_same (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {c : Cut2}
    (hc0 : c.rs = rs0) (hcd : c.dirty = [(0, 0, 608)]) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) c P g st (rtRel σ0.own))
    {S1 : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) S1 d1)
    (hlim : writesWithin S1 [(0, 0, 608)] = true) {i : Nat} (hi : i < tabB.length) :
    d1.dmem.get? (tabA + BitVec.ofNat 64 i) = m0.dmem.get? (tabA + BitVec.ofNat 64 i) := by
  obtain ⟨hout, hunm, hnum⟩ := tab_byte hpre hS hi
  obtain ⟨⟨⟨hS1, -, -⟩, -⟩, -⟩ := hpre
  have hb : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
  have hbn := toNat_base (m := m0) (by omega)
  have h0 : (c.envAt k g st.data).regions[0]? = some (g 17, 616) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, hc0]
    rfl
  have hnot : ∀ lim : List (Nat × Nat × Nat), (∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 616) →
      ¬InLim (c.envAt k g st.data) lim (tabA + BitVec.ofNat 64 i) := by
    rintro lim hl ⟨q, hq, b, sz, hbq, h1, h2⟩
    obtain ⟨hq0, hq6⟩ := hl q hq
    rw [hq0, h0] at hbq
    simp only [Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    rw [hb, hbn] at h1 h2
    omega
  rw [hm.sameOutside_within hA.wf hlim _ (hnot _ (by simp))]
  refine hA.frame _ fun h => ?_
  rcases h with h | (h | h) | h | h
  · exact hnot _ (by rw [hcd]; simp) h
  · exact hout h
  · exact hunm h
  · exact hout h
  · exact hunm h

omit [Host] in
open Native.Keccak.Proof in
theorem length_lanesBytes (s : LeanVM.Semantics.KeccakState) : (lanesBytes s).length = 200 := by
  show (Native.Keccak.wordsBytes s.toList).length = 200
  rw [length_wordsBytes, Vector.length_toList]

omit [Host] in
theorem bytesOf_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs := by
  apply List.ext_getElem (by simp [NativeRustcX64.bytesOf])
  intro i h1 h2
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

omit [Host] in
theorem ofInt_lit (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n :=
  BitVec.ofInt_natCast 64 n

/-- **A call of `keccak_f`** from `cA` or `cK` on the state at frame offset `136` reaches `cK`. -/
theorem keccak_call (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) {c : Cut2} (hc0 : c.rs = rs0) (hcd : c.dirty = [(0, 0, 608)]) (hcl : c.labels = labs0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) c P g st (rtRel σ0.own)) {S1 : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) S1 st1.data)
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call ProverAsm.Statement.Keccak.keccakFSym 83))
    (hrsp : S1.reg .rsp = some (.ptr 0 0)) (hrdi : S1.reg .rdi = some (.ptr 0 136))
    (hlim : writesWithin S1 [(0, 0, 608)] = true) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] c cK 6 S1 [(0, 0, 608)] [(0, 136, 336)] [] = true)
    (hcov : (c.dirty ++ [(0, 0, 608)] ++ [(0, 136, 336)]).all (covered σ (exOf [] []) c cK) = true)
    {σr : RtState} (hf : RtF rt σ0 m0 σr st.data.dmem) (hdf : st.data.df = false)
    {s : LeanVM.Semantics.KeccakState} (hst : BytesAt st1.data.dmem (g 17 + BitVec.ofNat 64 136) (lanesBytes s))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ d2 : MachineData, RtF rt σ0 m0 σr d2.dmem → d2.df = false →
      BytesAt d2.dmem (g 17 + BitVec.ofNat 64 136) (lanesBytes (LeanVM.Semantics.keccakF1600 s)) →
      P' (gC σ [] [] (c.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun st2 => At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cK P' (gC σ [] [] (c.envAt k g st.data) st2.data) st2
        (rtRel σ0.own))
      st1 := by
  have hpre' := hpre
  obtain ⟨hby, -, hnw, hap, -, -⟩ := tab_facts hpre
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre'
  have hb : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
  have hbn := toNat_base (m := m0) (by omega)
  have hg := hbn ▸ congrArg BitVec.toNat hb
  have hSc : ProverAsm.Statement.Keccak.keccakFStack ≤ Sc Srt := Nat.le_max_right _ _
  have hkS : ProverAsm.Statement.Keccak.keccakFStack = 280 := rfl
  have h0 : (c.envAt k g st.data).regions[0]? = some (g 17, 616) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, hc0]
    rfl
  have hgot := gotG_of hA hcl (by rw [hc0]; rfl)
  have hreg := regs_rs0 hpre hS hA.fixed hgot hc0 σr
  have hrsp1 : rspOf st1.data = g 17 := by
    rw [rspOf, hm.regs .rsp _ hrsp]
    show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0]
    exact BitVec.add_zero _
  have hrdi1 : NativeRustcX64.reg st1.data .rdi = g 17 + BitVec.ofNat 64 136 := by
    rw [NativeRustcX64.reg, hm.regs .rdi _ hrdi]
    show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 (136 : Nat) = _
    rw [Env.base_eq h0, ofInt_lit 136]
  have hk : KeptOff σ0.own m0.dmem st1.data.dmem := hA.kept.off.trans_kept (hm.kept_ro hA.wf)
  have hrsp0 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 := hrsp1.trans hb
  have hfr : ∀ i < 616, (st1.data.dmem.get? (g 17 + BitVec.ofNat 64 i)).isSome := fun i hi =>
    hb ▸ hk _ (frame_ent (Srt := Srt) hpre hS hi).2.1 (frame_ent (Srt := Srt) hpre hS hi).1
  have hf1 : RtF rt σ0 m0 σr st1.data.dmem :=
    rtf_walk hf hA.wf hm hlim (fun q hq b sz hbq => by
      simp only [List.mem_singleton] at hq
      subst hq
      rw [h0] at hbq
      simp only [Option.some.injEq, Prod.mk.injEq] at hbq
      rw [← hbq.2]
      decide) hreg (notGot_frame hpre (by omega) hA.fixed (.inl hc0))
  have hlen := length_lanesBytes s
  have hx : (rspOf st1.data - BitVec.ofNat 64 ProverAsm.Statement.Keccak.keccakFStack).toNat =
      (g 17).toNat - 280 := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega), hrsp1]; omega), toNat_ofNat_lt (by omega),
      hrsp1, hkS]
  -- `keccak_f`'s precondition
  have hPc : ProverAsm.Statement.Keccak.KeccakFPre st1.data := by
    refine ⟨hm.df.trans hdf, ⟨by rw [hkS, hrsp1, hg]; omega, by rw [hrsp1, hg]; omega, fun i hi => ?_⟩,
      fun t ht => ?_, ⟨?_, ?_, ?_⟩, fun t ht => ?_⟩
    · by_cases h280 : i < ProverAsm.Statement.Keccak.keccakFStack
      · have hs : InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt)
            (rspOf st1.data - BitVec.ofNat 64 ProverAsm.Statement.Keccak.keccakFStack + BitVec.ofNat 64 i) :=
          scratch_sub hpre hS hrsp0 hSc (by
            rw [inRange_iff (by rw [hx]; omega), toNat_add_ofNat _ _ (by rw [hx]; omega), hx]
            omega)
        exact hk _ (stack_m0 hpre hS hs).2 (stack_m0 hpre hS hs).1
      · have := hfr (i - 280) (by omega)
        rwa [show g 17 + BitVec.ofNat 64 (i - 280) =
            rspOf st1.data - BitVec.ofNat 64 ProverAsm.Statement.Keccak.keccakFStack + BitVec.ofNat 64 i from
          BitVec.eq_of_toNat_eq (by
            rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [hx]; omega), hx]
            omega)] at this
    · simp only [ProverAsm.Statement.Keccak.keccakFTables, List.mem_singleton] at ht
      subst ht
      show (BytesAt st1.data.dmem tabA tabB ∧
        tabA.toNat % ProverAsm.Statement.tableAlign ProverAsm.Statement.Keccak.rcLabel = 0) ∧
        ProverAsm.Statement.BufAt st1.data _ tabA tabB.length
      have hsame : ∀ i < tabB.length, st1.data.dmem.get? (tabA + BitVec.ofNat 64 i) = some tabB[i]! := by
        intro i hi
        rw [tab_same hpre hS hc0 hcd hA hm hlim hi, hby i hi]
        simp [hi]
      refine ⟨⟨fun i hi => by rw [hsame i hi]; simp [hi], ((NewPre.tables hpre) _ (List.mem_singleton_self _)).1.2⟩,
        fun i hi => by rw [hsame i hi]; rfl, hnw, ?_⟩
      unfold Apart at hap ⊢
      rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)] at hap
      show tabA.toNat + _ ≤ (rspOf st1.data - BitVec.ofNat 64 ProverAsm.Statement.Keccak.keccakFStack).toNat ∨
        (rspOf st1.data - BitVec.ofNat 64 ProverAsm.Statement.Keccak.keccakFStack).toNat + _ ≤ tabA.toNat
      rw [hx]
      omega
    · intro i hi
      rw [hrdi1, addr_add]
      exact hfr _ (by omega)
    · unfold NoWrap
      rw [hrdi1, toNat_add_ofNat _ _ (by omega), hg]
      omega
    · unfold Apart
      show _ ∨ (rspOf st1.data - BitVec.ofNat 64 280).toNat + (280 + 8) ≤ _
      rw [hrdi1, toNat_add_ofNat _ _ (by omega), toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega), hrsp1, hg]; omega),
        toNat_ofNat_lt (by omega), hrsp1, hg]
      omega
    · simp only [ProverAsm.Statement.Keccak.keccakFTables, List.mem_singleton] at ht
      subst ht
      show Apart _ 200 tabA tabB.length
      unfold Apart at hap ⊢
      rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)] at hap
      rw [hrdi1, toNat_add_ofNat _ _ (by omega), hg]
      omega
  refine At2.call hA hm hpc hkf hPc rfl
    (Rc := InRange (ProverAsm.Statement.stackOf st1.data ProverAsm.Statement.Keccak.keccakFStack)
      ProverAsm.Statement.Keccak.keccakFStack) hok fun st2 ⟨hby2, ⟨hso, hsv⟩, hdf2⟩ => ?_
  have hW : ∀ x, InRange (NativeRustcX64.reg st1.data .rdi) 200 x →
      InLim (c.envAt k g st.data) [(0, 136, 336)] x := by
    intro x hx
    rw [hrdi1, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega), hg]; omega),
      toNat_add_ofNat _ _ (by omega)] at hx
    exact ⟨_, List.mem_singleton_self _, g 17, 616, h0, by simp only; omega, by simp only; omega⟩
  have hstk : ∀ x, InRange (ProverAsm.Statement.stackOf st1.data ProverAsm.Statement.Keccak.keccakFStack)
      ProverAsm.Statement.Keccak.keccakFStack x →
      InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) x :=
    fun x hx => scratch_sub hpre hS hrsp0 hSc hx
  refine And.intro ⟨hso.mono fun x hx => hx.elim (fun h => .inl (hW x h)) fun h => .inr (.inl h),
      fun x hx => .inl (.inr (hstk x hx)), fun r b n hr i hi hx =>
        (hreg r b n hr i hi).notStack hpre hS (hstk _ hx), Kept.toRel hsv.2, hsv.1⟩
    (And.intro (fun _ hc => nomatch hc) (And.intro (fresh2_none (by decide)) (And.intro (fun _ hq => nomatch hq)
      (And.intro (fun _ hq => nomatch hq) (And.intro (fun a h => ?_) ?_)))))
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcov h)
    · exact .inr (.inl h)
  · refine hP' st2.data (rtF_frame hf1 hsv.2 hso (fun x hx => hx.elim
      (fun hx => (show Mapped st1.data.dmem (NativeRustcX64.reg st1.data .rdi) 200 from fun i hi => by
        rw [hrdi1, addr_add]; exact hfr _ (by omega)).isSome_of_inRange hx)
      fun hx => hk _ (stack_m0 hpre hS (hstk x hx)).2 (stack_m0 hpre hS (hstk x hx)).1) (fun x hx ho => ?_) fun l hl i
        hi hx => ?_) hdf2 ?_
    · rcases hx with hx | hx
      · obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := hW x hx
        simp only [List.mem_singleton] at hq
        subst hq
        rw [h0] at hbq
        simp only [Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        simp only at h1 h2
        have hx' : x = g 17 + BitVec.ofNat 64 (x.toNat - (g 17).toNat) := Env.addr_in_ro hA.wf h0 (by omega)
        rw [hx', hb] at ho
        exact ent_notOwn hf1 (frame_ent hpre hS (by omega)) ho
      · have := stack_m0 hpre hS (hstk x hx)
        rcases hf1.own x ho with h | h
        · exact this.2 h
        · unfold Unm at h
          have h' := this.1
          rw [Option.isNone_iff_eq_none.mp h] at h'
          cases h'
    · rcases hx with hx | hx
      · obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := hW _ hx
        simp only [List.mem_singleton] at hq
        subst hq
        rw [h0] at hbq
        simp only [Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        simp only at h1 h2
        exact notGot_rs0 hpre (by omega) hA.fixed (.inl hc0) (by decide) h0 (by omega) l hl i hi
          (Env.addr_in_ro hA.wf h0 (by omega))
      · exact hpre.1.2.2.2.2.2 l hl i hi (callee_scr hpre hS (hstk _ hx))
    · have hb2 := hby2
      rw [← hlen, hrdi1, bytesOf_eq hst, lanesOf_lanesBytes] at hb2
      exact hb2

end

end ProverAsm.Commit.X64.Merkle
