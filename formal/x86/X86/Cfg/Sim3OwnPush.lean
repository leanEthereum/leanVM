module

public import X86.Cfg.Sim3OwnLib
public import X86.Cfg.Sim3Lib
public import X86.Pilot.GrowNNOne

/-!
# Symbolic cuts, phase 3: a push into a caller's vector, a caller's block freed

Under `AtO3` over the erased entry, a caller's block is no region: its bytes are not data memory at the (erased) entry
and lie in no region of the cut, which is all a callee needs to move or free it (`CallEffO.of_savedOut`).

- `AtO3.growOne`: `grow_one` on a header the caller owns, 16 bytes of region `rh` at `oh` (`growShapeO`): the header's
  words memory results (capacity ghost `jcap`, block ghost `jN`), no new region; the block's facts at the call
  (`hown`, `hfree`) as `GrowOne.Pre` asks them, the callback gets `GrowOne.Post`.
- The element store after it: an edge that carves the slot `ptr + e * len` as a new region dirty whole
  (`AtO3.nextO`), then an edge that forgets it (`fg`, its bytes not data memory at the entry).
- `AtO3.freeO`: `free(x)` on such a block.
- `AtO.argWin`, `apart_notRegs`: a region's range apart from a callee's window; bytes in no region apart from a
  region's range.
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.GrowKit

@[expose] public section

/-- Bytes in no region are apart from a range of a region. -/
theorem apart_notRegs {l : List (BitVec 64 × Nat)} {x b : BitVec 64} {n nb r o len : Nat} (hx : NoWrap x n)
    (hn : 0 < n) (hout : ∀ a, InRange x n a → ¬InRegs l a) (hb : l[r]? = some (b, nb)) (hnwb : NoWrap b nb)
    (hsub : o + len ≤ nb) (hlen : 0 < len) : Apart x n (b + BitVec.ofNat 64 o) len := by
  unfold NoWrap at hx hnwb
  have ho : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  by_cases hap : Apart x n (b + BitVec.ofNat 64 o) len
  · exact hap
  exfalso
  obtain ⟨a, ha1, ha2⟩ := common_of_not_apart hn hlen hap
  rw [ho] at ha2
  exact hout a ((inRange_iff hx).mpr ha1) ⟨r, b, nb, hb, (inRange_iff hnwb).mpr ⟨by omega, by omega⟩⟩

variable [AllocModel]

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz w : Nat} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- **A range of a region apart from a callee's window** and return address: `At2.argWin` for `AtO`. -/
theorem AtO.argWin (hA : AtO k m0 fsz (allocO m0 fsz w) A P g st) (hw : AllocWin m0 fsz w)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + w)
    {r : Nat} {b : BitVec 64} {n o len : Nat} (hb : (A.regions g)[r]? = some (b, n)) (hol : o + len ≤ n)
    (hl : 0 < len) (hr : r ≠ 0 ∨ 8 ≤ o) :
    Apart (b + BitVec.ofNat 64 o) len (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) := by
  have hr1 := hA.rspCall hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr1, toNat_below (by omega), hF]
  have hnw := hA.wf.noWrap r b n hb
  have hbo : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  unfold Apart
  rw [hx, hbo]
  by_cases hr0 : r = 0
  · subst hr0
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have ho : 8 ≤ o := hr.resolve_left (fun h => h rfl)
    omega
  · have hout : Apart b n (winBase m0 fsz w) (stack + w) := hA.outer r b n hb _ (win_memO m0 fsz w)
    have hdis := hA.wf.disjoint r 0 b (g 17) n (fsz + 8) hr0 hb hb0
    unfold Apart at hout
    rw [hW] at hout
    omega

/-- The shape of a growth's call on a caller's header: from the frame's base, `self` the 16 bytes of region `rh` at
`oh`. -/
def growShapeO (A : Cut2) (S : SState) (fsz rh oh : Nat) : Bool :=
  frameCall A.toCut S fsz && S.reg .rdi == some (.ptr rh oh) && decide (oh + 16 ≤ sizeAt A.toCut rh) &&
    (rh != 0 || decide (8 ≤ oh))

/-- **A call to a `grow_one` copy on a caller's header** (alignment `a`, element size `e`), `self` 16 bytes of region
`rh` at `oh`, its block (none or a live block of `cap * e` bytes) no region, not data memory at the entry: no new
region, the header's words memory results, `GrowOne.Post` given to the callback; no registry carried. -/
theorem AtO.growOne (hA : AtO k m0 fsz (allocO m0 fsz w) A P g st) (hw : AllocWin m0 fsz w) (hc : 216 ≤ w)
    (hal16 : (rspOf m0).toNat % 16 = 8) (hf16 : fsz % 16 = 0) (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {a e : Nat} (hga : Spec (Labels.label l) (GrowOne.PreNN a e) (GrowOne.Post a e)) (hi : B.i = i)
    {σ0 : List (Nat × Sym)} {rh oh jres jcap jN : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B B.rs.length S lim
      [(rh, oh, oh + 16)] [] [] = true)
    (hsh : growShapeO A S fsz rh oh = true)
    (hal : B.aliases = []) (he : e ≠ 0)
    (hcap : GrowOne.capOf st1.data * e < 2 ^ 63) (hnc : GrowOne.newCap e st1.data * e ≤ 2 ^ 63 - a)
    (hown : GrowOne.capOf st1.data ≠ 0 → GrowOne.ptrOf st1.data ≠ 0 ∧
      live st1.data.dmem (GrowOne.ptrOf st1.data) = some (GrowOne.capOf st1.data * e) ∧
      Mapped st1.data.dmem (GrowOne.ptrOf st1.data) (GrowOne.capOf st1.data * e) ∧
      NoWrap (GrowOne.ptrOf st1.data) (GrowOne.capOf st1.data * e) ∧
      Apart (GrowOne.ptrOf st1.data) (GrowOne.capOf st1.data * e) base size)
    (hfree : ∀ x, InRange (GrowOne.ptrOf st1.data) (GrowOne.osz e st1.data) x →
      m0.dmem.get? x = none ∧ ¬InRegs (A.regions g) x)
    (hP : ∀ st2 : MachineState, GrowOne.Post a e st1.data st2.data →
      P' (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually stepX (fun st2 => AtO k m0 fsz (allocO m0 fsz w) B P'
      (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [growShapeO, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.or_eq_true] at hsh
  obtain ⟨⟨⟨hfc, hdi⟩, hohs⟩, hrh⟩ := hsh
  obtain ⟨J, -, hA2⟩ := hA.at2
  have hsp : ptrIn A.toCut S .rdi rh oh 16 = true := by
    simp only [ptrIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨hdi, hohs⟩, by decide⟩
  obtain ⟨hsv0, hsM, hsN, hsO⟩ := hA2.arg hm hsp
  obtain ⟨bh, nh, hbh⟩ := region_of (c := A.toCut) (g := g) (r := rh) (by omega)
  have hnh := sizeAt_of hbh
  have hhnw := hA.wf.noWrap rh bh nh hbh
  have hEh : (A.envAt k g st.data).base rh = bh := Env.base_eq (env := A.envAt k g st.data) hbh
  have hself : GrowOne.selfOf st1.data = bh + BitVec.ofNat 64 oh := by
    show st1.data.regs.get64 .rdi = _
    rw [hsv0, hEh]
  obtain ⟨hK0, hKm, hKn, hKg, hKo⟩ := hA.win hw hm hfc (K := stack + 216) (by omega)
  have hr1 := hA.rspCall hm hfc
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have e224 : stack + 224 = stack + 216 + 8 := by omega
  have hsW : Apart (GrowOne.selfOf st1.data) 16 (GrowOne.W st1.data) (stack + 224) := by
    rw [hself, e224]
    exact hA.argWin hw hm hfc (K := stack + 216) (by omega) hbh (by omega) (by decide) hrh
  have hosz : GrowOne.capOf st1.data ≠ 0 → GrowOne.osz e st1.data = GrowOne.capOf st1.data * e := fun h => by
    unfold GrowOne.osz
    simp only [h, ↓reduceIte]
  have hpre : GrowOne.Pre e st1.data :=
    { capOk := hcap
      sp := hK0
      al := by
        obtain ⟨-, hF⟩ := hw.nat
        have := hw.sp
        rw [hr1, hF]
        omega
      wMap := e224 ▸ hKm
      wNw := e224 ▸ hKn
      wG := e224 ▸ hKg
      sMap := hsM
      sNw := hsN
      sG := hsO _ (List.mem_append_left _ (reg_memO m0 fsz w))
      sW := hsW
      own := fun hc0 => by
        obtain ⟨h0, hlv, hmp, hnw, hg⟩ := hown hc0
        have hpos : 0 < GrowOne.capOf st1.data * e := Nat.mul_pos (Nat.pos_of_ne_zero hc0) (Nat.pos_of_ne_zero he)
        have hfr' : ∀ x, InRange (GrowOne.ptrOf st1.data) (GrowOne.capOf st1.data * e) x →
            m0.dmem.get? x = none ∧ ¬InRegs (A.regions g) x := fun x hx => hfree x (by rw [hosz hc0]; exact hx)
        refine ⟨h0, hlv, hmp, hnw, hg, ?_, ?_⟩
        · rw [e224]
          exact hA.apartWin hw hm hfc (K := stack + 216) (by omega) hpos hnw hfr'
        · rw [hself]
          exact apart_notRegs hnw hpos (fun x hx => (hfr' x hx).2) hbh hhnw (by omega) (by decide)
      df := hdf }
  refine AtO.callS hA hm hpc hga ⟨hpre, hnc⟩ hi hok fun st2 hq => ?_
  obtain ⟨-, hmov, hso, hsv⟩ := id hq
  obtain ⟨-, hpNnw, -, -, -, -, hfreshN, -, -, -, -⟩ := hmov
  have hpNnw' := hpNnw
  unfold NoWrap at hpNnw'
  -- the new block's bytes outside the old one were not data memory before the call
  have hnewB : ∀ x, InRange (word st2.data.dmem (GrowOne.selfOf st1.data + BitVec.ofNat 64 8))
      (GrowOne.newCap e st1.data * e) x → ¬InRange (GrowOne.ptrOf st1.data) (GrowOne.osz e st1.data) x →
      st1.data.dmem.get? x = none := fun x hx hno => by
    rw [inRange_iff hpNnw'] at hx
    obtain ⟨ii, hii, rfl⟩ := addr_of_range hx.1 hx.2
    exact hfreshN ii hii hno
  have hfrO : ∀ x, InRange (GrowOne.ptrOf st1.data) (GrowOne.osz e st1.data) x →
      FreeOk m0 st1.data (A.envAt k g st.data) x := fun x hx => .inr (hfree x hx)
  refine ⟨CallEffO.of_savedOut (F := InRange (GrowOne.ptrOf st1.data) (GrowOne.osz e st1.data))
    (hso.mono fun x hx => ?_) hsv hfree, fun c hc => (by cases hc), fresh2_none (Nat.le_refl _),
    fun q hq => (by rw [hal] at hq; cases hq), hP st2 hq⟩
  · rcases hx with hx | hx | hx | hx | hx
    · rw [hself] at hx
      exact .inl (inLim_part hbh (by omega) hx)
    · exact .inr (.inr (.inr (hfrO x hx)))
    · by_cases ho : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz e st1.data) x
      · exact .inr (.inr (.inr (hfrO x ho)))
      · exact .inr (.inr (.inr (.inl (hnewB x hx ho))))
    · exact .inr (.inl ⟨_, reg_memO m0 fsz w, hx⟩)
    · exact .inr (.inl (hKo x hx))


/-- **`AtO.growOne` under `AtO3`**: the registry carried, every entry but the old and new blocks' kept. -/
theorem AtO3.growOne (hA : AtO3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 216 ≤ w)
    (hal16 : (rspOf m0).toNat % 16 = 8) (hf16 : fsz % 16 = 0) (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {a e : Nat} (hga : Spec (Labels.label l) (GrowOne.PreNN a e) (GrowOne.Post a e)) (hi : B.i = i)
    {σ0 : List (Nat × Sym)} {rh oh jres jcap jN : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B B.rs.length S lim
      [(rh, oh, oh + 16)] [] [] = true)
    (hsh : growShapeO A S fsz rh oh = true)
    (heq : bornEq (infer σ0 (exOf [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)]) A.toCut B.toCut S)
      (exOf [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)]) A B B.rs.length = true)
    (hfit : fits A.toCut lim = true) (hal : B.aliases = []) (he : e ≠ 0)
    (hcap : GrowOne.capOf st1.data * e < 2 ^ 63) (hnc : GrowOne.newCap e st1.data * e ≤ 2 ^ 63 - a)
    (hown : GrowOne.capOf st1.data ≠ 0 → GrowOne.ptrOf st1.data ≠ 0 ∧
      live st1.data.dmem (GrowOne.ptrOf st1.data) = some (GrowOne.capOf st1.data * e) ∧
      Mapped st1.data.dmem (GrowOne.ptrOf st1.data) (GrowOne.capOf st1.data * e) ∧
      NoWrap (GrowOne.ptrOf st1.data) (GrowOne.capOf st1.data * e) ∧
      Apart (GrowOne.ptrOf st1.data) (GrowOne.capOf st1.data * e) base size)
    (hfree : ∀ x, InRange (GrowOne.ptrOf st1.data) (GrowOne.osz e st1.data) x →
      m0.dmem.get? x = none ∧ ¬InRegs (A.regions g) x)
    (hP : ∀ st2 : MachineState, GrowOne.Post a e st1.data st2.data →
      P' (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually stepX (fun st2 => AtO3 k m0 fsz w B P'
      (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hinh := hok'.1.1.1.1.1.1.2
  have hlim := hok'.1.1.1.1.1.2
  have hbo := hok'.1.1.2
  have hlv := hA.liveLeaf hm hlim hfit
  have hk1 := hm.kept hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  refine AtO.growOne hA hw hc hal16 hf16 hm hpc hga hi hok hsh hal he hcap hnc hown hfree
    fun st2 hq => ⟨?_, hP st2 hq⟩
  obtain ⟨-, hmov, -, -⟩ := id hq
  obtain ⟨-, hpNnw, -, -, -, -, hfreshN, -, -, -, hothers⟩ := hmov
  have hpNnw' := hpNnw
  unfold NoWrap at hpNnw'
  have hnewB : ∀ x, InRange (word st2.data.dmem (GrowOne.selfOf st1.data + BitVec.ofNat 64 8))
      (GrowOne.newCap e st1.data * e) x → ¬InRange (GrowOne.ptrOf st1.data) (GrowOne.osz e st1.data) x →
      st1.data.dmem.get? x = none := fun x hx hno => by
    rw [inRange_iff hpNnw'] at hx
    obtain ⟨ii, hii, rfl⟩ := addr_of_range hx.1 hx.2
    exact hfreshN ii hii hno
  have hfar : ∀ q, (st1.data.dmem.get? q).isSome → (InRegs (A.regions g) q ∨ (m0.dmem.get? q).isSome) →
      live st2.data.dmem q = live st.data.dmem q := fun q h1 h2 => by
    have hnot : ¬InRange (GrowOne.ptrOf st1.data) (GrowOne.osz e st1.data) q := fun hin => by
      obtain ⟨h0, hR⟩ := hfree q hin
      rcases h2 with h2 | h2
      · exact hR h2
      · rw [h0] at h2
        cases h2
    refine (hothers q (fun hn hq => hnot ?_) (fun hq => ?_)).trans (hlv q)
    · rw [hq]
      show (GrowOne.ptrOf st1.data - GrowOne.ptrOf st1.data).toNat < _
      rw [BitVec.sub_self]
      exact Nat.pos_of_ne_zero hn
    · have hp0 : InRange (word st2.data.dmem (GrowOne.selfOf st1.data + BitVec.ofNat 64 8))
          (GrowOne.newCap e st1.data * e) q := by
        rw [hq]
        show (word st2.data.dmem (GrowOne.selfOf st1.data + BitVec.ofNat 64 8) -
          word st2.data.dmem (GrowOne.selfOf st1.data + BitVec.ofNat 64 8)).toNat < _
        rw [BitVec.sub_self]
        exact Nat.mul_pos (by unfold GrowOne.newCap; omega) (Nat.pos_of_ne_zero he)
      rw [hnewB q hp0 hnot] at h1
      cases h1
  refine Live.inherit gC_gok hinh hbo heq hA.lv (fun r' hr' b n hb => .inr ?_)
    (fun q hq => hfar q (hk01 q hq) (.inr hq)) (fun _ _ hp _ _ hb => (none_from hp hb).elim)
  have hpos := (hA.lv.born r' hr' b n hb).1
  have hb1 := hk1 _ (hA.wf.mapped r' b n hb 0 hpos)
  rw [BitVec.add_zero] at hb1
  refine hfar b hb1 (.inl ⟨r', b, n, hb, ?_⟩)
  show (b - b).toNat < n
  rw [BitVec.sub_self]
  exact hpos

/-- **A call to `free(x)`** on a block that is no region (a caller's, or one a callee left), `n > 0` bytes live at `x`,
not data memory at the (erased) entry: the registry without it, the rest kept. -/
theorem AtO3.freeO (hA : AtO3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i))
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ0 [] [] A B B.rs.length S lim [] [] [] = true)
    (hfc : frameCall A.toCut S fsz = true)
    (heq : bornEq (infer σ0 (exOf [] []) A.toCut B.toCut S) (exOf [] []) A B B.rs.length = true)
    (hfit : fits A.toCut lim = true) (hal : B.aliases = []) {n : Nat} (hn : 0 < n)
    (hx0 : reg st1.data .rdi ≠ 0) (hlx : live st1.data.dmem (reg st1.data .rdi) = some n)
    (hmx : Mapped st1.data.dmem (reg st1.data .rdi) n) (hnx : NoWrap (reg st1.data .rdi) n)
    (hgx : Apart (reg st1.data .rdi) n base size)
    (hout : ∀ x, InRange (reg st1.data .rdi) n x → m0.dmem.get? x = none ∧ ¬InRegs (A.regions g) x)
    (hP : ∀ st2 : MachineState, FreePost st1.data st2.data →
      P' (gC σ0 [] [] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually stepX
      (fun st2 => AtO3 k m0 fsz w B P' (gC σ0 [] [] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := hA.win hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hwap := hA.apartWin hw hm hfc (K := stack) (by omega) hn hnx hout
  have hpre : FreePre st1.data := ⟨⟨hK0, hWm, hWn, hWg, hdf⟩, .inr ⟨n, hlx, hmx, hnx, hgx, hwap⟩⟩
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hinh := hok'.1.1.1.1.1.1.2
  have hlim := hok'.1.1.1.1.1.2
  have hbo := hok'.1.1.2
  have hlv := hA.liveLeaf hm hlim hfit
  have hk1 := hm.kept hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  refine AtO.callS hA hm hpc hfree hpre hi hok fun st2 hq => ?_
  obtain ⟨-, hq2⟩ := id hq
  obtain ⟨-, -, hothers, hfr, hsv⟩ := hq2 n hlx hx0
  have hx : InRange (reg st1.data .rdi) n (reg st1.data .rdi) := by
    show (reg st1.data .rdi - reg st1.data .rdi).toNat < n
    rw [BitVec.sub_self]
    exact hn
  have hfar : ∀ q, (InRegs (A.regions g) q ∨ (m0.dmem.get? q).isSome) →
      live st2.data.dmem q = live st.data.dmem q := fun q h2 => by
    refine (hothers q fun hq => ?_).trans (hlv q)
    obtain ⟨h0, hR⟩ := hout q (by rw [hq]; exact hx)
    rcases h2 with h2 | h2
    · exact hR h2
    · rw [h0] at h2
      cases h2
  refine ⟨CallEffO.of_savedOut (F := InRange (reg st1.data .rdi) n) (hfr.mono fun a ha => ?_) hsv hout,
    fun c hc => (by cases hc), fresh2_none (Nat.le_refl _), fun q hq => (by rw [hal] at hq; cases hq), ?_, hP st2 hq⟩
  · rcases ha with ha | ha | ha
    · exact .inr (.inr (.inr (.inr (hout a ha))))
    · exact .inr (.inl ⟨_, reg_memO m0 fsz w, ha⟩)
    · exact .inr (.inl (hWo a ha))
  · refine Live.inherit gC_gok hinh hbo heq hA.lv (fun r' hr' b nb hb => .inr (hfar b (.inl ⟨r', b, nb, hb, ?_⟩)))
      (fun q hq => hfar q (.inr hq)) (fun _ _ hp _ _ hb => (none_from hp hb).elim)
    show (b - b).toNat < nb
    rw [BitVec.sub_self]
    exact (hA.lv.born r' hr' b nb hb).1

end

end

end X86.Cfg
