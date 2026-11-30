module

public import X86.Cfg.Sim3Lib
public import X86.Pilot.GrowNNAmortized
public import X86.Pilot.GrowNNOne

/-!
# Symbolic cuts, phase 3: a vector's growth as one application

`At3.growCall`: a call that moves a block, born region `rb` of `cap * e` bytes whose header (capacity, then pointer) is
16 bytes of region `rh` at `oh`, to a fresh block of `nb` bytes, `B`'s new region `p` (`growShape`): the header's words
are memory results (capacity ghost `jcap`, the new block's base ghost `jN`), the old region dropped, the new one a copy
of the old's bytes (`cp`). `At3.growAm` and `At3.growOne` are `grow_amortized`'s and `grow_one`'s contracts
(`GrowNNProgram`) through it, literal arguments checked by `growArgs`; the callback gets the new capacity.

Usage (`grow_amortized(self, len, add, align, e)` from cut `A` to `B`):
`At3.growAm hA hw (by decide) hal hf16 hm hpc hga rfl okGA (by decide +kernel) (by decide +kernel) (by decide)
  (by decide +kernel) (by decide +kernel) fun st2 hcap hres => ...`.
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.GrowKit

@[expose] public section

/-- `grow_amortized`'s new capacity. -/
def ncOf (e cap len add : Nat) : Nat := max (GrowAmortized.minNZ e) (max (2 * cap) (len + add))

/-- The shape of a growth's call from the frame's base: `self` the 16 bytes of region `rh` at `oh` (capacity `cap`, then
the block, born region `rb` of `cap * e` bytes, `cap * e` positive); `B`'s new region `p` (base ghost `jN`, born) the
new block of `nb` bytes, at least the old's. -/
def growShape (A B : Cut2) (S : SState) (fsz rh oh rb cap e p jN nb : Nat) : Bool :=
  frameCall A.toCut S fsz && (S.reg .rdi == some (.ptr rh oh) && (S.regions == A.rs.map (·.2) &&
    (decide (oh + 16 ≤ sizeAt A.toCut rh) && ((rh != 0 || decide (8 ≤ oh)) &&
    (loadSym (S.mem ++ S.known) rh oh 8 == .lit cap && (loadSym (S.mem ++ S.known) rh (oh + 8) 8 == .ptr rb 0 &&
    (A.born.contains rb && (rb != rh && (rb != 0 && (sizeAt A.toCut rb == cap * e && (decide (0 < cap * e) &&
    (decide (cap < 2 ^ 64) && (decide (cap * e ≤ nb) && (B.rs.length == p + 1 && (B.rs[p]? == some (jN, nb) &&
    (B.born.contains p && (B.rs.all (fun q => decide (0 < q.2)) && B.aliases.isEmpty)))))))))))))))))

/-- A region's size in the walk's state. -/
theorem regions_size {c : Cut} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (c.regions g)[r]? = some (b, n)) : (c.rs.map (·.2))[r]? = some n := by
  rw [Cut.regions_get] at h
  rw [List.getElem?_map]
  cases hq : c.rs[r]? with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.2]

/-- A range of a list's ranges. -/
theorem inLim_sub {env : Env} {l l' : List (Nat × Nat × Nat)} (hs : ∀ q ∈ l, q ∈ l') {a : BitVec 64}
    (h : InLim env l a) : InLim env l' a := by
  obtain ⟨q, hq, rest⟩ := h
  exact ⟨q, hs q hq, rest⟩

/-- The header's ghosts after a growth: memory results. -/
theorem gC_grow [Labels] {σ0 : List (Nat × Sym)} {r : Reg64} {jr rh o1 o2 j1 j2 : Nat} {A B : Cut2} {S : SState}
    {env : Env} {d2 : MachineData} (h1 : jr ≠ j1) (h2 : jr ≠ j2) (h3 : j1 ≠ j2) :
    gC σ0 [(r, jr)] [(rh, o1, j1), (rh, o2, j2)] A B S env d2 j1 = word d2.dmem (env.base rh + BitVec.ofNat 64 o1) ∧
      gC σ0 [(r, jr)] [(rh, o1, j1), (rh, o2, j2)] A B S env d2 j2 =
        word d2.dmem (env.base rh + BitVec.ofNat 64 o2) := by
  have e1 : (jr == j1) = false := beq_eq_false_iff_ne.mpr h1
  have e2 : (jr == j2) = false := beq_eq_false_iff_ne.mpr h2
  have e3 : (j1 == j2) = false := beq_eq_false_iff_ne.mpr h3
  constructor <;> unfold gC <;> simp only [List.find?, e1, e2, e3, beq_self_eq_true]

section
variable {k : Nat} {m0 : MachineData} {fsz w : Nat} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- **A growth's call**: the block of region `rb` moved to `B`'s new region `p`; the header's words memory results. -/
theorem At3.growCall [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 0 < w)
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {rh oh rb cap e p jN nb jres jcap al : Nat}
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B p S lim
      [(rh, oh, oh + 16), (rb, 0, cap * e)] [rb] [(p, rb, cap * e)] = true)
    (hsh : growShape A B S fsz rh oh rb cap e p jN nb = true) (hj : (jres != jcap && (jres != jN && jcap != jN)) = true)
    (heq : bornEq (infer σ0 (exOf [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)]) A.toCut B.toCut S)
      (exOf [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)]) A B p = true)
    (hfit : fits A.toCut lim = true) {K : Nat} (hK : K ≤ stack + w)
    (hQ : ∀ d2, Qc st1.data d2 →
      Moved st1.data.dmem d2.dmem ((A.envAt k g st.data).base rb) (cap * e)
        (word d2.dmem ((A.envAt k g st.data).base rh + BitVec.ofNat 64 oh + BitVec.ofNat 64 8)) nb al ∧
      SameOutside st1.data.dmem d2.dmem (fun q => InRange ((A.envAt k g st.data).base rh + BitVec.ofNat 64 oh) 16 q ∨
        InRange ((A.envAt k g st.data).base rb) (cap * e) q ∨
        InRange (word d2.dmem ((A.envAt k g st.data).base rh + BitVec.ofNat 64 oh + BitVec.ofNat 64 8)) nb q ∨
        InRange base size q ∨ InRange (rspOf st1.data - BitVec.ofNat 64 K) K q) ∧
      SavedOut st1.data d2 (InRange ((A.envAt k g st.data).base rb) (cap * e)))
    (hP : ∀ st2 : MachineState, Qc st1.data st2.data →
      P' (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At3 k m0 fsz w B P'
      (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [growShape, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff] at hsh
  obtain ⟨hfc, -, -, hohs, -, -, -, hrbB, -, -, hszb, hpos0, -, hle, hlen, hrp, -, hpos, hal⟩ := hsh
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at hj
  obtain ⟨hj1, hj2, hj3⟩ := hj
  have hrb : rb ∈ A.born := by simpa using hrbB
  obtain ⟨bh, nh, hbh⟩ := region_of (c := A.toCut) (g := g) (r := rh) (by omega)
  obtain ⟨b0, n0, hb0⟩ := region_of (c := A.toCut) (g := g) (r := rb) (by rw [hszb]; exact hpos0)
  have hn0 : n0 = cap * e := (sizeAt_of hb0).symm.trans hszb
  subst hn0
  have hnh := sizeAt_of hbh
  have hEh : (A.envAt k g st.data).base rh = bh := Env.base_eq (env := A.envAt k g st.data) hbh
  have hE0 : (A.envAt k g st.data).base rb = b0 := Env.base_eq (env := A.envAt k g st.data) hb0
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hinh := hok'.1.1.1.1.1.1.2
  have hlim := hok'.1.1.1.1.1.2
  have hbo := hok'.1.1.2
  obtain ⟨-, hdrop, hdb⟩ := callOk2_parts hok
  have hlv := live_leaf hA (reg_memO m0 fsz w) hm hlim hfit
  obtain ⟨-, -, -, -, hKo⟩ := hA.win hw hm hfc hK
  have h0nw := hA.wf.noWrap rb b0 (cap * e) hb0
  have hhnw := hA.wf.noWrap rh bh nh hbh
  refine At2.call hA hm hpc hspec hPc hi hok fun st2 hq => ?_
  obtain ⟨hmov, hfr2, hso⟩ := hQ st2.data hq
  rw [hEh, hE0] at hmov hfr2
  rw [hE0] at hso
  obtain ⟨hpN0, hpNnw, hpNmap, hpNG, -, hcopy, hfreshN, hfreed, hliveN, -, hothers⟩ := hmov
  let E := A.envAt k g st.data
  let pN := word st2.data.dmem (bh + BitVec.ofNat 64 oh + BitVec.ofNat 64 8)
  let g' := gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S E st2.data
  have hEhE : E.base rh = bh := hEh
  have hgN : g' jN = pN := by
    show gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S E st2.data jN = pN
    rw [(gC_grow hj1 hj2 hj3).2, hEhE, BitVec.ofNat_add, ← BitVec.add_assoc]
  have hbN : (B.regions g')[p]? = some (pN, nb) := by rw [base_of hrp g', hgN]
  have hpNnw' := hpNnw
  unfold NoWrap at hpNnw'
  have hin0 : ∀ a, InRange b0 (cap * e) a → InDrop E [rb] a := fun a ha => by
    rw [inRange_iff h0nw] at ha
    exact ⟨rb, List.mem_singleton_self _, b0, cap * e, hb0, ha.1, ha.2⟩
  have hnewB : ∀ ii < nb, st1.data.dmem.get? (pN + BitVec.ofNat 64 ii) = none ∨
      InDrop E [rb] (pN + BitVec.ofNat 64 ii) := fun ii hii => by
    by_cases hin : InRange b0 (cap * e) (pN + BitVec.ofNat 64 ii)
    · exact .inr (hin0 _ hin)
    · exact .inl (hfreshN ii hii hin)
  refine ⟨⟨hfr2.mono fun a ha => ?_, fun a ha hnd => hso.2.1 a (fun hin => hnd (hin0 a hin)) ha, fun a ha => ?_,
      hso.1, hso.2.2⟩, fun c hc j hj => ?_, fresh2_alloc (drop := [rb]) hA hm gC_gok hinh hdrop hdb hlen hpos hbN
      hpNmap hpNnw hnewB fun o ho => ?_, fun q hq => (by rw [hal] at hq; cases hq), ⟨?_, hP st2 hq⟩⟩
  · rcases ha with ha | ha | ha | ha | ha
    · exact .inl (inLim_sub (by simp) (inLim_part hbh (by omega) ha))
    · exact .inl (inLim_sub (by simp) (inLim_of_inRange hb0 h0nw ha))
    · rw [inRange_iff hpNnw'] at ha
      exact .inr (.inr ⟨p, pN, nb, Nat.le_refl _, hbN, ha.1, ha.2⟩)
    · exact .inr (.inl ⟨_, reg_memO m0 fsz w, ha⟩)
    · exact .inr (.inl (hKo a ha))
  · by_cases hin : InRange pN nb a
    · rw [inRange_iff hpNnw'] at hin
      exact .inl ⟨p, pN, nb, Nat.le_refl _, hbN, hin.1, hin.2⟩
    · refine .inr ?_
      obtain ⟨r', hr', b', n', hb', h1, h2⟩ := ha
      rw [List.mem_singleton] at hr'
      rw [hr', show E.regions = A.regions g from rfl, hb0, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨ii, hii, rfl⟩ := addr_of_range h1 h2
      exact hfreed ii hii hin
  · simp only [List.mem_singleton] at hc
    subst hc
    have hj' : j < cap * e := by simpa using hj
    try dsimp only
    rw [Env.base_eq (env := B.envAt k g' st2.data) hbN, hE0]
    exact hcopy j (Nat.lt_min.mpr ⟨hj', by omega⟩)
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact .inl ⟨by omega, hw.map⟩
    · exact .inr hpNG
  · refine Live.inherit gC_gok hinh hbo heq (At3.lv hA) (fun r' hr' b' n' hb' => ?_) (fun q hq => ?_)
      (fun r _ hp b nn hb => ?_)
    · by_cases hrr : r' = rb
      · exact .inl (hdrop r' (List.mem_singleton.mpr hrr))
      · have hpos' := ((At3.lv hA).born r' hr' b' n' hb').1
        have hd1 : (st1.data.dmem.get? b').isSome := by
          have := mapped_leaf hA hm hb' 0 hpos'
          rwa [BitVec.add_zero] at this
        refine .inr ((hothers b' (fun _ he => ?_) (fun he0 => ?_)).trans (hlv b'))
        · have := hA.wf.disjoint r' rb b' b0 n' (cap * e) hrr hb' hb0
          rw [he] at this
          omega
        · have he : b' = pN := he0
          rcases hnewB 0 (by omega) with h | h
          · rw [BitVec.add_zero, ← he] at h
            rw [h] at hd1
            cases hd1
          · rw [BitVec.add_zero, ← he] at h
            obtain ⟨r2, hr2, b2, n2, hb2, h3, h4⟩ := h
            rw [List.mem_singleton] at hr2
            rw [hr2] at hb2
            exact hrr (same_region hA.wf hb' hb2 ⟨Nat.le_refl _, by omega⟩ ⟨h3, h4⟩)
    · have hq1 := kept_leaf hA hm hq
      refine (hothers q (fun _ he => ?_) (fun he0 => ?_)).trans (hlv q)
      · have := hA.born rb hrb _ _ hb0 0 hpos0
        rw [BitVec.add_zero, ← he] at this
        rw [this] at hq
        cases hq
      · have he : q = pN := he0
        rcases hnewB 0 (by omega) with h | h
        · rw [BitVec.add_zero, ← he] at h
          rw [h] at hq1
          cases hq1
        · rw [BitVec.add_zero, ← he] at h
          have := inDrop_born hA hdb h
          rw [this] at hq
          cases hq
    · have hrp' : r = p := by
        rcases Nat.lt_or_ge r (p + 1) with h | h
        · omega
        · exact (none_from (by omega) hb).elim
      subst hrp'
      have hb' : (B.regions g')[r]? = some (b, nn) := hb
      rw [hbN, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by omega, hpN0, hliveN⟩

/-- `grow_amortized`'s literal arguments: `len`, `add`, `align`, `e`, the precondition's arithmetic. -/
def growArgs (S : SState) (cap len add al e : Nat) : Bool :=
  S.reg .rsi == some (.lit len) && (S.reg .rdx == some (.lit add) && (S.reg .rcx == some (.lit al) &&
    (S.reg .r8 == some (.lit e) && (decide (al = 2 ^ al.log2) && (e != 0 && (decide (cap * e < 2 ^ 63) &&
    (decide (len + add < 2 ^ 64) && (decide (ncOf e cap len add * e ≤ 2 ^ 63 - al) && (decide (al < 2 ^ 64) &&
    (decide (e < 2 ^ 64) && (decide (len < 2 ^ 64) && decide (add < 2 ^ 64))))))))))))

/-- The header at a growth's call: `self`, its capacity and its block. -/
theorem header_at [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    {rh oh rb cap e p jN nb : Nat} (hsh : growShape A B S fsz rh oh rb cap e p jN nb = true) :
    st1.data.regs.get64 .rdi = (A.envAt k g st.data).base rh + BitVec.ofNat 64 oh ∧
      word st1.data.dmem ((A.envAt k g st.data).base rh + BitVec.ofNat 64 oh) = BitVec.ofNat 64 cap ∧
      word st1.data.dmem ((A.envAt k g st.data).base rh + BitVec.ofNat 64 oh + BitVec.ofNat 64 8) =
        (A.envAt k g st.data).base rb := by
  simp only [growShape, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff] at hsh
  obtain ⟨-, hdi, hrS, hohs, -, hcapS, hptrS, -⟩ := hsh
  obtain ⟨bh, nh, hbh⟩ := region_of (c := A.toCut) (g := g) (r := rh) (by omega)
  have hnh := sizeAt_of hbh
  have hrsh : S.regions[rh]? = some nh := by rw [hrS]; exact regions_size hbh
  have hEh : (A.envAt k g st.data).base rh = bh := Env.base_eq (env := A.envAt k g st.data) hbh
  have hv : st1.data.regs.get64 .rdi = (A.envAt k g st.data).base rh + BitVec.ofNat 64 oh := by
    rw [hm.regs .rdi _ hdi]
    show (A.envAt k g st.data).base rh + BitVec.ofInt 64 (oh : Int) = _
    rw [BitVec.ofInt_natCast]
  have hw1 : word st1.data.dmem (bh + BitVec.ofNat 64 oh) =
      (loadSym (S.mem ++ S.known) rh oh 8).eval (A.envAt k g st.data) :=
    hm.withKnownMemory.word hA.wf hrsh hbh (by omega)
  have hw2 : word st1.data.dmem (bh + BitVec.ofNat 64 (oh + 8)) =
      (loadSym (S.mem ++ S.known) rh (oh + 8) 8).eval (A.envAt k g st.data) :=
    hm.withKnownMemory.word hA.wf hrsh hbh (by omega)
  rw [hcapS] at hw1
  rw [hptrS] at hw2
  refine ⟨hv, by rw [hEh]; exact hw1, ?_⟩
  rw [hEh, BitVec.add_assoc, ← BitVec.ofNat_add, hw2]
  show (A.envAt k g st.data).base rb + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A call to `grow_amortized(self, len, add, align, e)`**, `self` region `rh`'s 16 bytes at `oh` holding a nonzero
capacity `cap` and region `rb`'s block, literal arguments: `B`'s new region `p` the new block, the new capacity and
`Ok` given to the callback. -/
theorem At3.growAm [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 200 ≤ w)
    (hal16 : (rspOf m0).toNat % 16 = 8) (hf16 : fsz % 16 = 0) (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    (hga : Spec (Labels.label l) GrowAmortized.PreNN GrowAmortized.PostNN) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {rh oh rb cap e p jN jres jcap len add al : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B p S lim
      [(rh, oh, oh + 16), (rb, 0, cap * e)] [rb] [(p, rb, cap * e)] = true)
    (hsh : growShape A B S fsz rh oh rb cap e p jN (ncOf e cap len add * e) = true)
    (hargs : growArgs S cap len add al e = true) (hj : (jres != jcap && (jres != jN && jcap != jN)) = true)
    (heq : bornEq (infer σ0 (exOf [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)]) A.toCut B.toCut S)
      (exOf [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)]) A B p = true)
    (hfit : fits A.toCut lim = true)
    (hP : ∀ st2 : MachineState,
      gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data jcap =
        BitVec.ofNat 64 (ncOf e cap len add) →
      gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data jres =
        BitVec.allOnes 64 →
      P' (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At3 k m0 fsz w B P'
      (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hself, hcapW, hptrW⟩ := header_at hA hm hsh
  have hsh' := hsh
  simp only [growShape, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff] at hsh'
  obtain ⟨hfc, hdi, -, hohs, hrh, -, -, hrbB, hrbh, hrb0, hszb, hpos0, hcap64, -⟩ := hsh'
  simp only [growArgs, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hargs
  obtain ⟨hsi, hdx, hcx, hr8, hal2, he0, hcapOk, hreq, hfitN, hal64, he64, hlen64, hadd64⟩ := hargs
  have hrb : rb ∈ A.born := by simpa using hrbB
  obtain ⟨bh, nh, hbh⟩ := region_of (c := A.toCut) (g := g) (r := rh) (by omega)
  obtain ⟨b0, n0, hb0⟩ := region_of (c := A.toCut) (g := g) (r := rb) (by rw [hszb]; exact hpos0)
  have hn0 : n0 = cap * e := (sizeAt_of hb0).symm.trans hszb
  subst hn0
  have hnh := sizeAt_of hbh
  have hE0 : (A.envAt k g st.data).base rb = b0 := Env.base_eq (env := A.envAt k g st.data) hb0
  have hEh : (A.envAt k g st.data).base rh = bh := Env.base_eq (env := A.envAt k g st.data) hbh
  have hlim : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.2
  obtain ⟨-, hb00, hlb⟩ := At3.blk hA hm hlim hfit hrb hb0
  have h0nw := hA.wf.noWrap rb b0 (cap * e) hb0
  obtain ⟨hK0, hKm, hKn, hKg, -⟩ := hA.win hw hm hfc (K := stack + 200) (by omega)
  have hr1 := hA.rsp_call hm hfc
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have rv : ∀ {r : Reg64} {v : Nat}, S.reg r = some (.lit v) → v < 2 ^ 64 → (reg st1.data r).toNat = v :=
    fun h hv => by
      show (st1.data.regs.get64 _).toNat = _
      rw [hm.regs _ _ h]
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have hselfv : GrowAmortized.selfOf st1.data = (A.envAt k g st.data).base rh + BitVec.ofNat 64 oh := hself
  have hcapv : GrowAmortized.capOf st1.data = cap := by
    unfold GrowAmortized.capOf
    rw [hselfv, hcapW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
  have hptrv : GrowAmortized.ptrOf st1.data = (A.envAt k g st.data).base rb := by
    unfold GrowAmortized.ptrOf
    rw [hselfv, hptrW]
  have hlenv : GrowAmortized.lenOf st1.data = len := rv hsi hlen64
  have haddv : GrowAmortized.addOf st1.data = add := rv hdx hadd64
  have halv : GrowAmortized.alignOf st1.data = al := rv hcx hal64
  have helv : GrowAmortized.elemOf st1.data = e := rv hr8 he64
  have hcap0 : cap ≠ 0 := fun h => by rw [h, Nat.zero_mul] at hpos0; exact Nat.lt_irrefl 0 hpos0
  have hnewv : GrowAmortized.newCap st1.data = ncOf e cap len add := by
    unfold GrowAmortized.newCap
    rw [hcapv, hlenv, haddv, helv]
    rfl
  have hoszv : GrowAmortized.osz st1.data = cap * e := by
    unfold GrowAmortized.osz
    rw [hcapv, helv]
    simp only [hcap0, ↓reduceIte]
  have hsp : ptrAt A.toCut S .rdi rh oh 16 = true := by
    simp only [ptrAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨hdi, hohs⟩, by decide⟩
  obtain ⟨-, hsM, hsN, hsO⟩ := hA.arg hm hsp
  have e208 : stack + 208 = stack + 200 + 8 := by omega
  have hsW : Apart (st1.data.regs.get64 .rdi) 16 (GrowAmortized.W st1.data) (stack + 208) := by
    rw [hself, hEh, e208]
    exact hA.argWin hw hm hfc (K := stack + 200) (by omega) hbh (by omega) (by decide) hrh
  have h0W : Apart b0 (cap * e) (GrowAmortized.W st1.data) (stack + 208) := by
    have := hA.argWin hw hm hfc (K := stack + 200) (by omega) hb0 (o := 0) (len := cap * e) (by omega) hpos0
      (.inl hrb0)
    rw [BitVec.add_zero] at this
    rw [e208]
    exact this
  have h0s : Apart b0 (cap * e) (bh + BitVec.ofNat 64 oh) 16 :=
    (apart_in (hA.wf.disjoint rh rb bh b0 nh (cap * e) (Ne.symm hrbh) hbh hb0) (hA.wf.noWrap rh bh nh hbh)
      (by omega) (by decide)).symm
  have hpre : GrowAmortized.Pre st1.data :=
    { al2 := by rw [halv]; exact hal2
      e0 := by rw [helv]; exact he0
      capOk := by rw [hcapv, helv]; exact hcapOk
      sp := hK0
      al := by
        obtain ⟨-, hF⟩ := hw.nat
        have := hw.sp
        rw [hr1, hF]
        omega
      wMap := e208 ▸ hKm
      wNw := e208 ▸ hKn
      wG := e208 ▸ hKg
      sMap := hsM
      sNw := hsN
      sG := hsO _ (reg_memO m0 fsz w)
      sW := hsW
      own := fun _ => by
        rw [hptrv, hcapv, helv, hE0]
        refine ⟨hb00, hlb, mapped_leaf hA hm hb0, h0nw, hA.outer rb b0 (cap * e) hb0 _ (reg_memO m0 fsz w), h0W, ?_⟩
        rw [hselfv, hEh]
        exact h0s
      df := hdf }
  have hpreNN : GrowAmortized.PreNN st1.data :=
    ⟨hpre, by rw [hlenv, haddv]; exact hreq, by rw [hnewv, helv, halv]; exact hfitN⟩
  refine At3.growCall hA hw (by omega) hm hpc hga hpreNN hi hok hsh hj heq hfit (K := stack + 200) (al := al) (by omega)
    (fun d2 hq => ?_) (fun st2 hq => ?_)
  · obtain ⟨⟨hok2, -, hso⟩, hax⟩ := hq
    obtain ⟨-, -, hmov, hfr2⟩ := hok2 hax
    rw [hptrv, hoszv, hnewv, helv, halv, hselfv] at hmov
    rw [hptrv, hoszv, hnewv, helv, hselfv] at hfr2
    rw [hptrv, hoszv] at hso
    exact ⟨hmov, hfr2, hso⟩
  · obtain ⟨⟨hok2, -, -⟩, hax⟩ := hq
    obtain ⟨-, hcap2, -, -⟩ := hok2 hax
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at hj
    refine hP st2 ?_ ?_
    · rw [(gC_grow hj.1 hj.2.1 hj.2.2).1, ← hselfv, hcap2, hnewv]
    · rw [gC_res]
      exact hax

/-- **A call to a `grow_one` copy** (alignment `a`, element size `e`), `self` as for `At3.growAm`: `B`'s new region `p`
the new block, the new capacity given to the callback. -/
theorem At3.growOne [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 216 ≤ w)
    (hal16 : (rspOf m0).toNat % 16 = 8) (hf16 : fsz % 16 = 0) (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {a e : Nat} (hga : Spec (Labels.label l) (GrowOne.PreNN a e) (GrowOne.Post a e)) (hi : B.i = i)
    {σ0 : List (Nat × Sym)}
    {rh oh rb cap p jN jres jcap : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B p S lim
      [(rh, oh, oh + 16), (rb, 0, cap * e)] [rb] [(p, rb, cap * e)] = true)
    (hsh : growShape A B S fsz rh oh rb cap e p jN (ncOf e cap cap 1 * e) = true)
    (hargs : (decide (cap * e < 2 ^ 63) && decide (ncOf e cap cap 1 * e ≤ 2 ^ 63 - a)) = true)
    (hj : (jres != jcap && (jres != jN && jcap != jN)) = true)
    (heq : bornEq (infer σ0 (exOf [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)]) A.toCut B.toCut S)
      (exOf [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)]) A B p = true)
    (hfit : fits A.toCut lim = true)
    (hP : ∀ st2 : MachineState,
      gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data jcap =
        BitVec.ofNat 64 (ncOf e cap cap 1) →
      P' (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At3 k m0 fsz w B P'
      (gC σ0 [(.rax, jres)] [(rh, oh, jcap), (rh, oh + 8, jN)] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hself, hcapW, hptrW⟩ := header_at hA hm hsh
  have hsh' := hsh
  simp only [growShape, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff] at hsh'
  obtain ⟨hfc, hdi, -, hohs, hrh, -, -, hrbB, hrbh, hrb0, hszb, hpos0, hcap64, -⟩ := hsh'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hargs
  obtain ⟨hcapOk, hfitN⟩ := hargs
  have hrb : rb ∈ A.born := by simpa using hrbB
  obtain ⟨bh, nh, hbh⟩ := region_of (c := A.toCut) (g := g) (r := rh) (by omega)
  obtain ⟨b0, n0, hb0⟩ := region_of (c := A.toCut) (g := g) (r := rb) (by rw [hszb]; exact hpos0)
  have hn0 : n0 = cap * e := (sizeAt_of hb0).symm.trans hszb
  subst hn0
  have hnh := sizeAt_of hbh
  have hE0 : (A.envAt k g st.data).base rb = b0 := Env.base_eq (env := A.envAt k g st.data) hb0
  have hEh : (A.envAt k g st.data).base rh = bh := Env.base_eq (env := A.envAt k g st.data) hbh
  have hlim : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.2
  obtain ⟨-, hb00, hlb⟩ := At3.blk hA hm hlim hfit hrb hb0
  have h0nw := hA.wf.noWrap rb b0 (cap * e) hb0
  obtain ⟨hK0, hKm, hKn, hKg, -⟩ := hA.win hw hm hfc (K := stack + 216) (by omega)
  have hr1 := hA.rsp_call hm hfc
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hselfv : GrowOne.selfOf st1.data = (A.envAt k g st.data).base rh + BitVec.ofNat 64 oh := hself
  have hcapv : GrowOne.capOf st1.data = cap := by
    unfold GrowOne.capOf
    rw [hselfv, hcapW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
  have hptrv : GrowOne.ptrOf st1.data = (A.envAt k g st.data).base rb := by
    unfold GrowOne.ptrOf
    rw [hselfv, hptrW]
  have hcap0 : cap ≠ 0 := fun h => by rw [h, Nat.zero_mul] at hpos0; exact Nat.lt_irrefl 0 hpos0
  have hnewv : GrowOne.newCap e st1.data = ncOf e cap cap 1 := by
    unfold GrowOne.newCap
    rw [hcapv]
    rfl
  have hoszv : GrowOne.osz e st1.data = cap * e := by
    unfold GrowOne.osz
    rw [hcapv]
    simp only [hcap0, ↓reduceIte]
  have hsp : ptrAt A.toCut S .rdi rh oh 16 = true := by
    simp only [ptrAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨hdi, hohs⟩, by decide⟩
  obtain ⟨-, hsM, hsN, hsO⟩ := hA.arg hm hsp
  have e208 : stack + 224 = stack + 216 + 8 := by omega
  have hsW : Apart (st1.data.regs.get64 .rdi) 16 (GrowOne.W st1.data) (stack + 224) := by
    rw [hself, hEh, e208]
    exact hA.argWin hw hm hfc (K := stack + 216) (by omega) hbh (by omega) (by decide) hrh
  have h0W : Apart b0 (cap * e) (GrowOne.W st1.data) (stack + 224) := by
    have := hA.argWin hw hm hfc (K := stack + 216) (by omega) hb0 (o := 0) (len := cap * e) (by omega) hpos0
      (.inl hrb0)
    rw [BitVec.add_zero] at this
    rw [e208]
    exact this
  have h0s : Apart b0 (cap * e) (bh + BitVec.ofNat 64 oh) 16 :=
    (apart_in (hA.wf.disjoint rh rb bh b0 nh (cap * e) (Ne.symm hrbh) hbh hb0) (hA.wf.noWrap rh bh nh hbh)
      (by omega) (by decide)).symm
  have hpre : GrowOne.Pre e st1.data :=
    { capOk := by rw [hcapv]; exact hcapOk
      sp := hK0
      al := by
        obtain ⟨-, hF⟩ := hw.nat
        have := hw.sp
        rw [hr1, hF]
        omega
      wMap := e208 ▸ hKm
      wNw := e208 ▸ hKn
      wG := e208 ▸ hKg
      sMap := hsM
      sNw := hsN
      sG := hsO _ (reg_memO m0 fsz w)
      sW := hsW
      own := fun _ => by
        rw [hptrv, hcapv, hE0]
        refine ⟨hb00, hlb, mapped_leaf hA hm hb0, h0nw, hA.outer rb b0 (cap * e) hb0 _ (reg_memO m0 fsz w), h0W, ?_⟩
        rw [hselfv, hEh]
        exact h0s
      df := hdf }
  have hpreNN : GrowOne.PreNN a e st1.data := ⟨hpre, by rw [hnewv]; exact hfitN⟩
  refine At3.growCall hA hw (by omega) hm hpc hga hpreNN hi hok hsh hj heq hfit (K := stack + 216) (al := a) (by omega)
    (fun d2 hq => ?_) (fun st2 hq => ?_)
  · obtain ⟨-, hmov, hfr2, hso⟩ := hq
    rw [hptrv, hoszv, hnewv, hselfv] at hmov
    rw [hptrv, hoszv, hnewv, hselfv] at hfr2
    rw [hptrv, hoszv] at hso
    exact ⟨hmov, hfr2, hso⟩
  · obtain ⟨hcap2, -, -, -⟩ := hq
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at hj
    refine hP st2 ?_
    rw [(gC_grow hj.1 hj.2.1 hj.2.2).1, ← hselfv, hcap2, hnewv]

end

end

end X86.Cfg
