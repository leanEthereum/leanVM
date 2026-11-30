module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: a block done

`step143`: blocks left, the next one (64); else the two `Vec`s swap: while `2 w < n` the next pass from the merged
order (46: the heap swapped first, `At2H.permHeap`), else `free` of the old source (171) with the destination the
sorted order (`sortAux_step`, `sortAux_stop`). The two leaves skipping `free` refuted (the capacity is `n`).
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.MallocKit
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

/-- The sort after the pass at width `w`, `n <= 2 w`: the pass. -/
theorem sorted_last {le : Nat → Nat → Bool} {n w kk : Nat} {ord : List Nat} (hw : w = 2 ^ kk) (hlt : w < n)
    (h : CovModel.orderByKey le n = CovModel.sortAux le n (n - kk) w ord) (h2 : n ≤ 2 * w) :
    CovModel.orderByKey le n = CovModel.pass le ord n w := by
  have hf := CovModel.fuel_pos (n := n) (k := kk) (by omega)
  rw [h, show n - kk = (n - kk - 1) + 1 by omega, CovModel.sortAux_step le n _ w ord hlt,
    CovModel.sortAux_stop le n _ _ _ h2]

/-- The sort after the pass at width `w`, `2 w < n`: the passes from width `2 w`. -/
theorem sorted_next {le : Nat → Nat → Bool} {n w kk : Nat} {ord : List Nat} (hw : w = 2 ^ kk) (hlt : w < n)
    (h : CovModel.orderByKey le n = CovModel.sortAux le n (n - kk) w ord) :
    CovModel.orderByKey le n = CovModel.sortAux le n (n - (kk + 1)) (2 * w) (CovModel.pass le ord n w) := by
  have hf := CovModel.fuel_pos (n := n) (k := kk) (by omega)
  rw [h, show n - kk = (n - (kk + 1)) + 1 by omega, CovModel.sortAux_step le n _ w ord hlt]

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
  {P : (Nat → BitVec 64) → MachineData → Prop}

/-- **The next block**. -/
theorem e143a (hA : At2H k m0 176 (allocO m0 176 120) c143 P g st) {ord : List Nat} {t lo : Nat}
    (hpb : PB m0 g st.data) (hsrc : Src m0 g st.data ord) (hblk : Blk m0 g t lo) (h34 : (g 34).toNat = lo + 2 * wOf g)
    (hwd : Words st.data (g 26) (passOf m0 ord (wOf g)) (min (lo + 2 * wOf g) (nOf m0)))
    (hrest : (passOf m0 ord (wOf g)).drop (min (lo + 2 * wOf g) (nOf m0)) = restOf m0 ord (wOf g) (lo + 2 * wOf g))
    (h33 : 2 ≤ (g 33).toNat) {st1 : MachineState} (hm : Match (c143.envAt k g st.data) w143.S0 st1.data)
    (hpc : st1.pc = Host.addrOf (k + 64)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c64 (P64 m0) g' st1 ∧ g' 32 = g 32 ∧ (g' 33).toNat < (g 33).toNat := by
  obtain ⟨kk, hkk0, -⟩ := hsrc.1.pw
  have hkk : (g 32).toNat = 2 ^ kk := hkk0
  have hw0 : 0 < (g 32).toNat := by rw [hkk]; exact Nat.two_pow_pos kk
  have hn2 := hpb.n2
  let E := c143.envAt k g st.data
  have he : ∀ j, 25 ≤ j → j ≤ 32 → At2H.g' [] c143 c64 w143.S0 E j = g j := g'_keeps (by rw [i143a]; decide)
  have he' : ∀ j, 34 ≤ j → j ≤ 35 → At2H.g' [] c143 c64 w143.S0 E j = g j := g'_keeps (by rw [i143a]; decide)
  have t33 : (At2H.g' [] c143 c64 w143.S0 E 33).toNat = (g 33).toNat - 1 := by
    rw [show At2H.g' [] c143 c64 w143.S0 E 33 = BinOp.apply .sub .W64 (g 33) (BitVec.ofNat 64 1) from
      g'_lit (v := .bin .sub .W64 (.var 33) (.lit 1)) i143a rfl, sub_toNat (by rw [lit_toNat (by decide)]; omega),
      lit_toNat (by decide)]
  obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim143a fit143a (fun q hq => by cases hq) hpb
    (fun j h1 h2 => he j h1 (by omega))
  have hw' : wOf (At2H.g' [] c143 c64 w143.S0 E) = wOf g := by
    show (At2H.g' [] c143 c64 w143.S0 E 32).toNat = _
    rw [he 32 (by decide) (by decide)]
  have hlo : 2 * wOf g * (t + 1) < nOf m0 := by
    have := hblk.rsi
    exact (CovModel.blocks_iff (by omega) (by unfold wOf; omega)).mpr (by unfold wOf blocks at *; omega)
  have hmin : min (lo + 2 * wOf g) (nOf m0) = (g 34).toNat := by
    rw [h34, hblk.lo]
    unfold wOf at *
    rw [Nat.min_eq_left (by rw [Nat.mul_add] at hlo; omega)]
  refine ⟨_, hA.next (B := c64) (P' := P64 m0) (σ0 := []) (p := 1) hm hpc ok143a (fun q hq => by cases hq)
    (pw_one (by decide)) (fun q hq => by cases hq) ⟨hpb', ord, t + 1, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
    he 32 (by decide) (by decide), by rw [t33]; omega⟩
  · rw [hw']; exact hsrc.1
  · rw [he 25 (by decide) (by decide)]; exact hwk _ _ _ (.inl rfl) (Nat.le_refl _) hsrc.2
  · rw [he' 35 (by decide) (by decide), hw']; exact hblk.e35
  · rw [he' 34 (by decide) (by decide), hw', h34, hblk.lo]
    unfold wOf
    rw [Nat.mul_add, Nat.mul_one]
  · rw [t33, hw']
    have := hblk.rsi
    omega
  · rw [t33]; omega
  · rw [he' 34 (by decide) (by decide), he 26 (by decide) (by decide), hw', ← hmin]
    exact hwk _ _ _ (.inr rfl) (Nat.min_le_right _ _) hwd
  · rw [he' 34 (by decide) (by decide), hw', ← hmin, hrest, hmin, h34]

/-- **The next pass**: the merged order the new source. -/
theorem e143b (hA : At2H k m0 176 (allocO m0 176 120) c143 P g st) {ord : List Nat} {t lo : Nat}
    (hpb : PB m0 g st.data) (hsrc : Src m0 g st.data ord) (hblk : Blk m0 g t lo)
    (hwd : Words st.data (g 26) (passOf m0 ord (wOf g)) (min (lo + 2 * wOf g) (nOf m0)))
    (h33 : (g 33).toNat = 1) (h2w : 2 * wOf g < nOf m0) {st1 : MachineState}
    (hm : Match (c143.envAt k g st.data) w143.S1 st1.data) (hpc : st1.pc = Host.addrOf (k + 46)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c46 (P46 m0) g' st1 ∧ wOf g' = 2 * wOf g := by
  obtain ⟨kk, hkk0, hsort⟩ := hsrc.1.pw
  have hkk : (g 32).toNat = 2 ^ kk := hkk0
  have hw0 : 0 < (g 32).toNat := by rw [hkk]; exact Nat.two_pow_pos kk
  have hwlt : (g 32).toNat < nOf m0 := hsrc.1.lt
  have hn2 := hpb.n2
  have hA' : At2H k m0 176 (allocO m0 176 120) c143s P g st := hA.permHeap rfl
    (List.Perm.swap (Sym.var 25, n8S) (Sym.var 26, n8S)
      [(Sym.var Reg64.rsi.idx, n64S), (Sym.var Reg64.rdi.idx, .lit 24)])
  let E := c143s.envAt k g st.data
  obtain ⟨hpb1, hwk⟩ := pb_frame (g' := g) hA rfl rfl rfl hm lim143b fit143b (fun q hq => by
    obtain rfl := List.mem_singleton.mp hq; rfl) hpb (fun _ _ _ => rfl)
  have hmin : min (lo + 2 * wOf g) (nOf m0) = nOf m0 := by
    have hr := hblk.rsi
    have hnb : ¬(2 * wOf g * (t + 1) < nOf m0) := fun h =>
      absurd ((CovModel.blocks_iff (by omega) (by unfold wOf; omega)).mp h) (by unfold wOf blocks at *; omega)
    rw [hblk.lo]
    unfold wOf at *
    rw [Nat.mul_add, Nat.mul_one] at hnb
    omega
  have hg : ∀ (j : Nat) (v : Sym), (infer [] [] c143s.toCut c46.toCut w143.S1).lookup j = some v →
      At2H.g' [] c143s c46 w143.S1 E j = v.eval E := fun j v h => At2H.g'_eq h
  have e25 : At2H.g' [] c143s c46 w143.S1 E 25 = g 26 := hg 25 (.var 26) (by rw [i143b]; rfl)
  have e26 : At2H.g' [] c143s c46 w143.S1 E 26 = g 25 := hg 26 (.var 25) (by rw [i143b]; rfl)
  have e27 : At2H.g' [] c143s c46 w143.S1 E 27 = g 29 := hg 27 (.var 29) (by rw [i143b]; rfl)
  have e28 : At2H.g' [] c143s c46 w143.S1 E 28 = g 30 := hg 28 (.var 30) (by rw [i143b]; rfl)
  have e29 : At2H.g' [] c143s c46 w143.S1 E 29 = g 27 := hg 29 (.var 27) (by rw [i143b]; rfl)
  have e30 : At2H.g' [] c143s c46 w143.S1 E 30 = g 28 := hg 30 (.var 28) (by rw [i143b]; rfl)
  have e31 : At2H.g' [] c143s c46 w143.S1 E 31 = g 31 := hg 31 (.var 31) (by rw [i143b]; rfl)
  have e32 : At2H.g' [] c143s c46 w143.S1 E 32 = g 35 := hg 32 (.var 35) (by rw [i143b]; rfl)
  have hw' : wOf (At2H.g' [] c143s c46 w143.S1 E) = 2 * wOf g := by
    show (At2H.g' [] c143s c46 w143.S1 E 32).toNat = _
    rw [e32]
    exact hblk.e35
  refine ⟨_, hA'.next (B := c46) (P' := P46 m0) (σ0 := []) (p := 1) hm hpc ok143b (fun q hq => by cases hq)
    (pw_one (by decide)) (fun q hq => by cases hq) ⟨⟨hpb1.keep, ?_, ?_, hpb1.cl, hpb.n2, hpb.nlt, ?_, ?_, ?_, ?_, ?_⟩,
    passOf m0 ord (wOf g), ⟨⟨?_, ⟨kk + 1, ?_, ?_⟩, ?_⟩, ?_⟩⟩, hw'⟩
  · rw [e25]; exact hpb1.bd
  · rw [e26]; exact hpb1.bs
  · rw [e27]; exact hpb.e29
  · rw [e28]; exact hpb.e30
  · rw [e29]; exact hpb.e27
  · rw [e30]; exact hpb.e28
  · rw [e31]; exact hpb.e31
  · exact CovModel.state_perm (leK m0) hw0 hsrc.1.perm
  · rw [hw', Nat.pow_succ]
    unfold wOf
    omega
  · rw [hw']
    exact sorted_next hkk hwlt hsort
  · rw [hw']; exact h2w
  · rw [e25]
    have := hwk _ _ _ (.inr rfl) (Nat.min_le_right _ _) hwd
    rw [hmin] at this
    exact this

/-- **The last pass done**: `free` of the old source, the destination the sorted order. -/
theorem e143f (hpre : Pre m0) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hA : At2H k m0 176 (allocO m0 176 120) c143 P g st) (hpb : PB m0 g st.data)
    (hwd : Words st.data (g 26) (sorted m0) (nOf m0)) {st1 : MachineState}
    (hm : Match (c143.envAt k g st.data) w143.S4 st1.data)
    (hpc : Stop.Ok (c143.envAt k g st.data) k st1 (.call "free" 171)) :
    Eventually stepX (fun st2 => ∃ g', At2H k m0 176 (allocO m0 176 120) c171 (P171 m0) g' st2) st1 := by
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c143) rfl hA.fixed hpb.nlt
  have hn2 := hpb.n2
  have hnlt := hpb.nlt
  have hs := hG.ns
  have ht := hG.nt
  have hst := hG.st
  have hsc := hG.sc
  have hnc := hG.nc
  let E := c143.envAt k g st.data
  obtain ⟨hpb1, hwk⟩ := pb_frame (g' := g) hA rfl rfl rfl hm limF fitF (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl) hpb (fun _ _ _ => rfl)
  have hw1 := hwk _ _ _ (.inr rfl) (Nat.le_refl _) hwd
  have hlv := hA.live_leaf (reg_memO m0 176 120) hm limF fitF
  have hdi : reg st1.data .rdi = g 25 := hm.regs .rdi _ diF
  obtain ⟨-, -, -, -, hWo⟩ := hA.win hpre.win hm fcF (K := stack) (by omega)
  have noO : ∀ (x : BitVec 64) (l : Nat), (x, l) ∈ c143.H k g st.data → 0 < l → ∀ a, InRange x l a →
      InOuter (allocO m0 176 120) a → False := by
    intro x l hx hl a ha ⟨o, ho, hin⟩
    have hap : Apart x l o.1 o.2 := hA.hO _ hx hl o ho
    have honw := hpre.win.onw o ho
    have hxnw : x.toNat + l ≤ 2 ^ 64 := hA.hnw _ hx
    unfold NoWrap at honw
    rw [inRange_iff honw] at hin
    rw [inRange_iff hxnw] at ha
    unfold Apart at hap
    omega
  have h26 : ((g 26, nOf m0 * 8) : BitVec 64 × Nat) ∈ c143.H k g st.data := by rw [hH]; simp
  have hcl : ((clOf m0, 64 * nOf m0) : BitVec 64 × Nat) ∈ c143.H k g st.data := by rw [hH]; simp
  refine X86.Eventually.mono (At2H.free hA hpre.win hm hpc hfree rfl okF fcF rfl (x := g 25) (n := nOf m0 * 8)
    (by rw [hH]; rfl) (by omega) hdi (by rw [hlv]; exact hpb.bs.lv) hpb.bs.nz hpb.bs.born
    fun st2 hq => ⟨fun q hq' => (by cases hq'), ?_⟩) fun _ h => ⟨_, h⟩
  have hgc : ∀ (j : Nat) (v : Sym), [((18 : Nat), (Sym.var 26)), (19, .var 29), (20, .var 30)].lookup j = some v →
      gCH [] [] [] c143 c171 w143.S4 E st2.data j = v.eval E := by
    intro j v h
    show (sv (infer [] (exOf [] []) c143.toCut c171.toCut w143.S4) j).eval E = _
    unfold sv
    rw [iF, h]
    rfl
  have e18 : gCH [] [] [] c143 c171 w143.S4 E st2.data 18 = g 26 := hgc 18 (.var 26) rfl
  have e19 : gCH [] [] [] c143 c171 w143.S4 E st2.data 19 = g 29 := hgc 19 (.var 29) rfl
  have e20 : gCH [] [] [] c143 c171 w143.S4 E st2.data 20 = g 30 := hgc 20 (.var 30) rfl
  obtain ⟨-, hq2⟩ := hq
  rw [hdi] at hq2
  obtain ⟨-, -, hoth, hAF, -⟩ := hq2 _ (by rw [hlv]; exact hpb.bs.lv) hpb.bs.nz
  have hso : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (g 25) (nOf m0 * 8) q ∨
    InRange base size q ∨ InRange (win st1.data) stack q) := hAF
  have hne : ∀ q, (m0.dmem.get? q).isSome → q ≠ g 25 := by
    rintro q hq rfl
    have h0 := hpb.bs.born 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [h0] at hq
    cases hq
  have h26ne : g 26 ≠ g 25 := by
    intro h
    rw [h] at hst
    omega
  refine ⟨⟨fun q hq' => ?_, ⟨?_, ?_, ?_⟩, fun i hi => ?_, hn2, hnlt, ?_, ?_⟩, ?_⟩
  · rw [hoth q (hne q hq'), hlv q]
    exact hpb.keep q hq'
  · rw [e18, hoth _ h26ne, hlv]
    exact hpb.bd.lv
  · rw [e18]; exact hpb.bd.nz
  · rw [e18]; exact hpb.bd.born
  · have hyi : (clOf m0 + BitVec.ofNat 64 i).toNat = (clOf m0).toNat + i := toNat_add_ofNat _ _ (by omega)
    have hin : InRange (clOf m0) (64 * nOf m0) (clOf m0 + BitVec.ofNat 64 i) := by
      rw [inRange_iff (by omega), hyi]
      omega
    rw [hso _ fun hR => ?_]
    · exact hpb1.cl i hi
    · rcases hR with hR | hR | hR
      · rw [inRange_iff (by omega), hyi] at hR
        omega
      · exact noO _ _ hcl (by omega) _ hin ⟨_, reg_memO m0 176 120, hR⟩
      · exact noO _ _ hcl (by omega) _ hin (hWo _ hR)
  · rw [e19]; exact hpb.e29
  · rw [e20]; exact hpb.e30
  · intro s' hs'
    rw [e18, hso.word fun i hi hR => ?_]
    · exact hw1 s' hs'
    · have hyi : (g 26 + BitVec.ofNat 64 (8 * s') + BitVec.ofNat 64 i).toNat = (g 26).toNat + 8 * s' + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      have hin : InRange (g 26) (nOf m0 * 8) (g 26 + BitVec.ofNat 64 (8 * s') + BitVec.ofNat 64 i) := by
        rw [inRange_iff (by omega), hyi]
        omega
      rcases hR with hR | hR | hR
      · rw [inRange_iff (by omega), hyi] at hR
        omega
      · exact noO _ _ h26 (by omega) _ hin ⟨_, reg_memO m0 176 120, hR⟩
      · exact noO _ _ h26 (by omega) _ hin (hWo _ hR)

omit [XHost] [AllocModel] in
theorem ja_of {x y : BitVec 64} {v : Bool} (h : (!CmpOp.apply .ult .W64 x y && !CmpOp.apply .eq .W64 x y) = v) :
    y.toNat < x.toNat ↔ v = true := by
  rw [← h]
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  constructor
  · intro h1
    exact ⟨by omega, fun he => by rw [he] at h1; omega⟩
  · rintro ⟨h1, h2⟩
    have : x.toNat ≠ y.toNat := fun he => h2 (BitVec.eq_of_toNat_eq he)
    omega

omit [XHost] [AllocModel] in
theorem dec_ne {x : BitVec 64} {v : Bool} (hx : 1 ≤ x.toNat)
    (h : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = v) :
    x.toNat = 1 ↔ v = false := by
  rw [← cnd_neq h]
  constructor
  · intro h1
    apply BitVec.eq_of_toNat_eq
    rw [sub_toNat (by rw [lit_toNat (by decide)]; omega), lit_toNat (by decide), h1]
    rfl
  · intro h1
    have := congrArg BitVec.toNat h1
    rw [sub_toNat (by rw [lit_toNat (by decide)]; omega), lit_toNat (by decide),
      show (BitVec.ofNat 64 0).toNat = 0 from rfl] at this
    omega

/-- **A block done**. -/
theorem step143 (hp : Placed code k) (hpre : Pre m0) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hA : At2H k m0 176 (allocO m0 176 120) c143 (P143 m0) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m0 176 (allocO m0 176 120) c64 (P64 m0) g' st' ∧ g' 32 = g 32 ∧
      (g' 33).toNat < (g 33).toNat) ∨ (∃ g', At2H k m0 176 (allocO m0 176 120) c46 (P46 m0) g' st' ∧
      nOf m0 - wOf g' < nOf m0 - wOf g) ∨ ∃ g', At2H k m0 176 (allocO m0 176 120) c171 (P171 m0) g' st') st := by
  obtain ⟨hpb, ord, t, lo, hsrc, hblk, h34, hwd, hrest⟩ := hA.p
  obtain ⟨kk, hkk0, hsort⟩ := hsrc.1.pw
  have hkk : (g 32).toNat = 2 ^ kk := hkk0
  have hw0 : 0 < (g 32).toNat := by rw [hkk]; exact Nat.two_pow_pos kk
  have hwlt : (g 32).toNat < nOf m0 := hsrc.1.lt
  have h27 : (g 27).toNat = nOf m0 := by rw [hpb.e27]; rfl
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hA.fixed.regs .rdx]; rfl
  have h35 : (g 35).toNat = 2 * (g 32).toNat := hblk.e35
  have hpos := hblk.pos
  have hn2 := hpb.n2
  refine hA.walk hp w143 (by walk_ret) ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h1 := dec_ne hpos hc.1
    simp only [Bool.true_eq_false, iff_false] at h1
    obtain ⟨g', h1, h2, h3⟩ := e143a hA hpb hsrc hblk h34 hwd hrest (by omega) hm hpc
    exact .done _ (.inl ⟨g', h1, h2, h3⟩)
  · have h1 := ja_of (x := g Reg64.rdx.idx) (y := g 35) hc.1
    have h2 := dec_ne hpos hc.2.1
    simp only [iff_true] at h1 h2
    rw [hN, h35] at h1
    obtain ⟨g', h1', h2'⟩ := e143b hA hpb hsrc hblk hwd h2 h1 hm hpc
    refine .done _ (.inr (.inl ⟨g', h1', ?_⟩))
    rw [h2']
    unfold wOf
    omega
  · have h1 := eq_of (x := g 27) (y := BitVec.ofNat 64 0) hc.2.1
    simp only [decide_eq_true_eq] at h1
    rw [h1] at h27
    exact absurd h27 (by show 0 ≠ _; omega)
  · have h1 := eq_of (x := g 27) (y := BitVec.ofNat 64 0) hc.2.1
    simp only [decide_eq_true_eq] at h1
    rw [h1] at h27
    exact absurd h27 (by show 0 ≠ _; omega)
  · have h1 := ja_of (x := g Reg64.rdx.idx) (y := g 35) hc.2.1
    simp only [Bool.false_eq_true, iff_false] at h1
    rw [hN, h35] at h1
    have hmin : min (lo + 2 * wOf g) (nOf m0) = nOf m0 := by unfold wOf; omega
    have hws : Words st.data (g 26) (sorted m0) (nOf m0) := by
      rw [sorted, sorted_last hkk hwlt hsort (by omega)]
      rw [hmin] at hwd
      exact hwd
    exact (e143f hpre hfree hA hpb hws hm hpc).mono fun _ h => .inr (.inr h)

end

end

end X86.Pilot.CovPass
