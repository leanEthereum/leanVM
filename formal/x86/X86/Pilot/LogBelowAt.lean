module

public import X86.Pilot.LogBelowDefs

/-!
# `GPow::log_below`: the cut points and what the memory keeps

`At15` back from `index.get(x)`, `At30` the resolve loop's head at turn `j` with `y`, `At35` back from
`coarse.get(y)`, `At59` back from `dlog`, `At67` the join with a candidate `K`, `At73` back from `note(K)`, `At77` the
exit. `GPowOk.keepX`: a `GPowOk` through any change missing its headers and blocks. `Mid.gpow`: the `GPow` between the
entry and `note`; `MemPost.ofMid`: the exit's memory when nothing is announced.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit

@[expose] public section

/-- `j < a`: the powers below the old length are the old ones. -/
theorem powM_lt {p : Nat → BitVec 64} {a : Nat} : ∀ {j}, j < a → powM p a j = p j
  | 0, _ => rfl
  | j + 1, h => by simp only [powM, h, ↓reduceIte]

/-- A map's table in memory as a state it is. -/
theorem tblIs_of [AllocModel] {d : DataMem} {h : BitVec 64} {c : St} (hk : MapOk d h) (hs : MapIs d h c)
    (hn : c.2.1 ≠ 0) : Dlog.TblIs d (mP d h) c := by
  have hN := hs.1
  have hn' : mN d h ≠ 0 := by rw [hN]; exact hn
  obtain ⟨t1, t2, -, -, -, t6, -⟩ := hk.tbl hn'
  refine ⟨?_, by omega, by rw [← hN]; exact (word d (h + BitVec.ofNat 64 16)).isLt, by rw [← hN]; exact t1,
    by rw [← hN]; exact t2, by rw [← hN]; exact t6, hs.2.2⟩
  rw [← hN]
  exact hk.pow hn'

section
variable [AllocModel]

/-- **A `GPowOk` through a change missing its headers and blocks**, data memory's registry entries kept. -/
theorem GPowOk.keepX {d d' : DataMem} {s : BitVec 64} (gp : GPowOk d s) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hk : Kept d d') (hs : ∀ i < 88, ¬X (s + BitVec.ofNat 64 i))
    (hp : ∀ i < capW d s * 8, ¬X (ptrW d s + BitVec.ofNat 64 i))
    (hi : mN d (s + BitVec.ofNat 64 24) ≠ 0 → ∀ i < 24 * mN d (s + BitVec.ofNat 64 24),
      ¬X (mP d (s + BitVec.ofNat 64 24) + BitVec.ofNat 64 i))
    (hc : mN d (s + BitVec.ofNat 64 56) ≠ 0 → ∀ i < 24 * mN d (s + BitVec.ofNat 64 56),
      ¬X (mP d (s + BitVec.ofNat 64 56) + BitVec.ofNat 64 i))
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    GPowOk d' s ∧ ptrW d' s = ptrW d s ∧ capW d' s = capW d s ∧ lenW d' s = lenW d s ∧
      (∀ j < capW d s, pw d' s j = pw d s j) ∧
      MapIs d' (s + BitVec.ofNat 64 24) (stOf d (s + BitVec.ofNat 64 24)) ∧
      mP d' (s + BitVec.ofNat 64 24) = mP d (s + BitVec.ofNat 64 24) ∧
      MapIs d' (s + BitVec.ofNat 64 56) (stOf d (s + BitVec.ofNat 64 56)) ∧
      mP d' (s + BitVec.ofNat 64 56) = mP d (s + BitVec.ofNat 64 56) := by
  have sn := gp.sNw
  have e0 : word d' s = word d s := hf.word fun i hi => hs i (by omega)
  have e8 : ptrW d' s = ptrW d s := hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega)
  have e16 : lenW d' s = lenW d s := by
    unfold lenW
    rw [hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)]
  have hc' : capW d' s = capW d s := by unfold capW; rw [e0]
  have hpw : ∀ j < capW d s, pw d' s j = pw d s j := fun j hj => by
    unfold pw
    rw [e8]
    exact hf.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hp _ (by omega)
  have hh : ∀ {o : Nat}, o + 32 ≤ 88 → ∀ q, X q → ¬InRange (s + BitVec.ofNat 64 o) 32 q :=
    fun ho q hq h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e, BitVec.add_assoc, ← BitVec.ofNat_add] at hq
      exact hs _ (by omega) hq
  have l1 := gp.len1
  have l2 := gp.lenle
  have hm0 : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n → 0 < n → (d.get? a).isSome := fun hm hn => by
    have := hm 0 hn
    rwa [BitVec.add_zero] at this
  have hlvP : live d' (ptrW d s) = live d (ptrW d s) := hlv _ (hm0 gp.pMap (by omega))
  obtain ⟨hidx, hiIs, hiP⟩ := gp.idx.keep hf (fun q hq => ⟨hh (by decide) q hq, fun hn h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact hi hn _ hlt hq⟩) fun hn => hlv _ (hm0 (gp.idx.tbl hn).1 (by omega))
  obtain ⟨hcrs, hcIs, hcP⟩ := gp.crs.keep hf (fun q hq => ⟨hh (by decide) q hq, fun hn h => by
      obtain ⟨e, hlt⟩ := inRange_at h
      rw [e] at hq
      exact hc hn _ hlt hq⟩) fun hn => hlv _ (hm0 (gp.crs.tbl hn).1 (by omega))
  have hiN : mN d' (s + BitVec.ofNat 64 24) = mN d (s + BitVec.ofNat 64 24) := hiIs.1
  have hcN : mN d' (s + BitVec.ofNat 64 56) = mN d (s + BitVec.ofNat 64 56) := hcIs.1
  refine ⟨⟨gp.sMap.of_kept hk, sn, gp.sG, by rw [e16]; exact gp.len1, by rw [e16, hc']; exact gp.lenle,
    by rw [hc']; exact gp.capOk, by rw [e8]; exact gp.pNz, by rw [e8, hc', hlvP]; exact gp.pLive,
    by rw [e8, hc']; exact gp.pMap.of_kept hk, by rw [e8, hc']; exact gp.pNw, by rw [e8, hc']; exact gp.pG,
    by rw [e8, hc']; exact gp.pS, hidx, hcrs, fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_,
    fun hn hn' => ?_⟩, e8, hc', e16, hpw, hiIs, hiP, hcIs, hcP⟩
  · rw [hiN] at hn ⊢
    rw [hiP]
    exact gp.iS hn
  · rw [hcN] at hn ⊢
    rw [hcP]
    exact gp.cS hn
  · rw [hiN] at hn ⊢
    rw [hiP, e8, hc']
    exact gp.pI hn
  · rw [hcN] at hn ⊢
    rw [hcP, e8, hc']
    exact gp.pC hn
  · rw [hiN] at hn ⊢
    rw [hcN] at hn' ⊢
    rw [hiP, hcP]
    exact gp.iC hn hn'

/-- A box kept by a change missing it and its table. -/
theorem BoxOk.keep {m : MachineData} {d d' : DataMem} {B : BitVec 64} (h : BoxOk m d B) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < 40, ¬X (B + BitVec.ofNat 64 i))
    (hT : ∀ i < 24 * mN d B, ¬X (mP d B + BitVec.ofNat 64 i))
    (hlv : mN d B ≠ 0 → live d' (mP d B) = live d (mP d B)) :
    BoxOk m d' B ∧ mP d' B = mP d B ∧ mN d' B = mN d B := by
  obtain ⟨hok, hP, hN⟩ := h.ok.keep hf hX hT hlv
  refine ⟨⟨hok, ⟨h.w.b, ?_⟩, ⟨h.s.b, ?_⟩, ⟨h.p.b, ?_⟩, fun hn => ⟨(h.i hn).b, ?_⟩,
    fun hn => ⟨(h.c hn).b, ?_⟩⟩,
    hP, hN⟩ <;> rw [hP, hN]
  · exact h.w.t
  · exact h.s.t
  · exact h.p.t
  · exact (h.i hn).t
  · exact (h.c hn).t

section
variable [XHostV]

theorem Pre.geo {m : MachineData} (hpre : Pre m) : Geo m := geo_of hpre.sp hpre.wNw

theorem n88 {m : MachineData} (hpre : Pre m) : NoWrap (selfOf m + BitVec.ofNat 64 88) 8 := by
  have h := hpre.sNw
  unfold NoWrap at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A range of the window: data memory (through `Kept`), not wrapping. -/
theorem Pre.win {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (WL m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (WL m).toNat + (stack + 432)) : Mapped d b n ∧ NoWrap b n :=
  part_ok hpre.wMap hpre.wNw hk h1 h2

theorem Pre.frame {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (FL m) 120 ∧ NoWrap (FL m) 120 := by
  have g := hpre.geo
  have := g.f
  have := g.w
  exact hpre.win hk (by omega) (by omega)

/-- The registry kept by a change inside the window. -/
theorem Pre.live {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (WL m) (stack + 424))) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi hx => not_inRange_of_apart (hpre.wG.symm.mono (Nat.le_refl _) (by omega)) base_nw
    (hpre.wNw.mono (by omega)) hi hx

/-- A range `Mid` cannot change: data memory, apart from the box word, the window and the registry. -/
theorem notXM {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (ha : NoWrap a n) (hm : Mapped m.dmem a n)
    (h88 : Apart a n (selfOf m + BitVec.ofNat 64 88) 8) (hW : Apart a n (WL m) (stack + 432))
    (hG : Apart a n base size) : ∀ i < n, ¬(InRange (selfOf m + BitVec.ofNat 64 88) 8 (a + BitVec.ofNat 64 i) ∨
      InRange (WL m) (stack + 424) (a + BitVec.ofNat 64 i) ∨ InRange base size (a + BitVec.ofNat 64 i) ∨
      m.dmem.get? (a + BitVec.ofNat 64 i) = none) := by
  intro i hi hx
  rcases hx with hx | hx | hx | hx
  · exact not_inRange_of_apart h88 ha (n88 hpre) hi hx
  · exact not_inRange_of_apart (hW.mono (Nat.le_refl _) (by omega)) ha (hpre.wNw.mono (by omega)) hi hx
  · exact not_inRange_of_apart hG ha base_nw hi hx
  · have := hm i hi
    rw [hx] at this
    exact absurd this (by simp)

/-- **The `GPow` between the entry and `note`**: a `GPowOk`, its headers, powers and maps as at the entry. -/
theorem Mid.gpow {m : MachineData} (hpre : Pre m) {d : DataMem} (h : Mid m d) :
    GPowOk d (selfOf m) ∧ ptrW d (selfOf m) = ptrW m.dmem (selfOf m) ∧
      capW d (selfOf m) = capW m.dmem (selfOf m) ∧ lenW d (selfOf m) = lenW m.dmem (selfOf m) ∧
      (∀ j < capW m.dmem (selfOf m), pw d (selfOf m) j = pw m.dmem (selfOf m) j) ∧
      MapIs d (selfOf m + BitVec.ofNat 64 24) (siOf m) ∧
      mP d (selfOf m + BitVec.ofNat 64 24) = mP m.dmem (selfOf m + BitVec.ofNat 64 24) ∧
      MapIs d (selfOf m + BitVec.ofNat 64 56) (scOf m) ∧
      mP d (selfOf m + BitVec.ofNat 64 56) = mP m.dmem (selfOf m + BitVec.ofNat 64 56) := by
  have gp := hpre.gp
  exact GPowOk.keepX gp h.so h.kp
    (notXM hpre gp.sNw (hpre.sMap.mono (by decide)) hpre.a88.hs hpre.aw.hs gp.sG)
    (notXM hpre gp.pNw gp.pMap hpre.a88.hp hpre.aw.hp gp.pG)
    (fun hn => notXM hpre (gp.idx.tbl hn).2.1 (gp.idx.tbl hn).1 (hpre.a88.hi hn) (hpre.aw.hi hn)
      (gp.idx.tbl hn).2.2.1)
    (fun hn => notXM hpre (gp.crs.tbl hn).2.1 (gp.crs.tbl hn).1 (hpre.a88.hc hn) (hpre.aw.hc hn)
      (gp.crs.tbl hn).2.2.1)
    fun q hq => h.lv q hq

/-- The box word kept by a change inside the window. -/
theorem box_frame {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (WL m) (stack + 424))) :
    Dlog.boxOf d (selfOf m) = Dlog.boxOf m.dmem (selfOf m) :=
  hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact not_inRange_of_apart (hpre.sW.mono (Nat.le_refl _) (by omega)) hpre.sNw (hpre.wNw.mono (by omega))
      (by omega)

/-- **`Mid` after a change inside the window.** -/
theorem Mid.frame {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (WL m) (stack + 424))) (hk : Kept m.dmem d) : Mid m d := by
  have hlv := hpre.live hf
  have hb := box_frame hpre hf
  have wn : NoWrap (WL m) (stack + 424) := hpre.wNw.mono (by omega)
  refine ⟨hf.mono fun q hq => .inr (.inl hq), hk, fun q _ => hlv q, fun _ => hb, fun hB => ?_,
    fun h0 h1 => absurd (hb.trans h0) h1⟩
  rw [hb] at hB ⊢
  have bx := hpre.box hB
  exact (bx.keep hf (fun i hi => not_inRange_of_apart (bx.w.b.mono (Nat.le_refl _) (by omega)) bx.ok.nw wn hi)
    (fun i hi => not_inRange_of_apart (bx.w.t.mono (Nat.le_refl _) (by omega)) bx.ok.tnw wn hi)
    fun _ => hlv _).1

/-- **The exit's memory when nothing is announced.** -/
theorem MemPost.ofMid {m : MachineData} (hpre : Pre m) {d : DataMem} (h : Mid m d) (hn : notedM m = none) :
    MemPost m d := by
  obtain ⟨gp1, e8, ec, e16, hpw, hiIs, hiP, hcIs, hcP⟩ := h.gpow hpre
  have gp := hpre.gp
  have eL : lenN m = lenW m.dmem (selfOf m) := by simp only [lenN, hn]
  have eC : cntN m = 0 := by simp only [cntN, hn]
  have eI : idxN m = siOf m := by simp only [idxN, hn]
  have hiN : mN d (selfOf m + BitVec.ofNat 64 24) = mN m.dmem (selfOf m + BitVec.ofNat 64 24) := hiIs.1
  have hcN : mN d (selfOf m + BitVec.ofNat 64 56) = mN m.dmem (selfOf m + BitVec.ofNat 64 56) := hcIs.1
  have l2 := gp.lenle
  refine ⟨gp1, e16.trans eL.symm, fun j hj => ?_, ?_, by rw [eI]; exact hiIs, ?_, ?_, ?_,
    ⟨h.so.mono fun q hq => ?_, fun q _ hq => h.kp q hq, fun q _ hq => h.lv q hq⟩, h.bk,
    fun hb => (h.bOk hb).ok, h.bNew⟩
  · rw [eL] at hj
    rw [hpw j (by omega), powM_lt hj]
  · rw [eC]
    exact hcIs
  · rw [e8, ec]
    exact fun i hi => .inl (.inl (.inl (inRange_add gp.pNw hi)))
  · rw [hcP, hcN]
    intro i hi
    have hn0 : mN m.dmem (selfOf m + BitVec.ofNat 64 56) ≠ 0 := fun h0 => by rw [h0] at hi; omega
    exact .inl (.inl (.inr (inRange_add (gp.crs.tbl hn0).2.1 hi)))
  · rw [hiP, hiN]
    intro i hi
    have hn0 : mN m.dmem (selfOf m + BitVec.ofNat 64 24) ≠ 0 := fun h0 => by rw [h0] at hi; omega
    exact .inl (.inr (inRange_add (gp.idx.tbl hn0).2.1 hi))
  · rcases hq with hq | hq | hq | hq
    · exact .inr hq
    · exact .inl (.inr (.inr (.inr (.inl hq))))
    · exact .inl (.inr (.inr (.inl hq)))
    · exact .inl (.inr (.inr (.inr (.inr hq))))

/-! ## The cut points -/

/-- Back from `index.get(x)`. -/
structure At15 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 15)
  rsp : rspOf st.data = FL m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = bndL m
  r12 : reg st.data .r12 = xL m
  r14 : reg st.data .r14 = selfOf m
  rax : reg st.data .rax = if (getS (siOf m) (xL m)).isSome then 1 else 0
  rdx : ∀ v, getS (siOf m) (xL m) = some v → reg st.data .rdx = v ∧ v.toNat < 2 ^ 32
  cf : CallFrame m (FL m) (wsL m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (WL m) (stack + 424))

/-- The resolve loop's head, turn `j` at `y`: the model's remaining turns give `resolve`'s result. -/
structure At30 (k : Nat) (m : MachineData) (j : Nat) (y : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 30)
  rsp : rspOf st.data = FL m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 0x800000000000000D
  rbp : reg st.data .rbp = BitVec.ofNat 64 (mN m.dmem (selfOf m + BitVec.ofNat 64 56))
  r12 : reg st.data .r12 = y
  r13 : reg st.data .r13 = mP m.dmem (selfOf m + BitVec.ofNat 64 56)
  r14 : reg st.data .r14 = selfOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  lt : j < 64
  md : resAt (scOf m) (64 - j) j y = resAt (scOf m) 64 0 (xL m)
  miss : getS (siOf m) (xL m) = none
  cf : CallFrame m (FL m) (wsB m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (WL m) (stack + 424))

/-- Back from `coarse.get(y)`. -/
structure At35 (k : Nat) (m : MachineData) (j : Nat) (y : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  rsp : rspOf st.data = FL m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 0x800000000000000D
  rbp : reg st.data .rbp = BitVec.ofNat 64 (mN m.dmem (selfOf m + BitVec.ofNat 64 56))
  r12 : reg st.data .r12 = y
  r13 : reg st.data .r13 = mP m.dmem (selfOf m + BitVec.ofNat 64 56)
  r14 : reg st.data .r14 = selfOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  lt : j < 64
  md : resAt (scOf m) (64 - j) j y = resAt (scOf m) 64 0 (xL m)
  miss : getS (siOf m) (xL m) = none
  rax : reg st.data .rax = if (getS (scOf m) y).isSome then 1 else 0
  rdx : ∀ v, getS (scOf m) y = some v → reg st.data .rdx = v ∧ v.toNat < 2 ^ 32
  cf : CallFrame m (FL m) (wsB m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (WL m) (stack + 424))

/-- Back from `dlog`: its result at `FL + 24`. -/
structure At59 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 59)
  rsp : rspOf st.data = FL m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = bndL m
  rbp : reg st.data .rbp = 0
  r14 : reg st.data .r14 = selfOf m
  r15 : reg st.data .r15 = FL m + BitVec.ofNat 64 24
  miss : getS (siOf m) (xL m) = none
  rmiss : resAt (scOf m) 64 0 (xL m) = none
  res : Dlog.ResIs st.data.dmem (FL m + BitVec.ofNat 64 24) (Dlog.dlogM (xL m) (nbM (bndL m)))
  cf : CallFrame m (FL m) (wsL m) st.data
  mid : Mid m st.data.dmem

/-- The join with the candidate `K`. -/
structure At67 (k : Nat) (m : MachineData) (K : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 67)
  rsp : rspOf st.data = FL m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = bndL m
  r14 : reg st.data .r14 = selfOf m
  r15 : reg st.data .r15 = BitVec.ofNat 64 K
  lt : K < 2 ^ 64
  miss : getS (siOf m) (xL m) = none
  cand : candM (scOf m) (xL m) (bndL m) = some K
  cf : CallFrame m (FL m) (wsL m) st.data
  mid : Mid m st.data.dmem

/-- Back from `note(K)`. -/
structure At73 (k : Nat) (m : MachineData) (K : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 73)
  rsp : rspOf st.data = FL m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = BitVec.ofNat 64 K
  res : resM m = some K
  words : WordsAt st.data.dmem (FL m) (wsL m)
  df : st.data.df = m.df
  fM : Mapped st.data.dmem (FL m) 120
  mem : MemPost m st.data.dmem

/-- The exit: EBP the result's tag, R15's low half its value. -/
structure At77 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 77)
  rsp : rspOf st.data = FL m + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = if (resM m).isSome then 1 else 0
  r15 : ∀ K, resM m = some K → Dlog.trunc32 (reg st.data .r15) = BitVec.ofNat 64 K
  words : WordsAt st.data.dmem (FL m) (wsL m)
  df : st.data.df = m.df
  fM : Mapped st.data.dmem (FL m) 120
  mem : MemPost m st.data.dmem

end

end

end

end X86.Pilot.LogBelow
