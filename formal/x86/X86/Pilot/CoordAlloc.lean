module

public import X86.Pilot.CoordEntry

/-!
# `tables::C::coord`, `S`: the empty `Vec`, or the allocation and the loop's first head

`S(cs)` with `cs` empty returns `Vec { cap: 0, ptr: 8, len: 0 }`; else `__rust_alloc(32 n, 8)`, a trap on null, then
the loop's head (`Head`): turn `j` with the first `j` elements' `Coord`s in the buffer `pb`.
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409 X86.Pilot.CoordModel X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit X86.Cfg

@[expose] public section

variable [XHostV] [AllocModel]

/-- `S(cs)` at RSI, its elements at `q`. -/
structure SOk (m : MachineData) (q : BitVec 64) (cs : List C) : Prop where
  c : cOf m = .S cs
  lt : cs.length < 2 ^ 58
  nw : NoWrap q (24 * cs.length)
  ch : ∀ i (h : i < cs.length), CAt m.dmem (Zm m) (q + BitVec.ofNat 64 (24 * i)) cs[i]

omit [XHostV] in
/-- What the loop writes: the stack below the return address, the registry and fresh bytes. -/
noncomputable def Wl (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (F m) (nF m) a ∨ InRange base size a ∨ m.dmem.get? a = none

omit [XHostV] in
/-- A byte of a `Sum` buffer of the buffer's elements: fresh, outside the buffer `pb` of `n` bytes. -/
def Yp (m : MachineData) (pb : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := Yf m a ∧ ¬InRange pb n a

/-- Turn `j` of `S(cs)`'s loop, its elements at `q`, the buffer at `pb`. -/
structure Head (k : Nat) (m : MachineData) (q : BitVec 64) (cs : List C) (pb : BitVec 64) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 70)
  lt : j < cs.length
  r12 : st.data.regs.get64 .r12 = pb + BitVec.ofNat 64 (32 * j)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j
  r15 : st.data.regs.get64 .r15 = q + BitVec.ofNat 64 (24 * j)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 cs.length
  r14 : st.data.regs.get64 .r14 = baseOf m
  rbx : st.data.regs.get64 .rbx = outOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  w8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 cs.length
  w16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = pb
  fnw : NoWrap pb (32 * cs.length)
  fy : ∀ i < 32 * cs.length, Yf m (pb + BitVec.ofNat 64 i)
  fmap : Mapped st.data.dmem pb (32 * cs.length)
  done : ∀ i (h : i < cs.length), i < j →
    CoordAt st.data.dmem (Yp m pb (32 * cs.length)) (pb + BitVec.ofNat 64 (32 * i)) (cs[i].coord (baseOf m))
  frame : SameOutside m.dmem st.data.dmem (Wl m)

/-- A byte of this level's frame is a byte of the stack. -/
theorem inF {m : MachineData} (hpre : Pre m) {a : BitVec 64} {lo n : Nat}
    (h : InRange (B m + BitVec.ofNat 64 lo) n a) (hle : lo + n ≤ 112) (hn : 0 < n) : InRange (F m) (nF m) a := by
  rw [← fb hpre.kLo, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact h.widen (by unfold nF; omega) (hpre.kNw.mono (by omega)) hn

/-- A byte of `__rust_alloc`'s window is a byte of the stack. -/
theorem inW {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h : InRange (WR 112 m) (stack + 32 + 112) a) :
    InRange (F m) (nF m) a := by
  rw [wr_eq hpre.kLo] at h
  exact h.widen (by unfold nF; omega) (hpre.kNw.mono (by omega)) (by omega)

omit [XHostV] [AllocModel] in
theorem fresh_none [AllocModel] {d d' : DataMem} {p a : BitVec 64} {n : Nat} (hF : Fresh d d' p n)
    (h : InRange p n a) : d.get? a = none := by
  have hnw := hF.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  have := hF.2.1 (a.toNat - p.toNat) (by omega)
  rwa [show p + BitVec.ofNat 64 (a.toNat - p.toNat) = a by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- A frame word after an entry walk that pushed. -/
theorem cf_entry {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data) (hp : pushOk S = true) (hr : S.regions = [120, 24, 40, 32]) :
    CallFrame m (B m) (ws m) st.data := by
  have hwf := ee_wf hpre (r := r)
  have hkm := kmap hpre (Kept.refl _)
  have hW : ∀ o, o + 8 ≤ 120 →
      word st.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EE m r) :=
    fun o ho => hm.word hwf (r := 0) (sz := 120) (by rw [hr]; rfl) rfl ho
  simp only [pushOk, pushes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨h64, h72, h80, h88, h96, h104⟩, h112⟩ := hp
  refine ⟨fun p hp => ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hW 64 (by decide), h64]; rfl
  · rw [hW 72 (by decide), h72]; rfl
  · rw [hW 80 (by decide), h80]; rfl
  · rw [hW 88 (by decide), h88]; rfl
  · rw [hW 96 (by decide), h96]; rfl
  · rw [hW 104 (by decide), h104]; rfl
  · rw [hW 112 (by decide), h112]
    show (EE m r).load 0 112 8 = _
    rw [load_eq (r := 0) rfl hkm (by decide), bk]

omit [XHostV] [AllocModel] in
/-- `x << 5` as `32 x`. -/
theorem shl5 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- **The allocation**: `__rust_alloc(32 n, 8)`, nonnull, then the loop's first head. -/
theorem allocStep {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {q : BitVec 64} {cs : List C} (hs : SOk m q cs) (hq : word m.dmem (pOf m + 8#64) = q)
    (hl : word m.dmem (pOf m + 16#64) = BitVec.ofNat 64 cs.length) (hn : cs.length ≠ 0) {st1 : MachineState}
    (hm1 : Match (EE m (Host.addrOf (k + 54)).toBitVec) wE4.S2 st1.data)
    (hpc1 : Stop.Ok (EE m (Host.addrOf (k + 54)).toBitVec) k st1 (.call allocL 54)) :
    Eventually (stepX) (fun st => ∃ pb, Head k m q cs pb 0 st) st1 := by
  have hs1 := hpre.stk
  obtain ⟨hW, hR⟩ := hs1.nat
  obtain ⟨g1, g2, -, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 112 * dOf m + stack + 144 := rfl
  have hlt := hs.lt
  have w0 := hs1.wNw
  have b0 := base_nw (self := ‹AllocModel›)
  have gk := hpre.kG
  unfold NoWrap at w0 b0
  unfold Apart at gk
  have hwf := ee_wf hpre (r := (Host.addrOf (k + 54)).toBitVec)
  have hkm := kmap hpre (Kept.refl _)
  ok_split wE4_ok with s0sp s0cs s0tag s0ww s0r s08 s016 s024 hdi1 hsi1 hbx1 hbp1 h141 h151 hsp1 hpu1 hww1 hr1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 : CallFrame m (B m) (ws m) st1.data := cf_entry hpre hm1 hpu1 hr1
  have hsp1' : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp1).trans (ptr0 rfl)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 112 m) 112) := by
    have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 120) (lo := 0) (hi := 112) rfl
      (by unfold NoWrap; omega) (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have hl16 : (EE m (Host.addrOf (k + 54)).toBitVec).load 1 16 8 = BitVec.ofNat 64 cs.length :=
    (ld1 hpre (by decide)).trans hl
  have hl8 : (EE m (Host.addrOf (k + 54)).toBitVec).load 1 8 8 = q := (ld1 hpre (by decide)).trans hq
  have hdi : (reg st1.data .rdi).toNat = 32 * cs.length := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi1]
    show (BinOp.apply .shl .W64 ((EE m (Host.addrOf (k + 54)).toBitVec).load 1 16 8) (BitVec.ofNat 64 5)).toNat = _
    rw [hl16, shl5, BitVec.toNat_ofNat]
    omega
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hsi1]; rfl
  have hpre1 := rustAllocPre hs1 hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EE m (Host.addrOf (k + 54)).toBitVec) (k := k) (i := 54) hpc1 hra hpre1
    fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hp0, hF, -, -, hfr, hfr1, hsv⟩ := afterRustAlloc hs1 hsp1' hk1 hf1 hq2
  rw [hdi] at hF hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (B m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hkm _ (by omega)) hx
    · revert hx; range_omega
    · revert hx; range_omega
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1']; rfl)
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have hbx2 : reg st2.data .rbx = outOf m := (hreg .rbx rfl).trans ((hm1.regs .rbx _ hbx1).trans (ptr0 rfl))
  have hbp2 : reg st2.data .rbp = BitVec.ofNat 64 cs.length :=
    (hreg .rbp rfl).trans ((hm1.regs .rbp _ hbp1).trans hl16)
  have h152 : reg st2.data .r15 = q := (hreg .r15 rfl).trans ((hm1.regs .r15 _ h151).trans hl8)
  have h142 : reg st2.data .r14 = baseOf m := (hreg .r14 rfl).trans (hm1.regs .r14 _ h141)
  have hkm2 : Mapped st2.data.dmem (B m) 120 := kmap hpre hk2
  have hom2 : Mapped st2.data.dmem (outOf m) 32 := hpre.oMap.of_kept hk2
  have g6 := hpre.ok
  unfold Apart at g6
  have hb : (B m).toNat + 120 ≤ 2 ^ 64 := by omega
  have hbo : (outOf m).toNat + 32 ≤ (B m).toNat ∨ (B m).toNat + 120 ≤ (outOf m).toNat := by omega
  let EA := Env.ofMachine st2.data [(B m, 120), (outOf m, 32)] (fun _ => 0) 0
  have hwfA : EA.WF := by env_auto
  have hmA : Match EA SA st2.data := by
    have h0 : Match EA (init [120, 32] [(.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st2.data .rbx = EA.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 32) rfl, hbx2, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wA_ok with a12 a13 asp akp aw8 aw16 aw24 aww ar
  have hpn : 0 < (st2.data.regs.get64 .rax).toNat := by
    rcases Nat.eq_zero_or_pos (st2.data.regs.get64 .rax).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hp0
    · exact h
  walk_leaves hp wA hwfA hpc2 hmA [hbp2, BitVec.and_self] as st3 hm3 hc3 hpc3
  refine .done _ ⟨reg st2.data .rax, ?_⟩
  have hk3 := hm3.kept hwfA
  have hW3 : ∀ o, o + 8 ≤ 120 →
      word st3.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S2.mem 0 o 8).eval EA :=
    fun o ho => hm3.word hwfA (r := 0) (sz := 120) (by rw [ar]; rfl) rfl ho
  have hfA : SameOutside st2.data.dmem st3.data.dmem (InRange (B m + BitVec.ofNat 64 8) 24) :=
    hm3.sameOutside_range hwfA aww (r := 0) (sz := 120) (lo := 8) (hi := 32) rfl (by unfold NoWrap; omega)
      (by decide)
  refine ⟨hpc3, by omega, (hm3.regs .r12 _ a12).trans (by rw [Nat.mul_zero, add_ofNat_zero]; rfl),
    (hm3.regs .r13 _ a13).trans rfl,
    (reg_all hm3 akp (q := .r15) (by simp)).trans (h152.trans (by rw [Nat.mul_zero, add_ofNat_zero])),
    (reg_all hm3 akp (q := .rbp) (by simp)).trans hbp2, (reg_all hm3 akp (q := .r14) (by simp)).trans h142,
    (reg_all hm3 akp (q := .rbx) (by simp)).trans hbx2, (hm3.regs .rsp _ asp).trans (eval_ptr rfl 8),
    hcf2.walk hm3 hwfA aww (r := 0) (sz := 120) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne,
    by rw [hW3 8 (by decide), aw8]; exact hbp2, by rw [hW3 16 (by decide), aw16]; rfl, hF.1,
    fun i hi => ⟨hF.2.1 i hi, not_inRange_of_apart hF.2.2.2 hF.1 base_nw hi⟩, hF.2.2.1.of_kept hk3,
    fun i _ hi => absurd hi (Nat.not_lt_zero _), (hfr.trans hfA).mono fun a h => ?_⟩
  rcases h with (h | h | h) | h
  · exact .inr (.inr (fresh_none hF h))
  · exact .inr (.inl h)
  · exact .inl (inW hpre h)
  · exact .inl (inF hpre h (by decide) (by decide))

/-- **`S`'s entry**: the empty `Vec` returned, or the loop's first head. -/
theorem entryS {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {q : BitVec 64} {cs : List C} (hs : SOk m q cs) (htag : TagAt m.dmem (pOf m) 4)
    (hq : word m.dmem (pOf m + 8#64) = q) (hl : word m.dmem (pOf m + 16#64) = BitVec.ofNat 64 cs.length) :
    Eventually (stepX) (fun st => (cs = [] ∧ RetC m (.sum []) st) ∨ ∃ pb, Head k m q cs pb 0 st)
      ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := (Host.addrOf (k + 54)).toBitVec)
  have hm : Match (EE m (Host.addrOf (k + 54)).toBitVec) (SE 4 ".LCoord_83ad8409_5") m :=
    ee_match hpre (t := 4) (by decide) htag
  ok_split wE4_ok with s0sp s0cs s0tag s0ww s0r s08 s016 s024 hdi1 hsi1 hbx1 hbp1 h141 h151 hsp1 hpu1 hww1 hr1
  have hlt := hs.lt
  have hl16 : (EE m (Host.addrOf (k + 54)).toBitVec).load 1 16 8 = BitVec.ofNat 64 cs.length :=
    (ld1 hpre (by decide)).trans hl
  walk_leaves hp wE4 hwf rfl hm [hl16, shl5, BitVec.and_self, Bool.or_eq_false_iff]
  · have h0 : cs.length = 0 := by leaf_nat hc [hl16, shl5, BitVec.and_self, Bool.or_eq_false_iff]
    refine .done _ (.inl ⟨List.eq_nil_of_length_eq_zero h0, ?_⟩)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exitE hpre hm' (by decide) (by decide) s0sp s0cs s0tag s0ww s0r hpc'
    refine ⟨h1, h2, .sum (q := BitVec.ofNat 64 8) h5 h6 ((outW hpre hm' s0r (by decide)).trans (by rw [s016]; rfl))
      ((outW hpre hm' s0r (by decide)).trans (by rw [s024]; rfl)) (by decide) (by unfold NoWrap; decide)
      (fun i hi => absurd hi (by simp)) (fun i hi => absurd hi (by simp)), h3, h4⟩
  · have hn : cs.length ≠ 0 := by leaf_nat hc [hl16, shl5, BitVec.and_self, Bool.or_eq_false_iff]
    exact Eventually.mono (allocStep hp hra hpre hs hq hl hn hm' hpc') fun _ h => .inr h

end

end X86.Pilot.Coord
