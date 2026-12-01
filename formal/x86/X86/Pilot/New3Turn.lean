module

public import X86.Pilot.New3Set

/-!
# `BitFold::new`: a turn of the inner loop

Entry `v` of the table: the weight of `v`'s lowest set bit (at `weights + 128 t + 16 tz(v)`) XOR entry `v & (v - 1)`,
then the next turn, or `memcpy`'s call after entry 255.
-/

namespace X86.Pilot.New3

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.New3Model X86.Pilot.New3Walks
open X86.Code.F.New_308451b4

@[expose] public section

theorem eqC (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h, this]

/-- The inner loop's test, at entry `u + 1`. -/
theorem c255_iff [Labels] {E : Env} {b : Bool} {u : Nat} (hu : u < 255) (hax : E.regs .rax = BitVec.ofNat 64 u)
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 255))).eval E = b) :
    b = true ↔ u + 1 ≠ 255 := by
  simp only [SBool.eval, Sym.eval, hax, eqC, BinOp.apply, low_W64, ext_W64] at h
  rw [← h]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem off32 (x : BitVec 64) (j : Nat) :
    x + BitVec.ofNat 64 8 + BitVec.ofNat 64 j = x + BitVec.ofNat 64 (40 + j) + BitVec.ofInt 64 (-32) := by
  have e1 : BitVec.ofNat 64 (40 + j) = BitVec.ofNat 64 8 + BitVec.ofNat 64 j + BitVec.ofNat 64 32 := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, show 8 + j + 32 = 40 + j by omega]
  have e2 : BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32) = BitVec.ofNat 64 0 := rfl
  rw [e1, BitVec.add_assoc x (BitVec.ofNat 64 8 + BitVec.ofNat 64 j + BitVec.ofNat 64 32),
    BitVec.add_assoc (BitVec.ofNat 64 8 + BitVec.ofNat 64 j) (BitVec.ofNat 64 32), e2, BitVec.add_zero,
    BitVec.add_assoc]

/-- A frame of two ranges, from a walk's writes in two regions from their bases. -/
theorem so_two [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    {r1 r2 h1 h2 : Nat}
    (hw : writesWithin S [(r1, 0, h1), (r2, 0, h2)] = true) {b1 b2 : BitVec 64} {s1 s2 : Nat}
    (hb1 : env.regions[r1]? = some (b1, s1)) (hb2 : env.regions[r2]? = some (b2, s2)) (hn1 : NoWrap b1 h1)
    (hn2 : NoWrap b2 h2) : SameOutside env.mem0 d.dmem (fun q => InRange b1 h1 q ∨ InRange b2 h2 q) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨pr, hpr, b, sz, hb, hlo, hhi⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · rw [hb1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inl ((inRange_iff hn1).mpr ⟨by simpa using hlo, hhi⟩)
    · rw [hb2] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact .inr ((inRange_iff hn2).mpr ⟨by simpa using hlo, hhi⟩)

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A weight's limb as at the entry, through a frame within `Fr`. -/
theorem wt_of {m : MachineData} (hpre : Pre m) {t b l : Nat} (ht : t < cOf m) (hb : b < 8) (hl : l < 2)
    {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) :
    word d (sOf m + BitVec.ofNat 64 (128 * t + 16 * b + 8 * l)) = wt m t l b :=
  hf.word fun j hj => by
    obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
    obtain ⟨hn8, -⟩ := hpre.c
    have sN := hpre.sNw
    have sW := hpre.sW
    have sG := hpre.sG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at sN b0
    unfold Apart at sW sG
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (sOf m + BitVec.ofNat 64 (128 * t + 16 * b + 8 * l + j)).toNat =
        (sOf m).toNat + (128 * t + 16 * b + 8 * l + j) := toNat_add_ofNat _ _ (by omega)
    rintro (h | h | h)
    · have := hpre.sMap (128 * t + 16 * b + 8 * l + j) (by omega)
      rw [h] at this
      exact absurd this (by decide)
    · rw [inRange_iff b0, e] at h
      omega
    · rw [inRange_iff (hpre.stk.wNw.mono (by omega)), e] at h
      omega

/-- **A turn**: entry `v` built; then the next turn, or `memcpy`'s call after entry 255. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {p : BitVec 64} {v : Nat}
    {st : MachineState} (hI : In k m t p v st) :
    Eventually (stepX) (fun s => In k m t p (v + 1) s ∨ AtCpy k m t p s) st := by
  have hc := hI.core
  have hk := hc.cf.kept
  have hlt := hc.lt
  have hv1 := hI.v1
  have hv2 := hI.v255
  obtain ⟨hW, hB, hs0, hr8⟩ := hpre.nat
  obtain ⟨hFm, hFn, hFg⟩ := hpre.frame
  have hFn' := hFn
  unfold NoWrap at hFn'
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  obtain ⟨hn8, hc63⟩ := hpre.c
  obtain ⟨hidx, htz8⟩ := idx_tz (v - 1) (by omega)
  have hand := idx_and (v - 1) (by omega)
  have hv : v - 1 + 1 = v := by omega
  rw [hv] at hidx htz8 hand
  have hi : v &&& (v - 1) < v := by have := and_lt (v - 1); rwa [hv] at this
  -- The regions: the frame's first 40 bytes, the weight, the entry read, the entry written.
  have sN := hpre.sNw
  have sW := hpre.sW
  unfold NoWrap at sN
  unfold Apart at sW
  have hA1 : (sOf m + BitVec.ofNat 64 (128 * t + 16 * tzv v)).toNat = (sOf m).toNat + (128 * t + 16 * tzv v) :=
    toNat_add_ofNat _ _ (by omega)
  have hA2 : (B m + BitVec.ofNat 64 (40 + 16 * (v &&& (v - 1)))).toNat = (B m).toNat + (40 + 16 * (v &&& (v - 1))) :=
    hpre.at (by omega)
  have hA3 : (B m + BitVec.ofNat 64 (40 + 16 * v)).toNat = (B m).toNat + (40 + 16 * v) := hpre.at (by omega)
  have hm1 : Mapped st.data.dmem (sOf m + BitVec.ofNat 64 (128 * t + 16 * tzv v)) 16 :=
    (hpre.sMap.shift (by omega)).of_kept hk
  have hn1 : NoWrap (sOf m + BitVec.ofNat 64 (128 * t + 16 * tzv v)) 16 := by unfold NoWrap; omega
  have hm2 : Mapped st.data.dmem (B m + BitVec.ofNat 64 (40 + 16 * (v &&& (v - 1)))) 16 :=
    (hFm.shift (by omega)).of_kept hk
  have hn2 : NoWrap (B m + BitVec.ofNat 64 (40 + 16 * (v &&& (v - 1)))) 16 := hFn.shift (by omega) (by decide)
  have hm3 : Mapped st.data.dmem (B m + BitVec.ofNat 64 (40 + 16 * v)) 16 := (hFm.shift (by omega)).of_kept hk
  have hn3 : NoWrap (B m + BitVec.ofNat 64 (40 + 16 * v)) 16 := hFn.shift (by omega) (by decide)
  have hRm : Mapped st.data.dmem (B m) 40 := (hFm.mono (by decide)).of_kept hk
  let E := Env.ofMachine st.data [(B m, 40), (sOf m + BitVec.ofNat 64 (128 * t + 16 * tzv v), 16),
    (B m + BitVec.ofNat 64 (40 + 16 * (v &&& (v - 1))), 16), (B m + BitVec.ofNat 64 (40 + 16 * v), 16)] (fun _ => 0)
    (Host.addrOf (k + 81)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hRm, hFn.mono (by decide)⟩, ⟨hm1, hn1⟩, ⟨hm2, hn2⟩, ⟨hm3, hn3⟩]
      [hA1, hA2, hA3, sW, hW, hB, hs0, hi, htz8, hlt, hn8, hv2, sN]
  have hm : Match E S57 st.data := by
    have h0 : Match E (init [40, 16, 16, 16] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · show BinOp.apply .add .W64 (reg st.data .rbx) (BinOp.apply .shl .W32 (UnOp.apply .tzcnt .W64
        (BinOp.apply .add .W64 (reg st.data .rax) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 4)) = E.base 1 +
        BitVec.ofInt 64 0
      rw [Env.base_eq (b := sOf m + BitVec.ofNat 64 (128 * t + 16 * tzv v)) (n := 16) rfl, hI.rbx, hI.rax, hidx,
        show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.ptr 0 8).eval E) (BinOp.apply .shl .W64 (BinOp.apply .and .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (reg st.data .rax)
        (reg st.data .r13))) (BinOp.apply .add .W64 (reg st.data .rax) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 4)) =
        E.base 2 + BitVec.ofInt 64 (-32)
      have hp8 : (Sym.ptr 0 8).eval E = B m + BitVec.ofNat 64 8 := eval_ptr rfl 8
      rw [Env.base_eq (b := B m + BitVec.ofNat 64 (40 + 16 * (v &&& (v - 1)))) (n := 16) rfl, hI.rax, hI.rg.r13,
        hand, hp8]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact off32 _ _
    · show reg st.data .rcx = E.base 3 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := B m + BitVec.ofNat 64 (40 + 16 * v)) (n := 16) rfl, hI.rcx,
        show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
      exact (BitVec.add_zero _).symm
  ok_split w57_ok with hsp0 hax0 hcx0 hkp0 hq0 hq8 hww0 hr0 hsp1 hdi1 hsi1 hdx1 hkp1 hq0' hq8' hww1 hr1
  -- The new limbs.
  have hwl : ∀ l < 2, E.load 1 (8 * l) 8 = wt m t l (tzv v) := fun l hl => by
    rw [load_eq (r := 1) rfl hm1 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact wt_of hpre hlt htz8 hl hc.fr
  have htl : ∀ l < 2, E.load 2 (8 * l) 8 = tbl m t l (v &&& (v - 1)) := fun l hl => by
    rw [load_eq (r := 2) rfl hm2 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hI.tb _ hi l hl
  have hnew : ∀ l < 2, wt m t l (tzv v) ^^^ tbl m t l (v &&& (v - 1)) = tbl m t l v := fun l hl => by
    unfold tbl
    conv => rhs; rw [← hv, sums_succ, hv]
    exact BitVec.xor_comm _ _
  have hx0 : x0.eval E = tbl m t 0 v := by
    show BinOp.apply .xor .W64 (E.load 1 0 8) (E.load 2 0 8) = _
    rw [← hnew 0 (by decide), ← hwl 0 (by decide), ← htl 0 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hx8 : x8.eval E = tbl m t 1 v := by
    show BinOp.apply .xor .W64 (E.load 1 8 8) (E.load 2 8 8) = _
    rw [← hnew 1 (by decide), ← hwl 1 (by decide), ← htl 1 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
  -- The table after a store of entry `v`, through a frame that misses its other entries.
  have htb : ∀ {d : MachineData} {Y : BitVec 64 → Prop},
      SameOutside st.data.dmem d.dmem (fun q => Y q ∨ InRange (B m + BitVec.ofNat 64 (40 + 16 * v)) 16 q) →
      (∀ q, Y q → q.toNat < (B m).toNat + 8) →
      word d.dmem (B m + BitVec.ofNat 64 (40 + 16 * v)) = tbl m t 0 v →
      word d.dmem (B m + BitVec.ofNat 64 (40 + 16 * v + 8)) = tbl m t 1 v →
      ∀ u < v + 1, ∀ l < 2, word d.dmem (B m + BitVec.ofNat 64 (40 + 16 * u + 8 * l)) = tbl m t l u :=
    fun hf hY h0 h8 u hu l hl => by
      rcases Nat.lt_or_ge u v with h | h
      · rw [← hI.tb u h l hl]
        refine hf.word fun j hj hx => ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have e := hpre.at (o := 40 + 16 * u + 8 * l + j) (by omega)
        rcases hx with hx | hx
        · have := hY _ hx; omega_only [this, e]
        · rw [inRange_iff hn3, hA3, e] at hx; omega_only [hx, h, hl, hj]
      · obtain rfl : u = v := by omega
        rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
        · rw [show 40 + 16 * u + 8 * 0 = 40 + 16 * u by omega]; exact h0
        · rw [show 40 + 16 * u + 8 * 1 = 40 + 16 * u + 8 by omega]; exact h8
  have hZ3 : ∀ q, InRange (B m + BitVec.ofNat 64 (40 + 16 * v)) 16 q → Z m q := fun q hq => .inr (by
    rw [inRange_iff hn3, hA3] at hq
    rw [inRange_iff (by rw [hpre.at (by decide)]; omega_only [hFn']), hpre.at (by decide)]
    omega_only [hq, hv2])
  have hrcx : E.regs .rcx = B m + BitVec.ofNat 64 (40 + 16 * v) := hI.rcx
  refine walk_then hp w57 hwf (by walk_ret) hI.pc hm ⟨fun st1 ⟨hm1', hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1', hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · -- The next turn.
    have hne : v - 1 + 1 ≠ 255 := (c255_iff (by omega) hI.rax hc1.1).mp rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 (40 + 16 * v)) 16) := by
      have h := hm1'.sameOutside_range hwf hww0 (r := 3) (sz := 16) (lo := 0) (hi := 16) rfl hn3 (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1'.kept hwf
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
      hm1'.regs q _ (keeps_reg hkp0 hq)
    refine ⟨hpc1, hc.keep hpre hf1 (fun q hq => .inl (hZ3 q hq)) hm1'.df hk1,
      ⟨(hr .r12 (by simp)).trans hI.rg.r12, (hr .r13 (by simp)).trans hI.rg.r13, (hr .r14 (by simp)).trans hI.rg.r14,
        (hr .r15 (by simp)).trans hI.rg.r15, (hr .rbp (by simp)).trans hI.rg.rbp⟩, (hr .rbx (by simp)).trans hI.rbx,
      (hm1'.regs .rsp _ hsp0).trans (eval_ptr rfl 8), by omega, by omega, ?_, ?_, ?_⟩
    · rw [show reg st1.data .rax = _ from hm1'.regs .rax _ hax0]
      show BinOp.apply .add .W64 (reg st.data .rax) (BitVec.ofNat 64 1) = _
      rw [hI.rax]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
      congr 1 <;> omega
    · rw [show reg st1.data .rcx = _ from hm1'.regs .rcx _ hcx0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rcx) = _
      rw [hrcx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2 <;> omega
    · refine htb (Y := fun _ => False) (hf1.mono fun q hq => .inr hq) (fun _ h => h.elim) ?_ ?_
      · have h := hm1'.word hwf (r := 3) (sz := 16) (by rw [hr0]; rfl) rfl (o := 0) (by decide)
        rw [BitVec.add_zero, hq0] at h
        exact h.trans hx0
      · have h := hm1'.word hwf (r := 3) (sz := 16) (by rw [hr0]; rfl) rfl (o := 8) (by decide)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hq8] at h
        exact h.trans hx8
  · -- Entry 255 built: `memcpy`'s call.
    have h255 : v = 255 := by
      have h := c255_iff (by omega) hI.rax hc1.1
      simp only [Bool.false_eq_true, false_iff, Classical.not_not] at h
      omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (fun q => InRange (B m) 8 q ∨ InRange (B m + BitVec.ofNat 64 (40 + 16 * v)) 16 q) :=
      so_two hm1' hwf hww1 (b1 := B m) (s1 := 40) (b2 := B m + BitVec.ofNat 64 (40 + 16 * v)) (s2 := 16) rfl rfl
        (hFn.mono (by decide)) hn3
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1'.kept hwf
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q := fun q hq =>
      hm1'.regs q _ (keeps_reg hkp1 hq)
    have hZ0 : ∀ q, InRange (B m) 8 q → Z m q := fun q hq => .inl (by
      rw [inRange_iff (hFn.mono (by decide))] at hq
      rw [inRange_iff (by omega_only [w0])]
      omega_only [hq, hW, hB, hs0])
    refine ⟨hpc1.1, hpc1.2, hc.keep hpre hf1 (fun q hq => .inl (hq.elim (hZ0 q) (hZ3 q))) hm1'.df hk1,
      ⟨(hr .r12 (by simp)).trans hI.rg.r12, (hr .r13 (by simp)).trans hI.rg.r13, (hr .r14 (by simp)).trans hI.rg.r14,
        (hr .r15 (by simp)).trans hI.rg.r15, (hr .rbp (by simp)).trans hI.rg.rbp⟩,
      (hm1'.regs .rsp _ hsp1).trans (ptr0 rfl), ?_, (hm1'.regs .rsi _ hsi1).trans hI.rg.r12, hm1'.regs .rdx _ hdx1, ?_⟩
    · rw [show reg st1.data .rdi = _ from hm1'.regs .rdi _ hdi1]
      show BinOp.apply .add .W64 (reg st.data .r15) (BinOp.apply .shl .W64 (reg st.data .r14) (BitVec.ofNat 64 12)) = _
      rw [hI.rg.r15, hI.rg.r14, shlN (by decide) (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      omega
    · subst h255
      refine htb (Y := InRange (B m) 8) (hf1.mono fun q hq => hq) (fun q hq => ?_) ?_ ?_
      · rw [inRange_iff (hFn.mono (by decide))] at hq; omega
      · have h := hm1'.word hwf (r := 3) (sz := 16) (by rw [hr1]; rfl) rfl (o := 0) (by decide)
        rw [BitVec.add_zero, hq0'] at h
        exact h.trans hx0
      · have h := hm1'.word hwf (r := 3) (sz := 16) (by rw [hr1]; rfl) rfl (o := 8) (by decide)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hq8'] at h
        exact h.trans hx8

end

end

end X86.Pilot.New3
