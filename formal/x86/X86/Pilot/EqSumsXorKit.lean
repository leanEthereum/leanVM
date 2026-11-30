module

public import X86.Pilot.EqSumsS180

/-!
# `multilinear::eq_sums`: the XOR loop's kit

`xor_fr`: the XOR walk writes slot `u` of the sums and below `B + 16`. `xor_keep`: what `Lp` keeps through it;
`xor_sum`: the sums after it. `Ch`: a change confined to a block `p`, `Lw` and the registry (`free(p)`), and
`Bk.keepC`, `Tabs.keepC`, `Ab.keepC`, `Slots.keepC`, `Sb.keepC` through it. `endS`, `endP`: the loop's two end tests.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.NC39Model (xv)

@[expose] public section

theorem xorApp (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = (a ^^^ c) ++ (b ^^^ d) := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_append]
  split <;> rfl

theorem xorW (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- `p + 16 u + 16` is `p + 16 c` iff `u + 1 = c`. -/
theorem end16 {p : BitVec 64} {u c : Nat} (hu : u < c) (hc : c < 2 ^ 60) :
    p + n64 (16 * (u + 1)) = p + n64 (16 * c) ↔ u + 1 = c := by
  unfold n64
  rw [BitVec.add_right_inj]
  constructor
  · intro h
    have h1 : 16 * (u + 1) < 2 ^ 64 := by omega_only [hu, hc]
    have h2 : 16 * c < 2 ^ 64 := by omega_only [hc]
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    omega_only [this]
  · intro h
    rw [h]

/-- The sums' end test. -/
theorem endS {p : BitVec 64} {u c : Nat} (hu : u < c) (hc : c < 2 ^ 60) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (n64 (16 * u)) p))
      (p + n64 (16 * c)) = true ↔ u + 1 = c := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq]
  rw [show BitVec.ofNat 64 16 + (n64 (16 * u) + p) = p + n64 (16 * (u + 1)) by
    unfold n64
    rw [Nat.mul_succ, BitVec.ofNat_add]
    ac_rfl]
  exact end16 hu hc

/-- The vector's end test. -/
theorem endP {p : BitVec 64} {u c : Nat} (hu : u < c) (hc : c < 2 ^ 60) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 p (n64 (16 * u))))
      (p + n64 (16 * c)) = true ↔ u + 1 = c := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq]
  rw [show BitVec.ofNat 64 16 + (p + n64 (16 * u)) = p + n64 (16 * (u + 1)) by
    unfold n64
    rw [Nat.mul_succ, BitVec.ofNat_add]
    ac_rfl]
  exact end16 hu hc

theorem sumAt_ne {m : MachineData} {b u t : Nat} (h : t ≠ u) : sumAt m b (u + 1) t = sumAt m b u t := by
  by_cases h1 : t < u
  · simp [sumAt, h1, Nat.lt_succ_of_lt h1]
  · have h2 : ¬t < u + 1 := by omega
    simp [sumAt, h1, h2]

theorem sumAt_eq {m : MachineData} {b u : Nat} :
    sumAt m b (u + 1) u = sumAt m b u u ^^^ (insE m).slotV b u := by
  simp [sumAt, xv]

section
variable [AllocModel]

/-- A change confined to a block `p`, `Lw` and the registry, keeping data memory outside `p` and the registry's
entries other than `p`'s. -/
structure Ch (D : Nat) (m : MachineData) (d d' : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  fr : SameOutside d d' (fun q => InRange p n q ∨ Lw D m q ∨ InRange base size q)
  so : ∀ q, ¬InRange p n q → (d.get? q).isSome → (d'.get? q).isSome
  lv : ∀ q, q ≠ p → live d' q = live d q

/-- A block's bytes outside a range apart from it, `Lw` and the registry. -/
theorem Bk.notAp {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} {q p : BitVec 64} {k n : Nat}
    (hq : Bk m d q k) (hap : Apart q k p n) (hpN : NoWrap p n) :
    ∀ i < k, ¬(InRange p n (q + BitVec.ofNat 64 i) ∨ Lw D m (q + BitVec.ofNat 64 i) ∨
      InRange base size (q + BitVec.ofNat 64 i)) := fun i hi h => by
  rcases h with h | h
  · exact not_inRange_of_apart hap hq.fresh.1 hpN hi h
  · exact hq.notCh hs hi (h.elim .inl (.inr ∘ .inl))

/-- A block's bytes outside a range apart from it and `Lw`. -/
theorem Bk.notSL {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} {q p : BitVec 64} {k n : Nat}
    (hq : Bk m d q k) (hap : Apart q k p n) (hpN : NoWrap p n) :
    ∀ i < k, ¬(InRange p n (q + BitVec.ofNat 64 i) ∨ Lw D m (q + BitVec.ofNat 64 i)) := fun i hi h =>
  hq.notAp hs hap hpN i hi (h.elim .inl (.inr ∘ .inl))

theorem Bk.keepC {D : Nat} {m : MachineData} {d d' : DataMem} {q p : BitVec 64} {k n : Nat} (hq : Bk m d q k)
    (hk : 0 < k) (hn : 0 < n) (hap : Apart q k p n) (hpN : NoWrap p n) (hc : Ch D m d d' p n) : Bk m d' q k := by
  have hne : q ≠ p := fun e => by
    subst e
    unfold Apart at hap
    omega
  exact ⟨hq.ne, hq.al, ⟨hq.fresh.1, hq.fresh.2.1, fun i hi => hc.so _ (not_inRange_of_apart hap hq.fresh.1 hpN hi)
    (hq.fresh.2.2.1 i hi), hq.fresh.2.2.2⟩, (hc.lv q hne).trans hq.lv⟩

theorem Tabs.keepC {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d d' : DataMem} {lo hi p : BitVec 64} {n : Nat}
    (ht : Tabs m d lo hi) (hn : 0 < n) (hpN : NoWrap p n) (hl : Apart lo (16 * 2 ^ lb m) p n)
    (hh : Apart hi (16 * 2 ^ nh m) p n) (hc : Ch D m d d' p n) : Tabs m d' lo hi := by
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  exact ⟨ht.lB.keepC (hpos _) hn hl hpN hc, ht.hB.keepC (hpos _) hn hh hpN hc, ht.lh,
    tbl_keep hc.fr (ht.lB.notAp hs hl hpN) ht.lT, tbl_keep hc.fr (ht.hB.notAp hs hh hpN) ht.hT⟩

theorem Ab.keepC {D : Nat} {m : MachineData} {d d' : DataMem} {lo hi a p : BitVec 64} {n : Nat}
    (h : Ab m d lo hi a) (hn : 0 < n) (hpN : NoWrap p n) (hap : Apart a (24 * bk m) p n) (hc : Ch D m d d' p n) :
    Ab m d' lo hi a :=
  ⟨h.blk.keepC (by have := bk_pos m; omega) hn hap hpN hc, h.apLo, h.apHi⟩

theorem Slots.keepC {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d d' : DataMem} {lo hi a p : BitVec 64}
    {ps : Nat → BitVec 64} {b0 b1 n : Nat} (h : Slots m d lo hi a ps b0) (hb : b0 ≤ b1) (hn : 0 < n)
    (hpN : NoWrap p n) (hc0 : 0 < cN m) (hab : Bk m d a (24 * bk m)) (hA : Apart a (24 * bk m) p n)
    (hS : ∀ b, b1 ≤ b → b < bk m → Apart (ps b) (16 * cN m) p n) (hc : Ch D m d d' p n) :
    Slots m d' lo hi a ps b1 := by
  have hw : ∀ b o, b < bk m → o + 8 ≤ 24 → word d' (sa a b + n64 o) = word d (sa a b + n64 o) := fun b o hb ho => by
    unfold sa n64
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_keep hc.fr (hab.notAp hs hA hpN) (by omega)
  refine ⟨fun b hb => ?_, fun b hb => (hw b 8 hb (by decide)).trans (h.ptr b hb),
    fun b hb => (hw b 16 hb (by decide)).trans (h.len b hb),
    fun b h1 h2 => (h.blk b (Nat.le_trans hb h1) h2).keepC (by omega) hn (hS b h1 h2) hpN hc,
    fun b h1 h2 t ht => (w128_keep hc.fr ((h.blk b (Nat.le_trans hb h1) h2).notAp hs (hS b h1 h2) hpN)
      (by omega)).trans (h.val b (Nat.le_trans hb h1) h2 t ht),
    fun b1' b2 h1 h12 h2 => h.ap b1' b2 (Nat.le_trans hb h1) h12 h2,
    fun b h1 h2 => h.apLo b (Nat.le_trans hb h1) h2, fun b h1 h2 => h.apHi b (Nat.le_trans hb h1) h2,
    fun b h1 h2 => h.apA b (Nat.le_trans hb h1) h2⟩
  have := hw b 0 hb (by decide)
  rw [n64, add0] at this
  exact this.trans (h.cap b hb)

theorem Sb.keepC {D : Nat} {m : MachineData} {d d' : DataMem} {lo hi a s p : BitVec 64} {ps : Nat → BitVec 64}
    {b0 b1 n : Nat} (h : Sb m d lo hi a s ps b0) (hb : b0 ≤ b1) (hn : 0 < n) (hpN : NoWrap p n) (hc0 : 0 < cN m)
    (hap : Apart s (16 * cN m) p n) (hc : Ch D m d d' p n) : Sb m d' lo hi a s ps b1 :=
  ⟨h.blk.keepC (by omega) hn hap hpN hc, h.apLo, h.apHi, h.apA, fun b h1 h2 => h.apS b (Nat.le_trans hb h1) h2⟩

/-- A change within a block and `Lw` keeps the registry. -/
theorem live_sl {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d d' : DataMem} {s : BitVec 64} {n : Nat}
    (hb : Bk m d s n) (hf : SameOutside d d' (fun q => InRange s n q ∨ Lw D m q)) : ∀ q, live d' q = live d q :=
  live_eq hf fun i hi h => by
    rcases h with h | h
    · exact not_inRange_of_apart hb.fresh.2.2.2.symm base_nw hb.fresh.1 hi h
    · have w0 := hs.wNw
      have bg := base_nw (self := ‹AllocModel›)
      have gw := hs.wG
      unfold NoWrap at w0 bg
      unfold Apart at gw
      unfold Lw at h
      rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [bg, hi])] at h
      omega_only [h, gw, hi]

/-- **The XOR walk's writes**: below `B + 16` and slot `u` of the sums. -/
theorem xor_fr [Labels] {D : Nat} {m d : MachineData} {r1 s : BitVec 64} {u : Nat} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Stk (fr D) m)
    (hm : Match (Env.ofMachine d [(B m, 336), (r1, 16), (s + n64 (16 * u), 16)] vars ret) S st.data)
    (hwf : (Env.ofMachine d [(B m, 336), (r1, 16), (s + n64 (16 * u), 16)] vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : lim.all (fun p => p == (0, 8, 16) || p == (2, 0, 16)) = true) (hsN : NoWrap (s + n64 (16 * u)) 16) :
    SameOutside d.dmem st.data.dmem (fun q => InRange (s + n64 (16 * u)) 16 q ∨ Lw D m q) := by
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  have w0 := hs.wNw
  unfold NoWrap at w0
  refine (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hb', h1, h2⟩ => ?_
  have hp' := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, beq_iff_eq] at hp'
  rcases hp' with rfl | rfl
  · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine .inr ?_
    unfold Lw
    rw [inRange_iff (by omega_only [w0])]
    omega_only [h1, h2, hW, hB, hsp, fr_eq D]
  · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine .inl ?_
    rw [inRange_iff hsN]
    omega_only [h1, h2]

omit [AllocModel] in
/-- Slot `u`'s bytes lie in the sums' block. -/
theorem slot_in {s : BitVec 64} {u c : Nat} (hu : u < c) (hsN : NoWrap s (16 * c)) {q : BitVec 64}
    (h : InRange (s + n64 (16 * u)) 16 q) : InRange s (16 * c) q := by
  unfold NoWrap at hsN
  have e1 : (s + n64 (16 * u)).toNat = s.toNat + 16 * u := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e1]; omega), e1] at h
  rw [inRange_iff hsN]
  omega

section
variable [XHost]

/-- **What the combine loop keeps through the XOR walk.** -/
theorem xor_keep {D : Nat} {m : MachineData} (hpre : Pre D m) {lo hi a s : BitVec 64} {ps : Nat → BitVec 64}
    {b : Nat} {d d' : MachineData} (hL : Lp D m lo hi a s ps b d)
    (hf : SameOutside d.dmem d'.dmem (fun q => InRange s (16 * cN m) q ∨ Lw D m q)) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) :
    Fm D m d' ∧ WordsAt d'.dmem (B m) (L88 m lo hi a ++ L134 m a) ∧ Tabs m d'.dmem lo hi ∧ Ab m d'.dmem lo hi a ∧
      Slots m d'.dmem lo hi a ps b ∧ Sb m d'.dmem lo hi a s ps b ∧ ∀ q, live d'.dmem q = live d.dmem q := by
  have hs := hpre.stk
  have hc0 := hpre.c0
  have hS := hL.sb.blk
  have hsN := hS.fresh.1
  have hl := live_sl hs hS hf
  have hn : 0 < 16 * cN m := by omega
  have hf3 : SameOutside d.dmem d'.dmem (fun q => InRange s (16 * cN m) q ∨ Lw D m q ∨ InRange base size q) :=
    hf.mono fun q h => h.elim .inl (.inr ∘ .inl)
  refine ⟨fm_call hs hL.fm (fun j hj => hS.none hj) hn hf3 (fun q hq => hk q (hL.fm.cf.kept q hq)) hdf
    (fun q _ _ => hl q),
    frame_keep3 hs hL.fm.cf.kept hf3 (by simp [L88, L0, L28, L66, Lcl, L134])
      (fresh_offL hS.fresh (frameM hs (Kept.refl _)).1 (by simp [L88, L0, L28, L66, Lcl, L134])) hL.w,
    hL.tabs.keepX hf hk (fun q _ => hl q) (hL.tabs.lB.notSL hs hL.sb.apLo.symm hsN)
      (hL.tabs.hB.notSL hs hL.sb.apHi.symm hsN),
    hL.ab.keepX hk (fun q _ => hl q),
    hL.slots.keepX hf hk (fun q _ => hl q) (hL.ab.blk.notSL hs hL.sb.apA.symm hsN)
      (fun b' h1 h2 => (hL.slots.blk b' h1 h2).notSL hs (hL.sb.apS b' h1 h2).symm hsN) hc0,
    hL.sb.keepX hk (fun q _ => hl q) hc0, hl⟩

/-- **The sums after the XOR walk**: slot `u` XORed with block `b`'s, the others kept. -/
theorem xor_sum {D k : Nat} {m : MachineData} (hpre : Pre D m) {lo hi a s : BitVec 64} {ps : Nat → BitVec 64}
    {b u : Nat} {st : MachineState} (hH : H162 D k m lo hi a s ps b u st) {d' : DataMem}
    (hf : SameOutside st.data.dmem d' (fun q => InRange (s + n64 (16 * u)) 16 q ∨ Lw D m q))
    (hlo : word d' (s + n64 (16 * u)) =
      word st.data.dmem (s + n64 (16 * u)) ^^^ word st.data.dmem (ps b + n64 (16 * u)))
    (hhi : word d' (s + n64 (16 * u) + BitVec.ofNat 64 8) = word st.data.dmem (s + n64 (16 * u) + BitVec.ofNat 64 8)
      ^^^ word st.data.dmem (ps b + n64 (16 * u) + BitVec.ofNat 64 8)) :
    ∀ t < cN m, word128 d' (s + n64 (16 * t)) = sumAt m b (u + 1) t := by
  have hs := hpre.stk
  have hL := hH.lp
  have hu := hH.ul
  have hS := hL.sb.blk
  have hsN := hS.fresh.1
  unfold NoWrap at hsN
  intro t ht
  by_cases htu : t = u
  · subst htu
    unfold word128
    rw [hlo, hhi, ← xorApp]
    have e1 := hH.sum t ht
    have e2 := hL.slots.val b (Nat.le_refl b) hL.lt t ht
    unfold word128 at e1 e2
    rw [e1, e2, sumAt_eq]
  · rw [sumAt_ne htu, ← hH.sum t ht]
    have hx : ∀ i < 16, ¬(InRange (s + n64 (16 * u)) 16 (s + n64 (16 * t) + BitVec.ofNat 64 i) ∨
        Lw D m (s + n64 (16 * t) + BitVec.ofNat 64 i)) := fun i hi h => by
      unfold n64 at h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rcases h with h | h
      · have e1 : (s + BitVec.ofNat 64 (16 * u)).toNat = s.toNat + 16 * u := toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (by rw [e1]; omega), e1, toNat_add_ofNat _ _ (by omega)] at h
        omega
      · exact hS.notCh hs (i := 16 * t + i) (by omega) (.inl h)
    have := w128_keep (o := 0) (n := 16) (a := s + n64 (16 * t)) hf hx (by decide)
    rwa [add0] at this

end

end

end

end X86.Pilot.EqSums
