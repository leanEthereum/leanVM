module

public import X86.Pilot.BumpTail

/-!
# `Mem::bump_access_counts`: a leaf of `w18` on the decoded `Mem`

`post18`: a leaf of `w18` (its writes `wrOk`) leaves turn `i + 1`'s memory facts (`Mem19`): the count and `counts`
bumped as `bstep` (`count_write`), output slot `i` the old count, the frame's words kept.
-/

namespace X86.Pilot.Bump

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put X86.Pilot.ExecScalarsMemSpec
  X86.Pilot.ExecScalarsCuts X86.Code.F.Bump_access_counts_e4dfe3e1

@[expose] public section

theorem trunc_toNat (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

theorem inc_val (x : BitVec 64) :
    (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 x (BitVec.ofNat 64 1))).toNat = (x.toNat + 1) % 2 ^ 32 := by
  rw [trunc_toNat]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem max_val (a b : BitVec 64) (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (UnOp.apply .trunc .W32
      (if (!(CmpOp.apply .ult .W32 a b) && !(CmpOp.apply .eq .W32 a b)) = true then a else b)).toNat =
      max a.toNat b.toNat := by
  have e1 : (low .W32 a).toNat = a.toNat := by rw [toNat_low]; exact Nat.mod_eq_of_lt ha
  have e2 : (low .W32 b).toNat = b.toNat := by rw [toNat_low]; exact Nat.mod_eq_of_lt hb
  simp only [CmpOp.apply]
  by_cases h : b.toNat < a.toNat
  · have c1 : (low .W32 a).ult (low .W32 b) = false := by
      simp only [BitVec.ult, e1, e2, decide_eq_false_iff_not]; omega
    have c2 : (low .W32 a == low .W32 b) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro he; have := congrArg BitVec.toNat he; rw [e1, e2] at this; omega
    simp only [c1, c2, Bool.not_false, Bool.and_self, ↓reduceIte, trunc_toNat]
    omega
  · have hc : ¬((!(low .W32 a).ult (low .W32 b) && !(low .W32 a == low .W32 b)) = true) := by
      intro hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne,
        ne_eq] at hc
      apply hc.2
      apply BitVec.eq_of_toNat_eq
      rw [e1, e2]; rw [e1, e2] at hc; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte, trunc_toNat]
    omega

theorem u32s_succ (d : DataMem) (p : BitVec 64) (n : Nat) :
    u32s d p (n + 1) = u32s d p n ++ [ExecScalarsDec.u32 d (at' p (4 * n))] := by
  simp only [u32s, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem rd [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o w sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + w ≤ sz) (hw : w ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) w = (loadSym S.mem r o w).eval env := by
  have h := hm.read hwf hr hle hw
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [AllocModel] [XHostV] {m : MachineData}

omit [XHostV] in
/-- A byte of cell `c`'s count is a byte of the `Mem`. -/
theorem cell16_mem {d : DataMem} {M : BitVec 64} (hi : MemInv d M) {c : Nat} (hc : c / 65536 < lenAt d M)
    {q : BitVec 64} (h : InRange (cellAddr d M c + BitVec.ofNat 64 16) 4 q) : InMem d M q := by
  obtain ⟨c1, c2, c3⟩ := cell_in hi hc
  have hCn : NoWrap (cellAddr d M c) 24 := by unfold NoWrap; omega
  have hP := (hi.pages.own _ hc).2.2.2.1
  have h1 := cell_sub hP (o := 24 * (c % 65536)) (by omega) rfl (k := 24) (by decide)
    (h.widen (by decide) hCn (by decide))
  obtain ⟨hk, he⟩ := inRange_eq h1
  rw [← he]
  exact inMem_of hi (mem_page hc) hk

/-- Turn `i + 1`'s memory facts. -/
structure Mem19 (m : MachineData) (i : Nat) (st' : MachineState) : Prop where
  words : WordsAt st'.data.dmem (F m) (ws m)
  df : st'.data.df = m.df
  eff : Eff m.dmem st'.data.dmem (MOf m) (Xs m)
  inv : MemInv st'.data.dmem (MOf m)
  hdr : HdrApart st'.data.dmem (MOf m)
  dec : memOf st'.data.dmem (MOf m) = (mdl m (i + 1)).2
  out : u32s st'.data.dmem (oOf m) (i + 1) = (mdl m (i + 1)).1

theorem post18 {k i : Nat} (hpre : BumpPre m) {st : MachineState} (hA : A18 k m i st) {S : SState}
    {st' : MachineState} (hm' : Match (E18 m i st) S st'.data) (hw : wrOk S = true) : Mem19 m i st' := by
  have hp := P.of hpre
  have hwf := env18 hpre hA
  have hi := hA.lt
  unfold wrOk at hw
  ok_split hw with h3 h1 h2 hww hrg
  obtain ⟨c1, c2, c3⟩ := cell_in hA.inv hA.clt
  have hcM : Mapped st.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i)) 20 := hwf.mapped 1 _ _ rfl
  have hMM : Mapped st.data.dmem (MOf m) 140 := hwf.mapped 2 _ _ rfl
  have hk : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have l16 : (E18 m i st).load 1 16 4 =
      wordN st.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i) + BitVec.ofNat 64 16) 4 :=
    load_eqN (r := 1) rfl hcM (by decide)
  have l136 : (E18 m i st).load 2 136 4 = wordN st.data.dmem (MOf m + BitVec.ofNat 64 136) 4 :=
    load_eqN (r := 2) rfl hMM (by decide)
  have hc32 := wordN4_lt (hcM.shift (o := 16) (n' := 4) (by decide))
  have hk32 := wordN4_lt (hMM.shift (o := 136) (n' := 4) (by decide))
  have hinc : (inc.eval (E18 m i st)).toNat =
      (ExecScalarsDec.u32 st.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i) + BitVec.ofNat 64 16) + 1) %
        2 ^ 32 := by
    show (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 ((E18 m i st).load 1 16 4) (BitVec.ofNat 64 1))).toNat = _
    rw [inc_val, l16]; rfl
  have u16 : ExecScalarsDec.u32 st'.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i) + BitVec.ofNat 64 16) =
      (ExecScalarsDec.u32 st.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i) + BitVec.ofNat 64 16) + 1) %
        2 ^ 32 := by
    unfold ExecScalarsDec.u32
    rw [rd hm' hwf (r := 1) (by rw [hrg]; rfl) rfl (by decide) (by decide), h1]
    exact hinc
  have u136 : ExecScalarsDec.u32 st'.data.dmem (MOf m + BitVec.ofNat 64 136) =
      max (ExecScalarsDec.u32 st.data.dmem (MOf m + BitVec.ofNat 64 136))
        ((ExecScalarsDec.u32 st.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i) + BitVec.ofNat 64 16) + 1) %
          2 ^ 32) := by
    unfold ExecScalarsDec.u32
    rw [rd hm' hwf (r := 2) (o := 136) (w := 4) (by rw [hrg]; rfl) rfl (by decide) (by decide), h2]
    show (UnOp.apply .trunc .W32 (if (!(CmpOp.apply .ult .W32 ((E18 m i st).load 2 136 4) (inc.eval (E18 m i st))) &&
      !(CmpOp.apply .eq .W32 ((E18 m i st).load 2 136 4) (inc.eval (E18 m i st)))) = true
      then (E18 m i st).load 2 136 4 else inc.eval (E18 m i st))).toNat = _
    rw [max_val _ _ (by rw [l136]; exact hk32) (by rw [hinc]; omega), l136, hinc]
    rfl
  have uO : ExecScalarsDec.u32 st'.data.dmem (oOf m + BitVec.ofNat 64 (4 * i)) =
      ExecScalarsDec.u32 st.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i) + BitVec.ofNat 64 16) := by
    unfold ExecScalarsDec.u32
    have h := rd hm' hwf (r := 3) (o := 0) (w := 4) (by rw [hrg]; rfl) rfl (by decide) (by decide)
    rw [BitVec.add_zero] at h
    rw [h, h3]
    show ((E18 m i st).load 1 16 4).toNat = _
    rw [l16]
  have hoN := hp.oN
  unfold NoWrap at hoN
  have eo : (oOf m + BitVec.ofNat 64 (4 * i)).toNat = (oOf m).toNat + 4 * i :=
    X86.Sym.toNat_add_ofNat _ _ (by omega_only [hoN, hi])
  have hMn := hp.mc.hNw
  unfold NoWrap at hMn
  have hf : SameOutside st.data.dmem st'.data.dmem (fun q =>
      InRange (cellAddr st.data.dmem (MOf m) (cAt m i) + BitVec.ofNat 64 16) 4 q ∨
      InRange (MOf m + BitVec.ofNat 64 136) 4 q ∨ InRange (oOf m + BitVec.ofNat 64 (4 * i)) 4 q) :=
    (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, hlo, hhi⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [E18, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at hlo hhi
      · left
        rw [X86.Sym.inRange_iff (by
            rw [X86.Sym.toNat_add_ofNat _ _ (by omega_only [c1, c2, c3])]; omega_only [c1, c2, c3]),
          X86.Sym.toNat_add_ofNat _ _ (by omega_only [c1, c2, c3])]
        omega_only [hlo, hhi]
      · right; left
        rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega_only [hMn])]; omega_only [hMn]),
          X86.Sym.toNat_add_ofNat _ _ (by omega_only [hMn])]
        omega_only [hlo, hhi]
      · right; right
        rw [X86.Sym.inRange_iff (by rw [eo]; omega_only [hoN, hi])]
        omega_only [hlo, hhi]
  have hslot : ∀ q, InRange (oOf m + BitVec.ofNat 64 (4 * i)) 4 q → InRange (oOf m) (4 * nOf m) q := fun q h => by
    obtain ⟨hk, he⟩ := inRange_eq h; rw [← he]; exact slot_in hp.oN hi hk
  obtain ⟨hi3, hh3, -, hdec3, he3⟩ := count_write hA.inv hA.hdr hp.mc.hNw hp.mc.hG hA.clt
    (Z := InRange (oOf m + BitVec.ofNat 64 (4 * i)) 4) hf (fun q h => notNearO hp hA.eff (hslot q h)) hk u16 u136
    (X := Xs m) fun q h => .inr (hslot q h)
  have hcell : (memOf st.data.dmem (MOf m)).cell (cAt m i) =
      cellOf st.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i)) := by
    show (if _ then _ else _) = _
    simp only [hA.clt, ↓reduceIte]
  have hcnt : ((memOf st.data.dmem (MOf m)).cell (cAt m i)).count =
      ExecScalarsDec.u32 st.data.dmem (cellAddr st.data.dmem (MOf m) (cAt m i) + BitVec.ofNat 64 16) := by
    rw [hcell]; rfl
  have hcts : (memOf st.data.dmem (MOf m)).counts = ExecScalarsDec.u32 st.data.dmem (MOf m + BitVec.ofNat 64 136) :=
    rfl
  have hm1 : mdl m (i + 1) = ((mdl m i).1 ++ [(((mdl m i).2.ensure (cAt m i)).cell (cAt m i)).count],
      bstep (cAt m i) (mdl m i).2) := by
    unfold mdl; rw [take_succ_cells hi, bump_snoc]
  have hN : ∀ q, Win m q → ¬Near st.data.dmem (MOf m) q := fun q h => notNearW hp hA.eff h
  have h136 : ∀ {q}, InRange (MOf m + BitVec.ofNat 64 136) 4 q → InRange (MOf m) 144 q :=
    fun h => h.widen (by decide) hp.mc.hNw (by decide)
  refine ⟨hA.words.keep hf fun p hpw j hj h => ?_, hm'.df.trans hA.df, hA.eff.trans he3, hi3, hh3, ?_, ?_⟩
  · obtain ⟨o1, o2⟩ := ws_bound hpw
    have hw : Win m (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frame_win hp (by omega_only [o2, hj])
    rcases h with h | h | h
    · exact hN _ hw (.inr (.inl (cell16_mem hA.inv hA.clt h)))
    · exact hN _ hw (.inl (h136 h))
    · exact (hp.oX _ (hslot _ h)).2.1 hw
  · rw [hdec3, hm1]
    unfold bstep
    rw [← hA.dec, hcnt, hcts]
  · rw [u32s_succ, hm1]
    dsimp only
    rw [← hA.out]
    congr 1
    · refine u32s_congr fun j hj => hf _ fun h => ?_
      have hin : InRange (oOf m) (4 * nOf m) (oOf m + BitVec.ofNat 64 j) := inRange_self hp.oN (by omega_only [hj, hi])
      rcases h with h | h | h
      · exact notNearO hp hA.eff hin (.inr (.inl (cell16_mem hA.inv hA.clt h)))
      · exact notNearO hp hA.eff hin (.inl (h136 h))
      · rw [X86.Sym.inRange_iff (by rw [eo]; omega_only [hoN, hi]), eo,
          X86.Sym.toNat_add_ofNat _ _ (by omega_only [hoN, hi, hj])] at h
        omega_only [h, hj]
    · rw [← hA.dec, hcnt]
      exact congrArg (fun x => [x]) uO

end

end X86.Pilot.Bump
