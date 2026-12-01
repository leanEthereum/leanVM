module

public import X86.Pilot.AddTermDefs
public import X86.Cfg.Tac
public meta import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Sym

/-!
# `constraints::add_term`: a term with the index found

The comparison's match: element `j` gains `w` by XOR of its two words, the pops, the return (`found`, from `wT`'s
second leaf).
-/

namespace X86.Pilot.AddTerm

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddTermWalks
  X86.Code.F.Constraints_add_term_8066f1a7

@[expose] public section

theorem key_eq [Labels] {E : Env} {x c : BitVec 64} (h1 : (Sym.load 1 0 8).eval E = x)
    (h2 : (Sym.reg .r12).eval E = c)
    (hc : (SBool.not (SBool.cmp .eq .W64 (Sym.load 1 0 8) (.reg .r12))).eval E = false) : x = c := by
  have h' : (!(CmpOp.apply .eq .W64 ((Sym.load 1 0 8).eval E) ((Sym.reg .r12).eval E))) = false := hc
  rw [h1, h2, eqN] at h'
  simp only [Bool.not_eq_false', decide_eq_true_eq] at h'
  exact BitVec.eq_of_toNat_eq h'

theorem key_ne [Labels] {E : Env} {x c : BitVec 64} (h1 : (Sym.load 1 0 8).eval E = x)
    (h2 : (Sym.reg .r12).eval E = c)
    (hc : (SBool.not (SBool.cmp .eq .W64 (Sym.load 1 0 8) (.reg .r12))).eval E = true) : x ≠ c := by
  have h' : (!(CmpOp.apply .eq .W64 ((Sym.load 1 0 8).eval E) ((Sym.reg .r12).eval E))) = true := hc
  rw [h1, h2, eqN] at h'
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
  exact fun h => h' (by rw [h])

theorem xor_eval (a b : BitVec 64) : BinOp.apply .xor .W64 a b = a ^^^ b := by
  simp only [BinOp.apply, low_W64, ext_W64]

section
variable [AllocModel]

/-- A nonempty vector's block. -/
theorem blk_ok {m : MachineData} (hpre : Pre m) (hl : 0 < lenM m) :
    capM m ≠ 0 ∧ blkM m = capM m * 24 ∧ Mapped m.dmem (ptrM m) (capM m * 24) ∧ NoWrap (ptrM m) (capM m * 24) ∧
      Apart (ptrM m) (capM m * 24) base size ∧ Apart (ptrM m) (capM m * 24) (vOf m) 24 ∧
      Apart (ptrM m) (capM m * 24) (W 264 m) (stack + 272) := by
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  obtain ⟨-, -, o3, o4, o5, o6⟩ := hpre.vec.own hc
  refine ⟨hc, by
    unfold blkM blkAt
    split
    · next h' => exact absurd h' hc
    · rfl, o3, o4, o5, o6, hpre.bW hc⟩

theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 48 q) :
    InRange (W 264 m) (stack + 264) q := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  have := (rspOf m).isLt
  omega

theorem B_out {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (ha : Apart a n (W 264 m) (stack + 272)) : ∀ i < n, ¬InRange (B m) 48 (a + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  intro i hi h
  unfold NoWrap at hn
  unfold Apart at ha
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

variable [XHostV]

/-- **The match**: element `j`'s index is `c`; it gains `(lo, hi)`, the return. -/
theorem found {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < lenM m) {st st' : MachineState}
    (hH : Hd m j st)
    (hm' : Match (Env.ofMachine st.data [(B m, 56), (slot m j, 24)] (fun _ => 0) 0) wT.S1 st'.data)
    (hc : (SBool.not (SBool.cmp .eq .W64 (Sym.load 1 0 8) (.reg .r12))).eval
      (Env.ofMachine st.data [(B m, 56), (slot m j, 24)] (fun _ => 0) 0) = false)
    (hpc' : st'.pc = Int64.ofBitVec
      ((Sym.load 0 48 8).eval (Env.ofMachine st.data [(B m, 56), (slot m j, 24)] (fun _ => 0) 0))) :
    Ret m st' := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  obtain ⟨sM0, sN, sB, sV⟩ := slot_ok hpre hj
  obtain ⟨hc0, hblk, bM, bN, bG, bV, bW⟩ := blk_ok hpre (by omega)
  have bN0 := bN
  have hk0 := hH.cf.kept
  have hBm : Mapped st.data.dmem (B m) 56 := hBm0.of_kept hk0
  have sM : Mapped st.data.dmem (slot m j) 24 := sM0.of_kept hk0
  have sB' := sB
  unfold Apart at sB'
  let E := Env.ofMachine st.data [(B m, 56), (slot m j, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  ok_split wT_ok with u1 u2 u3 u4 u5 u6 hk1 hsp1 hpop1 hw8 hw16 hww1 hr1
  have hkey := wT_key
  have b0 := base_nw (self := ‹AllocModel›)
  have vN := hpre.vN
  have vG := hpre.vG
  have vW := hpre.vW
  have sNn := sN
  unfold NoWrap at b0 vN bN sNn
  unfold Apart at vG vW bV bW bG
  -- the walk's frame
  have hst : SameOutside st.data.dmem st'.data.dmem (InRange (slot m j + BitVec.ofNat 64 8) 16) :=
    hm'.sameOutside_range hwf hww1 (r := 1) (sz := 24) (lo := 8) (hi := 24) rfl sN (by decide)
  have hk1' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hW1 : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (slot m j + BitVec.ofNat 64 o) =
      (loadSym wT.S1.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr1]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 24 → (Sym.load 1 o 8).eval E = word st.data.dmem (slot m j + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl sM ho
  -- the bytes `m` and `st` share outside the pushes
  have hmB : ∀ {a : BitVec 64}, (∀ i < 8, ¬InRange (B m) 48 (a + BitVec.ofNat 64 i)) →
      word st.data.dmem a = word m.dmem a := fun h => hH.fr.word h
  have sOut : ∀ o, o + 8 ≤ 24 → ∀ i < 8, ¬InRange (B m) 48 (slot m j + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact not_inRange_of_apart (sB.mono (Nat.le_refl _) (by omega)) sN (hBn.mono (by omega)) (by omega)
  have hx0 : word st.data.dmem (slot m j) = cOf m := by
    have := hL 0 (by decide)
    rw [BitVec.add_zero] at this
    exact key_eq this hH.r12 hc
  have hle : lenM m ≤ capM m := hpre.vec.le
  have hjc : 24 * j + 24 ≤ capM m * 24 := by omega
  have hlc : 8 * (3 * lenM m) ≤ capM m * 24 := by omega
  have es : (slot m j).toNat = (ptrM m).toNat + 24 * j := by unfold slot; rw [toNat_add_ofNat _ _ (by omega)]
  have wG := hpre.stk.wG
  have vB' := vB hpre
  unfold Apart at wG vB' sV
  have hfr : SameOutside m.dmem st'.data.dmem
      (fun q => InRange (B m) 48 q ∨ InRange (slot m j + BitVec.ofNat 64 8) 16 q) := hH.fr.trans hst
  have hv0 : word st'.data.dmem (vOf m) = word m.dmem (vOf m) := hfr.word fun i hi => by range_omega
  have hv8 : ptrAt st'.data.dmem (vOf m) = ptrM m := hfr.word fun i hi => by range_omega
  have hv16 : lenAt st'.data.dmem (vOf m) = lenM m := by
    unfold lenAt lenM lenAt
    rw [hfr.word fun i hi => by range_omega]
  have hlive : ∀ q, live st'.data.dmem q = live m.dmem q := GrowKit.live_of_same hfr fun i hi => by range_omega
  have hk : Kept m.dmem st'.data.dmem := hk0.trans hk1'
  have hV : VecAt st'.data.dmem (vOf m) 24 := hpre.vec.keep hv0 hv8 hv16 hlive hk
  have hcap : capAt st'.data.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  -- the elements
  have hxs1 : elems st.data.dmem (ptrM m) 3 (lenM m) = xsOf m := elems_keep hH.fr fun i hi => by range_omega
  have hxs2 : elems st'.data.dmem (ptrM m) 3 (lenM m) =
      (elems st.data.dmem (ptrM m) 3 (lenM m)).set j (elem st'.data.dmem (ptrM m) 3 j) :=
    elems_set hj (by unfold NoWrap; omega) (hst.mono fun q h => by revert h; range_omega)
  have hk00 : word st.data.dmem (slot m j) = word m.dmem (slot m j) :=
    hmB fun i hi => by have := sOut 0 (by decide) i hi; rwa [BitVec.add_zero] at this
  have e0 : word st'.data.dmem (slot m j) = cOf m := by
    have := hW1 0 (by decide)
    rw [BitVec.add_zero, beq_iff_eq.mp hkey, hL 0 (by decide), BitVec.add_zero, hx0] at this
    exact this
  have e8 : word st'.data.dmem (slot m j + BitVec.ofNat 64 8) =
      word m.dmem (slot m j + BitVec.ofNat 64 8) ^^^ loOf m := by
    rw [hW1 8 (by decide), hw8]
    show BinOp.apply .xor .W64 ((Sym.load 1 8 8).eval E) (reg st.data .r15) = _
    rw [hL 8 (by decide), hmB (sOut 8 (by decide)), hH.r15, xor_eval]
  have e16 : word st'.data.dmem (slot m j + BitVec.ofNat 64 16) =
      word m.dmem (slot m j + BitVec.ofNat 64 16) ^^^ hiOf m := by
    rw [hW1 16 (by decide), hw16]
    show BinOp.apply .xor .W64 ((Sym.load 1 16 8).eval E) (reg st.data .rbx) = _
    rw [hL 16 (by decide), hmB (sOut 16 (by decide)), hH.rbx, xor_eval]
  have hel : elem st'.data.dmem (ptrM m) 3 j = [cOf m, word m.dmem (slot m j + BitVec.ofNat 64 8) ^^^ loOf m,
      word m.dmem (slot m j + BitVec.ofNat 64 16) ^^^ hiOf m] := by
    rw [elem3]
    show [word st'.data.dmem (slot m j), word st'.data.dmem (slot m j + BitVec.ofNat 64 8),
      word st'.data.dmem (slot m j + BitVec.ofNat 64 16)] = _
    rw [e0, e8, e16]
  have hget : ∀ t < lenM m, (xsOf m).getD t [] = [word m.dmem (slot m t),
      word m.dmem (slot m t + BitVec.ofNat 64 8), word m.dmem (slot m t + BitVec.ofNat 64 16)] := fun t ht => by
    rw [xsOf, elems_getD ht, elem3]
    rfl
  have hlenx : j < (xsOf m).length := by simp only [xsOf, elems, List.length_map, List.length_range]; exact hj
  have hadd := addTerm_at (c := cOf m) (lo := loOf m) (hi := hiOf m) hlenx
    (fun t ht => by rw [hget t (by omega)]; simpa using hH.miss t ht)
    (by rw [hget j hj, ← hk00, hx0]; rfl)
  have hB56 : B m + BitVec.ofNat 64 56 = rspOf m + 8#64 := by
    unfold B; rw [← r_add 48 m, BitVec.add_assoc]; rfl
  refine ⟨exit_ret (r := 0) rfl hBm (o := 48) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp1 (k := 56) hB56, hV, ?_, ?_, hfr.mono fun q h => ?_,
    ⟨exit_saved hm' (r := 0) rfl hBm hpop1 (fun p hp => ?_) (fun q hq hn => ?_), fun q _ h => hk q h,
      hm'.df.trans hH.cf.df⟩⟩
  · rw [hv8, hv16, hxs2, hxs1, hadd, hget j hj, hel]
    rfl
  · rw [hv8, hcap, hblk]
    exact Realloc.refl bN0 hlive
  · rcases h with h | h
    · exact .inr (.inr (.inr (.inr (B_in hpre h))))
    · refine .inr (.inl ?_)
      rw [hblk]
      revert h
      range_omega
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hH.rbp | exact absurd (by simp [pops]) hn

end

end

end X86.Pilot.AddTerm
