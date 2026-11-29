module

public import X86.Pilot.ToBytes2Entry

/-!
# `AggregateClaims::to_bytes`: the DA tag

From the cut 86: the tag byte tested, the root copied into the scratch when it is `1`, the vector's fullness tested;
to the pushes' cuts (96 for `1`, 112 for `0`) directly or through `grow_one` (`tail`, `grow`).
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

theorem w8_eq1 (u : UInt8) :
    CmpOp.apply .eq .W8 (BitVec.ofNat 64 u.toNat) (BitVec.ofNat 64 1) = true ↔ u = 1 := by
  have hu := u.toNat_lt
  simp only [CmpOp.apply, low, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Width.bits]
  constructor
  · intro h
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_one]
    omega
  · intro h
    subst h
    rfl

theorem wordN1 {d : DataMem} {a : BitVec 64} (hm : (d.get? a).isSome) :
    wordN d a 1 = BitVec.ofNat 64 ((d.get? a).getD 0).toNat := by
  unfold wordN
  rw [loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) (fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hm
    rw [hy]
    rfl)]
  rw [Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]
  simp [Nat.ofBytes]

section
variable [AllocModel]

/-- **The tag test**: the walk's condition on `self`'s byte 48 is the tag's. -/
theorem tag_test [Labels] {m : MachineData} (h : Pre m) {d : MachineData} (hf : SameOutside m.dmem d.dmem (Xf m))
    (hk : Kept m.dmem d.dmem) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hr : R[1]? = some (selfOf m, 81)) {b : Bool}
    (hc : (SBool.not (SBool.cmp .eq .W8 (.load 1 48 1) (.lit 1))).eval (Env.ofMachine d R vars ret) = b) :
    b = true ↔ tag m ≠ 1 := by
  have hM : Mapped d.dmem (selfOf m) 81 := h.sMap.of_kept hk
  have hl := load_eqN (m := d) (vars := vars) (ret := ret) (r := 1) (off := 48) (w := 1) hr hM (by decide)
  have hq : (d.dmem.get? (selfOf m + BitVec.ofNat 64 48)).isSome := by
    have := hM 48 (by decide)
    exact this
  have ht : (d.dmem.get? (selfOf m + BitVec.ofNat 64 48)).getD 0 = tag m := by
    unfold tag
    rw [hf _ (by have := self_not h 48 (by decide); exact this)]
  rw [wordN1 hq, ht] at hl
  simp only [SBool.eval, Sym.eval] at hc
  rw [show Env.load (Env.ofMachine d R vars ret) 1 48 1 = _ from hl] at hc
  rw [← hc, Bool.not_eq_true', ← Bool.not_eq_true, w8_eq1]

end

section
variable [AllocModel] [Host]

/-- At the tail's cuts: RSP at the frame's base, the vector holding `bs`, its length in RBX, `out` in R14. -/
structure AtT (k : Nat) (m : MachineData) (bs : List UInt8) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  mid : Mid m bs st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 bs.length
  r14 : reg st.data .r14 = outOf m

/-- The root's copy in the scratch. -/
def RootAt (m : MachineData) (d : DataMem) : Prop :=
  bytesOf d (B m + BitVec.ofNat 64 48) 32 = bytesOf m.dmem (selfOf m + BitVec.ofNat 64 49) 32

omit [Host] in
/-- The length word, from the vector. -/
theorem len_word {m : MachineData} {d : DataMem} {bs : List UInt8} (hv : VecOk m d bs) :
    word d (B m + BitVec.ofNat 64 40) = BitVec.ofNat 64 bs.length := by
  have hL := hv.len
  have hle := hv.hdr.lenle
  have hco := hv.hdr.capOk
  simp only [lenW, V, ← add_ofNat_add, Nat.reduceAdd] at hL hle
  apply BitVec.eq_of_toNat_eq
  rw [hL, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The scratch's bytes miss `Xc` and the callee's return slot. -/
theorem scr_not {m : MachineData} (h : Pre m) : ∀ i < 32, ¬Xc m (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 i) ∧
    ¬((B m).toNat + 8 ≤ (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat ∧
      (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat < (B m).toNat + 16) := by
  intro i hi
  have e : (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat = (B m).toNat + 48 + i := by
    rw [← add_ofNat_add, bN h (by omega)]
    omega
  obtain ⟨hW, hB, hE, -⟩ := geo h
  obtain ⟨fM, fN, fG⟩ := frame_ok h (Kept.refl m.dmem)
  have h0 := h.sp
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at fG
  refine ⟨fun hx => ?_, by omega⟩
  rcases hx with hx | hx | hx
  · rw [inRange_iff (h.wNw.mono (by omega_only [])), e] at hx
    omega
  · rw [inRange_iff b0, e] at hx
    omega
  · have := fM (48 + i) (by omega)
    rw [add_ofNat_add, hx] at this
    exact absurd this (by decide)

/-- **The tail**: the tag and the fullness tested, the root copied for `1`. -/
theorem tail {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {bs : List UInt8} (st : MachineState)
    (hA : AtC k m bs 86 st) :
    Eventually (step1 Host.exe) (fun st' =>
      (tag m = 1 ∧ ((AtT k m bs 130 st' ∧ capW st'.data.dmem (V m) = bs.length) ∨
        (AtT k m bs 96 st' ∧ bs.length < capW st'.data.dmem (V m))) ∧ RootAt m st'.data.dmem) ∨
      (tag m ≠ 1 ∧ ((AtT k m bs 135 st' ∧ capW st'.data.dmem (V m) = bs.length) ∨
        (AtT k m bs 112 st' ∧ bs.length < capW st'.data.dmem (V m))))) st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hA.mid.cf.kept
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre hk
  have sM : Mapped st.data.dmem (selfOf m) 81 := hpre.sMap.of_kept hk
  have sW := hpre.sW
  unfold Apart at sW
  simp only [← Nat.add_assoc] at sW
  have h88 : word st.data.dmem (B m + BitVec.ofNat 64 88) = selfOf m :=
    hA.mid.cf.words (88, selfOf m) (by simp [ws])
  have h80 : word st.data.dmem (B m + BitVec.ofNat 64 80) = outOf m :=
    hA.mid.cf.words (80, outOf m) (by simp [ws])
  have hv := hA.mid.vec
  have hlen := len_word hv
  have hle := hv.hdr.lenle
  rw [hv.len] at hle
  let E := Env.ofMachine st.data [(B m, 192), (selfOf m, 81)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨sM, hpre.sNw⟩] [hB, hW, sW, h0]
  have hm : Match E S86 st.data := by
    match_with using [S86] [hA.rsp] [hal]
    show E.load 0 88 8 = _
    rw [load_eq (r := 0) rfl fM (by decide), h88, Env.base_eq (b := selfOf m) (n := 81) rfl,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  have hL : ∀ o, o + 8 ≤ 192 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM ho
  -- The fullness test.
  have hfull : ∀ b : Bool, (SBool.cmp .eq .W64 (.load 0 40 8) (.load 0 24 8)).eval E = b →
      (b = true ↔ capW st.data.dmem (V m) = bs.length) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [hL 40 (by decide), hL 24 (by decide), hlen] at hb
    rw [← hb, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hv.hdr.capOk; omega)]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  -- What every leaf keeps.
  have atT : ∀ {S : SState} {lim : List (Nat × Nat × Nat)} {j : Nat} {st' : MachineState},
      Match E S st'.data → st'.pc = Host.addrOf (k + j) → writesWithin S lim = true →
      lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 184) && decide (48 ≤ p.2.1)) = true →
      wordsAvoid (ws m ++ hdrW) 0 192 lim = true → S.reg .rbx = some (.load 0 40 8) →
      S.reg .r14 = some (.load 0 80 8) → S.reg .rsp = some (.ptr 0 16) →
      AtT k m bs j st' ∧ capW st'.data.dmem (V m) = capW st.data.dmem (V m) := by
    intro S lim j st' hm' hpc' hww hl hav hb hr hs
    have hl0 : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 184)) = true := List.all_eq_true.mpr fun p hp => by
      have := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true] at this ⊢
      exact this.1
    have hl1 : lim.all (fun p => p.1 == 0) = true := List.all_eq_true.mpr fun p hp => by
      have := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true] at this
      exact this.1.1
    refine ⟨⟨hpc', (reg_of hm' hs).trans (eval_ptr rfl 16), hA.mid.walk hpre hm' hwf hww rfl hl0 hav,
      (reg_of hm' hb).trans ((hL 40 (by decide)).trans hlen), (reg_of hm' hr).trans ((hL 80 (by decide)).trans h80)⟩,
      ?_⟩
    have hnot : ∀ j < 8, ¬∃ p ∈ lim, (B m).toNat + p.2.1 ≤ (V m + BitVec.ofNat 64 j).toNat ∧
        (V m + BitVec.ofNat 64 j).toNat < (B m).toNat + p.2.2 := by
      intro j hj hx
      obtain ⟨p, hp, h1, h2⟩ := hx
      have := List.all_eq_true.mp hl p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      rw [V, toNat_add_ofNat _ _ (by rw [bN hpre (by decide)]; omega), bN hpre (by decide)] at h1 h2
      omega
    unfold capW
    rw [(frR hm' hwf hww rfl hl1).word hnot]
  -- The root's copy.
  have root : ∀ {st' : MachineState}, Match E w86.S1 st'.data → RootAt m st'.data.dmem := by
    intro st' hm'
    ok_split w86_ok with b0 r0 s0 ww0 rg0 b1 r1 s1 l48 l56 l64 l72 ww1 rg1
    have hk' : Kept m.dmem st'.data.dmem := hk.trans (hm'.kept hwf)
    have hW' : ∀ o, o + 8 ≤ 192 →
        word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w86.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 192) (by rw [rg1]; rfl) rfl ho
    have hcp : ∀ o, o + 8 ≤ 32 → loadSym w86.S1.mem 0 (48 + o) 8 = .load 1 (49 + o) 8 →
        word st'.data.dmem (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 o) =
          word m.dmem (selfOf m + BitVec.ofNat 64 49 + BitVec.ofNat 64 o) := fun o ho hl => by
      rw [← add_ofNat_add, hW' _ (by omega), hl, ← add_ofNat_add]
      show E.load 1 (49 + o) 8 = _
      rw [load_eq (r := 1) rfl sM (by omega)]
      exact self_word hpre hA.mid.fr (by omega)
    refine bytes32_eq ((fM.shift (o := 48) (by decide)).of_kept (hm'.kept hwf)) (hpre.sMap.shift (by decide))
      fun o ho => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact hcp 0 (by decide) l48
    · exact hcp 8 (by decide) l56
    · exact hcp 16 (by decide) l64
    · exact hcp 24 (by decide) l72
  ok_split w86_ok with b0 r0 s0 ww0 rg0 b1 r1 s1 l48 l56 l64 l72 ww1 rg1
  refine walk_then hp w86 hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hA.pc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
      fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · obtain ⟨hT, hc'⟩ := atT hm' hpc' ww0 (by decide) (by simp [wordsAvoid, ws, hdrW]) b0 r0 s0
    exact ⟨(tag_test hpre hA.mid.fr hk (R := [(B m, 192), (selfOf m, 81)]) rfl hc.2.1).mp rfl,
      .inl ⟨hT, by rw [hc']; exact (hfull _ hc.1).mp rfl⟩⟩
  · obtain ⟨hT, hc'⟩ := atT hm' hpc' ww0 (by decide) (by simp [wordsAvoid, ws, hdrW]) b0 r0 s0
    have hn : ¬capW st.data.dmem (V m) = bs.length := fun h' => absurd ((hfull _ hc.1).mpr h') (by decide)
    exact ⟨(tag_test hpre hA.mid.fr hk (R := [(B m, 192), (selfOf m, 81)]) rfl hc.2.1).mp rfl,
      .inr ⟨hT, by rw [hc']; omega⟩⟩
  · obtain ⟨hT, hc'⟩ := atT hm' hpc' ww1 (by decide) (by simp [wordsAvoid, ws, hdrW]) b1 r1 s1
    have ht : tag m = 1 := by
      refine Decidable.byContradiction fun hne => ?_
      exact absurd ((tag_test hpre hA.mid.fr hk (R := [(B m, 192), (selfOf m, 81)]) rfl hc.2.1).mpr hne)
        (by decide)
    exact ⟨ht, .inl ⟨hT, by rw [hc']; exact (hfull _ hc.1).mp rfl⟩, root hm'⟩
  · obtain ⟨hT, hc'⟩ := atT hm' hpc' ww1 (by decide) (by simp [wordsAvoid, ws, hdrW]) b1 r1 s1
    have ht : tag m = 1 := by
      refine Decidable.byContradiction fun hne => ?_
      exact absurd ((tag_test hpre hA.mid.fr hk (R := [(B m, 192), (selfOf m, 81)]) rfl hc.2.1).mpr hne)
        (by decide)
    have hn : ¬capW st.data.dmem (V m) = bs.length := fun h' => absurd ((hfull _ hc.1).mpr h') (by decide)
    exact ⟨ht, .inr ⟨hT, by rw [hc']; omega⟩, root hm'⟩

/-- **Through `grow_one`** from the cut `j` on a full vector, then the jump to the push `j'`: room, the root kept. -/
theorem grow {k : Nat} (hp : Placed code k)
    (hgo : Spec (Labels.label goL) (GrowNNInline.Pre 1 1 GrowNNOne4.nc) (GrowNNInline.Post 1 1 GrowNNOne4.nc))
    {m : MachineData} (hpre : Pre m) {bs : List UInt8} {j r j' : Nat} {S : SState} (hS : growOk S = true)
    (hlen : bs.length + 1 ≤ 2 ^ 60) (hwG : run code jumps cuts j SF = some [⟨[], S, .call goL r⟩])
    (hwB : run code jumps cuts r SF = some [⟨[], w134.S0, .at j'⟩]) (st : MachineState) (hA : AtT k m bs j st)
    (hfull : capW st.data.dmem (V m) = bs.length) :
    Eventually (step1 Host.exe) (fun st' => AtT k m bs j' st' ∧ bs.length < capW st'.data.dmem (V m) ∧
      (RootAt m st.data.dmem → RootAt m st'.data.dmem)) st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre hA.mid.cf.kept
  let E := Env.ofMachine st.data [(B m, 192)] (fun _ => 0) (Host.addrOf (k + r)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E SF st.data := by match_with using [SF] [hA.rsp] [hal]
  refine walk_then hp hwG hwf ⟨rfl, trivial⟩ hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  ok_split (show (keeps S [.rbx, .r14] && S.reg .rdi == some (.ptr 0 24) && S.reg .rsp == some (.ptr 0 8) &&
    writesWithin S [(0, 8, 16)] && S.regions == [192]) = true from hS) with kk di sp ww rg
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hM1 := hA.mid.walk hpre hm1 hwf ww rfl (by decide) (by simp [wordsAvoid, ws, hdrW])
  have hnot : ∀ j < 8, ¬∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (B m).toNat + p.2.1 ≤ (V m + BitVec.ofNat 64 j).toNat ∧
        (V m + BitVec.ofNat 64 j).toNat < (B m).toNat + p.2.2 := by
    intro j hj hx
    obtain ⟨p, hp, h1, h2⟩ := hx
    simp only [List.mem_singleton] at hp
    subst hp
    rw [V, toNat_add_ofNat _ _ (by rw [bN hpre (by decide)]; omega), bN hpre (by decide)] at h1 h2
    simp only at h1 h2
    omega
  have hcap1 : capW st1.data.dmem (V m) = bs.length := by
    rw [← hfull]
    unfold capW
    rw [hf1.word hnot]
  refine growCall hpre hgo hpc1 hM1 ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans (eval_ptr rfl 24)) hcap1 hlen fun st2 hpc2 hsp2 hM2 hroom hcs2 hX2 => ?_
  obtain ⟨fM2, -, -⟩ := frame_ok hpre hM2.cf.kept
  let E2 := Env.ofMachine st2.data [(B m, 192)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨fM2, fN⟩] []
  have hm2 : Match E2 SF st2.data := by match_with using [SF] [hsp2] [hal]
  refine walk_then hp hwB hwf2 ⟨trivial, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  ok_split wG_ok with g1 g2 g3 g4 g5 g6 g7 g8
  have hww3 : writesWithin w134.S0 [] = true := by simp only [writesWithin, g3, List.all_nil]
  have hf3 := frR hm3 hwf2 hww3 (r := 0) rfl rfl
  have hn3 : ∀ q : BitVec 64, ¬∃ p ∈ ([] : List (Nat × Nat × Nat)), (B m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (B m).toNat + p.2.2 := fun q ⟨p, hp, _⟩ => absurd hp (by simp)
  refine ⟨⟨hpc3, (reg_of hm3 g2).trans (eval_ptr rfl 16),
    hM2.walk hpre hm3 hwf2 hww3 rfl (by decide) (by simp [wordsAvoid, ws, hdrW]), ?_, ?_⟩, ?_, fun hR => ?_⟩
  · refine (reg_all hm3 g1 (q := .rbx) (by simp)).trans ((hcs2 .rbx rfl).trans ?_)
    exact (reg_all hm1 kk (q := .rbx) (by simp)).trans hA.rbx
  · refine (reg_all hm3 g1 (q := .r14) (by simp)).trans ((hcs2 .r14 rfl).trans ?_)
    exact (reg_all hm1 kk (q := .r14) (by simp)).trans hA.r14
  · unfold capW
    rw [hf3.word fun j _ => hn3 _]
    exact hroom
  · unfold RootAt at hR ⊢
    have hs1 : ∀ i < 32, ¬∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
        (B m).toNat + p.2.1 ≤ (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat ∧
        (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat < (B m).toNat + p.2.2 := by
      intro i hi hx
      obtain ⟨p, hp, h1, h2⟩ := hx
      simp only [List.mem_singleton] at hp
      subst hp
      exact (scr_not hpre i hi).2 ⟨h1, h2⟩
    rw [bytesOf_congr hf3 fun i _ => hn3 _, bytesOf_congr hX2 fun i hi => (scr_not hpre i hi).1,
      bytesOf_congr hf1 hs1, hR]

end

end

end X86.Pilot.ToBytes2
