module

public import X86.Pilot.NC5Geo
public import X86.Pilot.NC5Rows

/-!
# `keccak_gkr::open::slices`' pool task: a row of the fold

`sR`: row `r`'s walk (`wR r`) XORs into the instance's output value `r` its row's eight table lookups, each at the
row's byte (`ixS`, bounded by 4081 in the walk's state): `fold_row` (`foldH`), so the value moves past fold chunk `c`.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

/-! ## The lookups' values -/

theorem ixv (v : BitVec 64) (k : Nat) :
    (BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes k 1) .W64 v)) (BitVec.ofNat 64 4)).toNat =
      16 * bN v k := by
  simp only [BinOp.apply, UnOp.apply, Sym.bytesOf, low, ext, shiftCount, shiftMask, bN]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits,
    BitVec.zeroExtend_eq_setWidth, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reduceAnd, Nat.reducePow, Nat.reduceMul]
  have h1 : v.toNat / 2 ^ (8 * k) % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize v.toNat / 2 ^ (8 * k) % 256 = a at h1 ⊢
  omega

theorem ix_eval [Labels] (E : Env) (r k : Nat) :
    ((ixS r k).eval E).toNat = 16 * bN ((Sym.load 0 (160 + 8 * r) 8).eval E) k :=
  ixv _ k

theorem ix_lt [Labels] (E : Env) (r : Nat) :
    AllOf (fun p => (p.1.eval E).toNat < p.2) ((List.range 8).map fun k => (ixS r k, 4081)) := by
  have h : ∀ k, ((ixS r k).eval E).toNat < 4081 := fun k => by
    rw [ix_eval]
    have : bN ((Sym.load 0 (160 + 8 * r) 8).eval E) k < 256 := Nat.mod_lt _ (by decide)
    omega
  simp only [List.range, List.range.loop, List.map, AllOf, h, and_self]

theorem accT_eval [Labels] (E : Env) (r h : Nat) : ∀ n, (accT r h n).eval E =
    (List.range n).foldl (fun a k => a ^^^ E.load 2 (4096 * k + h + 16 * bN ((Sym.load 0 (160 + 8 * r) 8).eval E) k) 8)
      0
  | 0 => rfl
  | n + 1 => by
    rw [accT, eval_mkBin, accT_eval E r h n, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, BinOp.apply, low_W64, ext_W64]
    show _ ^^^ E.load 2 (4096 * n + h + ((ixS r n).eval E).toNat) 8 = _
    rw [ix_eval]

theorem foldl_congr {α β : Type} {f g : α → β → α} : ∀ (l : List β) (a : α), (∀ b, ∀ x ∈ l, f b x = g b x) →
    l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h a x List.mem_cons_self]
    exact foldl_congr l _ fun b y hy => h b y (List.mem_cons_of_mem _ hy)

/-! ## The step -/

section
variable [Host]

/-- The lookups' sum: `fold_row`'s limb `h` of the row at frame word `160 + 8 r`, from the tables' words. -/
theorem fold_eval {m : MachineData} {E : Env} {c r h : Nat} (hl : ∀ k < 8, ∀ b < 256,
    E.load 2 (4096 * k + h + 16 * b) 8 = lk m c k b h) :
    (accT r h 8).eval E = foldH m c ((Sym.load 0 (160 + 8 * r) 8).eval E) h := by
  rw [accT_eval, foldH]
  refine foldl_congr _ _ fun a k hk => ?_
  rw [hl k (List.mem_range.mp hk) (bN _ k) (Nat.mod_lt _ (by decide))]

/-- **Row `r` of the fold**: output value `r` of the instance past fold chunk `c`; the next row, or the latch. -/
theorem sR {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i r : Nat} (st : MachineState)
    (hP : P143 k m j c i r st) :
    Eventually (step1 Host.exe) (fun st' => P143 k m j c i (r + 1) st' ∨ P90 k m j c i st') st := by
  obtain ⟨lf, hw, hok⟩ := wR_some hP.hr
  unfold rLeaf at hok
  ok_split hok with hs hc0 hrg hsp hbp hcx hax hsi hdx hkp ho0 ho8 hww
  have hI := hP.inn
  have hk := hI.cf.kept
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hge := hI.ge
  have hlt := hI.lt
  have hii := hI.hi
  have hr64 := hP.hr
  have hoI := oS_nat hpre hge hlt (o := 1024 * i) (by omega)
  have hmO : Mapped st.data.dmem (oS m j + BitVec.ofNat 64 (1024 * i)) 1024 :=
    (mapped_sub hpre.oMap hpre.oNw (by omega) (by
      have : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega)).of_kept hk
  have hmT : Mapped st.data.dmem (tA m c) 32768 := (hpre.tMap c hI.hc).of_kept hk
  have t1 := hpre.tNw c hI.hc
  have t2 := hpre.tK c hI.hc
  have t3 := hpre.tO c hI.hc
  have o1 := hpre.oNw
  have o2 := hpre.oK
  have k1 := hpre.kNw
  unfold NoWrap at t1 o1 k1
  unfold Apart at t2 t3 o2
  have hm16 : 16384 * (j - sOf m) + 16384 ≤ 16384 * (eOf m - sOf m) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  let E := Env.ofMachine st.data [(Fb m, 1256), (oS m j + BitVec.ofNat 64 (1024 * i), 1024), (tA m c, 32768)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SR r) st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hI.rbp.trans (ptr0 rfl).symm, hP.rcx.trans (ptr0 rfl).symm, hP.rax,
      hP.rsi, hP.rdx, trivial⟩ trivial (ix_lt E r) trivial
  have hret : AllOf (fun lf : Leaf => lf.stop.RetOk E k) [lf] := by
    simp only [AllOf, hs, and_true]
    split <;> trivial
  refine walk_then hp hw hwf hret hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  -- The table's entries and the row.
  have hl : ∀ h < 9, ∀ k' < 8, ∀ b < 256, E.load 2 (4096 * k' + h + 16 * b) 8 = lk m c k' b h := by
    intro h hh k' hk' b hb
    rw [load_eq (r := 2) rfl hmT (by omega), keepRd hpre (j := j + 1) (by omega) hI.frame
      (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)]
    unfold lk
    rw [show 4096 * k' + h + 16 * b = 4096 * k' + 16 * b + h by omega]
  have hrow : (Sym.load 0 (160 + 8 * r) 8).eval E = trW m j c i r := by
    show E.load 0 _ 8 = _
    rw [load_eq (r := 0) rfl hmF (by have := hP.hr; omega), ← hP.tr r hP.hr]
  -- The output's words.
  have hw0 : ∀ h < 2, word st1.data.dmem (oS m j + BitVec.ofNat 64 (1024 * i + 16 * r + 8 * h)) =
      acc m j i r (8 * h) (c + 1) := by
    intro h hh
    have e : oS m j + BitVec.ofNat 64 (1024 * i + 16 * r + 8 * h) =
        oS m j + BitVec.ofNat 64 (1024 * i) + BitVec.ofNat 64 (16 * r + 8 * h) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    have hr := hP.hr
    rw [e, hm1.word hwf (r := 1) (o := 16 * r + 8 * h) (sz := 1024) (by rw [hrg]; rfl) rfl (by omega)]
    have hv : loadSym lf.S.mem 1 (16 * r + 8 * h) 8 = outT r (8 * h) := by
      rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
      · exact ho0
      · exact ho8
    rw [hv, outT, eval_mkBin, fold_eval fun k' hk' b hb => hl (8 * h) (by omega) k' hk' b hb, hrow]
    simp only [BinOp.apply, low_W64, ext_W64]
    show E.load 1 _ 8 ^^^ _ = _
    rw [load_eq (r := 1) rfl hmO (by omega), ← e, hP.cur i hI.hi r hP.hr h hh]
    simp only [Nat.lt_irrefl, false_or, ite_false, show ¬r < r from Nat.lt_irrefl r, and_false]
    rfl
  -- What the walk writes: the scratch word and output value `r`.
  have hX : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), 120, 128), (1, 16 * r, 16 * r + 16)], ∃ b sz,
      E.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      ((Fb m).toNat + 120 ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 128) ∨
      ((oS m (sOf m)).toNat + (16384 * (j - sOf m) + 1024 * i) + 16 * r ≤ p.toNat ∧
        p.toNat < (oS m (sOf m)).toNat + (16384 * (j - sOf m) + 1024 * i) + 16 * r + 16) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inl ⟨h1, h2⟩
    · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [hoI] at h1 h2
      exact .inr ⟨h1, h2⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem _ := (hm1.sameOutside_within hwf hww).mono hX
  have hkr : ∀ q ∈ [Reg64.rbx, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hcf : CallFrame m (Fb m) (wsC m j c) st1.data :=
    CallFrame.walkA hI.cf hm1 hwf hww (r := 0) rfl rfl ⟨.inl rfl, .inr (show Apart (oS m j + BitVec.ofNat 64 (1024 * i))
      (16 * r + 16) (Fb m) 1256 by unfold Apart; omega), trivial⟩
  have hfr : SameOutside m.dmem st1.data.dmem (Wr m (j + 1)) := by
    refine (hI.frame.trans hf1).mono fun p hp => hp.elim id fun hp => ?_
    unfold Wr InRange
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    · left
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), show j + 1 - sOf m = j - sOf m + 1 by omega]
      omega
  have hdn : DoneS m st1.data.dmem j := DoneS.keep hpre (by omega) hI.done hf1 fun p hp => by omega
  have hcur : Cur m st1.data.dmem j c i (r + 1) := by
    intro i' hi' z hz h hh
    by_cases he : i' = i ∧ z = r
    · obtain ⟨rfl, rfl⟩ := he
      have hc' : i' < i' ∨ i' = i' ∧ z < z + 1 := .inr ⟨rfl, Nat.lt_succ_self z⟩
      rw [hw0 h hh]
      split
      · rfl
      · exact absurd hc' ‹_›
    · have ha := oS_nat hpre hge hlt (o := 1024 * i' + 16 * z + 8 * h) (by omega)
      rw [hf1.word fun b hb hx => by
        rw [toNat_add_ofNat _ _ (by omega), ha] at hx
        omega, hP.cur i' hi' z hz h hh]
      have hAB : (i' < i ∨ i' = i ∧ z < r) = (i' < i ∨ i' = i ∧ z < r + 1) := propext (by omega)
      simp only [hAB]
  have htr : ∀ z < 64, word st1.data.dmem (Fb m + BitVec.ofNat 64 (160 + 8 * z)) = trW m j c i z := fun z hz => by
    rw [hf1.word fun b hb hx => by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega]
    exact hP.tr z hz
  have hinn : In m j c i st1 := ⟨(hkr .rbx (by simp)).trans hI.rbx, hge, hlt, hI.hc, hii, hcf,
    (hm1.regs .rbp _ hbp).trans ((ptr0 rfl).trans rfl), (hkr .r13 (by simp)).trans hI.r13,
    (hkr .r15 (by simp)).trans hI.r15, hdn, hfr⟩
  have hsp1 : rspOf st1.data = Fb m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have h14 : st1.data.regs.get64 .r14 = fS m c := (hkr .r14 (by simp)).trans hP.r14
  by_cases h63 : r < 63
  · rw [hs] at hpc1
    simp only [h63, ↓reduceIte] at hpc1
    exact .done _ (.inl ⟨hpc1, hsp1, hinn, hcur, by omega, hm1.regs .rax _ hax,
      (hm1.regs .rcx _ hcx).trans (ptr0 rfl), hm1.regs .rsi _ hsi, hm1.regs .rdx _ hdx, h14, htr⟩)
  · rw [hs] at hpc1
    simp only [h63, ↓reduceIte] at hpc1
    obtain rfl : r = 63 := by have := hP.hr; omega
    exact .done _ (.inr ⟨hpc1, hsp1, hinn, hcur, h14⟩)

end

end

end X86.Pilot.NC5Model
