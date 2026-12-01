module

public import X86.Pilot.TfBRgA
public import X86.Pilot.TfBKSlice
public import X86.Pilot.NC26RgLay
public import X86.Pilot.FromElemRg

/-!
# `transform_block` keeping the registry's invariant: the slices

`turn89Rg`: a slice's walk keeps `RV`. `lay104Rg`: `layers` (restoring the registry, `NC26.LayPostRg`) from a state with
the `Vec` the one extra entry (`RegInv` there by `Reg0Alloc.regInv_one`) keeps `RV`. `sliceRg`: `sliceK` with `RV`.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Transform_block_d4d1c2fa X86.Cfg
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The next slice keeps `RV`**: walk `w89`'s leaf 0 writes only slot `j`. -/
theorem turn89Rg {k : Nat} {m : MachineData} {v : BitVec 64} {j : Nat} {st st1 : MachineState} (hpre : Pre m)
    (hA : At89 k m v j st) (hrv : RV m v st.data) (hm1 : Match (E89 k m v j st.data) w89.S0 st1.data) :
    RV m v st1.data := by
  obtain ⟨hwf, -⟩ := env89 hpre hA
  obtain ⟨-, n1, -, -⟩ := hA.slice hpre
  have hF := hA.mem.vec.fresh
  have hj := hA.lt
  have hsl := hpre.slot hj
  have hc8 := cnt8 m
  ok_split w89_0 with e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hS1 : SameOutside st.data.dmem st1.data.dmem (InRange (v + BitVec.ofNat 64 (16 * j)) 16) := by
    have := hm1.sameOutside_range hwf e8 (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl n1 (by decide)
    rwa [BitVec.add_zero] at this
  have hl1 : live st1.data.dmem = live st.data.dmem := AllocModel.live_congr fun i hi => hS1 _
    (not_inRange_of_apart (apart_shift hF.2.2.2.symm hF.1 (by omega) (by decide)) base_nw n1 hi)
  intro r q hne
  rw [hl1]
  exact hrv r q hne

/-- **The last slice, `layers`**, with `RegKept` and `RV`. -/
theorem lay104Rg {k : Nat} {m : MachineData} {v : BitVec 64} {j : Nat} {st st1 : MachineState}
    (hly : Spec (Labels.label lyL) Lay.Pre NC26.LayPostRg) (hpre : Pre m) (hA : At89 k m v j st)
    (hrk : RegKept m st.data) (hrv : RV m v st.data)
    (hm1 : Match (E89 k m v j st.data) w89.S1 st1.data) (hc : c89.eval (E89 k m v j st.data) = false)
    (hpc1 : Stop.Ok (E89 k m v j st.data) k st1 (.call lyL 104)) :
    Eventually (stepX) (fun st' => At104 k m v st' ∧ RegKept m st'.data ∧ RV m v st'.data) st1 := by
  obtain ⟨hwf, -⟩ := env89 hpre hA
  obtain ⟨-, n1, a1, aBv⟩ := hA.slice hpre
  obtain ⟨-, rN, rG, -, -⟩ := hpre.bm
  have hF := hA.mem.vec.fresh
  have hj := hA.lt
  have hsub := hpre.sub
  have hsl := hpre.slot hj
  have hlen := hpre.lenLt
  have hc8 := cnt8 m
  ok_split w89_1 with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hkp : ∀ q ∈ [Reg64.rbx, .rcx, .rdi, .r8, .r12, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (keeps_reg e1 hq)
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (subOf m) := hA.r12
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (lenOf m - subOf m * j) := hA.r13
  have hc' : (CmpOp.apply .ult .W64 (st.data.regs.get64 .r12) (BinOp.apply .sub .W64 (st.data.regs.get64 .r13)
      (st.data.regs.get64 .r12)) || CmpOp.apply .eq .W64 (st.data.regs.get64 .r12)
      (BinOp.apply .sub .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .r12))) = false := hc
  have hx : BitVec.ofNat 64 (lenOf m - subOf m * j) - BitVec.ofNat 64 (subOf m) =
      BitVec.ofNat 64 (lenOf m - subOf m * (j + 1)) := by
    rw [sub_ofNat (by omega) (by omega), Nat.mul_succ]
    congr 1
    omega
  rw [hr12, hr13, subE, hx] at hc'
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne] at hc'
  obtain ⟨h1, h2⟩ := hc'
  rw [toN (by omega), toN (by omega)] at h1
  have hlast : j + 1 = cnt m := by
    have h2' : subOf m ≠ lenOf m - subOf m * (j + 1) := fun e => h2 (congrArg _ e)
    refine Classical.byContradiction fun hne => ?_
    have h3 : subOf m * (j + 1) + subOf m ≤ lenOf m := by
      rw [← Nat.mul_succ, hsub.2.1]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hrsp1 : rspOf st1.data = Bm m + BitVec.ofNat 64 32 := (hm1.regs _ _ e3).trans (eval_ptr rfl 32)
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (cnt m) := by
    rw [hm1.regs _ _ e2]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
    rw [addE, show st.data.regs.get64 .rdx = _ from hA.rdx, ← BitVec.ofNat_add, hlast]
  have hrax : st.data.regs.get64 .rax = v := hA.rax
  -- the memory through the walk
  have hS : SameOutside st.data.dmem st1.data.dmem
      (fun q => InRange (Bm m + BitVec.ofNat 64 32) 8 q ∨ InRange (v + BitVec.ofNat 64 (16 * j)) 16 q) := by
    refine (hm1.sameOutside_within hwf e9).mono fun a ⟨p, hp, b, sz, hb, ha1, ha2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hreg : (E89 k m v j st.data).regions = [(Bm m, 216), (v + BitVec.ofNat 64 (16 * j), 16)] := rfl
    rw [hreg] at hb
    unfold NoWrap at rN n1
    rcases hp with rfl | rfl <;> dsimp only at ha1 ha2
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      have e : (Bm m + BitVec.ofNat 64 32).toNat = (Bm m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
      exact .inl (by rw [inRange_iff (by rw [e]; omega), e]; omega)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inr (by rw [inRange_iff (by omega)]; omega)
  have hb32 : ∀ q, InRange (Bm m + BitVec.ofNat 64 32) 8 q → InRange (Bm m + BitVec.ofNat 64 32) 144 q :=
    fun q h => h.mono (by omega)
  have hin : ∀ q, InRange (v + BitVec.ofNat 64 (16 * j)) 16 q → InRange v (16 * cnt m) q := fun q h =>
    h.widen0 (by omega) hF.1
  have hap : ∀ q ∈ [((0 : Nat), (32 : Nat), (40 : Nat)), (1, 0, 16)], q.1 ≠ 0 → ∀ b sz',
      [(Bm m, 216), (v + BitVec.ofNat 64 (16 * j), 16)][q.1]? = some (b, sz') → Apart b q.2.2 (Bm m) 216 :=
    fun q hq hne b sz' hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact a1
  -- the `Vec` with every slice
  have hw := words_walk hm1 hwf (r := 1) (sz := 16) (by rw [e10]; rfl) rfl e8
  simp only [List.map] at hw
  obtain ⟨h0, hw⟩ := wuncons hw
  obtain ⟨h8, -⟩ := wuncons hw
  have hBx : ∀ {i : Nat}, i < 16 * cnt m → ¬InRange (Bm m + BitVec.ofNat 64 32) 8 (v + BitVec.ofNat 64 i) :=
    fun hi hq => not_inRange_of_apart aBv.symm hF.1 rN hi (hq.widen0 (by omega) rN)
  have hl1 : live st1.data.dmem = live st.data.dmem := AllocModel.live_congr fun i hi => hS _ fun hq => hq.elim
    (fun hq => not_inRange_of_apart rG.symm base_nw rN hi (hq.widen0 (by omega) rN))
    (not_inRange_of_apart (apart_shift hF.2.2.2.symm hF.1 (by omega) (by decide)) base_nw n1 hi)
  have hvec1 : VecAt m v (cnt m) st1.data := by
    refine ⟨hA.mem.vec.nz, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm1.kept hwf), hF.2.2.2⟩,
      by rw [hl1]; exact hA.mem.vec.lvv, fun q hq => by rw [hl1]; exact hA.mem.vec.lv q hq, fun c hc => ?_⟩
    rw [← hlast] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
    · have hn := hF.1
      have hv : ∀ o, o + 8 ≤ 16 * j → ∀ i < 8, ¬(InRange (Bm m + BitVec.ofNat 64 32) 8
          (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
          InRange (v + BitVec.ofNat 64 (16 * j)) 16 (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :=
        fun o ho i hi hq => hq.elim (fun hq => hBx (i := o + i) (by omega) (by
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hq))
          (slot_miss hn (by omega) (by omega) (by omega) hi)
      rw [hS.word (hv _ (by omega)), hS.word (hv _ (by omega))]
      exact hA.mem.vec.sl c hc
    · rw [BitVec.add_zero] at h0
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h8
      exact ⟨h0.trans hA.r14, h8.trans hr12⟩
  have hfs1 : SameOutside m.dmem st1.data.dmem (fun q => FrS m q ∨ InRange v (16 * cnt m) q) :=
    (hA.fs.trans hS).mono fun q h => h.elim id fun h => h.elim (fun h => .inl (w32in hpre (hb32 q h)))
      fun h => .inr (hin q h)
  have hk1 : Kept m.dmem st1.data.dmem := hA.mem.cf.kept.trans (hm1.kept hwf)
  have hL : AtLay m v st1.data := ⟨hrsp1, (hkp _ (by simp)).trans hA.rdi, (hm1.regs _ _ e4).trans hrax, hdx1,
    (hkp _ (by simp)).trans hA.rcx, (hkp _ (by simp)).trans hA.r8, hvec1, hk1, hfs1, hm1.df.trans hA.mem.cf.df⟩
  have hcf1 := CallFrame.walk hA.mem.cf hm1 hwf e9 (r := 0) (sz := 216) rfl (ws_avL m) hap
  have hfw1 := WordsAt.walk hA.fw hm1 hwf e9 (r := 0) (sz := 216) rfl (fwB_avL m) hap
  refine call_leaf hpc1 hly (layPre hpre hL.rsp hL.rdi hL.rsi hL.rdx hL.rcx hL.vec hL.k hL.fs hL.df)
    fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨⟨hout, -, hfr2, hsv⟩, hlv⟩, hsame⟩ := hq
  have hXB : ∀ {t : List (Nat × BitVec 64)}, t.all (fun p => decide (32 ≤ p.1 ∧ p.1 + 8 ≤ 216)) = true →
      ∀ p ∈ t, ∀ i < 8, ¬(Lay.InRuns st1.data (Bm m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
        Lay.Fr st1.data (Bm m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) := fun ht p hp i hi => by
    have := List.all_eq_true.mp ht p hp
    simp only [decide_eq_true_eq] at this
    exact hL.missB hpre this.1 (by omega)
  have hF1 := hvec1.fresh
  refine .done _ ⟨⟨hpc2, hA.big, hA.r1, hsp2.trans (by rw [hrsp1, BitVec.add_assoc]; rfl),
    (hsv.1 _ rfl).trans ((hm1.regs _ _ e5).trans hr12), (hsv.1 _ rfl).trans ((hm1.regs _ _ e6).trans hrax),
    (hsv.1 _ rfl).trans ((hm1.regs _ _ e7).trans hA.rbx), (hsv.1 _ rfl).trans ((hkp _ (by simp)).trans hA.r15),
    hfw1.keep hfr2 (hXB (fwB_in m)), ⟨hcf1.call hsv hfr2 (hXB (ws_in m)), (hfs1.trans hfr2).mono fun q h =>
      h.elim (fun h => h.elim (fun h => .inl (frS_fr h)) .inr) fun h => .inl (hL.fr hpre h), ?_⟩,
    hL.blk104 hpre hA.r1 hout⟩, fun q hq => by rw [hlv q (hk1 q hq), hl1]; exact hrk q hq, ?rv⟩
  case rv =>
    intro r q hne
    have h1 : RegInv st1.data.dmem := Reg0Alloc.regInv_one r hk1 (P := v) (N := 16 * cnt m) fun x => by
      by_cases hx : x = v
      · subst hx
        exact .inr (.inr ⟨rfl, by have := Nat.two_pow_pos (gOf m); unfold cnt; omega, hvec1.fresh, hvec1.lvv⟩)
      · exact .inr (.inl (by rw [hl1]; exact hrv r x hx))
    rw [hsame h1 q, hl1]
    exact hrv r q hne
  refine ⟨hvec1.nz, ⟨hF1.1, hF1.2.1, hF1.2.2.1.of_kept hsv.2.1, hF1.2.2.2⟩, ?_, fun q hq => ?_, fun c hc => ?_⟩
  · have h0 := hF1.2.2.1 0 (by have := Nat.two_pow_pos (gOf m); unfold cnt; omega)
    rw [BitVec.add_zero] at h0
    rw [hlv v h0]; exact hvec1.lvv
  · rw [hlv q (hk1 q hq)]; exact hvec1.lv q hq
  · have hv : ∀ o, o + 8 ≤ 16 * cnt m → ∀ i < 8, ¬(Lay.InRuns st1.data (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
        Lay.Fr st1.data (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := fun o ho i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hL.missV hpre (by omega)
    rw [hfr2.word (hv _ (by omega)), hfr2.word (hv _ (by omega))]
    exact hvec1.sl c hc

/-- **A slice step**, with `RegKept` and `RV`. -/
theorem sliceRg {k : Nat} (hp : Placed code k) (hly : Spec (Labels.label lyL) Lay.Pre NC26.LayPostRg)
    {m : MachineData} {v : BitVec 64} {j : Nat} {st : MachineState} (hpre : Pre m) (hA : At89 k m v j st)
    (hrk : RegKept m st.data) (hrv : RV m v st.data) :
    Eventually (stepX) (fun st' => (At89 k m v (j + 1) st' ∧ RegKept m st'.data ∧ RV m v st'.data) ∨
      (At104 k m v st' ∧ RegKept m st'.data ∧ RV m v st'.data)) st := by
  obtain ⟨hwf, hm⟩ := env89 hpre hA
  exact walk_then hp w89 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ =>
    .done _ (.inl ⟨turn89 hpre hA hm1 hc.1 hpc1, turn89K hpre hA hrk hm1, turn89Rg hpre hA hrv hm1⟩),
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.mono (lay104Rg hly hpre hA hrk hrv hm1 hc.1 hpc1) fun _ h => .inr h, trivial⟩

end

end

end X86.Pilot.TfB
