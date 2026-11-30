module

public import X86.Pilot.IsaFromGTurn

/-!
# `Program::from`: a store

From the store loop's head at column `j < 14` (`AtS`): the bounds check (refuted: the row is below `16 n`), the copy's
slot `j - 2` stored at `stacked[(3 + j - 2) n + pc]`, the head at `j + 1`. `M1.storeP`: `M1` through a store into
`stacked`'s block; `curF_store`: the model's next column.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From

@[expose] public section

/-- Row `3 + w`, column `pc`, as the binary counts it. -/
theorem idx_eq (n pc w : Nat) : 3 * n + pc + w * n = pc + (3 + w) * n := by
  rw [Nat.add_mul]
  omega

theorem idx_mod {n pc r : Nat} (hpc : pc < n) : (pc + r * n) % n = pc ∧ (pc + r * n) / n = r := by
  have hn : 0 < n := by omega
  refine ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpc], ?_⟩
  rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hpc, Nat.zero_add]

theorem idx_uniq {n i pc r : Nat} (h1 : i % n = pc) (h2 : i / n = r) : i = pc + r * n := by
  have := Nat.mod_add_div i n
  rw [h1, h2, Nat.mul_comm] at this
  omega

section
variable [XHost]

/-- **The model's next column**: column `w + 1` stores slot `w` of instruction `pc`'s tuple at its row. -/
theorem curF_store (m : MachineData) {pc w : Nat} (hpc : pc < nOf m) (hw : w < 13) :
    ∀ i, curF m pc (w + 1) i =
      if i = pc + (3 + w) * nOf m then (tupM m pc).getD w 0 else curF m pc w i := by
  intro i
  obtain ⟨h1, h2⟩ := idx_mod (r := 3 + w) hpc
  unfold curF
  by_cases hi : i = pc + (3 + w) * nOf m
  · subst hi
    simp only [h1, h2, ↓reduceIte]
    simp only [show ¬pc < pc by omega, false_or, show 3 + w < 3 + (w + 1) by omega, and_self, ↓reduceIte]
    unfold stv
    rw [h1, h2]
    simp only [show 3 ≤ 3 + w by omega, show 3 + w < 16 by omega, and_self, ↓reduceIte]
    rw [show 3 + w - 3 = w by omega]
    rfl
  · simp only [hi, ↓reduceIte]
    by_cases hc : i % nOf m = pc ∧ i / nOf m = 3 + w
    · exact absurd (idx_uniq hc.1 hc.2) hi
    · have : (i % nOf m < pc ∨ i % nOf m = pc ∧ i / nOf m < 3 + (w + 1)) ↔
          (i % nOf m < pc ∨ i % nOf m = pc ∧ i / nOf m < 3 + w) := by omega
      simp only [this]

end

section
variable [AllocModel] [XHost]

/-- `stacked`'s word `idx`, as numbers. -/
def ER (P : BitVec 64) (idx : Nat) (q : BitVec 64) : Prop :=
  (P + BitVec.ofNat 64 (8 * idx)).toNat ≤ q.toNat ∧ q.toNat < (P + BitVec.ofNat 64 (8 * idx)).toNat + 8

omit [XHost] in
/-- A byte of `stacked`'s word `idx` was not data memory at the entry. -/
theorem er_none {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hM : M1 m P cur d) {idx : Nat}
    (hidx : idx < 16 * nOf m) {q : BitVec 64} (hq : ER P idx q) : m.dmem.get? q = none := by
  obtain ⟨fnw, ffr, -, -⟩ := hM.fresh
  unfold NoWrap at fnw
  have hA : (P + BitVec.ofNat 64 (8 * idx)).toNat = P.toNat + 8 * idx := toNat_add_ofNat _ _ (by omega)
  obtain ⟨h1, h2⟩ := hq
  rw [hA] at h1 h2
  have hq : q = P + BitVec.ofNat 64 (q.toNat - P.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [hq]
  exact ffr _ (by omega)

/-- The caller's words miss `stacked`'s words. -/
theorem ws_notER {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d)
    {idx : Nat} (hidx : idx < 16 * nOf m) :
    ∀ p ∈ ws1 m P, ∀ j < 8, ¬ER P idx (B G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj hx
  obtain ⟨fM, -, -⟩ := Pre.fr0 hpre (Kept.refl m.dmem)
  have ho := ws1_off m P p hp
  have := er_none hM hidx hx
  rw [← add_ofNat_add] at this
  have h2 := fM (p.1 + j) (by omega)
  rw [this] at h2
  exact absurd h2 (by decide)

/-- **`M1` through writes in the stack and a store** of `v` into `stacked`'s word `idx`. -/
theorem M1.storeP {m d d' : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m)
    (hM : M1 m P cur d) {idx : Nat} (hidx : idx < 16 * nOf m) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem (fun q => X q ∨ ER P idx q))
    (hX : ∀ q, X q → InRange (K m) (stack + 1800) q) (hcf : CallFrame m (B G m) (ws1 m P) d')
    (hk : Kept d.dmem d'.dmem) {v : BitVec 64}
    (hv : _root_.X86.word d'.dmem (P + BitVec.ofNat 64 (8 * idx)) = v) {cur' : Nat → BitVec 64}
    (hc : ∀ i < 16 * nOf m, cur' i = if i = idx then v else cur i) : M1 m P cur' d' := by
  obtain ⟨fnw, ffr, fmap, fg⟩ := hM.fresh
  have pn := fnw
  unfold NoWrap at pn
  have hA : (P + BitVec.ofNat 64 (8 * idx)).toNat = P.toNat + 8 * idx := toNat_add_ofNat _ _ (by omega)
  have kg := hpre.kG
  have kn := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  have g := fg
  unfold NoWrap at kn b0
  unfold Apart at kg g
  have hg : ∀ i < size, ¬(X (base + BitVec.ofNat 64 i) ∨ ER P idx (base + BitVec.ofNat 64 i)) :=
    fun i hi hx => by
      have hb : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hx with hx | ⟨h1, h2⟩
      · have h1 := hX _ hx
        rw [inK_iff hpre, hb] at h1
        omega
      · rw [hA, hb] at h1 h2
        omega
  have hlv := MallocKit.live_eq hf hg
  refine ⟨hcf, (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => hq.elim (fun hq => .inl (hX q hq))
    fun hq => .inr (.inr (er_none hM hidx hq)), hM.p0, ⟨fnw, ffr, fmap.of_kept hk, fg⟩, by rw [hlv]; exact hM.lvP,
    fun i hi => ?_, fun q hq => by rw [hlv]; exact hM.lv q hq⟩
  rw [hc i hi]
  by_cases he : i = idx
  · subst he
    simp only [↓reduceIte]
    exact hv
  · simp only [he, ↓reduceIte]
    rw [hf.word fun j hj hx => ?_]
    · exact hM.cont i hi
    rw [← add_ofNat_add] at hx
    have hb : (P + BitVec.ofNat 64 (8 * i + j)).toNat = P.toNat + (8 * i + j) := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | ⟨h1, h2⟩
    · have := inK_data hpre (hX _ hx)
      rw [ffr _ (by omega)] at this
      exact absurd this (by decide)
    · rw [hA, hb] at h1 h2
      have : i < idx ∨ idx < i := by omega
      omega

/-- **A store** at column `j < 14`. -/
theorem sturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {P : BitVec 64} {pc j : Nat}
    {st : MachineState} (hA : AtS k m P pc j st) (hj : j < 14) :
    Eventually (stepX) (AtS k m P pc (j + 1)) st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have b16 := g.b16
  have hlt := hA.lt
  have j2 := hA.j2
  obtain ⟨S0, S1, hw, hc, hsp, hks, hww⟩ := s_some j2 hj
  unfold sCommon at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  -- The row.
  have hrow : 3 * nOf m + pc + (j - 2) * nOf m = pc + (3 + (j - 2)) * nOf m := idx_eq _ _ _
  have hlt16 : pc + (3 + (j - 2)) * nOf m < 16 * nOf m := by
    have : (3 + (j - 2)) * nOf m + nOf m ≤ 16 * nOf m := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  generalize hidx : pc + (3 + (j - 2)) * nOf m = idx at hrow hlt16
  obtain ⟨fnw, ffr, fmap, fg⟩ := hA.mid.fresh
  have pn := fnw
  unfold NoWrap at pn
  have hAn : (P + BitVec.ofNat 64 (8 * idx)).toNat = P.toNat + 8 * idx := toNat_add_ofNat _ _ (by omega)
  obtain ⟨fM, fN, -⟩ := Pre.fr0 hpre hA.mid.cf.kept
  obtain ⟨fM0, -, -⟩ := Pre.fr0 hpre (Kept.refl m.dmem)
  have aM : Mapped st.data.dmem (P + BitVec.ofNat 64 (8 * idx)) 8 := fmap.shift (by omega)
  have aN : NoWrap (P + BitVec.ofNat 64 (8 * idx)) 8 := by unfold NoWrap; omega
  have aF : ∀ i < 8, m.dmem.get? (P + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 i) = none := fun i hi => by
    rw [← add_ofNat_add]
    exact ffr _ (by omega)
  have hap : Apart (B G m) 464 (P + BitVec.ofNat 64 (8 * idx)) 8 :=
    (fresh_apart aF aN fM0 (by decide) (by decide)).symm
  let E := Env.ofMachine st.data [(B G m, 464), (P + BitVec.ofNat 64 (8 * idx), 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨aM, aN⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match E (SS j) st.data := by
    match_with using [SS] [hA.rsp, hA.rax] [b16]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 8)) =
        (P + BitVec.ofNat 64 (8 * idx)) + BitVec.ofInt 64 0
    rw [show st.data.regs.get64 .r14 = P from hA.r14, show st.data.regs.get64 .rcx = _ from hA.rcx, hrow]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
    rw [BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ hA.ip hm
    ⟨fun st0 ⟨_, hc0, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h := hc0.1
    simp only [bC, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rw [show E.regs .rcx = st.data.regs.get64 .rcx from rfl, show E.regs .r15 = st.data.regs.get64 .r15 from rfl,
      show st.data.regs.get64 .rcx = _ from hA.rcx, show st.data.regs.get64 .r15 = _ from hA.r15, hrow,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
    simp only [Width.bits] at h
    have := hpre.nLe
    omega_only [h, this, hlt16]
  -- The store.
  have hf := frR hm1 hwf hww (r := 1) rfl (by decide)
  have hv : _root_.X86.word st1.data.dmem (P + BitVec.ofNat 64 (8 * idx)) = (tupM m pc).getD (j - 2) 0 := by
    have h := hm1.word hwf (r := 1) (sz := 8) (o := 0) (by rw [c5]; rfl) rfl (by decide)
    rw [BitVec.add_zero] at h
    rw [h, c1, show (Sym.load 0 (280 + 8 * j) 8).eval E = E.load 0 (280 + 8 * j) 8 from rfl,
      load_eq (r := 0) rfl fM (by omega), show 280 + 8 * j = 296 + 8 * (j - 2) by omega, hA.cp _ (by omega)]
  have hfE : SameOutside st.data.dmem st1.data.dmem (ER P idx) := hf.mono fun q ⟨p, hp, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    exact ⟨by omega, by omega⟩
  have hM1 := hA.mid.storeP hpre hlt16 (X := fun _ => False) (hfE.mono fun q hq => .inr hq) (fun _ h => h.elim)
    (hA.mid.cf.keep hfE (ws_notER hpre hA.mid hlt16) hm1.df (hm1.kept hwf)) (hm1.kept hwf) hv
    (cur' := curF m pc (j + 1 - 2)) fun i _ => by
      rw [show j + 1 - 2 = j - 2 + 1 by omega, curF_store m hlt (by omega) i, hidx]
  refine ⟨hpc1, hlt, by omega, by omega, (reg_of hm1 hsp).trans (eval_ptr rfl 16), reg_of hm1 c2, ?_,
    (reg_all hm1 hks (q := .rsi) (by simp)).trans hA.rsi, (reg_all hm1 c4 (q := .r12) (by simp)).trans hA.r12,
    (reg_all hm1 c4 (q := .r13) (by simp)).trans hA.r13, (reg_all hm1 c4 (q := .r14) (by simp)).trans hA.r14,
    (reg_all hm1 c4 (q := .r15) (by simp)).trans hA.r15, fun s hs => ?_, hM1⟩
  · refine (reg_of hm1 c3).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .rcx) = _
    rw [show st.data.regs.get64 .r12 = _ from hA.r12, show st.data.regs.get64 .rcx = _ from hA.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    rw [show j + 1 - 2 = (j - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  · rw [hf.word fun i hi hx => ?_]
    · exact hA.cp s hs
    obtain ⟨p, hp, h1, h2⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    have hB := hap
    unfold Apart at hB
    rw [← add_ofNat_add] at h1 h2
    rw [bo hpre (by omega)] at h1 h2
    omega

end

end

end X86.Pilot.IsaFrom
