module

public import ProverX64V3Clmul.Pool.Leaves.BlockCopy

/-!
# `build_leaves`' trampoline: a copy's tail, and the levels after it

- `lv1B_get`, `lv2B_get`, `stB_succ_get`: the levels after each copy, buffer by buffer;
- `Ok.lvAt_full`: a part copied whole, the levels with it written (`lvAt_of_copy`);
- `Ok.copyTail`: `memcpy` of a copy's tail, then a cut with the part copied whole.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock writeAt size_writeAt)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of eq_add_of_inRange)
open LeanVM.Parameters (E)

public section

/-! ## The levels after each copy -/

section
variable {y : LeavesJob} {t ci j : Nat}

theorem lv1B_get {l s : Nat} (hl : l < 3) (h : (l, s) ≠ (0, (blkOf y t j).side)) :
    (lv1B y t ci j).get l s = (stB y t ci j).1.get l s := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · have : s ≠ (blkOf y t j).side := fun e ↦ h (by rw [e])
    simp [lv1B, Levels.get, this]
  · simp [lv1B, Levels.get]
  · simp [lv1B, Levels.get]

theorem lv1B_set :
    (lv1B y t ci j).get 0 (blkOf y t j).side =
      writeAt ((stB y t ci j).1.get 0 (blkOf y t j).side) (cPos y t ci j 0) (lvsB y t ci j) := by
  simp [lv1B, Levels.get, cPos]

theorem lv2B_get {l s : Nat} (hl : l < 3) (h : (l, s) ≠ (1, (blkOf y t j).side)) :
    (lv2B y t ci j).get l s = (lv1B y t ci j).get l s := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · simp [lv2B, lv1B, Levels.get]
  · have : s ≠ (blkOf y t j).side := fun e ↦ h (by rw [e])
    simp [lv2B, lv1B, Levels.get, this]
  · simp [lv2B, lv1B, Levels.get]

theorem lv2B_set :
    (lv2B y t ci j).get 1 (blkOf y t j).side =
      writeAt ((lv1B y t ci j).get 1 (blkOf y t j).side) (cPos y t ci j 1) (f4B y t ci j) := by
  simp [lv2B, lv1B, Levels.get, cPos]

theorem stB_succ_get (hj : j < (grpOf y t).length) {l s : Nat} (hl : l < 3)
    (h : (l, s) ≠ (2, (blkOf y t j).side)) :
    (stB y t ci (j + 1)).1.get l s = (lv2B y t ci j).get l s := by
  rw [stB_succ' hj]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · simp [lv2B, lv1B, Levels.get]
  · simp [lv2B, lv1B, Levels.get]
  · have : s ≠ (blkOf y t j).side := fun e ↦ h (by rw [e])
    simp [lv2B, lv1B, Levels.get, this]

theorem stB_succ_set (hj : j < (grpOf y t).length) :
    (stB y t ci (j + 1)).1.get 2 (blkOf y t j).side =
      writeAt ((lv2B y t ci j).get 2 (blkOf y t j).side) (cPos y t ci j 2) (f16B y t ci j) := by
  rw [stB_succ' hj]
  simp [Levels.get, lv2B, lv1B, cPos]

/-- The buffers' sizes, kept by a write of one of them. -/
theorem sizes_write {lv lv' : Levels} (hsz : ∀ l < 3, ∀ s < 3, (lv.get l s).size = y.levelLen l s)
    {l s pos : Nat} {src : Array (Option E)}
    (hother : ∀ l' < 3, ∀ s' < 3, (l', s') ≠ (l, s) → lv'.get l' s' = lv.get l' s')
    (hset : lv'.get l s = writeAt (lv.get l s) pos src) :
    ∀ l' < 3, ∀ s' < 3, (lv'.get l' s').size = y.levelLen l' s' := fun l' hl' s' hs' ↦ by
  by_cases he : (l', s') = (l, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [hset, size_writeAt, hsz l' hl' s' hs']
  · rw [hother l' hl' s' hs' he, hsz l' hl' s' hs']

theorem sizes_stB : ∀ l < 3, ∀ s < 3, ((stB y t ci j).1.get l s).size = y.levelLen l s := by
  intro l hl s hs
  rw [size_stB]
  rcases l with _ | _ | _ | l
  · simp [noLevels, Levels.get, LeavesJob.levelLen]
  · simp [noLevels, Levels.get, LeavesJob.levelLen]
  · simp [noLevels, Levels.get, LeavesJob.levelLen]
  · omega

theorem sizes_lv1B : ∀ l < 3, ∀ s < 3, ((lv1B y t ci j).get l s).size = y.levelLen l s :=
  sizes_write sizes_stB (fun _ hl _ _ h ↦ lv1B_get hl h) lv1B_set

theorem sizes_lv2B : ∀ l < 3, ∀ s < 3, ((lv2B y t ci j).get l s).size = y.levelLen l s :=
  sizes_write sizes_lv1B (fun _ hl _ _ h ↦ lv2B_get hl h) lv2B_set

end

/-! ## A part copied whole -/

section
variable [Host] {x : Ctx}

/-- **A part copied whole**: the levels `lv'`, copy `l`'s levels with its part written, are in
memory. -/
theorem Ok.lvAt_full (hx : Ok x) {l ci j : Nat} {g : Nat → BitVec 64} {d : MachineData} (hl : l < 3)
    (h : PCb x l (cN x.y (tk g) l) ci j g d)
    (hsz : ∀ l' < 3, ∀ s < 3, ((cLv x.y (tk g) ci j l).get l' s).size = x.y.levelLen l' s) {lv' : Levels}
    (hother : ∀ l' < 3, ∀ s' < 3, (l', s') ≠ (l, (blkOf x.y (tk g) j).side) →
      lv'.get l' s' = (cLv x.y (tk g) ci j l).get l' s')
    (hset : lv'.get l (blkOf x.y (tk g) j).side =
      writeAt ((cLv x.y (tk g) ci j l).get l (blkOf x.y (tk g) j).side) (cPos x.y (tk g) ci j l)
        (cPart x.y (tk g) ci j l)) :
    LvAt x.y (bef x (tk g)) lv' d.dmem := by
  obtain ⟨hC, -, -, hlc, h1, h4, h16, -, hs⟩ := h
  have hj : j < (grpOf x.y (tk g)).length := hC.2.2.2.2.2.1
  have hw := written_B (ci := ci) hx.filled hj
  have hfit := hx.copyFit hC (l := l)
  have hap := fun l hl s hs ↦ (hx.inv.2.2.2.2.2.2.2.2.2 l hl s hs).2.2.2
  have e : ∀ {a : Array (Option E)}, 24 * a.size = cN x.y (tk g) l →
      LvCopy x.y (bef x (tk g)) (cLv x.y (tk g) ci j l) (cDst x.y (tk g) ci j l) (off x.fb (cSo l))
        (24 * a.size) d.dmem := fun h2 ↦ by rw [h2]; exact hlc
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · refine lvAt_of_copy hx.fit hap hl hs hsz hother hset ?_ (by rw [cPart, size_lvsB]; exact hw.1) (a := stage x) ?_ h1
    · rw [cPart, size_lvsB]; simpa using hfit
    · exact e (by rw [cPart, size_lvsB, cN_eq]; simp)
  · refine lvAt_of_copy hx.fit hap hl hs hsz hother hset ?_ (by rw [cPart, size_f4B]; exact hw.2.1) (a := stage4 x) ?_ h4
    · rw [cPart, size_f4B]; simpa using hfit
    · exact e (by rw [cPart, size_f4B, cN_eq]; simp)
  · refine lvAt_of_copy hx.fit hap hl hs hsz hother hset ?_ (by rw [show cPart x.y (tk g) ci j 2 = f16B x.y (tk g) ci j from rfl, size_f16B]; exact hw.2.2) (a := stage16 x) ?_ h16
    · rw [show cPart x.y (tk g) ci j 2 = f16B x.y (tk g) ci j from rfl, size_f16B]; simpa using hfit
    · exact e (by rw [show cPart x.y (tk g) ci j 2 = f16B x.y (tk g) ci j from rfl, size_f16B, cN_eq]; simp)

end

/-! ## A copy's tail -/

section
variable [Host] {k : Nat} {x : Ctx}

omit [Host] in
theorem noWrap_sub {D : BitVec 64} {N c : Nat} (h : NoWrap D N) (hc : c ≤ N) :
    NoWrap (D + BitVec.ofNat 64 c) (N - c) := by
  unfold NoWrap at h ⊢
  rcases Nat.lt_or_ge c N with hlt | hge
  · rw [toNat_add_ofNat_of (by omega)]; omega
  · have := (D + BitVec.ofNat 64 c).isLt; omega

omit [Host] in
theorem cHB_le {y : LeavesJob} {t ci j l : Nat} : cH y t ci j l + cB y t ci j l ≤ cN y t l := by
  have : cH y t ci j l ≤ cN y t l := Nat.min_le_left _ _
  unfold cB; omega

omit [Host] in
theorem cHB_mod8 {y : LeavesJob} {t ci j l : Nat} (h8 : (cDst y t ci j l).toNat % 8 = 0) :
    (cH y t ci j l + cB y t ci j l) % 8 = 0 := by
  have h1 : cN y t l % 8 = 0 := by rw [cN_eq]; omega
  have h2 := toAlign_mod8 h8
  have h3 : cH y t ci j l % 8 = 0 := by
    unfold cH
    rcases Nat.le_total (cN y t l) (toAlign (cDst y t ci j l).toNat) with h | h
    · rw [Nat.min_eq_left h]; exact h1
    · rw [Nat.min_eq_right h]; exact h2
  have h4 : cB y t ci j l % 64 = 0 := by unfold cB; omega
  omega

/-- **Copy `l`'s tail**: `memcpy` of the bytes after its 64-byte blocks, then `B` with the part
copied whole, or a stop entry. -/
theorem Ok.copyTail (hx : Ok x) (hms : MemcpySpec x.S') {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own)) (hArs : A.rs = rsB) (hAl : A.labels = labsAt)
    (hAd : A.dirty = [(0, 0, fsz)]) (hAb : A.born = []) {l ci j : Nat} (hl : l < 3)
    (h0 : PCb x l (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l) ci j g st1.data)
    (hin : ∀ p, x.y.inputs p → st1.data.dmem.get? p = x.m0.dmem.get? p)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hok : callOk2 [] [] [] A B 12 S limF [] [] = true)
    (hBrs : B.rs = rsB) (hBd : B.dirty = [(0, 0, fsz)]) (hBal : B.aliases = blockAl)
    (hbd : ∀ d : MachineData, x.y.ReadsAt d.dmem → ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2)
    (hrdi : reg st1.data .rdi = cDst x.y (tk g) ci j l + BitVec.ofNat 64 (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l))
    (hrsi : reg st1.data .rsi = off x.fb (cSo l) + BitVec.ofNat 64 (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l))
    (hrdx : (reg st1.data .rdx).toNat = cN x.y (tk g) l - (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l))
    (hP : ∀ d2 : MachineData, PCb x l (cN x.y (tk g) l) ci j g d2 → x.y.ReadsAt d2.dmem → P' g d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k x.m0 fsz x.Out NoH B P' g st2 (rtRel x.σ0.own) ∨ AtStop st2) st1 := by
  obtain ⟨hC, hrt, hdf, -, -, -, -, -, hs⟩ := id h0
  have hcN : cH x.y (tk g) ci j l + cB x.y (tk g) ci j l ≤ cN x.y (tk g) l := cHB_le
  obtain ⟨h8, hnw, hout⟩ := hx.dstOut hC hs hl
  unfold NoWrap at hnw
  have hc8 := cHB_mod8 h8
  obtain ⟨h192, hso⟩ := cSo_fit l (y := x.y) (t := tk g)
  obtain ⟨hap, hapR⟩ := hx.dstApart hC hs hl (n := cN x.y (tk g) l - (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l))
    (by omega) hc8
  have hsrc : off x.fb (cSo l) + BitVec.ofNat 64 (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l) =
      off x.fb (cSo l + (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l)) := by
    rw [off, off, ProverAsm.Witness.X64.Tramp.add_ofNat_add]
  rw [hsrc] at hrsi hap
  have hDo : ∀ i < cN x.y (tk g) l - (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l),
      x.y.Out (cDst x.y (tk g) ci j l + BitVec.ofNat 64 (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l) +
        BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]; exact hout _ (by omega)
  have e0 : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ gOf_var rfl
  refine (hx.memcpyCall hms hA hArs hAl hAd hAb hC hrt hdf hm hpc hi hrsp hok hBrs hBd hrdi hrsi hrdx
      (by omega) hDo (noWrap_sub (by unfold NoWrap; omega) hcN) hap hapR
      fun st2 hcp hso2 hk2 _ hdf2 ↦ ?_).mono fun st2 h ↦ by rwa [e0] at h
  have hin2 := hx.inputs_copy hin hDo hso2
  have hr2 : x.y.ReadsAt st2.data.dmem := hx.reads hin2
  rw [e0]
  refine ⟨by rw [hBal]; exact blockAl_ok hBrs hC hr2, hbd _ hr2, hP _ ?_ hr2⟩
  have hp := hx.pcbStep h0 hl (n := cN x.y (tk g) l - (cH x.y (tk g) ci j l + cB x.y (tk g) ci j l))
    (d' := st2.data) (by rw [hsrc]; exact hcp) hso2 hk2 (hdf2.trans hdf.symm) (by omega)
  rwa [Nat.add_sub_cancel' hcN] at hp

end

end

end ProverX64V3Clmul.Pool.Leaves
