module

public import X86.Auto.WCommitDefs
public import X86.Pilot.SOCArgs

/-!
# `commit`: `commit_words`' precondition at the call, from the views

The call's state `d` (`CallAt`): RSP 32 below the entry's, the argument registers, `log_inv_rate` and `lane_major`
pushed above the return slot, only the window written. `preC`: `WhirCommit.Pre SX d`. `argsOf d` is `argsC m` but for
the message read from `d`, which the window's writes leave as at the entry (`argsD`).
-/

namespace X86.Auto.WCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.WhirCommit (Args Blk LevelAt Pre Res)
open X86.Pilot.KeccakF (tbl rcL)
open X86.Pilot.PermuteAvx2 (m0L m1L)

@[expose] public section

section
variable [XHostV] [AllocModel] {SX : Nat} {m d : MachineData}

/-- The state at `commit_words`' entry. -/
structure CallAt (SX : Nat) (m d : MachineData) : Prop where
  rsp : rspOf d = rspOf m - BitVec.ofNat 64 32
  df : d.df = false
  rdi : reg d .rdi = reg m .rdi
  rsi : reg d .rsi = reg m .rsi
  rdx : reg d .rdx = reg m .rdx
  rcx : reg d .rcx = BitVec.ofNat 64 (nl m)
  r8 : reg d .r8 = 64#64
  r9 : reg d .r9 = BitVec.ofNat 64 (lnOf m - 6 + lirOf m)
  lir : word d.dmem (rspOf d + BitVec.ofNat 64 8) = BitVec.ofNat 64 (lirOf m)
  lm : d.dmem.get? (rspOf d + BitVec.ofNat 64 16) = some 1
  kept : Kept m.dmem d.dmem
  wr : Wr SX m d.dmem

theorem PreV.e51 (h : PreV SX m) : lnOf m - 6 + lirOf m < 51 := by
  have := h.bnd
  refine Nat.lt_of_not_le fun hc => ?_
  have h2 : 2 ^ 51 ≤ 2 ^ (lnOf m - 6 + lirOf m) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem PreV.len0 (h : PreV SX m) : 0 < lenOf m := by
  have := h.ml
  have h1 := h.nl1
  have h2 : 0 < 2 ^ (lnOf m - 6) := Nat.two_pow_pos _
  rw [this]
  exact Nat.mul_pos h1 h2

theorem PreV.nl_lt (h : PreV SX m) : nl m < 2 ^ 64 := by have := h.nl64; omega

theorem PreV.lir_lt (_h : PreV SX m) : lirOf m < 2 ^ 64 := (reg m .r8).isLt

theorem PreV.ld_lt (h : PreV SX m) : lnOf m - 6 + lirOf m < 2 ^ 64 := by have := h.e51; omega

theorem PreV.mr_eq (h : PreV SX m) : (argsC m).mr = 2 ^ (lnOf m - 6) := by
  show lenOf m / nl m = _
  rw [h.ml]
  exact Nat.mul_div_cancel_left _ (by have := h.nl1; omega)

omit [XHostV] [AllocModel] in
theorem CallAt.W (c : CallAt SX m d) : X86.Pilot.WhirCommit.W SX d = Wc SX m := by
  unfold X86.Pilot.WhirCommit.W Wc
  rw [c.rsp, BitVec.sub_sub, ← BitVec.ofNat_add]
  congr 2
  omega

omit [XHostV] [AllocModel] in
theorem CallAt.rsp_nat (c : CallAt SX m d) (hs : 32 ≤ (rspOf m).toNat) : (rspOf d).toNat = (rspOf m).toNat - 32 := by
  rw [c.rsp, toNat_below hs]

/-- A read-only cell misses the window. -/
theorem PreV.ro_win (h : PreV SX m) {y : Rng} (hy : y ∈ ro m) {a : BitVec 64} (ha : In y a) {n : Nat}
    (hn : n ≤ 1168 + SX) : ¬InRange (Wc SX m) n a := fun hr =>
  not_in_ap (h.sep.ro (Wc SX m, 1168 + SX) (by simp [own]) y hy) (h.sep.nw _ (by simp [own]))
    (h.sep.nw y (List.mem_append_right _ hy)) (InRange.mono hr hn) ha

theorem PreV.cell0 (h : PreV SX m) :
    Mapped m.dmem (Wc SX m) (1168 + SX) ∧ NoWrap (Wc SX m) (1168 + SX) ∧ Apart (Wc SX m) (1168 + SX) base size :=
  h.sep.cell (c := (Wc SX m, 1168 + SX)) (by simp [own])

theorem PreV.cellO (h : PreV SX m) : Mapped m.dmem (outP m) 64 ∧ NoWrap (outP m) 64 ∧ Apart (outP m) 64 base size :=
  h.sep.cell (c := (outP m, 64)) (by simp [own])

theorem PreV.cellM (h : PreV SX m) :
    Mapped m.dmem (msgP m) (8 * lenOf m) ∧ NoWrap (msgP m) (8 * lenOf m) ∧ Apart (msgP m) (8 * lenOf m) base size :=
  h.sep.cell (c := (msgP m, 8 * lenOf m)) (by simp [ro])

theorem PreV.wO (h : PreV SX m) : Apart (Wc SX m) (1168 + SX) (outP m) 64 :=
  (h.sep.ap_own (i := 0) (j := 1) rfl rfl (by decide)).apart (by dsimp only; omega) (Nat.succ_pos _)

theorem PreV.wM (h : PreV SX m) : Apart (msgP m) (8 * lenOf m) (Wc SX m) (1168 + SX) :=
  h.sep.apart_ro (x := (Wc SX m, 1168 + SX)) (y := (msgP m, 8 * lenOf m)) (by simp [own]) (by simp [ro])
    (by dsimp only; omega) (by have := h.len0; dsimp only; omega)

theorem PreV.oM (h : PreV SX m) : Apart (msgP m) (8 * lenOf m) (outP m) 64 :=
  h.sep.apart_ro (x := (outP m, 64)) (y := (msgP m, 8 * lenOf m)) (by simp [own]) (by simp [ro])
    (Nat.succ_pos _) (by have := h.len0; dsimp only; omega)

theorem PreV.apW (h : PreV SX m) {y : Rng} (hy : y ∈ ro m) (hp : 0 < y.2) :
    Apart y.1 y.2 (Wc SX m) (1168 + SX) :=
  h.sep.apart_ro (x := (Wc SX m, 1168 + SX)) (y := y) (by simp [own]) hy (by dsimp only; omega) hp

theorem PreV.apO (h : PreV SX m) {y : Rng} (hy : y ∈ ro m) (hp : 0 < y.2) : Apart y.1 y.2 (outP m) 64 :=
  h.sep.apart_ro (x := (outP m, 64)) (y := y) (by simp [own]) hy (Nat.succ_pos _) hp

omit [XHostV] [AllocModel] in
theorem apart_shr {a b : BitVec 64} {n N n' : Nat} (h : Apart a n b N) (h' : n' ≤ N) : Apart a n b n' := by
  unfold Apart at *
  omega

omit [XHostV] [AllocModel] in
theorem apart_shl {a b : BitVec 64} {n N n' : Nat} (h : Apart a N b n) (h' : n' ≤ N) : Apart a n' b n := by
  unfold Apart at *
  omega

/-- The arguments at the call. -/
theorem argsD (hv : PreV SX m) (c : CallAt SX m d) :
    X86.Pilot.WhirCommit.argsOf d =
      { argsC m with msg := fun i => word d.dmem (msgP m + BitVec.ofNat 64 (8 * i)) } := by
  have e1 : (reg d .rcx).toNat = nl m := by
    rw [c.rcx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv.nl_lt
  have e3 : (reg d .r9).toNat = lnOf m - 6 + lirOf m := by
    rw [c.r9, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv.ld_lt
  have e4 : (word d.dmem (rspOf d + BitVec.ofNat 64 8)).toNat = lirOf m := by
    rw [c.lir, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv.lir_lt
  have e5 : (reg d .rdx).toNat = lenOf m := by unfold lenOf; rw [c.rdx]
  have e6 : (reg d .r8).toNat = 64 := by rw [c.r8]; rfl
  have e7 : X86.Pilot.WhirCommit.msgP d = msgP m := c.rsi
  have e8 : ((d.dmem.get? (rspOf d + BitVec.ofNat 64 16)).getD 0 != 0) = true := by rw [c.lm]; rfl
  unfold X86.Pilot.WhirCommit.argsOf
  simp only [X86.Pilot.WhirCommit.mlOf, e1, e3, e4, e5, e6, e7, e8, argsC]

/-- **`commit_words`' precondition** at the call. -/
theorem preC (hv : PreV SX m) (c : CallAt SX m d) : Pre SX d := by
  have hs := hv.sp
  have hal := hv.al
  have hW := c.W (SX := SX) (m := m) (d := d)
  have hO : X86.Pilot.WhirCommit.outOf d = outP m := c.rdi
  have hMp : X86.Pilot.WhirCommit.msgP d = msgP m := c.rsi
  have hMl : X86.Pilot.WhirCommit.mlOf d = lenOf m := by
    unfold X86.Pilot.WhirCommit.mlOf lenOf; rw [c.rdx]
  have hk := c.kept
  have hr := c.rsp_nat (m := m) (d := d) (by omega)
  have ha := argsD hv c
  have hc0 := hv.cell0
  have hcO := hv.cellO
  have hcM := hv.cellM
  have win : ∀ y ∈ ro m, ∀ i < y.2, ¬InRange (Wc SX m) (1160 + SX) (y.1 + BitVec.ofNat 64 i) := fun y hy i hi =>
    hv.ro_win hy (in_off y.1 hi) (by omega)
  have apwin : ∀ y ∈ ro m, 0 < y.2 → Apart y.1 y.2 (X86.Pilot.WhirCommit.W SX d) (SX + 1152) := fun y hy hp => by
    rw [hW]; exact apart_shr (hv.apW hy hp) (by omega)
  have apout : ∀ y ∈ ro m, 0 < y.2 → Apart y.1 y.2 (X86.Pilot.WhirCommit.outOf d) 64 := fun y hy hp => by
    rw [hO]; exact hv.apO hy hp
  have apreg : ∀ y ∈ ro m, Apart y.1 y.2 base size := fun y hy => hv.sep.reg y (List.mem_append_right _ hy)
  have mrc : (tbl rcL, 192) ∈ ro m := by simp [ro]
  have mm0 : (tbl m0L, 32) ∈ ro m := by simp [ro]
  have mm1 : (tbl m1L, 32) ∈ ro m := by simp [ro]
  have men : (tbl X86.Pilot.HashMany.endL, 8) ∈ ro m := by simp [ro]
  have miv : (F64Inv.T, 128) ∈ ro m := by simp [ro]
  have mzs : (tbl X86.Pilot.WhirCommit.zsL, 200) ∈ ro m := by simp [ro]
  have tabAp : ∀ (b : BitVec 64) (n : Nat), (∀ y ∈ ro m, 0 < y.2 → Apart y.1 y.2 b n) →
      X86.Pilot.HashManyCall.TabsAp b n := fun b n h =>
    ⟨h _ mrc (Nat.succ_pos _), h _ mm0 (Nat.succ_pos _), h _ mm1 (Nat.succ_pos _), h _ men (Nat.succ_pos _)⟩
  have hX : ∀ q, InRange (Wc SX m) (1160 + SX) q → InRange (Wc SX m) (1168 + SX) q := fun q h =>
    InRange.mono h (by omega)
  refine {
    sp := (by omega),
    al := (by omega),
    wMap := ?_,
    wNw := ?_,
    wG := ?_,
    df := c.df,
    oMap := ?_,
    oNw := ?_,
    oW := ?_,
    oG := ?_,
    mMap := ?_,
    mNw := ?_,
    mW := ?_,
    mG := ?_,
    mO := ?_,
    rw0 := ?_,
    rwl := ?_,
    lirl := ?_,
    ml := ?_,
    bnd := ?_,
    tabs := ?_,
    tW := tabAp _ _ apwin,
    tO := tabAp _ _ apout,
    tG := tabAp _ _ (fun y hy _ => apreg y hy),
    ivAt := ?_,
    ivNw := hv.sep.nw _ (List.mem_append_right _ miv),
    ivW := apwin _ miv (Nat.succ_pos _),
    ivO := apout _ miv (Nat.succ_pos _),
    ivG := apreg _ miv,
    zAt := ?_,
    zNw := hv.sep.nw _ (List.mem_append_right _ mzs),
    zW := apwin _ mzs (Nat.succ_pos _),
    zO := apout _ mzs (Nat.succ_pos _),
    zG := apreg _ mzs,
    img := ?_,
    imgSep := ?_,
    lir1 := ?_ }
  · rw [hW]; exact (hc0.1.mono (by omega)).of_kept hk
  · rw [hW]; exact hc0.2.1.mono (by omega)
  · rw [hW]; exact apart_shl hc0.2.2 (by omega)
  · rw [hO]; exact hcO.1.of_kept hk
  · rw [hO]; exact hcO.2.1
  · rw [hO, hW]; exact apart_shr hv.wO.symm (by omega)
  · rw [hO]; exact hcO.2.2
  · rw [hMp, hMl]; exact hcM.1.of_kept hk
  · rw [hMp, hMl]; exact hcM.2.1
  · rw [hMp, hMl, hW]; exact apart_shr hv.wM (by omega)
  · rw [hMp, hMl]; exact hcM.2.2
  · rw [hMp, hMl, hO]; exact hv.oM
  · rw [ha]; exact hv.nl1
  · rw [ha]; exact hv.nl64
  · rw [ha]; exact Nat.le_add_left _ _
  · rw [ha]
    show lenOf m = nl m * 2 ^ (lnOf m - 6 + lirOf m - lirOf m)
    rw [Nat.add_sub_cancel]; exact hv.ml
  · rw [ha]; exact hv.bnd
  · exact hv.tabs.keep c.wr (fun i hi => win _ mrc i (by simpa using hi)) (fun i hi => win _ mm0 i hi)
      (fun i hi => win _ mm1 i hi) (fun i hi => win _ men i hi)
  · exact X86.Pilot.HashManyCall.BytesAt.keep hv.ivAt c.wr
      (fun i hi => win _ miv i (by simpa [F64Inv.stepBytes_length] using hi))
  · exact X86.Pilot.HashManyCall.BytesAt.keep hv.zAt c.wr
      (fun i hi => win _ mzs i (by rwa [List.length_replicate] at hi))
  · exact X86.Loaded.of_sameOutside hv.img c.wr (hv.imgSep.imp fun _ _ _ h i hi hx => h i hi (.inl (hX _ hx)))
  · refine hv.imgSep.imp fun _ _ _ h i hi hr => h i hi ?_
    rcases hr with h1 | h1 | h1
    · rw [hW] at h1; exact .inl (InRange.mono h1 (by omega))
    · exact .inr (.inl h1)
    · rw [hO] at h1; exact .inr (.inr h1)
  · rw [ha]; exact hv.lir1

end

end

end X86.Auto.WCommit
