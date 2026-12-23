module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColIter

/-!
# `fold_group`'s column loop (x86-64)

`col_loop`: the `N` passes of the column loop of limb `k` and half `h` (`col_iter` each), from
zero accumulators, leave in the accumulators `accReg i` the model's `columnAcc` of the columns
`cols` and the nibble tables `nibbles` (`ProverAsm.Mle.columnAcc`), zero above 256 bits. Column `j`'s
bytes of the half are at `cb + 64 j`; the tables of column `j` (entries `24 j + 8 k` to `+ 7`, two
halves each) at `nb + 1536 j`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Mle

public section

/-- `forRange` of updates at the indices: the update of each index below `n`. -/
theorem forRange_update {β : Type} (g : Nat → β → β) (acc : Nat → β) :
    ∀ n i, forRange n (fun i acc ↦ Function.update acc i (g i (acc i))) acc i =
      if i < n then g i (acc i) else acc i
  | 0, i => by simp
  | n + 1, i => by
    rw [forRange_succ, Function.update_apply]
    by_cases hin : i = n
    · subst hin
      rw [ite_eq_left rfl, forRange_update g acc i i, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
    · rw [ite_eq_right hin, forRange_update g acc n i]
      by_cases hlt : i < n
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- **Accumulator `i` after column `j`** is `colStep` of it. -/
theorem columnStep_apply (nibbles : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8)
    (k h j : Nat) (acc : Nat → BitVec 256) {i : Nat} (hi : i < 8) :
    columnStep nibbles cols k h j acc i = colStep (acc i) (fun p ↦ cols j (32 * h + p))
      (nibbles (24 * j + 8 * k + i) 0) (nibbles (24 * j + 8 * k + i) 1) := by
  have := forRange_update (fun i a ↦ colStep a (fun p ↦ cols j (32 * h + p))
    (nibbles (24 * j + 8 * k + i) 0) (nibbles (24 * j + 8 * k + i) 1)) acc 8 i
  rw [ite_eq_left hi] at this
  exact this

theorem ofNat_inj64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl
    rfl

theorem lt64 {a : Nat} (h : a ≤ 98304) : a < 2 ^ 64 := Nat.lt_of_le_of_lt h (by decide)

end

public section
variable [Host]

/-- **The column loop of limb `k`, half `h`**: from zero accumulators to `columnAcc`. -/
theorem col_loop {blk : List Directive} {off h colsOff : Nat} {nibR : Reg64} {lim : Nat}
    {lbl : Label} (hk : blk.IsInfixAt Host.prog off) (hok : colOk blk h colsOff nibR lim lbl = true)
    (hlbl : Kraken.Labels.label! lbl = Host.addrOf off) (hR : nibR ≠ .rcx ∧ nibR ≠ .rax)
    {N k : Nat} (hN : 0 < N) (hN64 : N ≤ 64) (hlim : lim = if h = 0 then 64 * N else 1536 * N)
    (cols : Nat → Nat → UInt8) (nibbles : Nat → Nat → Nat → UInt8) (st : MachineState)
    (hpc : st.pc = Host.addrOf off)
    (hcnt : if h = 0 then reg st.data .rcx = 0#64 else reg st.data .rax = 0#64)
    (hcnw : NoWrap (colWin h colsOff st.data) (64 * N))
    (hnnw : NoWrap (nibWin h nibR st.data) (1536 * N - 1024))
    (hcols : ∀ j < N, ∀ p < 32, st.data.dmem.get? (colWin h colsOff st.data +
      BitVec.ofNat 64 (64 * j + p)) = some (cols j (32 * h + p)))
    (hnib : ∀ j < N, ∀ t < 16, ∀ p < 32, st.data.dmem.get? (nibWin h nibR st.data +
      BitVec.ofNat 64 (1536 * j + 32 * t + p)) = some (nibbles (24 * j + 8 * k + t / 2) (t % 2) p))
    (hmask : (st.data.zmms.get512 .mm0).setWidth 256 = nibbleMask)
    (hacc : ∀ i < 8, st.data.zmms.get512 (accReg i) = 0#512) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (off + blk.length) ∧
      reg st'.data .rcx = reg st.data .rcx + BitVec.ofNat 64 (64 * N) ∧
      reg st'.data .rax = reg st.data .rax + BitVec.ofNat 64 (1536 * N) ∧
      (∀ r, r ≠ .rcx → r ≠ .rax → reg st'.data r = reg st.data r) ∧
      st'.data.zmms.get512 .mm0 = st.data.zmms.get512 .mm0 ∧
      (∀ i < 8, st'.data.zmms.get512 (accReg i) =
        (columnAcc nibbles cols N k h i).setWidth 512) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df) st := by
  set m0 := st.data with hm0
  let acc : Nat → Nat → BitVec 256 := fun j ↦ forRange j (columnStep nibbles cols k h) fun _ ↦ 0
  -- After `j` passes.
  let I : Nat → MachineState → Prop := fun t s ↦ ∃ j, t = N - j ∧ j < N ∧
    s.pc = Host.addrOf off ∧
    reg s.data .rcx = reg m0 .rcx + BitVec.ofNat 64 (64 * j) ∧
    reg s.data .rax = reg m0 .rax + BitVec.ofNat 64 (1536 * j) ∧
    (∀ r, r ≠ .rcx → r ≠ .rax → reg s.data r = reg m0 r) ∧
    s.data.zmms.get512 .mm0 = m0.zmms.get512 .mm0 ∧
    (∀ i < 8, s.data.zmms.get512 (accReg i) = (acc j i).setWidth 512) ∧
    s.data.dmem = m0.dmem ∧ s.data.df = m0.df
  refine loop I (fun t s ⟨j, ht, hj, hpcs, hcx, hax, hregs, h0, haccs, hmem, hdf⟩ ↦ ?_)
    ⟨0, rfl, hN, hpc, by simp [m0], by simp [m0], fun _ _ _ ↦ rfl, rfl, fun i hi ↦ by rw [hacc i hi]; simp [acc],
      rfl, rfl⟩
  -- The pass's windows.
  have hcw : colWin h colsOff s.data = colWin h colsOff m0 + BitVec.ofNat 64 (64 * j) := by
    unfold colWin
    split_ifs with h0'
    · rw [ite_eq_left h0'] at hcnt
      rw [hregs .rsp (by decide) (by decide), hcx, hcnt]
      ac_rfl
    · rw [hcx]
  have hnw : nibWin h nibR s.data = nibWin h nibR m0 + BitVec.ofNat 64 (1536 * j) := by
    unfold nibWin
    split_ifs with h0'
    · rw [hax, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      ac_rfl
    · rw [ite_eq_right h0'] at hcnt
      rw [hregs nibR hR.1 hR.2, hax, hcnt, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
      ac_rfl
  have hcnt0 : (if h = 0 then 64#64 + reg s.data .rcx else 1536#64 + reg s.data .rax) =
      BitVec.ofNat 64 (if h = 0 then 64 * (j + 1) else 1536 * (j + 1)) := by
    split_ifs with h0'
    · rw [ite_eq_left h0'] at hcnt
      rw [hcx, hcnt, BitVec.zero_add, ← BitVec.ofNat_add]
      congr 1
      omega
    · rw [ite_eq_right h0'] at hcnt
      rw [hax, hcnt, BitVec.zero_add, ← BitVec.ofNat_add]
      congr 1
      omega
  have hnext : cntNext h s.data = BitVec.ofNat 64 lim ↔ j + 1 = N := by
    unfold cntNext
    rw [hcnt0, hlim]
    split_ifs
    · exact (ofNat_inj64 (lt64 (by omega)) (lt64 (by omega))).trans (by omega)
    · exact (ofNat_inj64 (lt64 (by omega)) (lt64 (by omega))).trans (by omega)
  refine (col_iter hk hok hlbl s hpcs (c := fun p ↦ cols j (32 * h + p))
    (T := fun t p ↦ nibbles (24 * j + 8 * k + t / 2) (t % 2) p) (A := acc j) ?_ ?_ ?_ ?_
    (by rw [h0]; exact hmask) haccs).mono
    fun s' ⟨hpc', hcx', hax', hregs', h0', hacc', hmem', hdf'⟩ ↦ ?_
  · rw [hcw]
    unfold NoWrap at hcnw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hnw]
    unfold NoWrap at hnnw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · intro p hp
    rw [hmem, hcw, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcols j hj p hp
  · intro t ht p hp
    rw [hmem, hnw, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
    exact hnib j hj t ht p hp
  -- After the pass.
  have hacc1 : ∀ i < 8, s'.data.zmms.get512 (accReg i) = (acc (j + 1) i).setWidth 512 := by
    intro i hi
    rw [hacc' i hi]
    congr 1
    simp only [acc]
    rw [forRange_succ, columnStep_apply _ _ _ _ _ _ hi]
    have e0 : (2 * i) / 2 = i := by omega
    have e1 : (2 * i + 1) / 2 = i := by omega
    have e2 : (2 * i) % 2 = 0 := by omega
    have e3 : (2 * i + 1) % 2 = 1 := by omega
    simp only [e0, e1, e2, e3]
  have hcx1 : reg s'.data .rcx = reg m0 .rcx + BitVec.ofNat 64 (64 * (j + 1)) := by
    rw [hcx', hcx, show 64 * (j + 1) = 64 * j + 64 by omega, BitVec.ofNat_add]
    ac_rfl
  have hax1 : reg s'.data .rax = reg m0 .rax + BitVec.ofNat 64 (1536 * (j + 1)) := by
    rw [hax', hax, show 1536 * (j + 1) = 1536 * j + 1536 by omega, BitVec.ofNat_add]
    ac_rfl
  have hregs1 : ∀ r, r ≠ .rcx → r ≠ .rax → reg s'.data r = reg m0 r := fun r h1 h2 ↦
    (hregs' r h1 h2).trans (hregs r h1 h2)
  by_cases hend : j + 1 = N
  · refine .inl ⟨by rw [hpc', ite_eq_left (hnext.mpr hend)], by rw [hcx1, hend],
      by rw [hax1, hend], hregs1, h0'.trans h0, fun i hi ↦ by rw [hacc1 i hi, hend]; rfl,
      hmem'.trans hmem, hdf'.trans hdf⟩
  · exact .inr ⟨t - 1, by omega, j + 1, by omega, by omega,
      by rw [hpc', ite_eq_right (fun e ↦ hend (hnext.mp e))], hcx1, hax1, hregs1, h0'.trans h0,
      hacc1, hmem'.trans hmem, hdf'.trans hdf⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
