module

public import ProverX64V3Clmul.Shim.Drop.Hints.Scan

/-!
# The hint map's drop: a full bucket

The drop of the `t`th full bucket, from `b8` (the scan's mask not zero) to `b4` (its bit cleared):

- `b8`, `b9` (`bucket_b8`): the bucket's address from the mask's lowest bit, its `Vec`'s buffer and
  end saved in the frame, the first `RHint` (`El`), or `b17` if there is none (`Bk`);
- `b13` (`elem_b13`): the jump on the `RHint`'s tag through `.LJTI11_0` (`jt_target`), its `String`
  or `Vec` freed if it owns one (`b10`, `b14`, `b15`, `b11`);
- `b12` (`elem_b12`): the next `RHint`, or `b17`; `elems` loops over them by induction;
- `b17`, `b18`, `b19` (`bucket_b17`): the `Vec`'s buffer freed if its capacity is not zero.
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaRHintHashMap

@[expose] public section

/-- **At the `t`th full bucket**: the scan's state, the mask not zero, the bucket's `Vec`'s buffer
at frame `16`, the bucket's end at `32`, the full buckets left at `40`. -/
structure Bk [Kraken.Labels] (m0 : MachineData) (h : BitVec 64) (t g B : Nat) (st : MachineState) :
    Prop where
  scan : Scan m0 h t g B st
  hB : B ≠ 0
  ht : t < itm m0 h
  l16 : LW m0 st.data.dmem 16 (vptr m0 h t)
  l32 : LW m0 st.data.dmem 32 (bk m0 h t + BitVec.ofNat 64 32).toNat
  l40 : LW m0 st.data.dmem 40 (itm m0 h - t)

/-- **At the `j`th `RHint` of the `t`th full bucket**: `Bk`, R14 sixteen bytes into it, R12 the
`RHint`s left. -/
structure El [Kraken.Labels] (m0 : MachineData) (h : BitVec 64) (t g B j : Nat) (st : MachineState) :
    Prop extends Bk m0 h t g B st where
  hj : j < vlen m0 h t
  r14 : st.data.regs.get64 .r14 = elem m0 h t j + BitVec.ofNat 64 16
  r12 : (st.data.regs.get64 .r12).toNat = vlen m0 h t - j

end

public section

/-- The frame words `Bk` reads. -/
theorem Bk.keep [Kraken.Labels] {m0 : MachineData} {h : BitVec 64} {t g B : Nat} {st st' : MachineState}
    (K : Bk m0 h t g B st)
    (hr : ∀ r ∈ [Reg64.rbx, .r13, .rbp, .r15], st'.data.regs.get64 r = st.data.regs.get64 r)
    (hw : ∀ off ∈ [8, 16, 24, 32, 40], wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8) : Bk m0 h t g B st' where
  scan := K.scan.keep hr fun off hoff ↦ hw off (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff ⊢; omega)
  hB := K.hB
  ht := K.ht
  l16 := (hw 16 (by simp)).trans K.l16
  l32 := (hw 32 (by simp)).trans K.l32
  l40 := (hw 40 (by simp)).trans K.l40

/-- The low 16 bits' lowest set bit, two ways. -/
theorem lowest_unique {R a b : Nat} (ha : R.testBit a = true) (hla : ∀ j < a, R.testBit j = false)
    (hb : R.testBit b = true) (hlb : ∀ j < b, R.testBit j = false) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [hlb a h] at ha; cases ha
  · rw [hla b h] at hb; cases hb

/-- A bucket's end, from the group's base and its index in the group. -/
theorem bk_end (c : BitVec 64) (g i : Nat) (hi : 16 * g ≤ i) :
    c - BitVec.ofNat 64 (512 * g) - BitVec.ofNat 64 (32 * (i - 16 * g)) =
      c - BitVec.ofNat 64 (32 * (i + 1)) + BitVec.ofNat 64 32 := by
  have e : 32 * (i + 1) = 512 * g + 32 * (i - 16 * g) + 32 := by omega
  rw [e, BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (512 * g) = x
  generalize BitVec.ofNat 64 (32 * (i - 16 * g)) = y
  bv_omega

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {h : BitVec 64}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState} {t g B : Nat}

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

omit [Host] C in
/-- The blocks up to the `j`th `RHint` of the `t`th full bucket come before the table's. -/
theorem pfx_el {j : Nat} (ht : t < itm m0 h) (hj : j ≤ vlen m0 h t) :
    pre m0 h t ++ ups (rbk m0 h t) j <+: pre m0 h (itm m0 h) := by
  refine List.IsPrefix.trans ?_ (ups_prefix _ (show t + 1 ≤ itm m0 h by omega))
  rw [show ups (bblk m0.dmem (ctl m0 h) (msk m0 h)) (t + 1) = pre m0 h (t + 1) from rfl, ← pfx_vec,
    List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr ((ups_prefix _ hj).trans (List.prefix_append _ _))

omit C in
/-- The `t`th full bucket of the scan: its address, from the mask's lowest bit. -/
theorem bucket_at (I : Scan m0 h t g B st) (hB : B ≠ 0) :
    BinOp.apply .sub .W64 (st.data.regs.get64 .r13)
        (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (st.data.regs.get64 .rbx)) (BitVec.ofNat 64 5)) =
      bk m0 h t + BitVec.ofNat 64 32 := by
  have ht := I.grp.tlt
  obtain ⟨hge, hlt, hb, hlow⟩ := I.grp.hit hB
  have hx : (st.data.regs.get64 .rbx).toNat % 2 ^ 16 ≠ 0 := by rw [I.rbx]; exact hB
  obtain ⟨hcb, hcl, hc16⟩ := ctz32_lo _ hx
  rw [I.rbx] at hcb hcl
  have e := lowest_unique hcb hcl hb hlow
  have hsh := ctzShl _ hc16
  rw [e] at hsh
  have hfi : fiAt m0.dmem (ctl m0 h) (msk m0 h) t = (fi m0.dmem (ctl m0 h) (msk m0 h))[t] := by
    unfold fiAt; rw [List.getD_eq_getElem _ _ ht]
  rw [show BinOp.apply .shl .W32 _ _ = BitVec.ofNat 64 (32 * ((fi m0.dmem (ctl m0 h) (msk m0 h))[t] - 16 * g))
    from BitVec.eq_of_toNat_eq (by
      rw [hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [I.r13, bk_end _ _ _ hge, bk, hfi]
  rfl

end

/-! ## `b8`, `b9`: the bucket -/

omit [Host] in
theorem b8_split : b8.take 5 ≠ [] ∧ b8.drop 5 ≠ [] ∧ 5 + (b8.drop 5).length = b8.length := by
  decide

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

/-- **`b8`, `b9`**: the `t`th full bucket's address, its `Vec`'s buffer and end saved; no `RHint`,
`b17` (`Bk`); else the first `RHint` (`El`, at `b13`). -/
theorem bucket_b8 (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h t) st)
    (I : Scan m0 h t g B st) (hB : B ≠ 0) (h40 : LW m0 st.data.dmem 40 (itm m0 h - t))
    (hpc : st.pc = Host.addrOf (k + b8Offset)) {R : MachineState → Prop}
    (empty : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h t) st' → Bk m0 h t g B st' →
      vlen m0 h t = 0 → st'.pc = Host.addrOf (k + b17Offset) → Eventually (step1 Host.exe) R st')
    (first : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h t) st' → El m0 h t g B 0 st' →
      st'.pc = Host.addrOf (k + b13Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have ht : t < itm m0 h := by have := I.grp.tlt; rwa [C.fi_len] at this
  have hd : pre m0 h t <+: pre m0 h (itm m0 h) := ups_prefix _ (by omega)
  obtain ⟨hs1, hs2, hs3⟩ := b8_split
  -- `b8.take 5`: the bucket's end in RCX.
  refine C.run T (infix_take b8_in_code 5) hs1 (q8a_exit ▸ q8a.run) (fun _ h ↦ by cases h)
    (wf0 (ret := 0) (C.frmOk T)) (m_n T.rsp 0) (by rw [q8a_mem]; simp) ⟨q8a_regs.1, rfl⟩ hpc
    fun st1 T1 hm1 hfw1 hpc1 ↦ ?_
  obtain ⟨-, hrcx1, hk1⟩ := q8a_regs
  have hw1 : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st1.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw1 off hle (by rw [q8a_mem]; simp)
  have hr1 : ∀ r ∈ [Reg64.rbx, .r13, .r15, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm1.regs r _ (hk1 r hr)
  have I1 : Scan m0 h t g B st1 := I.keep (fun r hr ↦ hr1 r (reg_sub (by decide) hr)) fun off hoff ↦
    hw1 off (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl <;> decide)
  have ercx : st1.data.regs.get64 .rcx = bk m0 h t + BitVec.ofNat 64 32 := by
    rw [hm1.regs _ _ hrcx1]
    exact bucket_at I hB
  simp only [PcOk] at hpc1
  rw [List.length_take_of_le (by omega), Nat.add_assoc] at hpc1
  -- `b8.drop 5`: the buffer and the end saved, the length tested.
  have hwf2 := wf1 (ret := 0) (a := (bk m0 h t, 32)) (C.frmOk T1) (C.bkArea T1 hd ht)
  refine C.run T1 (infix_drop b8_in_code 5) hs2 (q8b_exit ▸ q8b.run) (fun _ h ↦ by cases h) hwf2
    (m_bk T1.rsp 0 ercx) (by rw [q8b_mem]; decide) ⟨q8b_regs.1, rfl⟩ hpc1 fun st2 T2 hm2 hfw2 hpc2 ↦ ?_
  obtain ⟨-, hr12, hk2⟩ := q8b_regs
  have hw2 : ∀ off ∈ [8, 24, 40], wordOf st2.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st1.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hoff ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl <;> exact hfw2 _ (by decide) (by rw [q8b_mem]; decide)
  have hr2 : ∀ r ∈ [Reg64.rbx, .r13, .r15, .rbp], st2.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ hm2.regs r _ (hk2 r hr)
  have hbw : ∀ off, off + 8 ≤ 32 → wordOf st1.data.dmem (bk m0 h t + BitVec.ofNat 64 off) 8 =
      wordOf m0.dmem (bk m0 h t + BitVec.ofNat 64 off) 8 := fun off ho ↦ C.bk_word T1 hd ht ho (by decide)
  have hl : ∀ {off : Nat}, off + 8 ≤ 32 → (E m0 st1.data [(bk m0 h t, 32)]).load 1 off 8 =
      BitVec.ofNat 64 (wordOf m0.dmem (bk m0 h t + BitVec.ofNat 64 off) 8) := fun ho ↦ by
    rw [load_rest (r := 0) rfl, hbw _ ho]
  have K : Bk m0 h t g B st2 := {
    scan := I1.keep (fun r hr ↦ hr2 r (reg_sub (by decide) hr)) fun off hoff ↦ hw2 off (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff ⊢; omega)
    hB := hB
    ht := ht
    l16 := by
      unfold LW
      rw [loc_written hm2 rfl (by decide) (v := .load 1 16 8) (by rw [q8b_mem]; decide)]
      show ((E m0 st1.data [(bk m0 h t, 32)]).load 1 16 8).toNat = _
      rw [hl (by decide), toNat_ofNat_word]
      rfl
    l32 := by
      unfold LW
      rw [loc_written hm2 rfl (by decide) (v := .ptr 1 32) (by rw [q8b_mem]; decide)]
      rfl
    l40 := (hw2 40 (by simp)).trans ((hw1 40 (by decide)).trans h40) }
  have hlen : (E m0 st1.data [(bk m0 h t, 32)]).load 1 24 8 = BitVec.ofNat 64 (vlen m0 h t) := by
    rw [hl (by decide)]; rfl
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 24 8) (.load 1 24 8)) (.lit 0)).eval
      (E m0 st1.data [(bk m0 h t, 32)]) = decide (vlen m0 h t = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hlen, and_self_eq0, toNat_field]
  simp only [PcOk, hc] at hpc2
  by_cases hv : vlen m0 h t = 0
  · simp only [hv, decide_true, ↓reduceIte, C.lbl label_12_at, label_12_eq] at hpc2
    exact empty st2 T2 K hv hpc2
  · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
    rw [Nat.add_assoc, Nat.add_assoc, hs3, b8_next] at hpc2
    -- `b9`: the first `RHint`.
    refine C.run T2 b9_in_code (List.cons_ne_nil _ _) (q9_exit ▸ q9.run) (fun _ h ↦ by cases h)
      (wf0 (ret := 0) (C.frmOk T2)) (m_n T2.rsp 0) (by rw [q9_mem]; simp) ⟨q9_regs.1, rfl⟩ hpc2
      fun st3 T3 hm3 hfw3 hpc3 ↦ ?_
    obtain ⟨-, hr14, hk3⟩ := q9_regs
    have hw3 : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st3.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
        wordOf st2.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw3 off hle (by rw [q9_mem]; simp)
    have hr3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15, .rbp], st3.data.regs.get64 r = st2.data.regs.get64 r :=
      fun r hr ↦ hm3.regs r _ (hk3 r hr)
    simp only [PcOk, C.lbl label_7_at, label_7_eq] at hpc3
    refine first st3 T3 {
      toBk := K.keep (fun r hr ↦ hr3 r (reg_sub (by decide) hr)) fun off hoff ↦ hw3 off (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide)
      hj := by omega
      r14 := by
        rw [hm3.regs _ _ hr14]
        show BinOp.apply .add .W64 ((E m0 st2.data []).load 0 16 8) (BitVec.ofNat 64 16) = _
        rw [load_frameN K.l16]
        simp only [BinOp.apply, low_W64, ext_W64, elem, Nat.mul_zero, BitVec.add_zero]
      r12 := by
        rw [hr3 _ (by simp), hm2.regs _ _ hr12]
        show ((E m0 st1.data [(bk m0 h t, 32)]).load 1 24 8).toNat = _
        rw [hlen, toNat_field, Nat.sub_zero] } hpc3

end

end

end ProverX64V3Clmul.Shim.Drop.Hints
