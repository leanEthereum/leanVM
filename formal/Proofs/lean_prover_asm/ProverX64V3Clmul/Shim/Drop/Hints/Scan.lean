module

public import ProverX64V3Clmul.Shim.Drop.Hints.Env

/-!
# The hint map's drop: the scan of the groups

The scan's state between buckets (`Scan`): the mask of the group's full buckets left in BX's low
16 bits, the group's bucket base in R13, the next group's control bytes in RBP, the jump table in
R15, the map and the bucket mask in the frame. The blocks:

- `b5` (`scan_b5`): the count of full buckets left saved at RSP + 32, then the next bucket if the
  mask is not zero, else the next groups;
- `b6`, `b7` (`scan_next`): the next groups until one has a full bucket, by induction on the
  groups left;
- `b4` (`scan_b4`): the bucket's bit cleared and the count one less: the next bucket, or the end.

`scan_to8` puts `b5` to `b7` together: from `b5` to the next bucket's `b8`.
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaRHintHashMap

@[expose] public section

/-- **The scan's registers and locals**, `t` full buckets done, in group `g` with the mask `B`. -/
structure Scan [Kraken.Labels] (m0 : MachineData) (h : BitVec 64) (t g B : Nat) (st : MachineState) :
    Prop where
  rbx : (st.data.regs.get64 .rbx).toNat % 2 ^ 16 = B
  r13 : st.data.regs.get64 .r13 = ctl m0 h - BitVec.ofNat 64 (512 * g)
  rbp : st.data.regs.get64 .rbp = ctl m0 h + BitVec.ofNat 64 (16 * g + 16)
  r15 : st.data.regs.get64 .r15 = jtA
  l8 : LW m0 st.data.dmem 8 h.toNat
  l24 : LW m0 st.data.dmem 24 (msk m0 h)
  grp : GrpInv m0.dmem (ctl m0 h) (msk m0 h) t g B
  hg : 16 * g ≤ msk m0 h

end

public section

theorem infix_take {α : Type} {b c : List α} {j : Nat} (h : b.IsInfixAt c j) (n : Nat) :
    (b.take n).IsInfixAt c j :=
  (List.take_prefix n b).trans h

theorem infix_drop {α : Type} {b c : List α} {j : Nat} (h : b.IsInfixAt c j) (n : Nat) :
    (b.drop n).IsInfixAt c (j + n) := by
  unfold List.IsInfixAt at *
  simpa [List.drop_drop, Nat.add_comm] using h.drop n

theorem r13_next (c : BitVec 64) (g : Nat) :
    BitVec.ofNat 64 18446744073709551104 + (c - BitVec.ofNat 64 (512 * g)) =
      c - BitVec.ofNat 64 (512 * (g + 1)) := by
  rw [show 512 * (g + 1) = 512 * g + 512 by omega, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (512 * g) = x
  bv_omega

theorem rbp_next (c : BitVec 64) (g : Nat) :
    c + BitVec.ofNat 64 (16 * g + 16) + BitVec.ofInt 64 16 = c + BitVec.ofNat 64 (16 * (g + 1) + 16) := by
  rw [show 16 * (g + 1) + 16 = (16 * g + 16) + 16 by omega, BitVec.ofNat_add (16 * g + 16) 16,
    ← BitVec.add_assoc]
  rfl

/-- A register of `nS` but RSP is its atom. -/
theorem nS_reg {r : Reg64} (h : r ≠ .rsp) : nS.reg r = some (.reg r) := by
  cases r <;> first | rfl | exact absurd rfl h

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {h : BitVec 64}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState} {t g B : Nat}

omit [Host] in
theorem Scan.keep [Kraken.Labels] {st' : MachineState} (I : Scan m0 h t g B st)
    (hr : ∀ r ∈ [Reg64.rbx, .r13, .rbp, .r15], st'.data.regs.get64 r = st.data.regs.get64 r)
    (hw : ∀ off ∈ [8, 24], wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8) : Scan m0 h t g B st' where
  rbx := by rw [hr _ (by simp)]; exact I.rbx
  r13 := by rw [hr _ (by simp)]; exact I.r13
  rbp := by rw [hr _ (by simp)]; exact I.rbp
  r15 := by rw [hr _ (by simp)]; exact I.r15
  l8 := by unfold LW; rw [hw _ (by simp)]; exact I.l8
  l24 := by unfold LW; rw [hw _ (by simp)]; exact I.l24
  grp := I.grp
  hg := I.hg

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

/-- **A block that is not a call**, from `S0` in the environment `E` of `rest`, its writes in the
locals: `Tail` after it, and the frame's words it does not write as before. -/
theorem Cx.run (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st) {rest : List Blk} {ret : BitVec 64}
    {S0 S' : SState} {bt : List Directive} {j : Nat} {x : Exit} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Isa.IsaRHintHashMap.code j) (hne : bt ≠ []) (hx : exec bt S0 = some (S', x))
    (hnc : ∀ l, x ≠ .call l) (hwf : (E m0 st.data rest ret).WF) (hm : Match (E m0 st.data rest ret) S0 st.data)
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 8 + hF.L)
    (hrsp : S'.reg .rsp = S0.reg .rsp ∧ (S0.reg .rsp).isSome = true) (hpc : st.pc = Host.addrOf (k + j))
    (cont : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' →
      Match (E m0 st.data rest ret) S' st'.data →
      (∀ off, off + 8 ≤ hF.P + 16 → (∀ w ∈ S'.mem, w.r = 0 ∧ (w.off + w.n ≤ off ∨ off + 8 ≤ w.off)) →
        wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
          wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8) →
      PcOk (E m0 st.data rest ret) x (Host.addrOf (k + j + bt.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  T.write C.V C.P C.hdk (hk.trans C.hp.1 hne) hx hnc hwf hm rfl rfl hw hrsp hpc
    fun st' B' hm' _ hpc' ↦ cont st' B' hm'
      (fun _ hle hw' ↦ loc_kept hwf hm' rfl C.V.frm_noWrap hle hw') hpc'

/-- The label of a block of the drop: its address. -/
theorem Cx.lbl {l : Label} {j : Nat} (hl : Isa.IsaRHintHashMap.code[j]? = some (.label l)) :
    Kraken.label! l = Host.addrOf (k + j) :=
  C.hp.label hl

end

/-! ## `b5`: the count saved, the mask tested -/

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

/-- **`b5`**: the count of full buckets left saved at RSP + 32; the mask not zero, the bucket
(`b8`), else the next group (`b6`). -/
theorem scan_b5 (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st) (I : Scan m0 h t g B st)
    {n : Nat} (hrcx : (st.data.regs.get64 .rcx).toNat = n) (hpc : st.pc = Host.addrOf (k + b5Offset))
    {R : MachineState → Prop}
    (hit : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → Scan m0 h t g B st' →
      LW m0 st'.data.dmem 40 n → B ≠ 0 → st'.pc = Host.addrOf (k + b8Offset) →
      Eventually (step1 Host.exe) R st')
    (miss : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → Scan m0 h t g B st' →
      LW m0 st'.data.dmem 40 n → B = 0 → st'.pc = Host.addrOf (k + b6Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := wf0 (ret := 0) (C.frmOk T)
  refine C.run T b5_in_code (List.cons_ne_nil _ _) (q5_exit ▸ q5.run) (fun _ h ↦ by cases h) hwf
    (m_n T.rsp 0) (by rw [q5_mem]; decide) ⟨q5_regs _ (by simp), rfl⟩ hpc fun st' B' hm' hfw hpc' ↦ ?_
  have hreg : ∀ r ∈ [Reg64.rbx, .rcx, .r13, .r15, .rbp], st'.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm'.regs r _ ((q5_regs r (reg_sub (by decide) hr)).trans (nS_reg (reg_ne (by decide) hr)))
  have I' : Scan m0 h t g B st' := I.keep
    (fun r hr ↦ hreg r (reg_sub (by decide) hr))
    (fun off hoff ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl <;> exact hfw _ (by decide) (by rw [q5_mem]; decide))
  have h40 : LW m0 st'.data.dmem 40 n := by
    unfold LW
    rw [loc_written hm' rfl (by decide) (v := .reg .rcx) (by rw [q5_mem]; decide)]
    exact hrcx
  have hc : (SBool.not (.cmp .eq .W16 (.bin .and .W16 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval
      (E m0 st.data []) = !decide (B = 0) := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [andZero, I.rbx]
  simp only [PcOk, hc] at hpc'
  by_cases hB : B = 0
  · simp only [hB, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b5_next] at hpc'
    exact miss st' B' I' h40 hB hpc'
  · simp only [hB, decide_false, Bool.not_false, ↓reduceIte, C.lbl label_5_at, label_5_eq] at hpc'
    exact hit st' B' I' h40 hB hpc'

end

/-! ## `b6`, `b7`: the next groups -/

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

/-- Group `g`'s control bytes, `16 g` at most the mask: their address, 16-aligned. -/
theorem Cx.grp_al {g : Nat} (hg : 16 * g ≤ msk m0 h) :
    (ctl m0 h + BitVec.ofNat 64 (16 * g)).toNat = (ctl m0 h).toNat + 16 * g ∧
      (ctl m0 h + BitVec.ofNat 64 (16 * g)).toNat % 16 = 0 := by
  obtain ⟨-, h2⟩ := C.table_nat
  have ha : (ctl m0 h).toNat % 16 = 0 := by
    show (BitVec.ofNat 64 (fieldOf m0.dmem h 0)).toNat % 16 = 0
    rw [toNat_field]
    exact (C.tab C.mask).2.1
  have e : (ctl m0 h + BitVec.ofNat 64 (16 * g)).toNat = (ctl m0 h).toNat + 16 * g :=
    toNat_add_of_lt (by omega)
  exact ⟨e, by rw [e]; omega⟩

/-- A byte of group `g`'s control bytes: the table's, `bucketFull` of its bucket. -/
theorem Cx.grp_byte (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st)
    (hd : d <+: pre m0 h (itm m0 h)) {g j : Nat} (hg : 16 * g ≤ msk m0 h) (hj : j < 16) :
    decide (((st.data.dmem.get? (ctl m0 h + BitVec.ofNat 64 (16 * g) + BitVec.ofNat 64 j)).getD 0).toNat < 0x80) =
      bucketFull m0.dmem (ctl m0 h) (16 * g + j) := by
  rw [C.tbl_get T hd ((C.group_in hg).inRange (C.V.blk C.table_mem).2.2 hj), add_add_ofNat]
  rfl

/-- **`b6`**: on to `b7`. -/
theorem scan_b6 (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st) (I : Scan m0 h t g B st) {n : Nat}
    (h40 : LW m0 st.data.dmem 40 n) (hpc : st.pc = Host.addrOf (k + b6Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → Scan m0 h t g B st' →
      LW m0 st'.data.dmem 40 n → st'.pc = Host.addrOf (k + b7Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine C.run T b6_in_code (List.cons_ne_nil _ _) (q6_exit ▸ q6.run) (fun _ h ↦ by cases h)
    (wf0 (ret := 0) (C.frmOk T)) (m_n T.rsp 0) (by rw [q6_mem]; simp) ⟨q6_regs _ (by simp), rfl⟩ hpc
    fun st' T' hm' hfw hpc' ↦ ?_
  have hreg : ∀ r ∈ [Reg64.rbx, .r13, .rbp, .r15], st'.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm'.regs r _ ((q6_regs r (reg_sub (by decide) hr)).trans (nS_reg (reg_ne (by decide) hr)))
  have hw : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw off hle (by rw [q6_mem]; simp)
  refine cont st' T' (I.keep hreg fun off hoff ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl <;> exact hw _ (by decide)) ((hw 40 (by decide)).trans h40) ?_
  simp only [PcOk] at hpc'
  rw [hpc', Nat.add_assoc, b6_next]

/-- **`b7`**: the next group's mask, the scan's registers moved on a group; its mask zero, `b7`
again, else the bucket (`b8`). -/
theorem scan_b7 (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st) (I : Scan m0 h t g 0 st)
    (hd : d <+: pre m0 h (itm m0 h)) {n : Nat} (h40 : LW m0 st.data.dmem 40 n)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) {R : MachineState → Prop}
    (cont : ∀ st' B', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → Scan m0 h t (g + 1) B' st' →
      LW m0 st'.data.dmem 40 n →
      st'.pc = Host.addrOf (k + (if B' = 0 then b7Offset else b8Offset)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hft := I.grp.tlt
  have hmiss := I.grp.miss rfl
  have hfm := (fi_getElem_mem hft).1
  have hg1 : 16 * (g + 1) ≤ msk m0 h := by omega
  have hal := C.grp_al hg1
  have hwf := wf1 (ret := 0) (a := (ctl m0 h + BitVec.ofNat 64 (16 * (g + 1)), 16)) (C.frmOk T) (C.grpArea T hd hg1)
  have hrbp : st.data.regs.get64 .rbp = ctl m0 h + BitVec.ofNat 64 (16 * (g + 1)) := I.rbp
  refine C.run T b7_in_code (List.cons_ne_nil _ _) (q7_exit ▸ q7.run) (fun _ h ↦ by cases h) hwf
    (m_g7 T.rsp 0 hrbp hal.2) (by rw [q7_mem]; simp) ⟨q7_regs.1, rfl⟩ hpc fun st' T' hm' hfw hpc' ↦ ?_
  obtain ⟨-, hrbp7, hr13, hrbx, hr15⟩ := q7_regs
  have hw : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw off hle (by rw [q7_mem]; simp)
  -- The next group's mask.
  generalize hx : (grpMsk 1).eval (E m0 st.data [(ctl m0 h + BitVec.ofNat 64 (16 * (g + 1)), 16)]) = x
  have hbits : ∀ j < 16, (nlo x).testBit j = bucketFull m0.dmem (ctl m0 h) (16 * (g + 1) + j) :=
    fun j hj ↦ by rw [← hx]; exact (nlo_grp 1 hj).trans (C.grp_byte T hd hg1 hj)
  have I' : Scan m0 h t (g + 1) (nlo x) st' := {
    rbx := by rw [hm'.regs _ _ hrbx, ← hx]; exact mergeXor_lo _ _
    r13 := by
      rw [hm'.regs _ _ hr13]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 _) (st.data.regs.get64 .r13) = _
      rw [I.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact r13_next _ _
    rbp := by
      rw [hm'.regs _ _ hrbp7]
      exact rbp_next _ _
    r15 := by rw [hm'.regs _ _ hr15]; exact I.r15
    l8 := (hw 8 (by decide)).trans I.l8
    l24 := (hw 24 (by decide)).trans I.l24
    grp := I.grp.next rfl (nlo_lt x) hbits
    hg := hg1 }
  refine cont st' (nlo x) T' I' ((hw 40 (by decide)).trans h40) ?_
  have hc : (SBool.cmp .eq .W16 (.bin .xor .W16 (grpMsk 1) (.lit 18446744073709551615)) (.lit 0)).eval
      (E m0 st.data [(ctl m0 h + BitVec.ofNat 64 (16 * (g + 1)), 16)]) = decide (nlo x = 0) := by
    rw [← hx]
    exact xorZero _
  simp only [PcOk, hc] at hpc'
  by_cases hB : nlo x = 0
  · simp only [hB, decide_true, ↓reduceIte, C.lbl label_4_at, label_4_eq] at hpc' ⊢
    exact hpc'
  · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b7_next] at hpc' ⊢
    exact hpc'


/-- **The next groups** (`b7`, by induction on the groups left), to the bucket (`b8`). -/
theorem scan_loop7 (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st) (I : Scan m0 h t g 0 st)
    (hd : d <+: pre m0 h (itm m0 h)) {n : Nat} (h40 : LW m0 st.data.dmem 40 n)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) {R : MachineState → Prop}
    (cont : ∀ st' g' B', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → Scan m0 h t g' B' st' →
      LW m0 st'.data.dmem 40 n → B' ≠ 0 → st'.pc = Host.addrOf (k + b8Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨N, hN⟩ : ∃ N, msk m0 h - 16 * g = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing g st with
  | _ N ih =>
  refine scan_b7 C T I hd h40 hpc fun st' B' T' I' h40' hpc' ↦ ?_
  by_cases hB : B' = 0
  · subst hB
    simp only [↓reduceIte] at hpc'
    exact ih (msk m0 h - 16 * (g + 1)) (by have := I'.hg; omega) T' I' h40' hpc' rfl
  · simp only [hB, ↓reduceIte] at hpc'
    exact cont st' (g + 1) B' T' I' h40' hB hpc'

/-- **From `b5` to the next bucket** (`b8`): the scan's mask, or the next groups'. -/
theorem scan_to8 (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st) (I : Scan m0 h t g B st)
    (hd : d <+: pre m0 h (itm m0 h)) {n : Nat} (hrcx : (st.data.regs.get64 .rcx).toNat = n)
    (hpc : st.pc = Host.addrOf (k + b5Offset)) {R : MachineState → Prop}
    (cont : ∀ st' g' B', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → Scan m0 h t g' B' st' →
      LW m0 st'.data.dmem 40 n → B' ≠ 0 → st'.pc = Host.addrOf (k + b8Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  scan_b5 C T I hrcx hpc (fun st' T' I' h40 hB hpc' ↦ cont st' g B T' I' h40 hB hpc')
    fun st' T' I' h40 hB hpc' ↦ by
      subst hB
      exact scan_b6 C T' I' h40 hpc' fun st2 T2 I2 h402 hpc2 ↦ scan_loop7 C T2 I2 hd h402 hpc2 cont

/-! ## `b4`: the bucket done -/

/-- **`b4`**: the bucket's bit cleared, the count one less; the last bucket done, the end (`b20`),
else the next (`b5`). -/
theorem scan_b4 (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st) (I : Scan m0 h t g B st)
    (hB : B ≠ 0) (h40 : LW m0 st.data.dmem 40 (itm m0 h - t)) (hpc : st.pc = Host.addrOf (k + b4Offset))
    {R : MachineState → Prop}
    (last : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → LW m0 st'.data.dmem 8 h.toNat →
      LW m0 st'.data.dmem 24 (msk m0 h) → t + 1 = itm m0 h → st'.pc = Host.addrOf (k + b20Offset) →
      Eventually (step1 Host.exe) R st')
    (next : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' →
      Scan m0 h (t + 1) g (B &&& (B - 1)) st' → (st'.data.regs.get64 .rcx).toNat = itm m0 h - (t + 1) →
      st'.pc = Host.addrOf (k + b5Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlt : t < itm m0 h := by have := I.grp.tlt; rwa [C.fi_len] at this
  have hitm : itm m0 h < 2 ^ 64 := fieldOf_lt _ _ _
  refine C.run T b4_in_code (List.cons_ne_nil _ _) (q4_exit ▸ q4.run) (fun _ h ↦ by cases h)
    (wf0 (ret := 0) (C.frmOk T)) (m_n T.rsp 0) (by rw [q4_mem]; simp) ⟨q4_regs.1, rfl⟩ hpc
    fun st' T' hm' hfw hpc' ↦ ?_
  obtain ⟨-, hrbx, hrcx, hkeep⟩ := q4_regs
  have hw : ∀ off, off + 8 ≤ hF.P + 16 → wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 := fun off hle ↦ hfw off hle (by rw [q4_mem]; simp)
  have hreg : ∀ r ∈ [Reg64.r13, .r15, .rbp], st'.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm'.regs r _ (hkeep r hr)
  have hl40 := load_frameN (rest := []) (ret := 0) h40
  have hcx : (st'.data.regs.get64 .rcx).toNat = itm m0 h - (t + 1) := by
    rw [hm'.regs _ _ hrcx]
    show (BinOp.apply .sub .W64 ((E m0 st.data []).load 0 40 8) (BitVec.ofNat 64 1)).toNat = _
    rw [hl40, sub1_toNat (by omega) (by omega)]
    omega
  have hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 0 40 8) (.lit 1)) (.lit 0)).eval (E m0 st.data []) =
      decide (t + 1 = itm m0 h) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 ((E m0 st.data []).load 0 40 8) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hl40, sub1_eq0 (by omega) (by omega)]
    simp only [decide_eq_decide]
    omega
  simp only [PcOk, hc] at hpc'
  by_cases hl : t + 1 = itm m0 h
  · simp only [hl, decide_true, ↓reduceIte, C.lbl label_15_at, label_15_eq] at hpc'
    exact last st' T' ((hw 8 (by decide)).trans I.l8) ((hw 24 (by decide)).trans I.l24) hl hpc'
  · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b4_next] at hpc'
    have hlt' : t + 1 < (fi m0.dmem (ctl m0 h) (msk m0 h)).length := by rw [C.fi_len]; omega
    refine next st' T' {
      rbx := by
        rw [hm'.regs _ _ hrbx]
        have := I.rbx
        exact (clr_lo (st.data.regs.get64 .rbx) (by omega)).trans (by rw [this])
      r13 := (hreg _ (by simp)).trans I.r13
      rbp := (hreg _ (by simp)).trans I.rbp
      r15 := (hreg _ (by simp)).trans I.r15
      l8 := (hw 8 (by decide)).trans I.l8
      l24 := (hw 24 (by decide)).trans I.l24
      grp := I.grp.clear hB hlt'
      hg := I.hg } hcx hpc'

end

end

end ProverX64V3Clmul.Shim.Drop.Hints
