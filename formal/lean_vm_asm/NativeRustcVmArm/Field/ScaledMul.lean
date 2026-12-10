module

public import NativeRustcVmArm.Field.ScaledMul.Exec
public import NativeRustcVmArm.Field.Norm
public import NativeRustcVmArm.Spec.Scaled
public import NativeRustcVm.MemLemmas

/-!
# `Scaled::mul` on AArch64

`scaledMul_spec`: rustc's `Scaled::mul(&self, a)`, placed anywhere in the program, reads one
entry of each of the 22 tables, at the window of `a`'s limb the table belongs to, and returns their
sum, `Model.Scaled.mul s a` for the `s` the tables hold; a leaf that writes no memory.

An `eor` tree is the `xor` of its leaves (`eval_leaves`), which a permutation keeps
(`xorAll_perm`); the leaves are the entries' limbs (`eval_entS`: window `j` of the limb times 16,
`idx_toNat`), whose `xor` window by window is the model's sum (`xorAll_expL`).
-/

namespace NativeRustcVmArm.Field.ScaledMul

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Model.Scaled NativeRustcVm.Field
  NativeRustcVmArm.Vm.ScaledMul NativeRustcVmArm.Arrays

@[expose] public section

/-- The model's sum after the windows below `n`. -/
def upTo (s : Scaled) (a : EW) (n : Nat) : EW :=
  (List.range n).foldl (fun product j ↦
    product + (s.tables.getD j #[]).getD (windowOf a.c0 j) 0 +
      (s.tables.getD (scaledWindows + j) #[]).getD (windowOf a.c1 j) 0) 0

end

public section

theorem partial_succ (s : Scaled) (a : EW) (n : Nat) :
    upTo s a (n + 1) = upTo s a n + (s.tables.getD n #[]).getD (windowOf a.c0 n) 0 +
      (s.tables.getD (scaledWindows + n) #[]).getD (windowOf a.c1 n) 0 := by
  rw [upTo, List.range_succ, List.foldl_append]
  rfl

theorem windowOf_lt (c : UInt64) (j : Nat) : windowOf c j < 64 := by
  unfold windowOf
  have := UInt64.toNat_lt (c >>> (scaledWindow * j).toUInt64 % 64)
  rw [UInt64.toNat_mod] at *
  exact Nat.mod_lt _ (by decide)

/-- Window `j` as rustc extracts it. -/
theorem idx_toNat (x : BitVec 64) {j : Nat} (hj : j < 11) :
    (match j with
      | 0 => BinOp.apply .and .W64 x (BitVec.ofNat 64 63)
      | j => UnOp.apply (.ubfm (6 * j) (min (6 * j + 5) 63)) .W64 x).toNat =
      windowOf (UInt64.ofBitVec x) j := by
  simp only [windowOf, UInt64.toNat_mod, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec,
    scaledWindow]
  interval_cases j <;>
    simp [BinOp.apply, UnOp.apply, evalUBFM, BitVec.take, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and,
      show ∀ a : Nat, a &&& 63 = a % 64 from fun a ↦ Nat.and_two_pow_sub_one_eq_mod a 6] <;> omega

variable [Labels]

theorem eval_idxS (env : Env) (r : XReg) {j : Nat} (hj : j < 11) :
    ((idxS r j).eval env).toNat = windowOf (UInt64.ofBitVec (env.regs r)) j := by
  rw [← idx_toNat (env.regs r) hj]
  cases j <;> rfl

/-- The `xor` of the leaves' values. -/
def xorAll (env : Env) (l : List Sym) : BitVec 64 := l.foldr (fun s acc ↦ s.eval env ^^^ acc) 0

theorem xorAll_append (env : Env) (l₁ l₂ : List Sym) :
    xorAll env (l₁ ++ l₂) = xorAll env l₁ ^^^ xorAll env l₂ := by
  induction l₁ with
  | nil => simp [xorAll]
  | cons a l ih =>
    simp only [xorAll, List.cons_append, List.foldr_cons] at *
    rw [ih, BitVec.xor_assoc]

theorem xorAll_perm (env : Env) {l₁ l₂ : List Sym} (h : l₁.Perm l₂) :
    xorAll env l₁ = xorAll env l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [xorAll, List.foldr_cons] at *; rw [ih]
  | swap x y l =>
    simp only [xorAll, List.foldr_cons]
    rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (x.eval env)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **An `eor` tree** is the `xor` of its leaves. -/
theorem eval_leaves (env : Env) (s : Sym) : s.eval env = xorAll env (leaves s) := by
  induction s using leaves.induct with
  | case1 a b iha ihb =>
    rw [leaves, xorAll_append, ← iha, ← ihb]
    show BinOp.apply .eor .W64 _ _ = _
    exact eor_apply _ _
  | case2 s h =>
    rw [leaves.eq_2 s h]
    simp [xorAll]

omit [Labels] in
/-- **An entry's limb**, loaded: limb `h / 8` (`pr`) of entry `n` of table `t`. -/
theorem load_entry {env : Env} {s : Scaled} (hs : ScaledAt env.mem0 (env.base 0) s)
    {pr : EW → UInt64} {h : Nat} (hpr : ∀ x : EW, (h = 0 ∧ pr x = x.c0) ∨ (h = 8 ∧ pr x = x.c1))
    {t n : Nat} (ht : t < 22) (hn : n < 64) :
    env.load 0 (1024 * t + h + 16 * n) 8 = (pr ((s.tables.getD t #[]).getD n 0)).toBitVec := by
  obtain ⟨hsz, hall⟩ := hs
  have htz : t < s.tables.size := by rw [hsz]; exact ht
  obtain ⟨hsz', hws⟩ := hall t htz
  have hnz : n < s.tables[t].toList.length := by rw [Array.length_toList, hsz']; exact hn
  have he := NativeRustcVm.ewAt_iff.mp (hws.getElem hnz)
  have hg : (s.tables.getD t #[]).getD n 0 = s.tables[t].toList[n] := by
    have hnn : n < s.tables[t].size := by rw [hsz']; exact hn
    simp [Array.getD, htz, hnn]
  rw [hg, load8_eq]
  rcases hpr s.tables[t].toList[n] with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rw [hp] <;>
    refine congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt ?_)
  · have := he.1
    rwa [NativeRustcVm.Transcript.off, addr_add,
      show scaledTableBytes * t + 16 * n = 1024 * t + 0 + 16 * n from rfl] at this
  · have := he.2
    rw [NativeRustcVm.Transcript.off, addr_add, addr_add] at this
    rwa [show 1024 * t + 8 + 16 * n = scaledTableBytes * t + (16 * n + 8) by
      rw [show scaledTableBytes = 1024 from rfl]; omega]

/-- An entry's load. -/
theorem eval_entS {env : Env} {s : Scaled} (hs : ScaledAt env.mem0 (env.base 0) s)
    {pr : EW → UInt64} {h : Nat} (hpr : ∀ x : EW, (h = 0 ∧ pr x = x.c0) ∨ (h = 8 ∧ pr x = x.c1))
    {r : XReg} {t j : Nat} (ht : t < 22) (hj : j < 11) :
    (entS r h t j).eval env =
      (pr ((s.tables.getD t #[]).getD (windowOf (UInt64.ofBitVec (env.regs r)) j) 0)).toBitVec := by
  show env.load 0 (1024 * t + h + (UnOp.apply (.shift .LSL 4) .W64 ((idxS r j).eval env)).toNat) 8 = _
  have hi := eval_idxS env r hj
  have hw := windowOf_lt (UInt64.ofBitVec (env.regs r)) j
  rw [lsl_apply, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hi,
    Nat.mod_eq_of_lt (by omega), show windowOf (UInt64.ofBitVec (env.regs r)) j * 2 ^ 4 =
      16 * windowOf (UInt64.ofBitVec (env.regs r)) j by omega]
  exact load_entry hs hpr ht hw

/-- **The loads' `xor`** is the model's sum. -/
theorem xorAll_expL {env : Env} {s : Scaled} (hs : ScaledAt env.mem0 (env.base 0) s)
    {pr : EW → UInt64} {h : Nat} (hpr : ∀ x : EW, (h = 0 ∧ pr x = x.c0) ∨ (h = 8 ∧ pr x = x.c1))
    (hadd : ∀ x y : EW, pr (x + y) = pr x ^^^ pr y) (h0 : pr 0 = 0) :
    xorAll env (expL h) = (pr (s.mul
      ⟨UInt64.ofBitVec (env.regs .X1), UInt64.ofBitVec (env.regs .X2)⟩)).toBitVec := by
  suffices H : ∀ n ≤ 11, xorAll env ((List.range n).flatMap fun j ↦ [entS .X1 h j j,
      entS .X2 h (11 + j) j]) = (pr (upTo s
        ⟨UInt64.ofBitVec (env.regs .X1), UInt64.ofBitVec (env.regs .X2)⟩ n)).toBitVec from
    H 11 le_rfl
  intro n hn
  induction n with
  | zero => simp [xorAll, upTo, h0]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, xorAll_append, ih (by omega), partial_succ,
      hadd, hadd]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, xorAll, List.foldr_cons,
      List.foldr_nil]
    rw [eval_entS hs hpr (by omega) (by omega), eval_entS hs hpr (by omega) (by omega)]
    have xz : ∀ x : BitVec 64, x ^^^ 0 = x := fun x ↦ by simp
    simp only [UInt64.toBitVec_xor, scaledWindows, BitVec.xor_assoc, xz]

end

public section

theorem allOf_of_forall {α : Type} {P : α → Prop} {l : List α} (h : ∀ a ∈ l, P a) : AllOf P l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)⟩

/-- **`Scaled::mul` returns the model's product.** -/
theorem scaledMul_spec [Host] {k : Nat} (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost := by
  intro m hpre
  obtain ⟨hmap, hnw⟩ := hpre
  rw [show Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label (j := entryOffset) entry_at]
  have hk : b0.IsInfixAt Host.prog (k + b0Offset) :=
    b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _)
  let env := Env.ofMachine m [(m.regs.X0.toBitVec, 22528)]
  have hwf : env.WF := wf_one hmap hnw
  have hb : ∀ (r : XReg) (j : Nat), j < 11 → ((idxS r j).eval env).toNat < 64 := fun r j hj ↦ by
    rw [eval_idxS env r hj]; exact windowOf_lt _ _
  have hbnds : AllOf (fun p : Sym × Nat ↦ (p.1.eval env).toNat < p.2) bnds := by
    have : ∀ p ∈ bnds, (p.1.eval env).toNat < p.2 := fun p hp' ↦ by
      simp only [bnds, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hp'
      obtain ⟨j, hj, rfl | rfl⟩ := hp' <;> exact hb _ _ hj
    exact allOf_of_forall this
  have hm : Match env startS m :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h Bool.false_ne_true, trivial⟩ rfl
      ⟨show m.regs.X0.toBitVec = m.regs.X0.toBitVec + BitVec.ofInt 64 0 by simp, trivial⟩
      trivial hbnds trivial
  obtain ⟨hmem, hkeep, h30, h0, h1⟩ := after_eq run_b0 ▸ facts
  refine exec_then hk run_b0 hwf hm fun st hm' hpc ↦ .done _ ⟨?_, fun sc hs ↦ ⟨?_, ?_⟩, ?_,
    Match.saved hm hm' hwf rfl hkeep⟩
  · simp only [PcOk] at hpc
    rw [hpc]
    simp only [retOf, show st.data.regs.X30 = m.regs.X30 from Match.reg_eq hm hm' rfl h30]
  · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp h0
    apply UInt64.toBitVec_inj.mp
    show (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm'.regs .X0 v hv, eval_leaves, xorAll_perm env (List.isPerm_iff.mp hc),
      xorAll_expL (env := env) (pr := EW.c0) hs (fun _ ↦ .inl ⟨rfl, rfl⟩) (fun _ _ ↦ rfl) rfl]
    rfl
  · obtain ⟨v, hv, hc⟩ := Option.map_eq_some_iff.mp h1
    apply UInt64.toBitVec_inj.mp
    show (st.data.regs.getXReg .X1).toBitVec = _
    rw [hm'.regs .X1 v hv, eval_leaves, xorAll_perm env (List.isPerm_iff.mp hc),
      xorAll_expL (env := env) (pr := EW.c1) hs (fun _ ↦ .inr ⟨rfl, rfl⟩) (fun _ _ ↦ rfl) rfl]
    rfl
  · intro p _
    rw [hm'.dmem_eq hwf hmem]
    rfl

end

end NativeRustcVmArm.Field.ScaledMul
