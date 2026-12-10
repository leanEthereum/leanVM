module

public import NativeRustcVmX64.Field.ScaledMul.Exec
public import NativeRustcVmX64.Field.Leaf
public import NativeRustcVmX64.Field.LinSound
public import NativeRustcVmX64.Spec.Scaled
public import NativeRustcVmX64.Keccak.Common
public import NativeRustcVm.MemLemmas

/-!
# `Scaled::mul` on x86-64

`scaledMul_spec`: rustc's `Scaled::mul(&self, a)`, placed anywhere in the program, reads one
entry of each of the 22 tables, at the window of `a`'s limb the table belongs to, and returns their
sum, `Model.Scaled.mul s a` for the `s` the tables hold; a leaf that writes no memory.

The block's index of table `j` (`idxS`, `idxF` its value) is window `j` of the limb times 16
(`ref`, `idxF_eq`, bit for bit; `ref_toNat`), so its load is the entry's limb (`load_entry`); its
`xor`s (`chain`) are the model's sums, one window at a time (`eval_chain`).
-/

namespace NativeRustcVmX64.Field.ScaledMul

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeVm.Model.Scaled NativeRustcVm.Field
open NativeRustcVmX64.Vm.ScaledMul

@[expose] public section

/-- Window `k` (from bit `k`) of `x` times 16. -/
def ref (x : BitVec 64) (k : Nat) : BitVec 64 := ((x >>> k) &&& 63#64) <<< 4

/-- `idxS r j`'s value, `x` the value of `r`. -/
def idxF (x : BitVec 64) : Nat → BitVec 64
  | 0 => BinOp.apply .shl .W32
      (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 4)
  | 10 => BinOp.apply .shl .W32 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 60)) (BitVec.ofNat 64 4)
  | j =>
    if j ≤ 4 then
      BinOp.apply .and .W32 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 x)
        (BitVec.ofNat 64 (6 * j - 4))) (BitVec.ofNat 64 1008)
    else BinOp.apply .shl .W32 (BinOp.apply .and .W32 (BinOp.apply .shr .W64 x
      (BitVec.ofNat 64 (6 * j))) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 4)

end

public section

set_option linter.unusedSimpArgs false in
theorem idxF_0 (x : BitVec 64) : idxF x 0 = ref x (6 * 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_1 (x : BitVec 64) : idxF x 1 = ref x (6 * 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_2 (x : BitVec 64) : idxF x 2 = ref x (6 * 2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_3 (x : BitVec 64) : idxF x 3 = ref x (6 * 3) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_4 (x : BitVec 64) : idxF x 4 = ref x (6 * 4) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_5 (x : BitVec 64) : idxF x 5 = ref x (6 * 5) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_6 (x : BitVec 64) : idxF x 6 = ref x (6 * 6) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_7 (x : BitVec 64) : idxF x 7 = ref x (6 * 7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_8 (x : BitVec 64) : idxF x 8 = ref x (6 * 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_9 (x : BitVec 64) : idxF x 9 = ref x (6 * 9) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem idxF_10 (x : BitVec 64) : idxF x 10 = ref x (6 * 10) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [idxF, BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, ref, Width.bits,
    Nat.reduceMul, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte]
  interval_cases i <;> simp

theorem idxF_eq (x : BitVec 64) {j : Nat} (hj : j < 11) : idxF x j = ref x (6 * j) := by
  interval_cases j
  · exact idxF_0 x
  · exact idxF_1 x
  · exact idxF_2 x
  · exact idxF_3 x
  · exact idxF_4 x
  · exact idxF_5 x
  · exact idxF_6 x
  · exact idxF_7 x
  · exact idxF_8 x
  · exact idxF_9 x
  · exact idxF_10 x

theorem ref_toNat (x : BitVec 64) {j : Nat} (hj : j < 11) :
    (ref x (6 * j)).toNat = 16 * windowOf (UInt64.ofBitVec x) j := by
  have h63 : (63#64).toNat = 2 ^ 6 - 1 := rfl
  simp only [ref, windowOf, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    h63, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_mod, UInt64.toNat_shiftRight,
    UInt64.toNat_ofBitVec, scaledWindow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  interval_cases j <;> simp <;> omega

/-- The model's sum after the windows below `n`. -/
def upTo (s : Scaled) (a : EW) (n : Nat) : EW :=
  (List.range n).foldl (fun product j ↦
    product + (s.tables.getD j #[]).getD (windowOf a.c0 j) 0 +
      (s.tables.getD (scaledWindows + j) #[]).getD (windowOf a.c1 j) 0) 0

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

variable [Labels]

theorem eval_idxS (env : Env) (r : Reg64) (j : Nat) :
    (idxS r j).eval env = idxF (env.regs r) j := by
  by_cases h0 : j = 0
  · subst h0; rfl
  by_cases h10 : j = 10
  · subst h10; rfl
  rw [idxS.eq_3 _ _ h0 h10, idxF.eq_3 _ _ h0 h10]
  split <;> rfl

omit [Labels] in
/-- **An entry's limb**, loaded: limb `h / 8` (`pr`) of entry `n` of table `t`. -/
theorem load_entry {env : Env} {s : Scaled} (hs : ScaledAt env.mem0 (env.base 1) s)
    {pr : EW → UInt64} {h : Nat} (hpr : ∀ x : EW, (h = 0 ∧ pr x = x.c0) ∨ (h = 8 ∧ pr x = x.c1))
    {t n : Nat} (ht : t < 22) (hn : n < 64) :
    env.load 1 (1024 * t + h + 16 * n) 8 = (pr ((s.tables.getD t #[]).getD n 0)).toBitVec := by
  obtain ⟨hsz, hall⟩ := hs
  have htz : t < s.tables.size := by rw [hsz]; exact ht
  obtain ⟨hsz', hws⟩ := hall t htz
  have hnz : n < s.tables[t].toList.length := by rw [Array.length_toList, hsz']; exact hn
  have he := (NativeRustcVm.ewAt_iff.mp (hws.getElem hnz))
  have hg : (s.tables.getD t #[]).getD n 0 = s.tables[t].toList[n] := by
    have hnn : n < s.tables[t].size := by rw [hsz']; exact hn
    simp [Array.getD, htz, hnn]
  rw [hg]
  rcases hpr s.tables[t].toList[n] with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rw [hp] <;>
    refine NativeRustcVmX64.Keccak.load_wordAt ?_
  · have := he.1
    rw [NativeRustcVm.Transcript.off, addr_add] at this
    rwa [show 1024 * t + 0 + 16 * n = scaledTableBytes * t + 16 * n from rfl]
  · have := he.2
    rw [NativeRustcVm.Transcript.off, addr_add, addr_add] at this
    rwa [show 1024 * t + 8 + 16 * n = scaledTableBytes * t + (16 * n + 8) by
      rw [show scaledTableBytes = 1024 from rfl]; omega]

/-- An indexed load of window `j`'s entry of table `t`. -/
theorem eval_loadx {env : Env} {s : Scaled} (hs : ScaledAt env.mem0 (env.base 1) s)
    {pr : EW → UInt64} {h : Nat} (hpr : ∀ x : EW, (h = 0 ∧ pr x = x.c0) ∨ (h = 8 ∧ pr x = x.c1))
    {r : Reg64} {t j : Nat} (ht : t < 22) (hj : j < 11) :
    (Sym.loadx 1 (1024 * t + h) (idxS r j) 8).eval env =
      (pr ((s.tables.getD t #[]).getD (windowOf (UInt64.ofBitVec (env.regs r)) j) 0)).toBitVec := by
  show env.load 1 (1024 * t + h + ((idxS r j).eval env).toNat) 8 = _
  rw [eval_idxS, idxF_eq _ hj, ref_toNat _ hj]
  exact load_entry hs hpr ht (windowOf_lt _ _)

/-- **The `xor`s are the model's sum**, after the windows up to `n`. -/
theorem eval_chain {env : Env} {s : Scaled} (hs : ScaledAt env.mem0 (env.base 1) s)
    {pr : EW → UInt64} {h : Nat} (hpr : ∀ x : EW, (h = 0 ∧ pr x = x.c0) ∨ (h = 8 ∧ pr x = x.c1))
    (hadd : ∀ x y : EW, pr (x + y) = pr x ^^^ pr y) (h0 : pr 0 = 0) {n : Nat} (hn : n < 11) :
    (chain h n).eval env = (pr (upTo s
      ⟨.ofBitVec (env.regs .rsi), .ofBitVec (env.regs .rdx)⟩ (n + 1))).toBitVec := by
  induction n with
  | zero =>
    show BinOp.apply .xor .W64 _ _ = _
    rw [Lin.xor_apply, show h = 1024 * 0 + h by omega, eval_loadx hs hpr (by decide) (by decide),
      show 11264 + (1024 * 0 + h) = 1024 * 11 + h by omega,
      eval_loadx hs hpr (by decide) (by decide), partial_succ, hadd, hadd, show upTo s _ 0 = 0
      from rfl, h0]
    simp [scaledWindows]
  | succ n ih =>
    show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 _ _) _ = _
    rw [Lin.xor_apply, Lin.xor_apply, ih (by omega), eval_loadx hs hpr (by omega) (by omega),
      show 11264 + 1024 * (n + 1) + h = 1024 * (11 + (n + 1)) + h by omega,
      eval_loadx hs hpr (by omega) (by omega), partial_succ _ _ (n + 1), hadd, hadd]
    simp only [UInt64.toBitVec_xor]
    rfl

omit [Labels] in
theorem allOf_of_forall {α : Type} {P : α → Prop} {l : List α} (h : ∀ a ∈ l, P a) : AllOf P l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨h a List.mem_cons_self, ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)⟩

/-- The indices are below their bounds. -/
theorem allOf_bnds (env : Env) : AllOf (fun p : Sym × Nat ↦ (p.1.eval env).toNat < p.2) bnds := by
  have h : ∀ (r : Reg64) (j : Nat), j < 11 → ((idxS r j).eval env).toNat < 1009 := fun r j hj ↦ by
    rw [eval_idxS, idxF_eq _ hj, ref_toNat _ hj]
    have := windowOf_lt (UInt64.ofBitVec (env.regs r)) j
    omega
  refine allOf_of_forall fun p hp ↦ ?_
  simp only [bnds, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  obtain ⟨j, hj, rfl | rfl⟩ := hp
  · exact h _ _ hj
  · exact h _ _ hj

end

public section

/-- **`Scaled::mul` returns the model's product.** -/
theorem scaledMul_spec [Host] {k : Nat} (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost := by
  intro m hpre
  obtain ⟨hstk, hmap, hnw, hap⟩ := hpre
  rw [show Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel = Host.addrOf k from
    hp.label NativeRustcVmX64.Vm.ScaledMul.entry_at]
  have hk : b0.IsInfixAt Host.prog k :=
    (b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _) :)
  let env := Env.ofMachine m [(stackBelow m 0, 8), (reg m .rdi, 22528)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ hstk.2.2 i hi, frame_noWrap hstk⟩, ⟨hmap, hnw⟩,
    trivial⟩ (List.pairwise_pair.mpr hap.symm)
  have hrsp : m.regs.get64 .rsp = (Sym.ptr 0 0).eval env := by
    show rspOf m = stackBelow m 0 + BitVec.ofInt 64 0
    simp [stackBelow]
  have hrdi : m.regs.get64 .rdi = (Sym.ptr 1 0).eval env := by
    show reg m .rdi = reg m .rdi + BitVec.ofInt 64 0
    simp
  have hm : Match env startS m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp, hrdi, trivial⟩ trivial (allOf_bnds env) trivial
  refine exec_then hk r.run hwf (by rw [exit_eq]; nofun) hm fun st hm' hpc ↦ ?_
  rw [exit_eq] at hpc
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf mem_eq
  refine .done _ ⟨?_, ?_, fun sc hs ↦ ⟨?_, ?_⟩, fun p _ ↦ by rw [hd],
    Match.saved hm hm' hwf rfl keeps_eq⟩
  · simp only [PcOk] at hpc
    rw [hpc]
    exact load_ret (F := 0) (vars := fun _ ↦ 0) (ret := 0) hstk fun _ _ ↦ rfl
  · rw [rspOf, hm'.regs .rsp _ rsp_eq]
    show stackBelow m 0 + BitVec.ofInt 64 8 = _
    simp [stackBelow]
  · rw [NativeRustcX64.reg, hm'.regs .rax _ rax_eq,
      eval_chain (env := env) (pr := EW.c0) hs (fun _ ↦ .inl ⟨rfl, rfl⟩) (fun _ _ ↦ rfl) rfl
        (by decide)]
    rfl
  · rw [NativeRustcX64.reg, hm'.regs .rdx _ rdx_eq,
      eval_chain (env := env) (pr := EW.c1) hs (fun _ ↦ .inr ⟨rfl, rfl⟩) (fun _ _ ↦ rfl) rfl
        (by decide)]
    rfl

end

end NativeRustcVmX64.Field.ScaledMul
