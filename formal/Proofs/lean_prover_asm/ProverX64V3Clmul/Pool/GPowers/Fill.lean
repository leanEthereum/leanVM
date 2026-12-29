module

public import ProverX64V3Clmul.Pool.GPowers.Acc

/-!
# A task's fill (x86-64)

`fill_spec`: from `L16` (`b17`) with the seed `s` in RAX, the chunk's length `L` (`1 ≤ L ≤ 4096`)
in RDI and its pointer `p` in RDX, the trampoline writes the words `gIter s j` (`j < L`) at
`p + 8 j` and reaches the loop's end (`L24`, `b3`), every other byte and the registers of
`fillKept` unchanged (`Filled`).

It writes `L mod 4` words in the remainder loop (`L20`, `b20`, `loop1`), then four at a time in the
unrolled loop (`L23`, `b26`, `loop4`). Each iteration runs in the environment of the bytes it
writes (`get?_one`); `filled_step` adds them to the words written so far. The run reads and writes only the chunk's bytes.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (EnvIn exec_atIn rwIn)

@[expose] public section

/-- The memory `d` is `d0` with the words `gIter s i` (`i < j`) at `p + 8 i`. -/
def Filled (d0 d : DataMem) (p s : BitVec 64) (j : Nat) : Prop :=
  ∀ q, d.get? q = if (q - p).toNat < 8 * j then
    some (Sym.byteOf (gIter s ((q - p).toNat / 8)) ((q - p).toNat % 8)) else d0.get? q

/-- What the fill keeps in a state `m` from `m0`, with `j` words written: the registers of
`fillKept`, the next word in RAX, its address in R10, and memory. -/
def FillAt (m0 m : MachineData) (p s : BitVec 64) (j : Nat) : Prop :=
  (∀ r ∈ fillKept, reg m r = reg m0 r) ∧ reg m .rax = gIter s j ∧
    reg m .r10 = p + BitVec.ofNat 64 (8 * j) ∧ Filled m0.dmem m.dmem p s j

/-- Where the fill's code is, in any `Host`. -/
structure FillCode [Host] (k : Nat) : Prop where
  b17 : b17.IsInfixAt Host.prog (k + b17Offset)
  b18 : b18.IsInfixAt Host.prog (k + b18Offset)
  b19 : b19.IsInfixAt Host.prog (k + b19Offset)
  b20 : b20.IsInfixAt Host.prog (k + b20Offset)
  b21 : b21.IsInfixAt Host.prog (k + b21Offset)
  b22 : b22.IsInfixAt Host.prog (k + b22Offset)
  b24 : b24.IsInfixAt Host.prog (k + b24Offset)
  b25 : b25.IsInfixAt Host.prog (k + b25Offset)
  b26 : b26.IsInfixAt Host.prog (k + b26Offset)
  b27 : b27.IsInfixAt Host.prog (k + b27Offset)
  l18 : Kraken.label! label_18 = Host.addrOf (k + b24Offset)
  l20 : Kraken.label! label_20 = Host.addrOf (k + b20Offset)
  l22 : Kraken.label! label_22 = Host.addrOf (k + b25Offset)
  l23 : Kraken.label! label_23 = Host.addrOf (k + b26Offset)
  l24 : Kraken.label! label_24 = Host.addrOf (k + b3Offset)

end

public section

/-! ## Memory -/

theorem mapped_sub {d : DataMem} {p : BitVec 64} {N a n : Nat} (h : Mapped d p N)
    (hn : a + n ≤ N) : Mapped d (p + BitVec.ofNat 64 a) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (a + i) (by omega)

/-- The bytes so far are mapped where `d0`'s were. -/
theorem Filled.mapped {d0 d : DataMem} {p s : BitVec 64} {j N : Nat} (hf : Filled d0 d p s j)
    (h : Mapped d0 p N) : Mapped d p N := fun i hi ↦ by
  rw [hf]
  split
  · rfl
  · exact h i hi

theorem Filled.zero (d : DataMem) (p s : BitVec 64) : Filled d d p s 0 := fun q ↦ by
  simp

/-- Writing `w` more words after `j` of them. -/
theorem filled_step {d0 d d' : DataMem} {p s : BitVec 64} {j w L : Nat} (hf : Filled d0 d p s j)
    (hjw : j + w ≤ L) (hL : p.toNat + 8 * L < 2 ^ 64)
    (hd : ∀ q, d'.get? q = if (q - (p + BitVec.ofNat 64 (8 * j))).toNat < 8 * w then
      some (Sym.byteOf (gIter s (j + (q - (p + BitVec.ofNat 64 (8 * j))).toNat / 8))
        ((q - (p + BitVec.ofNat 64 (8 * j))).toNat % 8)) else d.get? q) :
    Filled d0 d' p s (j + w) := fun q ↦ by
  have h8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by
    rw [BitVec.toNat_ofNat]; omega
  rw [hd, hf]
  by_cases hin : (q - (p + BitVec.ofNat 64 (8 * j))).toNat < 8 * w
  · have he : (q - p).toNat = 8 * j + (q - (p + BitVec.ofNat 64 (8 * j))).toNat := by bv_omega
    have h1 : ¬ (q - p).toNat < 8 * j := by omega
    have h2 : (q - p).toNat < 8 * (j + w) := by omega
    simp only [hin, h2, ↓reduceIte]
    rw [he, show ∀ x, (8 * j + x) / 8 = j + x / 8 from fun x ↦ by omega,
      show ∀ x, (8 * j + x) % 8 = x % 8 from fun x ↦ by omega]
  · have hiff : (q - p).toNat < 8 * j ∨ ¬ (q - p).toNat < 8 * (j + w) := by bv_omega
    rcases hiff with h | h
    · have h2 : (q - p).toNat < 8 * (j + w) := by omega
      simp only [hin, h, h2, ↓reduceIte]
    · have h1 : ¬ (q - p).toNat < 8 * j := by omega
      simp only [hin, h, h1, ↓reduceIte]

variable [Kraken.Labels]

/-- Memory after a block run in the environment of one region `b`, `n` bytes: the region's bytes
as the writes give them, every other byte `env.mem0`'s. -/
theorem get?_one {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {b : BitVec 64} {n : Nat} (hr : env.regions = [(b, n)]) (q : BitVec 64) :
    m.dmem.get? q = if (q - b).toNat < n then memByte env S.mem 0 b (q - b).toNat
      else env.mem0.get? q := by
  have hnw := hwf.noWrap 0 b n (by rw [hr]; rfl)
  split
  · rename_i h
    have hq : b + BitVec.ofNat 64 (q - b).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← hm.mem 0 b n (by rw [hr]; rfl) _ h, hq]
  · rename_i h
    refine hm.outside q fun r b' n' hb ↦ ?_
    rw [hr] at hb
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      bv_omega
    · simp at hb

/-! ## The words -/

theorem eval_mask2S (env : Env) (x : Sym) :
    (mask2S x).eval env = if (mulByG (x.eval env)).msb then 27#64 else 0#64 := by
  simp only [mask2S, eval_maskS, Sym.eval, BinOp.apply, low_W64, ext_W64, add_self_eq, msb_mulByG]

theorem eval_a1S (env : Env) : a1S.eval env = mulByG (env.regs .rax) := eval_stepS env _

theorem eval_a2S (env : Env) : a2S.eval env = mulByG (mulByG (env.regs .rax)) := by
  simp only [a2S, Sym.eval, eval_mask2S, eval_a1S, BinOp.apply, low_W64, ext_W64, add_self_eq]
  exact BitVec.xor_comm _ _

theorem eval_a3S (env : Env) : a3S.eval env = mulByG (mulByG (mulByG (env.regs .rax))) := by
  simp only [a3S, Sym.eval, eval_mask2S, eval_a1S, eval_a2S, BinOp.apply, low_W64, ext_W64,
    add_self_eq]
  exact BitVec.xor_comm _ _

theorem eval_a4S (env : Env) :
    a4S.eval env = mulByG (mulByG (mulByG (mulByG (env.regs .rax)))) := by
  simp only [a4S, Sym.eval, eval_mask2S, eval_a2S, eval_a3S, BinOp.apply, low_W64, ext_W64,
    add_self_eq]
  rfl

end

public section

/-! ## Arithmetic of the fill's counters -/

theorem gIter_add (x : BitVec 64) (a b : Nat) : gIter x (a + b) = gIter (gIter x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, gIter, ih, gIter]

theorem lastS_apply {L : Nat} (h1 : 1 ≤ L) (h2 : 8 * L < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 8)) =
      BitVec.ofNat 64 (8 * L - 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

theorem remS_apply {L : Nat} (h1 : 1 ≤ L) (h2 : 8 * L < 2 ^ 64) :
    BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .shr .W32
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (8 * L - 8))) (BitVec.ofNat 64 3))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (L % 4) := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 3) = 3 := rfl
  have hand : ∀ x : Nat, x &&& 3 = x % 4 := fun x ↦ Nat.and_two_pow_sub_one_eq_mod x 2
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, hs, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_add, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  rw [hand]
  omega

theorem shl3_apply {r : Nat} (h : r < 4) :
    BinOp.apply .shl .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * r) := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 3) = 3 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, hs, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem sub8_apply (x : BitVec 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) x = x - 8#64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.sub_eq_add_neg,
    show -8#64 = BitVec.ofNat 64 18446744073709551608 by decide]

theorem end_apply (p : BitVec 64) (L : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 8)) =
      p + BitVec.ofNat 64 (8 * L) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

theorem add_ofNat_eq_iff {p : BitVec 64} {a b : Nat} (ha : p.toNat + a < 2 ^ 64)
    (hb : p.toNat + b < 2 ^ 64) : p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  · rintro rfl
    rfl

/-! ## The fill, block by block -/

theorem reg_of_keepsAll [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    {rs : List Reg64} (hregs : ∀ r v, S.reg r = some v → reg m r = v.eval env)
    (h : keepsAll S rs = true) {r : Reg64} (hr : r ∈ rs) : reg m r = env.regs r := by
  have := List.all_eq_true.mp h r hr
  simp only [beq_iff_eq] at this
  exact hregs r _ this

theorem noneS_reg (r : Reg64) : noneS.reg r = some (.reg r) := by
  cases r <;> rfl

/-- `FillAt` survives a block that keeps RAX, R10, the registers of `fillKept` and memory. -/
theorem FillAt.same {m0 m m' : MachineData} {p s : BitVec 64} {j : Nat}
    (hf : FillAt m0 m p s j) (hr : ∀ r ∈ Reg64.rax :: .r10 :: fillKept, reg m' r = reg m r)
    (hd : m'.dmem = m.dmem) : FillAt m0 m' p s j :=
  ⟨fun r h ↦ (hr r (by simp [h])).trans (hf.1 r h), (hr _ (by simp)).trans hf.2.1,
    (hr _ (by simp)).trans hf.2.2.1, hd ▸ hf.2.2.2⟩

theorem ofNat_beq_zero {a : Nat} (h1 : 1 ≤ a) (h2 : a < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 0) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem eq32_ofNat {a : Nat} (h : a < 4) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 0) = decide (a = 0) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> decide

theorem ult24_ofNat {L : Nat} (h1 : 1 ≤ L) (h2 : 8 * L < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 (8 * L - 8)) (BitVec.ofNat 64 24) = decide (L < 4) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

/-- The four words of an iteration of the unrolled loop. -/
theorem memByte4 [Kraken.Labels] (env : Env) (b : BitVec 64) {i : Nat} (hi : i < 32) :
    memByte env [⟨0, 24, 8, a3S⟩, ⟨0, 16, 8, a2S⟩, ⟨0, 8, 8, a1S⟩, ⟨0, 0, 8, a0S⟩] 0 b i =
      some (Sym.byteOf (gIter (env.regs .rax) (i / 8)) (i % 8)) := by
  have e1 : gIter (env.regs .rax) 1 = mulByG (env.regs .rax) := rfl
  have e2 : gIter (env.regs .rax) 2 = mulByG (mulByG (env.regs .rax)) := rfl
  have e3 : gIter (env.regs .rax) 3 = mulByG (mulByG (mulByG (env.regs .rax))) := rfl
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with h | h | h | h
  · have h24 : ¬ (24 ≤ i) := by omega
    have h16 : ¬ (16 ≤ i) := by omega
    have h8 : ¬ (8 ≤ i) := by omega
    simp only [memByte, findWrite, h24, h16, h8, Nat.zero_le, h, true_and, false_and,
      and_false, ↓reduceIte, Nat.sub_zero, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    rfl
  · have h24 : ¬ (24 ≤ i) := by omega
    have h16 : ¬ (16 ≤ i) := by omega
    simp only [memByte, findWrite, h24, h16, h.1, show i < 8 + 8 by omega, true_and,
      false_and, and_self, ↓reduceIte, show i / 8 = 1 by omega, e1, eval_a1S]
    congr 2
    omega
  · have h24 : ¬ (24 ≤ i) := by omega
    simp only [memByte, findWrite, h24, h.1, show i < 16 + 8 by omega, true_and,
      false_and, and_self, ↓reduceIte, show i / 8 = 2 by omega, e2, eval_a2S]
    congr 2
    omega
  · simp only [memByte, findWrite, h, show i < 24 + 8 by omega, and_self,
      ↓reduceIte, show i / 8 = 3 by omega, e3, eval_a3S]
    congr 2
    omega

variable [Host] {k : Nat}

/-- A block without memory accesses, from any state, in the environment without regions. -/
theorem run_none {ds : List Directive} {K : Nat} {S' : SState} {x : Exit}
    (hk : ds.IsInfixAt Host.prog K) (hx : exec ds noneS = some (S', x))
    (hnc : ∀ l, x ≠ .call l) (hmem : S'.mem = []) {st : MachineState}
    (hpc : st.pc = Host.addrOf K) {R : MachineState → Prop}
    (cont : ∀ st', (∀ r v, S'.reg r = some v → reg st'.data r = v.eval (Env.ofMachine st.data [])) →
      st'.data.dmem = st.data.dmem →
      PcOk (Env.ofMachine st.data []) x (Host.addrOf (K + ds.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  exec_at hk hx (Env.wf_nil st.data) (fun l h ↦ absurd h (hnc l)) hpc (match_nil st.data)
    fun st' hm hp ↦ cont st' (fun r v h ↦ hm.regs r v h) (hm.dmem_eq (Env.wf_nil st.data) hmem) hp

variable {Rd Wr : BitVec 64 → Prop}

/-- **One iteration of the remainder loop** (`L20`, `b20`): the word `gIter s j` at `p + 8 j`. -/
theorem iter1 (hC : FillCode k) {m0 : MachineData} {p s : BitVec 64} {j L : Nat}
    (hjL : j + 1 ≤ L) (hL : p.toNat + 8 * L < 2 ^ 64) (hmap : Mapped m0.dmem p (8 * L))
    (hW : ∀ i < 8 * L, Rd (p + BitVec.ofNat 64 i) ∧ Wr (p + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b20Offset))
    (hf : FillAt m0 st.data p s j) {R : MachineState → Prop}
    (cont : ∀ st', FillAt m0 st'.data p s (j + 1) →
      reg st'.data .rbx = reg st.data .rbx - 8#64 →
      (∀ r ∈ [Reg64.rdx, .rdi, .r11], reg st'.data r = reg st.data r) →
      st'.pc = (if reg st.data .rbx - 8#64 = 0 then Host.addrOf (k + b21Offset)
        else Host.addrOf (k + b20Offset)) →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨hkeep, hrax, hr10, hfill⟩ := hf
  obtain ⟨b, hb⟩ : ∃ b, b = p + BitVec.ofNat 64 (8 * j) := ⟨_, rfl⟩
  let env := Env.ofMachine st.data [(b, 8)]
  have hbn : b.toNat = p.toNat + 8 * j := by
    rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hwf : env.WF := Env.wf_of
    ⟨⟨hb ▸ mapped_sub (hfill.mapped hmap) (by omega), by show b.toNat + _ ≤ 2 ^ 64; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env word1S st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by show reg st.data .r10 = b + BitVec.ofInt 64 0; rw [hr10, hb]; exact (BitVec.add_zero _).symm,
      trivial⟩
      trivial trivial trivial
  refine exec_atIn hC.b20 f20.run hwf.toWFRo
    (EnvIn.of ⟨rwIn (hb ▸ chunk_in hW (by omega)), trivial⟩) (fun _ h ↦ by rw [f20_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ ?_
  obtain ⟨hx, hrax', hrbx', hr10', hkeep', hmem'⟩ := f20_out
  rw [hx] at hp'
  have hregs : ∀ r ∈ Reg64.rdx :: .rdi :: .r11 :: fillKept, reg st'.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep' hr
  have hrbx : reg st'.data .rbx = reg st.data .rbx - 8#64 := by
    exact (hm'.regs .rbx _ hrbx').trans (sub8_apply _)
  refine cont st' ⟨fun r hr ↦ (hregs r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hr)))).trans (hkeep r hr), ?_, ?_, ?_⟩ hrbx
    (fun r hr ↦ hregs r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)) ?_
  · refine (hm'.regs .rax _ hrax').trans ?_
    rw [eval_stepS]
    exact congrArg mulByG hrax
  · refine (hm'.regs .r10 _ hr10').trans ?_
    show b + BitVec.ofInt 64 8 = _
    rw [hb, BitVec.add_assoc, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide,
      ← BitVec.ofNat_add, Nat.mul_succ]
  · refine filled_step hfill hjL hL fun q ↦ ?_
    rw [get?_one hm' hwf.toWFRo rfl, hmem', ← hb]
    by_cases hq : (q - b).toNat < 8
    · rw [ite_eq_left hq, ite_eq_left (by omega)]
      simp only [memByte, findWrite, Nat.zero_le, hq, Nat.zero_add, and_self, ↓reduceIte,
        Nat.sub_zero, Nat.div_eq_of_lt hq, Nat.add_zero, Nat.mod_eq_of_lt hq, Sym.eval]
      exact congrArg _ (congrArg (Sym.byteOf · _) hrax)
    · rw [ite_eq_right hq, ite_eq_right (by omega)]
      rfl
  · simp only [PcOk] at hp'
    rw [hp', hC.l20, Nat.add_assoc, b20_next]
    by_cases h0 : reg st.data .rbx - 8#64 = 0
    · rw [ite_eq_left h0, ite_eq_right]
      simp only [SBool.eval, Sym.eval, sub8_apply, CmpOp.apply, low_W64]
      show ¬ (!(reg st.data .rbx - 8#64 == BitVec.ofNat 64 0)) = true
      rw [h0]
      decide
    · rw [ite_eq_right h0, ite_eq_left]
      simp only [SBool.eval, Sym.eval, sub8_apply, CmpOp.apply, low_W64]
      show (!(reg st.data .rbx - 8#64 == BitVec.ofNat 64 0)) = true
      simpa using h0

/-- **One iteration of the unrolled loop** (`L23`, `b26`): the words `gIter s (j + i)`, `i < 4`, at
`p + 8 j`. -/
theorem iter4 (hC : FillCode k) {m0 : MachineData} {p s : BitVec 64} {j L : Nat}
    (hjL : j + 4 ≤ L) (hL : p.toNat + 8 * L < 2 ^ 64) (hmap : Mapped m0.dmem p (8 * L))
    (hW : ∀ i < 8 * L, Rd (p + BitVec.ofNat 64 i) ∧ Wr (p + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b26Offset))
    (hf : FillAt m0 st.data p s j) {R : MachineState → Prop}
    (cont : ∀ st', FillAt m0 st'.data p s (j + 4) → reg st'.data .rdx = reg st.data .rdx →
      st'.pc = (if p + BitVec.ofNat 64 (8 * (j + 4)) = reg st.data .rdx then
        Host.addrOf (k + b27Offset) else Host.addrOf (k + b26Offset)) →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨hkeep, hrax, hr10, hfill⟩ := hf
  obtain ⟨b, hb⟩ : ∃ b, b = p + BitVec.ofNat 64 (8 * j) := ⟨_, rfl⟩
  let env := Env.ofMachine st.data [(b, 32)]
  have hbn : b.toNat = p.toNat + 8 * j := by
    rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hwf : env.WF := Env.wf_of
    ⟨⟨hb ▸ mapped_sub (hfill.mapped hmap) (by omega), by show b.toNat + _ ≤ 2 ^ 64; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env word4S st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by show reg st.data .r10 = b + BitVec.ofInt 64 0; rw [hr10, hb]; exact (BitVec.add_zero _).symm,
      trivial⟩
      trivial trivial trivial
  refine exec_atIn hC.b26 f26.run hwf.toWFRo
    (EnvIn.of ⟨rwIn (hb ▸ chunk_in hW (by omega)), trivial⟩) (fun _ h ↦ by rw [f26_out.1] at h; cases h) hpc hm
    fun st' hm' hp' ↦ ?_
  obtain ⟨hx, hrax', hr10', hkeep', hmem'⟩ := f26_out
  rw [hx] at hp'
  have hregs : ∀ r ∈ Reg64.rdx :: fillKept, reg st'.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep' hr
  have hr10e : b + BitVec.ofInt 64 32 = p + BitVec.ofNat 64 (8 * (j + 4)) := by
    rw [hb, BitVec.add_assoc, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 by decide,
      ← BitVec.ofNat_add]
    congr 2
  refine cont st' ⟨fun r hr ↦ (hregs r (List.mem_cons_of_mem _ hr)).trans (hkeep r hr), ?_, ?_,
    ?_⟩ (hregs _ List.mem_cons_self) ?_
  · refine (hm'.regs .rax _ hrax').trans ?_
    rw [eval_a4S, gIter_add]
    show _ = gIter (gIter s j) 4
    rw [← hrax]
    rfl
  · exact (hm'.regs .r10 _ hr10').trans hr10e
  · refine filled_step hfill hjL hL fun q ↦ ?_
    rw [get?_one hm' hwf.toWFRo rfl, hmem', ← hb]
    by_cases hq : (q - b).toNat < 32
    · rw [ite_eq_left hq, ite_eq_left (by omega), memByte4 env b hq, gIter_add]
      show _ = some (Sym.byteOf (gIter (gIter s j) _) _)
      rw [← hrax]
      rfl
    · rw [ite_eq_right hq, ite_eq_right (by omega)]
      rfl
  · simp only [PcOk] at hp'
    rw [hp', hC.l23, Nat.add_assoc, b26_next]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    show (if (!(b + BitVec.ofInt 64 32 == reg st.data .rdx)) = true then _ else _) = _
    rw [hr10e]
    by_cases h : p + BitVec.ofNat 64 (8 * (j + 4)) = reg st.data .rdx
    · rw [ite_eq_left h, ite_eq_right (by simp [h])]
    · rw [ite_eq_right h, ite_eq_left (by simpa using h)]


/-- **The remainder loop**: from `j` words with `8 i` in RBX, the words to `j + i`. -/
theorem loop1 (hC : FillCode k) {m0 : MachineData} {p s : BitVec 64} {L : Nat}
    (hL : p.toNat + 8 * L < 2 ^ 64) (hmap : Mapped m0.dmem p (8 * L))
    (hW : ∀ i < 8 * L, Rd (p + BitVec.ofNat 64 i) ∧ Wr (p + BitVec.ofNat 64 i)) {R : MachineState → Prop} :
    ∀ i j, 0 < i → i < 4 → j + i ≤ L → ∀ st : MachineState,
      st.pc = Host.addrOf (k + b20Offset) → FillAt m0 st.data p s j →
      reg st.data .rbx = BitVec.ofNat 64 (8 * i) →
      (∀ st', FillAt m0 st'.data p s (j + i) →
        (∀ r ∈ [Reg64.rdx, .rdi, .r11], reg st'.data r = reg st.data r) →
        st'.pc = Host.addrOf (k + b21Offset) → Eventually (step1Acc Rd Wr Host.exe) R st') →
      Eventually (step1Acc Rd Wr Host.exe) R st
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | i + 1, j, _, hi4, hjL, st, hpc, hf, hrbx, cont => by
    refine iter1 hC (by omega) hL hmap hW hpc hf fun st1 hf1 hrbx1 hk1 hpc1 ↦ ?_
    have hsub : reg st.data .rbx - 8#64 = BitVec.ofNat 64 (8 * i) := by
      rw [hrbx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_left (by rw [hsub]; rfl)] at hpc1
      exact cont st1 hf1 hk1 hpc1
    · rw [ite_eq_right (by
        rw [hsub]
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
        omega)] at hpc1
      refine loop1 hC hL hmap hW i (j + 1) (by omega) (by omega) (by omega) st1 hpc1 hf1
        (hrbx1.trans hsub) fun st' hf' hk' hpc' ↦ ?_
      refine cont st' ?_ (fun r hr ↦ (hk' r hr).trans (hk1 r hr)) hpc'
      rwa [show j + (i + 1) = j + 1 + i by omega]

/-- **The unrolled loop**: from `j` words, `L - j` a positive multiple of `4`, the words to `L`. -/
theorem loop4 (hC : FillCode k) {m0 : MachineData} {p s : BitVec 64} {L : Nat}
    (hL : p.toNat + 8 * L < 2 ^ 64) (hmap : Mapped m0.dmem p (8 * L))
    (hW : ∀ i < 8 * L, Rd (p + BitVec.ofNat 64 i) ∧ Wr (p + BitVec.ofNat 64 i)) {R : MachineState → Prop} :
    ∀ i j, 0 < i → j + 4 * i = L → ∀ st : MachineState, st.pc = Host.addrOf (k + b26Offset) →
      FillAt m0 st.data p s j → reg st.data .rdx = p + BitVec.ofNat 64 (8 * L) →
      (∀ st', FillAt m0 st'.data p s L → st'.pc = Host.addrOf (k + b27Offset) →
        Eventually (step1Acc Rd Wr Host.exe) R st') →
      Eventually (step1Acc Rd Wr Host.exe) R st
  | 0, _, h, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | i + 1, j, _, hjL, st, hpc, hf, hrdx, cont => by
    refine iter4 hC (by omega) hL hmap hW hpc hf fun st1 hf1 hrdx1 hpc1 ↦ ?_
    rw [hrdx] at hpc1
    by_cases h0 : i = 0
    · subst h0
      have hj : j + 4 = L := by omega
      rw [ite_eq_left (by rw [hj])] at hpc1
      exact cont st1 (hj ▸ hf1) hpc1
    · rw [ite_eq_right (fun h ↦ absurd ((add_ofNat_eq_iff (by omega) (by omega)).mp h)
        (by omega))] at hpc1
      exact loop4 hC hL hmap hW i (j + 4) (by omega) (by omega) st1 hpc1 hf1 (hrdx1.trans hrdx) cont

/-- From `L22` (`b25`) with `j` words, `L - j` a positive multiple of `4`: the unrolled loop, then
`L24`. -/
theorem from_b25 (hC : FillCode k) {m0 : MachineData} {p s : BitVec 64} {L j : Nat}
    (hL : p.toNat + 8 * L < 2 ^ 64) (hmap : Mapped m0.dmem p (8 * L))
    (hW : ∀ i < 8 * L, Rd (p + BitVec.ofNat 64 i) ∧ Wr (p + BitVec.ofNat 64 i)) (hj : j + 4 ≤ L)
    (hj4 : (L - j) % 4 = 0) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b25Offset))
    (hf : FillAt m0 st.data p s j) (hrdx : reg st.data .rdx = p)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 L) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      FillAt m0 st'.data p s L) st := by
  refine run_noneAcc hC.b25 f25.run (fun _ h ↦ by rw [f25_out.1] at h; cases h) f25_out.2.2.2 hpc
    fun st1 hr1 _ hp1 ↦ ?_
  obtain ⟨hx, hrdx1, hk1, -⟩ := f25_out
  rw [hx] at hp1
  simp only [PcOk] at hp1
  rw [Nat.add_assoc, b25_next] at hp1
  have hf1 : FillAt m0 st1.data p s j := hf.same (fun r hr ↦ reg_of_keepsAll hr1 hk1 (by
    revert hr; cases r <;> simp [fillKept])) (by assumption)
  refine loop4 hC hL hmap hW ((L - j) / 4) j (by omega) (by omega) st1 hp1 hf1 ?_
    fun st2 hf2 hp2 ↦ ?_
  · refine (hr1 .rdx _ hrdx1).trans ?_
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rdx = p from hrdx, show st.data.regs.get64 .rdi = _ from hrdi]
    exact end_apply p L
  · refine run_noneAcc hC.b27 f27.run (fun _ h ↦ by rw [f27_out.1] at h; cases h)
      (by rw [f27_out.2]; rfl) hp2 fun st3 hr3 hd3 hp3 ↦ ?_
    rw [f27_out.1] at hp3
    simp only [PcOk] at hp3
    refine .done _ ⟨hp3.trans hC.l24, hf2.same (fun r _ ↦ hr3 r (.reg r) ?_) hd3⟩
    rw [f27_out.2]
    exact noneS_reg r

/-- **The fill** (`L16` to `L24`): from the seed `s` in RAX, the chunk's length `L` in RDI and its
pointer `p` in RDX, the words `gIter s j` (`j < L`) at `p + 8 j`. -/
theorem fill_spec (hC : FillCode k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b17Offset))
    {L : Nat} (hL1 : 1 ≤ L) (hL4 : L ≤ 4096) (hrdi : reg st.data .rdi = BitVec.ofNat 64 L)
    (hL : (reg st.data .rdx).toNat + 8 * L < 2 ^ 64)
    (hmap : Mapped st.data.dmem (reg st.data .rdx) (8 * L))
    (hW : ∀ i < 8 * L, Rd (reg st.data .rdx + BitVec.ofNat 64 i) ∧ Wr (reg st.data .rdx + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      FillAt st.data st'.data (reg st.data .rdx) (reg st.data .rax) L) st := by
  obtain ⟨p, hp⟩ : ∃ p, reg st.data .rdx = p := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, reg st.data .rax = s := ⟨_, rfl⟩
  rw [hp] at hL hmap hW ⊢
  rw [hs]
  have hrdi' : st.data.regs.get64 .rdi = BitVec.ofNat 64 L := hrdi
  -- `b17`: `L ≠ 0`.
  refine run_noneAcc hC.b17 f17.run (fun _ h ↦ by rw [f17_out.1] at h; cases h) f17_out.2.2 hpc
    fun st1 hr1 hd1 hp1 ↦ ?_
  rw [f17_out.1] at hp1
  have hp1' := pc_cond_false hp1 (by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, hrdi', CmpOp.apply, BinOp.apply, low_W64,
      ext_W64, BitVec.and_self]
    exact ofNat_beq_zero hL1 (by omega))
  rw [Nat.add_assoc, b17_next] at hp1'
  have h1 : ∀ r, reg st1.data r = reg st.data r :=
    fun r ↦ reg_of_keepsAll hr1 f17_out.2.1 (mem_allRegs r)
  -- `b18`: `8 L - 8` in R11, `L mod 4` in RBX.
  refine run_noneAcc hC.b18 f18.run (fun _ h ↦ by rw [f18_out.1] at h; cases h) f18_out.2.2.2.2 hp1'
    fun st2 hr2 hd2 hp2 ↦ ?_
  obtain ⟨hx18, hrbx18, hr1118, hk18, -⟩ := f18_out
  rw [hx18] at hp2
  have hrdi1 : st1.data.regs.get64 .rdi = BitVec.ofNat 64 L := (h1 .rdi).trans hrdi
  have hlast : lastS.eval (Env.ofMachine st1.data []) = BitVec.ofNat 64 (8 * L - 8) := by
    simp only [lastS, Sym.eval, Env.ofMachine_regs, hrdi1]
    exact lastS_apply hL1 (by omega)
  have hrem : remS.eval (Env.ofMachine st1.data []) = BitVec.ofNat 64 (L % 4) := by
    simp only [remS, Sym.eval, hlast]
    exact remS_apply hL1 (by omega)
  have h2 : ∀ r ∈ Reg64.rax :: .rdx :: .rdi :: .r10 :: fillKept, reg st2.data r = reg st.data r :=
    fun r hr ↦ (reg_of_keepsAll hr2 hk18 hr).trans (h1 r)
  have hr11 : reg st2.data .r11 = BitVec.ofNat 64 (8 * L - 8) := (hr2 _ _ hr1118).trans hlast
  have hc24 : ∀ {env : Env}, (Sym.reg .r11).eval env = BitVec.ofNat 64 (8 * L - 8) →
      (SBool.cmp .ult .W64 (.reg .r11) (.lit 24)).eval env = decide (L < 4) := fun h ↦ by
    simp only [SBool.eval, Sym.eval] at h ⊢
    rw [h]
    exact ult24_ofNat hL1 (by omega)
  have hc18 : (SBool.cmp .eq .W32 remS (.lit 0)).eval (Env.ofMachine st1.data []) =
      decide (L % 4 = 0) := by
    simp only [SBool.eval, Sym.eval, hrem]
    exact eq32_ofNat (Nat.mod_lt _ (by decide))
  have hmap' : Mapped st.data.dmem p (8 * L) := hmap
  by_cases h4 : L % 4 = 0
  · -- `L18` (`b24`): no remainder.
    have hp2' := pc_cond_true hp2 (by rw [hc18]; exact decide_eq_true h4)
    rw [hC.l18] at hp2'
    refine run_noneAcc hC.b24 f24.run (fun _ h ↦ by rw [f24_out.1] at h; cases h) f24_out.2.2.2 hp2'
      fun st3 hr3 hd3 hp3 ↦ ?_
    obtain ⟨hx24, hr1024, hk24, -⟩ := f24_out
    rw [hx24] at hp3
    have hp3' := pc_cond_false hp3 (by
      rw [hc24 (env := Env.ofMachine st2.data []) hr11]
      exact decide_eq_false (by omega))
    rw [Nat.add_assoc, b24_next] at hp3'
    have hk3 : ∀ r ∈ Reg64.rax :: .rdx :: .rdi :: fillKept, reg st3.data r = reg st.data r :=
      fun r hr ↦ (reg_of_keepsAll hr3 hk24 (by revert hr; cases r <;> simp [fillKept])).trans
        (h2 r (by revert hr; cases r <;> simp [fillKept]))
    refine from_b25 hC hL hmap' hW (j := 0) (by omega) (by omega) hp3' ⟨fun r hr ↦ hk3 r (by simp [hr]),
      (hk3 _ (by simp)).trans hs, ?_, ?_⟩ ((hk3 _ (by simp)).trans hp)
      ((hk3 _ (by simp)).trans hrdi)
    · refine ((hr3 _ _ hr1024).trans ((h2 _ (by simp)).trans hp)).trans ?_
      simp
    · rw [hd3, hd2, hd1]
      exact Filled.zero _ _ _
  · -- `b19`, then the remainder loop (`L20`).
    have hp2' := pc_cond_false hp2 (by rw [hc18]; exact decide_eq_false h4)
    rw [Nat.add_assoc, b18_next] at hp2'
    refine run_noneAcc hC.b19 f19.run (fun _ h ↦ by rw [f19_out.1] at h; cases h) f19_out.2.2.2.2
      hp2' fun st3 hr3 hd3 hp3 ↦ ?_
    obtain ⟨hx19, hrbx19, hr1019, hk19, -⟩ := f19_out
    rw [hx19] at hp3
    simp only [PcOk] at hp3
    rw [Nat.add_assoc, b19_next] at hp3
    have hk3 : ∀ r ∈ Reg64.rax :: .rdx :: .rdi :: .r11 :: fillKept,
        reg st3.data r = reg st2.data r :=
      fun r hr ↦ reg_of_keepsAll hr3 hk19 hr
    have hrbx3 : reg st3.data .rbx = BitVec.ofNat 64 (8 * (L % 4)) := by
      refine (hr3 _ _ hrbx19).trans ?_
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [show st2.data.regs.get64 .rbx = _ from (hr2 _ _ hrbx18).trans hrem]
      exact shl3_apply (Nat.mod_lt _ (by decide))
    have hf3 : FillAt st.data st3.data p s 0 :=
      ⟨fun r hr ↦ (hk3 r (by simp [hr])).trans (h2 r (by simp [hr])),
        (hk3 _ (by simp)).trans ((h2 _ (by simp)).trans hs),
        by
          refine ((hr3 _ _ hr1019).trans ((h2 _ (by simp)).trans hp)).trans ?_
          simp,
        by
          rw [hd3, hd2, hd1]
          exact Filled.zero _ _ _⟩
    refine loop1 hC hL hmap' hW (L % 4) 0 (by omega) (Nat.mod_lt _ (by decide)) (by omega) st3 hp3
      hf3 hrbx3 fun st4 hf4 hk4 hp4 ↦ ?_
    -- `b21`: `L < 4`, or the unrolled loop.
    refine run_noneAcc hC.b21 f21.run (fun _ h ↦ by rw [f21_out.1] at h; cases h) f21_out.2.2 hp4
      fun st5 hr5 hd5 hp5 ↦ ?_
    rw [f21_out.1] at hp5
    have h5 : ∀ r, reg st5.data r = reg st4.data r :=
      fun r ↦ reg_of_keepsAll hr5 f21_out.2.1 (mem_allRegs r)
    have h43 : ∀ r ∈ [Reg64.rdx, .rdi], reg st4.data r = reg st.data r := fun r hr ↦
      (hk4 r (by revert hr; cases r <;> simp)).trans ((hk3 r (by revert hr; cases r <;> simp [fillKept])).trans (h2 r (by revert hr; cases r <;> simp [fillKept])))
    have hr11_4 : reg st4.data .r11 = BitVec.ofNat 64 (8 * L - 8) :=
      (hk4 _ (by simp)).trans ((hk3 _ (by simp)).trans hr11)
    have hf5 : FillAt st.data st5.data p s (L % 4) := by
      have := hf4.same (fun r _ ↦ h5 r) hd5
      rwa [Nat.zero_add] at this
    by_cases hlt : L < 4
    · have hp5' := pc_cond_true hp5 (by
        rw [hc24 (env := Env.ofMachine st4.data []) hr11_4]
        exact decide_eq_true hlt)
      refine .done _ ⟨hp5'.trans hC.l24, ?_⟩
      rwa [Nat.mod_eq_of_lt hlt] at hf5
    · have hp5' := pc_cond_false hp5 (by
        rw [hc24 (env := Env.ofMachine st4.data []) hr11_4]
        exact decide_eq_false hlt)
      rw [Nat.add_assoc, b21_next] at hp5'
      -- `b22`: to `L22`.
      refine run_noneAcc hC.b22 f22.run (fun _ h ↦ by rw [f22_out.1] at h; cases h)
        (by rw [f22_out.2]; rfl) hp5' fun st6 hr6 hd6 hp6 ↦ ?_
      rw [f22_out.1] at hp6
      simp only [PcOk] at hp6
      have h6 : ∀ r, reg st6.data r = reg st5.data r :=
        fun r ↦ hr6 r (.reg r) (by rw [f22_out.2]; exact noneS_reg r)
      exact from_b25 hC hL hmap' hW (j := L % 4) (by omega) (by omega) (hp6.trans hC.l22)
        (hf5.same (fun r _ ↦ h6 r) hd6)
        ((h6 _).trans ((h5 _).trans ((h43 _ (by simp)).trans hp)))
        ((h6 _).trans ((h5 _).trans ((h43 _ (by simp)).trans hrdi)))

end

end ProverX64V3Clmul.Pool.GPowers
