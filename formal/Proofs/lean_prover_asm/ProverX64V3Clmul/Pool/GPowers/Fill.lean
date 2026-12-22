module

public import ProverX64V3Clmul.Pool.GPowers.Exec

/-!
# A task's fill (x86-64)

`fill_spec`: from `L16` (`b17`) with the seed `s` in RAX, the chunk's length `L` (`1 ≤ L ≤ 4096`)
in RDI and its pointer `p` in RDX, the trampoline writes the words `gIter s j` (`j < L`) at
`p + 8 j` and reaches the loop's end (`L24`, `b3`), every other byte and the registers of
`fillKept` unchanged (`Filled`).

It writes `L mod 4` words in the remainder loop (`L20`, `b20`, `loop1`), then four at a time in the
unrolled loop (`L23`, `b26`, `loop4`). Each iteration runs in the environment of the bytes it
writes (`get?_one`); `filled_step` adds them to the words written so far.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0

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

end ProverX64V3Clmul.Pool.GPowers
