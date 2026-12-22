module

public import ProverAsm.Bus.X64.Balance.Forms.Reg
public import Elf.X64.Sym.Cfg.Rt

/-!
# `prove_balance`'s forms: what each edge's check says

A walk's leaf from cut `A` to cut `B` is an edge (`edgeChk`) or a call (`callChk`): `edgeOk2` or `callOk2`, the
source's dirty ranges and the leaf's writes covered by `B`'s or in a block (a region from 8 on, `covOk`), the writes
`LimOk`, and for a call RSP at the return slot and the arguments `args`. A panic leaf has RSP 8 into the frame
(`stopChk`). Each walk module (`Walk0` to `Walk2`) checks its leaves with these.
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Balance

@[expose] public section

/-- The source's ranges `l` are covered by `B`'s dirty ranges, or lie in a block (a region from 8 on). -/
def covOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all fun q => covered σ ex A B q || decide (8 ≤ q.1) && decide (q.2.2 ≤ sizeAt A.toCut q.1)

/-- **An edge** from `A` to `B` under `σ`, new regions from `p` on, the leaf `S` writing `lim`. -/
def edgeChk (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σ A B p S lim && covOk σ [] A B (A.dirty ++ lim) && LimOk A entryRs lim

/-- **A call** from `A` returning at `B`, the results `res`, the arguments `args`. -/
def callChk (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) (args : List (Reg64 × Sym)) : Bool :=
  callOk2 σ res [] A B p S lim [] [] && covOk σ (exOf res []) A B (A.dirty ++ lim) && LimOk A entryRs lim &&
    S.reg .rsp == some (.ptr 0 0) && args.all fun a => S.reg a.1 == some a.2

/-- **A panic leaf**: RSP 8 into the frame. -/
def stopChk (S : SState) : Bool := S.reg .rsp == some (.ptr 0 8)

/-- The writes of a leaf from a cut with the forms' block: the frame below the pushes, the block. -/
def limB : List (Nat × Nat × Nat) := [(0, 0, 2416), (8, 0, 432)]

/-- With table `t`'s coefficients' block too. -/
def limZ (t : Nat) : List (Nat × Nat × Nat) := limB ++ [(9, 0, 24 * wd t)]

/-- The leaf's first `n` bytes of region `r`: each written as a zero literal, or (below `k`) not written. -/
def zeroOrKeep (S : SState) (r n k : Nat) : Bool :=
  (List.range n).all fun i => match findWrite r i S.mem with
    | some (v, _) => decide (v = .lit 0)
    | none => decide (i < k)

/-- The words `ws`: each byte written by the leaf as the word's, or (if `keep`) not written. -/
def wordsChk (S : SState) (keep : Bool) (ws : List Write) : Bool :=
  ws.all fun w => (List.range w.n).all fun i => match findWrite w.r (w.off + i) S.mem with
    | some vt => decide (vt = (w.v, i))
    | none => keep

/-- **Zero bytes after a leaf** (`zeroOrKeep`): the first `n` bytes of region `r`, the first `k` zero before. -/
theorem zero_bytes [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m) {r : Nat}
    {b : BitVec 64} {N n k : Nat} (hb : env.regions[r]? = some (b, N)) (hn : n ≤ N)
    (hk : BytesAt env.mem0 b (List.replicate k 0)) (hc : zeroOrKeep Sy r n k = true) :
    BytesAt m.dmem b (List.replicate n 0) := by
  intro i hi
  rw [List.length_replicate] at hi
  rw [List.getElem_replicate, hm.mem r b N hb i (by omega)]
  have hci := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  unfold memByte
  cases hf : findWrite r i Sy.mem with
  | some vt =>
    obtain ⟨v, t⟩ := vt
    rw [hf] at hci
    obtain rfl : v = .lit 0 := of_decide_eq_true hci
    simp [Sym.eval, byteOf]
  | none =>
    rw [hf] at hci
    have hik : i < k := of_decide_eq_true hci
    have := hk i (by rw [List.length_replicate]; exact hik)
    rw [List.getElem_replicate] at this
    exact this

/-- **A word after a leaf** (`wordsChk`): its bytes the leaf wrote, or (if `keep`) as before. -/
theorem word_after [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {b : BitVec 64} {N : Nat} {keep : Bool} {ws : List Write} (hc : wordsChk Sy keep ws = true) {w : Write}
    (hw : w ∈ ws) (hb : env.regions[w.r]? = some (b, N)) (hn : w.off + w.n ≤ N)
    (hk : keep = true → ∀ i < w.n,
      env.mem0.get? (b + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i)) :
    ∀ i < w.n, m.dmem.get? (b + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro i hi
  have hci := List.all_eq_true.mp (List.all_eq_true.mp hc w hw) i (List.mem_range.mpr hi)
  rw [hm.mem w.r b N hb (w.off + i) (by omega)]
  unfold memByte
  cases hf : findWrite w.r (w.off + i) Sy.mem with
  | some vt =>
    rw [hf] at hci
    obtain rfl := of_decide_eq_true hci
    rfl
  | none =>
    rw [hf] at hci
    exact hk hci i hi

end

end ProverAsm.Bus.X64.Balance.Forms
