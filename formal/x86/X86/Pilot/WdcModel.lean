module

public import X86.Pilot.WdcWalks
public import X86.Pilot.MallocKit
public import X86.Pilot.GrowNNOne
public import X86.Cfg.Tac2Kit

/-!
# `verifier::whir::derive_config`: the Rust, the contract, the loop's points

`derive_config(log_n, log_inv_rate)` (`crates/verifier/src/whir.rs`): `queries = whir_queries(log_n, log_inv_rate)`
(the table `WHIR_QUERIES` at `.Lanon…65`, rows by rate from 1, 240 bytes each, entries by `log_n` from 16, a slice's
pointer and length; `Err(WhirShape)` outside rates 1 to 4 and `log_n` 16 to 30), then `folds = vec![6]`,
`log_inv_rates = vec![rate]`, `remaining = log_n - 6`, and while `remaining > 5`: push `last rate + last fold - 3`
(`- 1` after the first), fold `min(4, remaining)` (always 4 here). So `rounds = (log_n - 8) / 4` turns,
`log_inv_rates[i] = rate + 3 i`, `folds = [6, 4, …]`. `Err(QueryCountLadder)` unless `queries.len() = rounds + 1`.
Out pointer RDI, `log_n` RSI, `log_inv_rate` RDX. `Err` is `-1` then the error's index (16, 17).
-/

namespace X86.Pilot.WdcModel

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg

@[expose] public section

/-! ## The Rust, closed -/

/-- The table's label. -/
def tL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.65"

/-- The loop's turns. -/
def rounds (n : Nat) : Nat := (n - 8) / 4
/-- `log_inv_rates[i]`. -/
def rateAt (r i : Nat) : Nat := r + 3 * i
/-- `folds[i]`. -/
def foldAt (i : Nat) : Nat := if i = 0 then 6 else 4

/-- The Rust's `while` loop on `(folds, log_inv_rates, remaining)`, at most `fuel` turns. -/
def loop : Nat → List Nat × List Nat × Nat → List Nat × List Nat × Nat
  | 0, s => s
  | f + 1, (fo, lr, rem) =>
    if 5 < rem then
      loop f (fo ++ [min 4 rem], lr ++ [lr.getLastD 0 + fo.getLastD 0 - (if fo.length = 1 then 3 else 1)],
        rem - min 4 rem)
    else (fo, lr, rem)

theorem loop_step (f : Nat) (r j rem : Nat) (h : 5 < rem) :
    loop (f + 1) ((List.range (j + 1)).map foldAt, (List.range (j + 1)).map (rateAt r), rem) =
      loop f ((List.range (j + 2)).map foldAt, (List.range (j + 2)).map (rateAt r), rem - 4) := by
  have e1 : ((List.range (j + 1)).map foldAt).getLastD 0 = foldAt j := by
    rw [List.range_succ, List.map_append, List.getLastD_eq_getLast?]; simp
  have e2 : ((List.range (j + 1)).map (rateAt r)).getLastD 0 = rateAt r j := by
    rw [List.range_succ, List.map_append, List.getLastD_eq_getLast?]; simp
  simp only [loop, h, ↓reduceIte, e1, e2, List.length_map, List.length_range]
  have f1 : foldAt (j + 1) = 4 := by simp [foldAt]
  have r1 : rateAt r j + foldAt j - (if j + 1 = 1 then 3 else 1) = rateAt r (j + 1) := by
    unfold rateAt foldAt
    by_cases hj : j = 0 <;> simp [hj] <;> omega
  rw [show min 4 rem = 4 by omega, show j + 2 = (j + 1) + 1 from rfl, List.range_succ (n := j + 1),
    List.map_append, List.map_append, r1]
  simp only [List.map_cons, List.map_nil, f1]

theorem loop_end (f : Nat) (s : List Nat × List Nat) (rem : Nat) (h : rem ≤ 5) : loop f (s.1, s.2, rem) =
    (s.1, s.2, rem) := by
  cases f <;> simp [loop, show ¬5 < rem by omega]

/-- **The Rust's loop, closed**: `rounds` turns from `log_n - 6`, for `log_n` from 16 to 30. -/
theorem loop_closed (n r : Nat) (h1 : 16 ≤ n) (h2 : n ≤ 30) :
    loop n ([6], [r], n - 6) =
      ((List.range (rounds n + 1)).map foldAt, (List.range (rounds n + 1)).map (rateAt r), n - 6 - 4 * rounds n) := by
  have key : ∀ t j f, j + t = rounds n → t ≤ f → 4 * j ≤ n - 6 →
      loop f ((List.range (j + 1)).map foldAt, (List.range (j + 1)).map (rateAt r), n - 6 - 4 * j) =
        ((List.range (rounds n + 1)).map foldAt, (List.range (rounds n + 1)).map (rateAt r),
          n - 6 - 4 * rounds n) := by
    intro t
    induction t with
    | zero =>
      intro j f hj _ _
      subst hj
      exact loop_end f (_, _) _ (by unfold rounds; omega)
    | succ t ih =>
      intro j f hj hf h4
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [loop_step f r j _ (by unfold rounds at hj; omega)]
      have := ih (j + 1) f (by omega) (by omega) (by unfold rounds at hj; omega)
      rw [show n - 6 - 4 * j - 4 = n - 6 - 4 * (j + 1) by omega]
      exact this
  have := key (rounds n) 0 n (by omega) (by unfold rounds; omega) (by omega)
  simpa [foldAt, rateAt] using this

/-! ## The contract -/

section
variable [AllocModel] [XHost]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def nOf (m : MachineData) : Nat := (reg m .rsi).toNat
def rOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- The table. -/
def T : BitVec 64 := (Labels.label tL).toBitVec
/-- The table's entry at `(log_n, rate)`. -/
def ent (m : MachineData) : BitVec 64 := T + BitVec.ofNat 64 (240 * (rOf m - 1) + 16 * (nOf m - 16))
/-- `queries`' pointer and length. -/
def qp (m : MachineData) : BitVec 64 := word m.dmem (ent m)
def ql (m : MachineData) : BitVec 64 := word m.dmem (ent m + BitVec.ofNat 64 8)
/-- The frame's base: the entry's RSP less 200 (region 0). -/
def B (m : MachineData) : BitVec 64 := R 200 m
/-- The shapes the table admits. -/
def Shape (m : MachineData) : Prop := 1 ≤ rOf m ∧ rOf m ≤ 4 ∧ 16 ≤ nOf m ∧ nOf m ≤ 30

/-- The precondition: the stack the callees use (`Stk 408`, `grow_one`'s window exactly), aligned as at a call; `out`
(64 bytes) and the table (960 bytes, nonnull) data memory, not wrapping, apart from the stack, the registry and each
other. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 408 m
  al : (rspOf m).toNat % 16 = 8
  oMap : Mapped m.dmem (outOf m) 64
  oNw : NoWrap (outOf m) 64
  oW : Apart (outOf m) 64 (W 408 m) (stack + 416)
  oG : Apart (outOf m) 64 base size
  tMap : Mapped m.dmem T 960
  tNw : NoWrap T 960
  t0 : T ≠ 0
  tW : Apart T 960 (W 408 m) (stack + 416)
  tG : Apart T 960 base size
  tO : Apart T 960 (outOf m) 64

/-- What the function may write: `out`, the registry, the stack below the return address, and bytes that were not data
memory. -/
def Wr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outOf m) 64 q ∨ InRange base size q ∨ InRange (W 408 m) (stack + 408) q ∨ m.dmem.get? q = none

/-- A block owned at `d`, of `cap` words, fresh since the entry. -/
structure Blk (m : MachineData) (d : DataMem) (p : BitVec 64) (cap : Nat) : Prop where
  nz : p ≠ 0
  live : live d p = some (cap * 8)
  map : Mapped d p (cap * 8)
  nw : NoWrap p (cap * 8)
  ag : Apart p (cap * 8) base size
  fr : ∀ i < cap * 8, m.dmem.get? (p + BitVec.ofNat 64 i) = none

/-- A `Vec<usize>` at `out + o` holding `f 0, …, f (len - 1)`. -/
structure VecAt (m m' : MachineData) (o len : Nat) (f : Nat → Nat) : Prop where
  ln : word m'.dmem (outOf m + BitVec.ofNat 64 (o + 16)) = BitVec.ofNat 64 len
  le : len ≤ (word m'.dmem (outOf m + BitVec.ofNat 64 o)).toNat
  blk : Blk m m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 (o + 8)))
    (word m'.dmem (outOf m + BitVec.ofNat 64 o)).toNat
  vals : ∀ i < len, word m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 (o + 8)) + BitVec.ofNat 64 (8 * i)) =
    BitVec.ofNat 64 (f i)

/-- `Err(e)`. -/
def Err (m m' : MachineData) (e : Nat) : Prop :=
  word m'.dmem (outOf m) = BitVec.allOnes 64 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 8) = BitVec.ofNat 64 e

/-- The postcondition: `Err(WhirShape)` outside the table's shapes; `Err(QueryCountLadder)` unless the query count is
`rounds + 1`; else `Ok(WhirConfig { log_inv_rates, folds, queries })`, both vectors fresh blocks; every byte outside
`Wr` as it was; the callee-saved registers, the data memory and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  (¬Shape m → Err m m' 16) ∧
  (Shape m → (ql m).toNat ≠ rounds (nOf m) + 1 → Err m m' 17) ∧
  (Shape m → (ql m).toNat = rounds (nOf m) + 1 → VecAt m m' 0 (rounds (nOf m) + 1) (rateAt (rOf m)) ∧
    VecAt m m' 24 (rounds (nOf m) + 1) foldAt ∧ word m'.dmem (outOf m + BitVec.ofNat 64 48) = qp m ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 56) = ql m) ∧
  SameOutside m.dmem m'.dmem (Wr m) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The loop's points -/

/-- The loop's exit test: `!((log_n - 12) >> 2)`. -/
def nx (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 1 - (nOf m - 12) / 4)

/-- The caller's words: the pushes and the return address. -/
def ws0 (m : MachineData) : List (Nat × BitVec 64) :=
  [(152, reg m .rbx), (160, reg m .r12), (168, reg m .r13), (176, reg m .r14), (184, reg m .r15),
    (192, reg m .rbp), (200, word m.dmem (rspOf m))]

/-- With the loop's constants: `out`, `queries`, the exit test. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  ws0 m ++ [(40, outOf m), (72, qp m), (80, ql m), (88, nx m)]

/-- The vectors' headers: `folds` at 16, `log_inv_rates` at 48. -/
def hdr (cF : Nat) (pF : BitVec 64) (lF cL : Nat) (pL : BitVec 64) (lL : Nat) : List (Nat × BitVec 64) :=
  [(16, BitVec.ofNat 64 cF), (24, pF), (32, BitVec.ofNat 64 lF), (48, BitVec.ofNat 64 cL), (56, pL),
    (64, BitVec.ofNat 64 lL)]

/-- What every point of the loop keeps: the frame, the vectors (`lL` rates, `lF` folds), the frame since the entry. -/
structure Body (m : MachineData) (cF : Nat) (pF : BitVec 64) (lF cL : Nat) (pL : BitVec 64) (lL : Nat)
    (d : MachineData) : Prop where
  sh : Shape m
  cf : CallFrame m (B m) (ws m) d
  hd : WordsAt d.dmem (B m) (hdr cF pF lF cL pL lL)
  bF : Blk m d.dmem pF cF
  bL : Blk m d.dmem pL cL
  ap : Apart pF (cF * 8) pL (cL * 8)
  hlF : lF ≤ cF
  hlL : lL ≤ cL
  cF16 : cF ≤ 16
  cL16 : cL ≤ 16
  vF : ∀ i < lF, word d.dmem (pF + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (foldAt i)
  vL : ∀ i < lL, word d.dmem (pL + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (rateAt (rOf m) i)
  fr : SameOutside m.dmem d.dmem (Wr m)

/-- The head (directive 68), `L` of each pushed. -/
structure AtH (k : Nat) (m : MachineData) (L : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 68)
  L1 : 1 ≤ L
  Lc : L ≤ rounds (nOf m)
  body : ∃ cF pF cL pL, Body m cF pF L cL pL L st.data ∧ reg st.data .rbp = BitVec.ofNat 64 cL ∧
    reg st.data .r12 = pL ∧ reg st.data .r15 = pF
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rax : reg st.data .rax = BitVec.ofNat 64 (L + 1)

/-- The rates' push (directive 84 and after its `grow_one`, 82): room for `rates[L]`. -/
structure AtP (k : Nat) (m : MachineData) (L : Nat) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  L1 : 1 ≤ L
  Lc : L ≤ rounds (nOf m)
  body : ∃ cF pF cL pL, Body m cF pF L cL pL L st.data ∧ L < cL ∧
    (i = 84 → reg st.data .rbp = BitVec.ofNat 64 cL ∧ reg st.data .r12 = pL) ∧ reg st.data .r15 = pF
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  r13 : reg st.data .r13 = BitVec.ofNat 64 (L + 1)
  r14 : reg st.data .r14 = BitVec.ofNat 64 L
  rbx : reg st.data .rbx = BitVec.ofNat 64 (rateAt (rOf m) L)

/-- The folds' push (directive 91): `rates[L]` pushed, room for `folds[L]`. -/
structure AtQ (k : Nat) (m : MachineData) (L : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 91)
  L1 : 1 ≤ L
  Lc : L ≤ rounds (nOf m)
  body : ∃ cF pF cL pL, Body m cF pF L cL pL (L + 1) st.data ∧ L < cF
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  r13 : reg st.data .r13 = BitVec.ofNat 64 (L + 1)

end

end

end X86.Pilot.WdcModel
