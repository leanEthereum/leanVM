import LeanVMTests.Programs.Support

/-!
# The compiler's test programs

Small programs over the guest language's runtime constructs (branches, `match` and dispatch, loops in the exponent, Keccak, hints), each proved and verified by the Rust prover on the public input it publishes (`crates/prover/lean_vm_core/tests/suite/inputs.rs`) and run by the interpreter on it (`LeanVMTests.Programs.Run`). `+` on words is `XOR`, and `g = 2`, so `3·g = 6`. Each writes its program as the notation reads (`formal/Proofs/lean_vm/LeanVM/Dsl/README.md`); where a value is bound before a branch or a call, it is because the program was compiled so, which its committed compilation pins.
-/

namespace LeanVMTests.Programs.Basic

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl LeanVMTests.Programs

/-- Runtime branches on field equality, the `else` of one a branch of its own, and a branch in a loop body (a helper's frame). Published: `(5, 13 + 17) = (5, 28)`. -/
def conditionals : TestProgram where
  name := "conditionals"
  publicInput := [lit 5, lit 28]
  program := [("main", [mainOf do
    let r ← B.heap 4
    let x ← val (GEN ^ 3)
    vm_if x == GEN ^ 3 then
      r[GEN ^ 0] := 5
    else
      r[GEN ^ 0] := 7
    let g1 ← val GEN
    let g3 ← val (GEN ^ 3)
    vm_if x == g1 then
      r[GEN] := 11
    else vm_if x == g3 then
      r[GEN] := 13
    else
      r[GEN] := 15
    for i in mul_range 1 (GEN ^ 4) carrying r do
      vm_if i == GEN ^ 2 then
        r[GEN ^ 2] := 17
      else
        pure ()
    publish r[GEN ^ 0] (r[GEN] + r[GEN ^ 2])])]

/-- `hash_pair(buf, j)`, a family over the compile-time `j`: the digest of the heap pair at `2j`, hashed with itself. -/
guest_fn hashPair (j : Nat) (buf : Word) : Word × Word := do
  let h ← B.stackBuf 2
  keccak buf[2 * j : 2 * j + 2] buf[2 * j : 2 * j + 2] h
  return (h[0], h[1])

/-- A family called directly and from a fused `match` (a dispatch), its instance at `0` shared. Published: `H(quad0, quad0) + H(quad1, quad1)`, cell by cell. -/
def constParams : TestProgram where
  name := "const_params"
  publicInput := [lit 157908933584918725715541133239856802159,
    lit 40624458567139149906120084677986376415]
  program := [("main", [mainOf do
    let buf ← B.heap 4
    buf[GEN ^ 0] := 5
    buf[GEN] := 7
    buf[GEN ^ 2] := 11
    buf[GEN ^ 3] := 13
    let (a0, a1) ← hashPair.call 0 buf
    let x ← val GEN
    let (b0, b1) ← vm_dispatch log x with j < 2 => hashPair j (buf)
    publish (a0 + b0) (a1 + b1)]),
    ("hash_pair", [hashPair 0, hashPair 1])]

/-- Fibonacci in the exponent: `fib[g^k]` holds `g^F_k`, one `MUL` per step, the state carried through the heap. Published: `(g^89, g^89)`. -/
def fibonacci : TestProgram where
  name := "fibonacci"
  publicInput := [gp 89, gp 89]
  program := [("main", [mainOf do
    let fib ← B.heap 12
    fib[GEN ^ 0] := 1
    fib[GEN] := GEN
    for i in mul_range 1 (GEN ^ 10) carrying fib do
      let q ← val (fib * i)  -- fib[i·g^2] = fib[i] · fib[i·g], the pointer fib·i made once
      q[GEN ^ 2] := q[GEN ^ 0] * q[GEN]
    let out ← val fib[GEN ^ 11]
    assert out == GEN ^ 89
    assert log out < 128
    publish out out])]

/-- The Fibonacci benchmark (`bench/`, `cargo leanvm-bench fibonacci --n N`): `N = 1000·B` steps in the exponent, the block count read at run time from the second public word `g^B`, so one program serves every `N`: block `j` reads its boundary pair at `g^{2j}`, `g^{2j+1}` of the heap, runs 1000 `MUL`s in frame cells and writes the next pair. Published: `(g^F(N), g^B)`; at `N = 2000`, `F(2000) mod 2^64 - 1 = 4133460837788448765`. -/
def fibonacciBench : TestProgram where
  name := "fibonacci_bench"
  publicInput := [lit 8035997182686239527, gp 2]
  program := [("main", [mainOf do
    let pub ← publicPtr
    let stop ← val pub[GEN]
    assert log stop < 16385
    let buff ← B.heapBufDyn (← val (stop * stop * GEN ^ 2))
    buff[GEN ^ 0] := 1
    buff[GEN] := GEN
    for x in mul_range 1 stop carrying buff do
      let q ← val (buff * (x * x))
      let f ← B.stackBuf 1002
      f[0] := q[GEN ^ 0]
      f[1] := q[GEN]
      for j in [2:1002] do
        f[j] := f[j - 2] * f[j - 1]
      q[GEN ^ 2] := f[1000]
      q[GEN ^ 3] := f[1001]
    let q ← val (buff * (stop * stop))
    pub[GEN ^ 0] := q[GEN ^ 0]])]

/-- A Keccak chain over heap pairs addressed by the loop counter: value `k` at `g^{2k}`, `g^{2k+1}`, value `k + 1 = H(value k, value k)`. Published: `H^3(5, 7)`. -/
def hashHeapChain : TestProgram where
  name := "hash_heap_chain"
  publicInput := [lit 27240554859721455327970068208906002034,
    lit 119514610692047185288834508057685931752]
  program := [("main", [mainOf do
    let buf ← B.heap 8
    buf[GEN ^ 0] := 5
    buf[GEN] := 7
    for i in mul_range 1 (GEN ^ 3) carrying buf do
      let q ← val (buf * (i * i))
      keccak q[0:2] q[0:2] q[2:4]
    publish buf[GEN ^ 6] buf[GEN ^ 7]])]

/-- Keccak over frame and heap slices, as inputs and as the output. Published: `H(H(a[0:2], hb[0:2]), a[0:2])`, read back from the heap. -/
def hashSlices : TestProgram where
  name := "hash_slices"
  publicInput := [lit 21505378141451040915105957038093575295,
    lit 314243486001112001756598571412583305209]
  program := [("main", [mainOf do
    let a ← B.stackBuf 4
    a[0] := 5
    a[1] := 7
    a[2] := 0
    a[3] := 0
    let hb ← B.heap 4
    hb[GEN ^ 0] := 11
    hb[GEN] := 13
    let h ← B.stackBuf 2
    keccak a[0:2] hb[0:2] h
    keccak h a[0:2] hb[2:4]
    publish hb[GEN ^ 2] hb[GEN ^ 3]])]

/-- A heap buffer sized at run time, the size in the exponent: a hinted `m = g^2` gives `m·m = g^4` cells, filled from a stream and summed. Published: `(1 + 2 + 4 + 8, g^3) = (15, g^3)`. -/
def heapbufDyn : TestProgram where
  name := "heapbuf_dyn"
  publicInput := [lit 15, gp 3]
  streams := [("m", [[gp 2]]), ("vals", [[lit 1, lit 2, lit 4, lit 8]])]
  program := [("main", [mainOf do
    let mb ← B.stackBuf 1
    hint_witness mb "m"
    let m := mb[0]
    let buf ← B.heapBufDyn (← val (m * m))
    hint_witness buf[0:4] "vals"
    publish (buf[GEN ^ 0] + buf[GEN] + buf[GEN ^ 2] + buf[GEN ^ 3]) (GEN ^ 3)])]

/-- Witness streams into frame cells and heap slices, each value pinned by the program (a range check, equalities, an `XOR`), one stream read twice. Published: `(g^5, 6)`. -/
def hint : TestProgram where
  name := "hint"
  publicInput := [gp 5, lit 6]
  streams := [("r", [[gp 5, lit 12], [lit 9]]), ("h", [[lit 3, lit 5, lit 6]])]
  program := [("main", [mainOf do
    let sb ← B.stackBuf 2
    hint_witness sb "r"
    assert log sb[0] < 8
    assert sb[1] == 12
    let hb ← B.heap 4
    hint_witness (← hb.slice 0 3) "h"
    assert hb[GEN ^ 0] + hb[GEN] == hb[GEN ^ 2]
    hint_witness (← hb.slice 3 1) "r"
    assert hb[GEN ^ 3] == 9
    publish sb[0] hb[GEN ^ 2]])]

/-- `match` on `log x`, in `main` and in a loop body (a helper of its own), each arm writing its constant into the target cell. Published: `(21, 5 + 7 + 9) = (21, 11)`. -/
def «match» : TestProgram where
  name := "match"
  publicInput := [lit 21, lit 11]
  program := [("main", [mainOf do
    let r ← B.heap 4
    let x ← val (GEN ^ 2)
    vm_match log x into v = [_] with
      | 0 => v[0] := 11
      | 1 => v[0] := 17
      | 2 => v[0] := 21
      | 3 => v[0] := 27
      | 4 => v[0] := 31
      | 5 => v[0] := 37
    r[GEN ^ 0] := v[0]
    for i in mul_range 1 (GEN ^ 3) carrying r do
      vm_match log i into w = [_] with
        | 0 => w[0] := 5
        | 1 => w[0] := 7
        | 2 => w[0] := 9
      r[i * GEN] := w[0]
    publish r[GEN ^ 0] (r[GEN] + r[GEN ^ 2] + r[GEN ^ 3])])]

/-- `shift(v) = v·g`. -/
guest_fn shift (v : Word) : Ex := do
  let g ← val GEN
  return v * g

/-- `two(v) = (v, v·g)`. -/
guest_fn two (v : Word) : Word × Ex := do
  let g ← val GEN
  return (v, v * g)

/-- `match` arms that call functions, each writing its returned values into the targets. With `x = g^3`: `shift(3) = 6`, `two(3) = (3, 6)`. Published: `(6, 3 + 6) = (6, 5)`. -/
def matchArms : TestProgram where
  name := "match_arms"
  publicInput := [lit 6, lit 5]
  program := [("main", [mainOf do
    let x ← val (GEN ^ 3)
    vm_match log x into r = [_] for i < 6 =>
      call_into shift [(i : Ex)] r
    assert r[0] == 6
    vm_match log x into ab = [_, _] for i < 6 =>
      call_into two [((if i < 2 then 1 else i : Nat) : Ex)] ab
    publish r[0] (ab[0] + ab[1])]),
    ("shift", [shift]), ("two", [two])]

/-- Loops to a runtime bound: a hinted `n = g^5`, range-checked, squares five times (`buf[g^k] = g^{2^k}`); a second loop's bound equals its start, so its impossible assertion never runs. Published: `(g^32, g^5)`. -/
def runtimeLoop : TestProgram where
  name := "runtime_loop"
  publicInput := [gp 32, gp 5]
  streams := [("n", [[gp 5]]), ("m", [[lit 1]])]
  program := [("main", [mainOf do
    let nb ← B.stackBuf 1
    hint_witness nb "n"
    let n := nb[0]
    assert log n < 16
    let buf ← B.heap 40
    buf[GEN ^ 0] := GEN
    for i in mul_range 1 n carrying buf do
      let q ← val (buf * i)
      let a ← val q[GEN ^ 0]
      q[GEN] := a * a
    let mb ← B.stackBuf 1
    hint_witness mb "m"
    let m := mb[0]
    assert log m < 16
    for _ in mul_range 1 m do
      assert 1 == 0
    let p ← val (buf * n)
    publish p[GEN ^ 0] n])]

/-- `walk(buf, n)`: `n` Keccak steps over heap pairs, then the last pair. -/
guest_fn walk (n : Nat) (buf : Word) : Ex × Ex := do
  for i in [0:n] do
    keccak buf[2 * i : 2 * i + 2] buf[2 * i : 2 * i + 2] buf[2 * i + 2 : 2 * i + 4]
  return (buf[GEN ^ (2 * n)], buf[GEN ^ (2 * n + 1)])

/-- A WOTS-style walk: a range-checked runtime digit dispatches to a family's instance; the recomputation at the end writes an already written pair, so write-once makes it a digest assertion; a branch not taken holds an impossible assertion. Published: `H^2(5, 7)`. -/
def wotsWalk : TestProgram where
  name := "wots_walk"
  publicInput := [lit 208822183413446500621413149391147122921,
    lit 118328345503752981047975230716482008923]
  program := [("main", [mainOf do
    let buf ← B.heap 16
    buf[GEN ^ 0] := 5
    buf[GEN] := 7
    let d ← val (GEN ^ 2)
    assert log d < 4
    let (t0, t1) ← vm_dispatch log d with i < 4 => walk i (buf)
    vm_if d != GEN ^ 2 then
      assert 1 == 0
    let v ← B.stackBuf 2
    v[0] := t0
    v[1] := t1
    keccak buf[2:4] buf[2:4] v
    publish t0 t1]),
    ("walk", (List.range 4).map walk)]

/-- `one()`: the first entry of stream `x`, asserted to be `1`. -/
guest_fn one : Word := do
  let x ← hint_witness "x"
  assert x == 1
  return x

/-- `one() ** 0` is `1`, and its base still runs: `one()` pops the first entry of stream `x` and asserts it, so the second pop reads the second entry, `5`. Published: `(5, 1)`. -/
def zeroPower : TestProgram where
  name := "zero_power"
  publicInput := [lit 5, lit 1]
  streams := [("x", [[lit 1], [lit 5]])]
  program := [("main", [mainOf do
    discard one.call
    let y ← val (1 : Nat)
    let z ← hint_witness "x"
    publish z y]), ("one", [one])]

/-- A `match` whose arms are a constant, `2^65 + 1`, a word past `u64`, lowered in place with no dispatch. Published: `(2^65 + 1, 2^65 + 1)`. -/
def matchBuiltin : TestProgram where
  name := "match_builtin"
  publicInput := [lit (2 ^ 65 + 1), lit (2 ^ 65 + 1)]
  program := [("main", [mainOf do
    let x ← val GEN
    vm_match log x into r = [_] with
      | 0 => r[0] := (2 ^ 65 + 1 : Nat)
      | 1 => r[0] := (2 ^ 65 + 1 : Nat)
    publish r[0] r[0]])]

/-! ## `keccak_row` on byte words

The bytes of `keccak_words`, hashed here by the statement's Keccak-256: a 42-byte header, two 20-byte values `x` and `y`, `Th1 = H(header | x)` and `Th2 = H(header | Th1 | y)` cut to 20 bytes, and the stream `header | c0 | c1 | c2 | c3 | Th2 | Th1 | y`, 182 bytes in two blocks, `Th2` across them. -/

namespace KeccakWords

open LeanVM.Protocol.KeccakHash

/-- `n` bytes, byte `i` being `a·i + b`. -/
def bytes (n a b : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (a * i + b)

/-- The bytes `[a, b)` of `bs` as the number they spell, the first byte lowest: `natWord` of it is the word holding them. -/
def le (bs : List UInt8) (a b : Nat) : Nat := ((bs.take b).drop a).foldr (fun x acc => x.toNat + 256 * acc) 0

/-- The first 20 bytes of Keccak-256. -/
def th (bs : List UInt8) : List UInt8 := (digestBytes (keccak256 bs)).take 20

def header : List UInt8 := bytes 42 3 1
def x : List UInt8 := bytes 20 7 5
def y : List UInt8 := bytes 20 11 2
def consts : List UInt8 := bytes 80 13 9
def th1 : List UInt8 := th (header ++ x)
def th2 : List UInt8 := th (header ++ th1 ++ y)
def stream : List UInt8 := header ++ consts ++ th2 ++ th1 ++ y
def digest : List UInt8 := digestBytes (keccak256 stream)

end KeccakWords

open KeccakWords in
/-- `keccak_row` on byte words, each hash one `KECCAK`. `Th1` reads the `head` layout (the header in three words of 16, 18 and 8 bytes, a 20-byte value one word, the padding's `0x01` and `0x80` constant words) and writes one word (`value`). `Th2` reads `Th1` as a value and writes its own cut at byte 14 (`cut`), the two words a stream takes of a value across its blocks. The stream's first block reads `head` and writes its state in the next block's layout (`state`, `out_packed`); the second reads `packed` at byte 6, each word the stream's added to the state's, the capacity in place, and writes the digest's two cells (`two`). Published: `H(stream)`. -/
def keccakWords : TestProgram where
  name := "keccak_words"
  publicInput := [natWord (le digest 0 16), natWord (le digest 16 32)]
  program := [("main", [mainOf do
    let h0 := le header 0 16
    let h1 := le header 16 34
    let h2 := le header 34 42
    let xw := le x 0 20
    let yw := le y 0 20
    -- the closing 0x80, byte 135 of a block: byte 13 of `head`'s word 7, byte 9 of word 7 packed at 6
    let closeHead : Nat := 0x80 * 2 ^ (8 * 13)
    let closePacked : Nat := 0x80 * 2 ^ (8 * 9)
    let t1 ← B.stackBuf 1
    keccak_row [h0, h1, h2, xw, 1, 0, 0, closeHead] t1 (head := 1) (value := 1)
    let t2 ← B.stackBuf 2
    keccak_row [h0, h1, h2, t1[0], yw, 1, 0, closeHead] t2 (head := 1) (cut := 14)
    let c0 := le consts 0 20
    let c1 := le consts 20 40
    let c2 := le consts 40 60
    let c3 := le consts 60 80
    let st ← B.stackBuf 13
    keccak_row [h0, h1, h2, c0, c1, c2, c3, t2[0]] st (head := 1) (state := 1) (out_packed := 6)
    let out ← B.stackBuf 2
    keccak_row [st[0] + t2[1], st[1] + t1[0], st[2] + yw, st[3] + 1, st[4], st[5], st[6], st[7] + closePacked, st[8]] out (cap := st[9:13]) (packed := 6) (two := 1)
    publish out[0] out[1]])]

/-! ## A stream of values over six blocks

The bytes of `keccak_stream`: the header, then 38 values of 20 bytes, 802 bytes in six blocks. Block `b ≥ 1` starts `(2 + 4b) mod 20` bytes into a value, so the five later blocks read the five packed layouts, and the five values across two blocks are cut at 14, 10, 6, 2 and 18 bytes. -/

namespace KeccakStream

open LeanVM.Protocol.KeccakHash KeccakWords

/-- The stream's values. -/
def count : Nat := 38

/-- The byte value `j` starts at. -/
def start (j : Nat) : Nat := 42 + 20 * j

/-- Whether value `j` lies across two blocks. -/
def across (j : Nat) : Bool := start j / 136 != (start j + 19) / 136

/-- What the hash of the value `j` across two blocks reads after the header. -/
def seed (j : Nat) : List UInt8 := bytes 20 3 j

/-- Value `j`: a hash's when it lies across two blocks, else constant bytes. -/
def value (j : Nat) : List UInt8 := if across j then th (header ++ seed j) else bytes 20 (j + 2) (5 * j)

def stream : List UInt8 := header ++ (List.range count).flatMap value
def digest : List UInt8 := digestBytes (keccak256 stream)
def blocks : Nat := stream.length / 136 + 1

/-- The padded stream's constant bytes: the values across two blocks zero. -/
def consts : List UInt8 :=
  let known := header ++ (List.range count).flatMap fun j => if across j then List.replicate 20 0 else value j
  ((known ++ List.replicate (blocks * 136 - known.length) 0).modify known.length (· ^^^ padFirst)).modify
    (blocks * 136 - 1) (· ^^^ padLast)

/-- The layout block `b` is read in: `head`, then packed at `(2 + 4b) mod 20`. -/
def layout (b : Nat) : LeanVM.Semantics.KeccakLayout :=
  if b = 0 then .head else .packed (Fin.ofNat 5 ((2 + 4 * b) % 20 / 4))

end KeccakStream

open KeccakWords (header le) in
open KeccakStream in
/-- A stream hash as a signature's key compression runs it, the rows built by the builder (`B.keccakRow`). Each value across two blocks is a hash cut where its first block ends (`cut`), its two words read by the two blocks. Block 0 reads `head` and each later block the packed layout its offset gives, every word the stream's (a constant, or a cut value's part) added to the state's, which the block before wrote in that layout (`state`, `out_packed`); the last block writes the digest's two cells (`two`). Published: `H(stream)`. -/
def keccakStream : TestProgram where
  name := "keccak_stream"
  publicInput := [natWord (le digest 0 16), natWord (le digest 16 32)]
  program := [("main", [mainOf do
    let h0 := le header 0 16
    let h1 := le header 16 34
    let h2 := le header 34 42
    let closeHead : Nat := 0x80 * 2 ^ (8 * 13)
    -- the values across two blocks: value `j`'s two words, cut after its bytes in the earlier block
    let mut cuts : List (Nat × List V) := []
    for j in [0:count] do
      if across j then
        let x := le (seed j) 0 20
        let parts ← B.stackBuf 2
        keccak_row [h0, h1, h2, x, 1, 0, 0, closeHead] parts (head := 1) (cut := 136 - start j % 136)
        cuts := cuts ++ [(j, parts)]
    let mut st : List V := []
    for b in [0:blocks] do
      let mut ws : List RowWord := []
      for c in [0:9] do
        let r := (layout b).range c
        -- the word's constant bytes, and the part of a value across two blocks it is: the first, or block `b`'s word 0
        let k := le consts (136 * b + r.1) (136 * b + r.2)
        let part : Option V := cuts.findSome? fun (j, parts) =>
          if start j == 136 * b + r.1 then parts[0]? else if start j / 136 + 1 == b && c == 0 then parts[1]? else none
        let sum : List Ex := (if b = 0 then [] else [Ex.w ⟨st.getD c default⟩]) ++
          (if k = 0 then [] else [Ex.c (natWord k)]) ++ (part.map fun v => Ex.w ⟨v⟩).toList
        ws := ws ++ [match sum with
          | [] => RowWord.zero
          | e :: es => ToRow.row (es.foldl (· + ·) e)]
      let last := b + 1 == blocks
      let dst ← B.stackBuf (if last then 2 else 13)
      B.keccakRow (.words ws) dst
        { head := b == 0, packed := if b = 0 then 0 else (2 + 4 * b) % 20, state := !last, two := last,
          outPacked := if last then 0 else (2 + 4 * (b + 1)) % 20 }
        (cap := if b = 0 then none else some (.frame (st.drop 9)))
      st := dst
    publish st[0] st[1]])]

/-! ## `keccak_cells` across blocks

The message of `keccak_shared_cells`, 416 bytes, 26 cells of 16 bytes in four blocks, so that cells 8 and 25 are each shared by an even block and the odd one after it. -/

namespace KeccakSharedCells

open LeanVM.Protocol.KeccakHash

def message : List UInt8 := KeccakWords.bytes 416 37 11
def cells : List E := (List.range 26).map fun i => natWord (KeccakWords.le message (16 * i) (16 * i + 16))
def digest : List UInt8 := digestBytes (keccak256 message)

end KeccakSharedCells

open KeccakSharedCells in
/-- A message of cells hashed across blocks, the shared cells' halves split by the builder (`B.splitHalves`): hinted cells in a frame run, in one statement; then the same cells in the heap, the first two blocks absorbed unpadded (`final := false`) and the last two from the state they leave, which writes the same digest again. Published: the digest. -/
def keccakSharedCells : TestProgram where
  name := "keccak_shared_cells"
  publicInput := [natWord (KeccakWords.le digest 0 16), natWord (KeccakWords.le digest 16 32)]
  streams := [("cells", [cells])]
  program := [("main", [mainOf do
    let run ← B.stackBuf 26
    hint_witness run "cells"
    let out ← B.stackBuf 2
    keccak_cells run out
    let buf ← B.heap 26
    for i in [0:26] do
      buf[GEN ^ i] := run[i]
    let st ← B.stackBuf 13
    keccak_cells buf[0:17] st (final := false)
    keccak_cells buf[17:26] out (state := st)
    publish out[0] out[1]])]

/-- The compiler's test programs. -/
def all : List TestProgram := [conditionals, constParams, fibonacci, fibonacciBench,
  hashHeapChain, hashSlices, heapbufDyn, hint, keccakSharedCells, keccakStream, keccakWords, «match», matchArms, matchBuiltin, runtimeLoop, wotsWalk,
  zeroPower]

end LeanVMTests.Programs.Basic
