/-
  Rv64mcFaithful.ProofF.RingSwitch2.Defs

  **The map of `verifier::ring_switch::ring_switch` on the faithful image** (`GenF.Idx.Verifier.RingSwitch.RingSwitch`,
  template `Rv64mc/GenF/Tmpl/Verifier/RingSwitch/RingSwitch.lean`, 2,481 instructions, 8 back-edges, 33 call sites,
  8 of them the allocator's), for wave T5, and the Model's partial values its cut predicates (`Cuts.lean`) name. The
  contract is `Shared/Contracts/RingSwitch.lean`'s `RingSwitchC`. Label `N` is the template's `Llabel N`, the
  executor's pc `2 N`, the image's address `0x80014fe0 + 4 N`. The pilot (`ProofF/RingSwitch/`) is for the same
  template; its labels agree, its statements are too weak (`waves.md` section 9, item 6) and are not reused.

  ## Arguments and frame

  `a0` the slot (`x18` from label 18), `a1` the point's header (`x20`), `a2`, `a3` the slice `s` (`x23`, `x21`), `a4`
  the transcript (`x22`). The frame is `0x290` bytes; `ra`, `s0`, `s1`, `s2` to `s11` are saved at `0x288` down to
  `0x228`. Its words, by phase (labels where written):

  * `0x210 .. 0x220` (`allocate_first_fit` at 43, 312, 334, 1368): its result, the pointer, the alignment (zero:
    failed) and the size.
  * `0x0`, `0x8`, `0x20`, `0x48` (339, 340, 317, 318): the header, the slot, `s`'s pointer, `|s|`.
  * `0x10`, `0x18` (387, 331): `ALLOCATOR` (its `used` word) and its `HoleList`.
  * `0x40`, `0x38`, `0x30` (402, 411, 386): the challenges' buffer `cb`; the powers' `pw`, `pw + 8`.
  * `0x1f8 .. 0x208` (325 to 327, 1216): the coefficients' `Vec` (capacity `64`, `kb`, length `8 p`).
  * `0x28`, `0x60`, `0x128`, `0x180 .. 0x1a8` (348 to 410): masks, `0x00ff..`, `0xaaaa..` (static data), `0x5555..`,
    `0xff000000`, `0xff00` and the four class masks, the last `0x8888..` (static data).
  * `0x50`, `0x58` (580, 421): row `p`'s `8 p` and `16 (p + 1)`.
  * `0x68 .. 0x120` (451 to 584): `f_p`'s 24 pieces (`pieces`, piece `j` at `0x120 - 8 j`).
  * `0x168 .. 0x178` (588 to 590): the product loop's cursor, `pw + 16 b + 8`, `-b`, `kb + 16 (8 p + b) + 8`.
  * `0x130 .. 0x160` (inside the products): partial sums, dead at every cut.
  * `0x1b0 .. 0x1c0` (1346 to 1348): the coefficients' `Vec`, copied.
  * `0xd0 .. 0xf8` (1361 to 1410): `16 |s|`; `cb + 0x88` (8 past `g[0]`); `16 i`, `i`; the images' buffer `ib`
    (`8`, dangling, for an empty `s`); `cb + 0x108`.
  * `0x168 .. 0x188` (1395 to 1404): the images' loop masks, `0xff000000`, `0x3333..`, `0x5555..`, `0x0f0f..`,
    `0xff00`.
  * `0x1a0`, `0x1a8` (2339, 2340): the target's limbs, inside the target's loop.

  ## Regions

  * R0, labels 0 to 26: the prologue, `grind_check(13)` (call at 22); `Err` to 27.
  * R1, 27 to 36 and 2459 to 2478: `Err`, the error and the niche into the slot, the point freed where its capacity
    is not zero (`deallocate` at 2460), the epilogue.
  * R2, 37 to 76: the challenges' allocation (inlined `__rust_alloc`, `allocate_first_fit` at 43, failure to 2479),
    sample 0 (the ground, or `duplex` at 64).
  * R3, 77 to 306: samples 1 to 15 (`duplex` at 79 to 302), each the state's first two lanes, the ground's tag
    re-read (never `Some` after a `duplex`).
  * R4, 307 to 411: `Vec::with_capacity(64)` and `g.to_vec()` (`allocate_first_fit` at 312, 334, failures to
    2479; `memcpy` at 393), the masks.
  * R5, 412 to 587: row `p`, `extend`'s room check (its `do_reserve` branch, 418 to 1331, is never taken), `f_p`'s
    pieces; the row loop's back-edge at 1329.
  * R6, 588 to 1212: `coefficients.push(f_p * g_b)`, an inlined `E` product (carry-less, by masked integer
    products); back-edge 1212.
  * R7, 1213 to 1342: `powers[j] = frobenius_8(powers[j], 1)`, eight inlined squarings each; loops at 1222
    (back-edge 1325) and 1226 (1321).
  * R8, 1343 to 1404: the powers freed (`deallocate` at 1354); the images allocated (`allocate_first_fit` at 1368,
    failure to 2479; none for an empty `s`, to 2332).
  * R9, 1405 to 2330: `images[i] = ring_psi(s[i], g)`, per `g_b` `psi += g_b * power` and `power =
    power.square()`, both inlined; loops at 1405 (back-edge 2330) and 1416 (2321).
  * R10, 2331 to 2419: the target's loop over `p` in `(0..8).rev()` (`frobenius_8` at 2345, 2358, `poly_eval` at
    2355, `clmul` at 2364, 2370, 2376); back-edge 2419.
  * R11, 2420 to 2478: the images freed (`deallocate` at 2429), `Ok` written, the challenges freed (2460), the
    epilogue.
  * R12, 2479 and 2480: an allocation failed, `halt`.

  ## Cuts (`Cuts.lean`) and parts

  Cut predicates, each walked against the code by path-aware liveness (every register and frame slot read before it
  is written, on some path from the label, is pinned; the inputs, the transcript and the blocks in use are restated):
  `GrindAt` (23), `SampAt k` (`sampLabel k`, `1 ≤ k ≤ 15`; the parts meet at 77, 190, 300, `k = 1, 8, 15`),
  `CoefAt p` (412), `MulAt p b` (588), `MulEnd p b` (1203), `SqAt p j i` (1226), `CoefDone` (1343), `PsiAt i b` (1416),
  `PsiEnd i b` (2321), `TgtAt q` (2339), `TgtDone` (2420); the function's exits are the contract's post and stop.
  The parts (from, to; the labels they cover; the calls):

  * A: entry to `GrindAt`; 0 to 22; `grind_check`.
  * B: `GrindAt` with `Err` to the post's `none`; 23 to 36, 2459 to 2478; `deallocate`.
  * C: `GrindAt` with `Ok` to `SampAt 1`, or the stop; 23 to 76; `allocate_first_fit`, `duplex`.
  * D: `SampAt 1` to `SampAt 8`; 77 to 189; `duplex` seven times.
  * E: `SampAt 8` to `SampAt 15`; 190 to 299; `duplex` seven times.
  * F: `SampAt 15` to `CoefAt 0`, or the stop; 300 to 411; `duplex`, `allocate_first_fit` twice, `memcpy`.
  * G: `CoefAt p` to `MulAt p 0`; 412 to 587; `do_reserve`'s branch excluded by `8 p < 64`; may split at 553.
  * H1 to H5: `MulAt p b` to `MulEnd p b`; 588 to 1202; the product `f_p * pw[b]`, split at 672, 776, 923, 1047.
  * I: `MulEnd p b` to `MulAt p (b + 1)` or `SqAt p 0 0`; 1203 to 1225.
  * J: `SqAt p j i` to `SqAt p j (i + 1)`, `SqAt p (j + 1) 0`, `CoefAt (p + 1)` or `CoefDone`; 1226 to 1330.
  * K: `CoefDone` to `PsiAt 0 0`, `TgtAt 0` or the stop; 1343 to 1415, 2331 to 2338; `deallocate`,
    `allocate_first_fit`.
  * L1 to L7: `PsiAt i b` to `PsiEnd i b`; 1416 to 2320; `g_b * power` and `power.square()`, split at 1499, 1634,
    1751, 1866, 1998, 2148.
  * M: `PsiEnd i b` to `PsiAt i (b + 1)`, `PsiAt (i + 1) 0` or `TgtAt 0`; 2321 to 2338.
  * N: `TgtAt q` to `TgtAt (q + 1)` or `TgtDone`; 2339 to 2419; `frobenius_8` twice, `poly_eval`, `clmul` three
    times (`f[p] * frob` by Karatsuba, `Shared/Lemmas/FieldBlocks`).
  * O: `TgtDone` to the post's `some`; 2420 to 2478; `deallocate` twice.

  Twenty-seven parts; the field-kernel parts (`waves.md` section 9) are G, H1 to H5, J and L1 to L7 (fourteen).
  The chunks inside H and L (the products' partial sums at min-liveness labels) are the parts' own lemmas, as wave
  K2's `open` cut its products: their values are the code's partial masked sums, not Model values, and the frozen
  predicates on both sides of each kernel fix what it must establish.

  ## Dead on purpose (WFcommon rule 17)

  `campaign/faithful/contract-fuzz/liveness.py` over the template at every cut label
  (`contract-fuzz/liveness_ringswitch.log`) reports, beyond what each cut pins, only these, each dead:

  * `a1` to `a7` before a call beyond the callee's arguments (the tool takes every call to read `a0` to `a7`): at 23
    `a4` to `a7`; at the sample labels `a1` to `a7`; at 412 `a4` to `a7`; at 1343
    `a4` to `a7`; at 2321 `a3` to `a6`; at 2339 `a3` to `a7`; at 2420 `a4` to `a7`. The callees read at most
    `a0 .. a3`: `grind_check` 2, `duplex` 1, `memcpy` 3, `frobenius_8` 3, `clmul` 2, `poly_eval` 4,
    `allocate_first_fit` 4, `deallocate` 4, `halt` 1, and `do_reserve_and_handle` 4 (set at 1331 to 1335; at 412 the
    tool's `a4` comes from its branch, which `CoefAt`'s `p < 8` excludes).
  * `0x210 .. 0x220`: `allocate_first_fit`'s result (its `sret`, the escaped address `0x210`), written by it before
    its loads at 44, 48, 49; 313, 320, 321; 335, 374, 375; 1369, 1375, 1376 (calls at 43, 312, 334, 1368).
  * The tool's `*` slots: `0x1f8 .. 0x208` (within 96 bytes of the escaped `0x1f8`, `do_reserve`'s `&mut Vec`),
    pinned by `Co` where reported, and `0x228 .. 0x288`, the saved registers, pinned by `Fr`.

  ## Main definitions

  * `Ctx`, `Ctx.Ok`, `LinkOk`, `sampLabel`, `coefStep`, `coefAcc`, `frobRow`, `psiStep`, `psiAcc`, `tgtStep`,
    `tgtAcc`, `pieces`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.RingSwitch
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.GenF.Needs
import Rv64mc.GenF.Tmpl.Verifier.RingSwitch.RingSwitch

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **One call of `ring_switch`**: the entry's registers and memory, its stack top, and the contract's ghosts (the
transcript's state and its proof's blocks, the point and its blocks, `s`, the blocks in use, the top bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  top : Word
  t : Model.TState
  bs : List Hole
  point : List E
  s : List E
  bp : List Hole
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: `top - 0x290`. -/
def sp : Word := X.top + 0xfffffffffffffd70#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The entry's write set (the contract's `HeapW`, owning the point's blocks). -/
def Wr : Word → Prop := HeapW X.env X.live X.bp RingSwitchOut X.regs X.m

/-- The images, `s.map (ring_psi · g)`. -/
def images (g : List E) : List E := X.s.map (Model.ringPsiRust · g)

/-- **The call's constants every part takes**, with `need` bytes of stack; none depends on the state at a cut:
* `need_ge`: the generated need, so that every call's callee need fits below the frame (parts A, C, D, E, F, K, N,
  O, B: the calls).
* `room`, `align`: `HoldsTH`'s entry room and the stack top's alignment (every part: the frame's `0x290` bytes and
  the callees' needs below `X.sp`, `X.sp`'s 16-alignment at each call).
* `win`: the windows at the entry (`top ≤ 0xc0000000`, the heap and the allocator's static inside theirs, the code
  between them); at a cut's state by `WindowsH.after` from `Fr`'s `M.code = X.m.code` (every part: every load and
  store in a window, `allocFacts`).
* `alloc`: the image's allocator (parts C, F, K: `AffSpecT.site`, `alloc_site` through `offs`; B, K, O:
  `DeallocSpecTC.site`, `dealloc_site`).
* `d8888`, `daaaa`: the two static words the code loads (part F: `0xaaaa..` at label 347, `0x8888..` at 371).
Not here: `KeccakFData` and the stack limit's alignment, which only the callees' image theorems (`duplex`,
`grind_check`) need, not a part (the parts take the callees' contracts); the Link's addresses (`LinkOk`). -/
structure Ok (need : Nat) : Prop where
  need_ge : GenF.Needs.Verifier.RingSwitch.RingSwitch ≤ need
  room : X.env.stackLimit.toNat + need ≤ X.top.toNat
  align : X.top.toNat % 16 = 0
  win : WindowsH X.env X.top X.m
  alloc : X.env.alloc = AllocEnv.image
  d8888 : (0xa0000348#64, 0x8888888888888888#64) ∈ X.env.data
  daaaa : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ X.env.data

variable {X} in
/-- The image's allocator offsets. -/
theorem Ok.offs {need : Nat} (h : X.Ok need) : Heap.Offs X.env.alloc := Heap.offs_of_image h.alloc

variable {X} in
/-- **`Ok` from `RingSwitchC`'s entry**: `HoldsTH`'s entry (any `Pre`) gives `room`, `align` and `win`; the image
theorem's environment facts (`hae`, the two static words, the generated need) give the rest. -/
theorem Ok.of_entry {need : Nat} {Pre : (Reg → Word) → MachineState → Prop} {ret : Word}
    (h : HoldsTH.pre X.env need Pre ret X.top X.regs X.m) (hn : GenF.Needs.Verifier.RingSwitch.RingSwitch ≤ need)
    (hae : X.env.alloc = AllocEnv.image) (h1 : (0xa0000348#64, 0x8888888888888888#64) ∈ X.env.data)
    (h2 : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ X.env.data) : X.Ok need :=
  ⟨hn, h.1.2.1, h.1.2.2.2.2, h.2, hae, h1, h2⟩

end Ctx

/-- **The template's Link facts the parts take** (a `Ctx` holds no Link): the allocator's static and the two static
words' addresses (`L.d_c8_d07a1b83` the class mask `0x8888..`, `L.d_c8_6893a08c` `0xaaaa..`). `rfl` at the image's
link. -/
def LinkOk (L : GenF.Verifier.RingSwitch.RingSwitch.Link) : Prop :=
  L.d_ALLOCATOR.addr = 0xa0002008#64 ∧ L.d_c8_d07a1b83.addr = 0xa0000348#64 ∧ L.d_c8_6893a08c.addr = 0xa00003e0#64

/-- The label of sample `k`'s `duplex` set-up (`set a0, s6`), where both of sample `k - 1`'s paths meet. -/
def sampLabel (k : Nat) : Nat :=
  [62, 77, 93, 109, 125, 141, 157, 173, 190, 207, 223, 239, 255, 271, 287, 300].getD k 0

/-- `ring_coefficients`' step for `f_p`, `Model.ringCoefficientsRust`'s fold body: extend by `f_p * g_b`, then raise
every power by `frobenius_8(·, 1)`. -/
def coefStep (acc : List E × List E) (fP : E) : List E × List E :=
  (acc.1 ++ acc.2.map (fP * ·), acc.2.map (Model.frobenius8Rust · 1))

/-- The coefficients and the powers after rows `f[0..p)`. -/
def coefAcc (f g : List E) (p : Nat) : List E × List E := (f.take p).foldl coefStep ([], g)

/-- The powers after `j` of row `p`'s Frobenius updates. -/
def frobRow (pw : List E) (j : Nat) : List E := (pw.take j).map (Model.frobenius8Rust · 1) ++ pw.drop j

/-- `ring_psi`'s step, `Model.ringPsiRust`'s fold body: `psi += g_b * power`, `power = power.square()`. -/
def psiStep (acc : E × E) (gB : E) : E × E := (acc.1 + gB * acc.2, Model.squareE acc.2)

/-- `(psi, power)` after `g[0..b)`, from `(ZERO, value)`. -/
def psiAcc (g : List E) (v : E) (b : Nat) : E × E := (g.take b).foldl psiStep (0, v)

/-- `ring_target`'s step for `p`, `Model.ringTargetRust`'s fold body. -/
def tgtStep (images f : List E) (acc : E × E) (p : Nat) : E × E :=
  let z := Model.frobenius8Rust acc.2 1
  (acc.1 + f.getD p 0 * Model.frobenius8Rust (Model.polyEvalRust images z) p, z)

/-- `(target, z)` after the first `q` of `(0..8).rev()`, from `(ZERO, GEN)`. -/
def tgtAcc (images f : List E) (q : Nat) : E × E :=
  (((List.range 8).reverse).take q).foldl (tgtStep images f) (0, gen)

/-- **The 24 pieces of a factor `x`** for the inlined carry-less products (wave K2's `Open.pieces`): each limb's and
their sum's four masked classes, then their bit reversals', in the frame's order from the highest slot down. -/
def pieces (x : E) : List Word :=
  [(Model.limbs x).1, (Model.limbs x).2, (Model.limbs x).1 ^^^ (Model.limbs x).2].flatMap fun w ↦
    [w &&& 0x1111111111111111#64, w &&& 0x2222222222222222#64, w &&& 0x4444444444444444#64,
      w &&& 0x8888888888888888#64, w.reverse &&& 0x1111111111111111#64, w.reverse &&& 0x2222222222222222#64,
      w.reverse &&& 0x4444444444444444#64, w.reverse &&& 0x8888888888888888#64]

end Rv64mc.ProofF.RingSwitch2
