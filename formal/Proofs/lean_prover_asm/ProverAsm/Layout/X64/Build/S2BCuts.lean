module

public import ProverAsm.Layout.X64.Build.S2ACuts
public import ProverAsm.Contract.Layout.BuildCallees
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `split_stack` (S2), its placements: cuts

From `c829` `split_stack` collects the stacked placements, `(i, p)` for each `Some p` among the `Layout`'s `210`
placements (the placements' scan, 839 to 898: `malloc` of `4` pairs at the first, 852, `do_reserve_and_handle` when
full, 882), sorts them by `p.index` (insertion sort below `21` pairs, 1408 to 1456, else `ipnsort`, 7874), allocates
the `210` windows (`__rust_alloc`, 915), sets each to the empty slice (the vectorized loops, 942 to 988), places each
stacked column's window in `q` (the placement loop, 1004 to 1027), and frees the pairs (`free`, 1037). It ends at
`c1038` (`.LBB325_164`), where the pad tail's dispatch (D2) begins.

The walks run on `c829P`, `c829` with the placements' count the literal `210` (the `Layout`'s fact
`placements.length = nColumnsRs`). The pairs' block has a runtime length, so it is no region: the bytes a walk reads
or writes in it are a region born at the cut (the `CfgSlice` technique), its bytes outer memory.

Regions past the allocations' (`rsS2 true true`, 0 to `rD + 1`): during the scan the placements (`rD + 2`, ghost
171, `5040` bytes, read-only) and a born scratch region (`rD + 3`: `malloc`'s first block, ghost 166, or the next
pair's slot, ghost 172); from the join `c907` on `.LCPI325_1` (`rD + 2`, ghost 165, the words `8, 0`) and the windows
(`rD + 3`, ghost 173, born); in the placement loop the pair (`rD + 4`, ghost 176); in the insertion sort the pairs at
hand (`rD + 2`, ghosts 190, 195, 197).
Ghosts from 165: the pairs' pointer, capacity and length (166 to 168), the first stacked placement's words (169,
170), the placement loop's (175 index, 177 end, 178 placed, 179 `q`'s cursor, 180 `q`'s rest, 181 the window's
length), the sort's (191 `24 i`, 192 the end, 193 `24 j`, 194 the key, 196 the pair's pointer, 198 and 199 its
words), the end's (182 `q`'s rest's pointer, 183 its length).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The edges -/

/-- **An edge to a cut**: the cut, the ghosts the leaf gives besides `σOfX`'s, a call's label, results and
ranges. -/
structure EdgeB where
  B : Cut2
  extra : SState → List (Nat × Sym) := fun _ => []
  call : Option Label := none
  res : List (Reg64 × Nat) := []
  resM : List (Nat × Nat × Nat) := []
  clim : List (Nat × Nat × Nat) := []

/-- An edge's ghosts: the extra ones, then `σOfX`'s. -/
def σB (e : EdgeB) (S : SState) : List (Nat × Sym) :=
  let x := e.extra S
  x ++ (σOfX (exOf e.res e.resM) e.B S).filter fun p => !(x.any (·.1 == p.1))

/-- The regions `B` inherits from `A`: its first, each with `A`'s ghost and size, that `σ` leaves. -/
def pB (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) : Nat :=
  ((A.rs.zip B.rs).takeWhile fun q => q.1 == q.2 && !(σ.any (·.1 == q.2.1)) && !ex.contains q.2.1).length

/-- `A`'s ranges `B` must cover: all but those of the born regions `B` does not inherit (outer memory). -/
def covL (A : Cut2) (p : Nat) (l : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  l.filter fun q => decide (q.1 < p) || !A.born.contains q.1

/-- A call of `l` returning to `r`, the edge `tgt r`'s call, the walk's writes in `lim`. -/
def callOkB (A : Cut2) (tgt : Nat → Option EdgeB) (lim : List (Nat × Nat × Nat)) (l : Label) (r : Nat) (S : SState) :
    Bool :=
  r == A.ret && match tgt r with
    | some e => e.call == some l &&
        let σ := σB e S
        let ex := exOf e.res e.resM
        let p := pB σ ex A e.B
        callOk2 σ e.res e.resM A e.B p S lim e.clim [] &&
          (covL A p (A.dirty ++ e.clim)).all (covered σ ex A e.B)
    | none => false

/-- **A leaf of a walk from `A` is an edge** (`tgt` at its directive, or at a call's return, the call's label
`e.call`), or a stop call, RSP 8 into the frame; the walk's writes in `lim`, `A`'s dirty ranges covered. -/
def leafOkB (A : Cut2) (tgt : Nat → Option EdgeB) (lim : List (Nat × Nat × Nat)) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    if stopSites.contains i then lf.S.reg .rsp == some (.ptr 0 8) else
    match tgt i with
    | some e =>
        let σ := σB e lf.S
        let p := pB σ [] A e.B
        edgeOk2 σ A e.B p lf.S lim && (covL A p A.dirty).all (covered σ [] A e.B)
    | none => false
  | .call l r => callOkB A tgt lim l r lf.S
  | .callAt (.label l) r => callOkB A tgt lim l r lf.S
  | _ => false

/-! ## The words -/

/-- `ws` less the words `new` overwrites, then `new`. -/
def ovr (ws new : List Write) : List Write :=
  ws.filter (fun w => !(new.any fun v => v.r == w.r && decide (v.off < w.off + w.n) && decide (w.off < v.off + v.n)))
    ++ new

/-- The placements' count `41` as the literal `210`. -/
def sub41 (w : Write) : Write := if w.v == .var 41 then { w with v := .lit 210 } else w

/-- The frame's words `split_stack` overwrites from the scan on: `g_powers`' `n` at `160(%rsp)`, its chunk view
at `1344(%rsp)` (each `+ 8`). -/
def scratchS2 (w : Write) : Bool := !(w.r == 0 && (w.off == 168 || w.off == 1352 || w.off == 1360 || w.off == 1368))

/-- The words from the scan on: the allocations' with the count `210`, the input words' `Vec` at `1712(%rsp)`, the
count at `88(%rsp)`. -/
def wB : List Write :=
  ovr (((wS2U ++ wIn 27).map sub41).filter scratchS2)
    [⟨0, 1720, 8, .lit 27⟩, ⟨0, 1728, 8, .ptr (rD + 1) 0⟩, ⟨0, 1736, 8, .lit 27⟩, ⟨0, 96, 8, .lit 210⟩]

/-- The pairs' `Vec` at `1344(%rsp)`: capacity, pointer, length. -/
def wVec : List Write := [⟨0, 1352, 8, .var 167⟩, ⟨0, 1360, 8, .var 166⟩, ⟨0, 1368, 8, .var 168⟩]

/-- The first stacked placement's words at `160(%rsp)`. -/
def wFound : List Write := [⟨0, 168, 8, .var 169⟩, ⟨0, 176, 8, .var 170⟩]

/-- The pairs' capacity at `160(%rsp)`, from the join on. -/
def wCap : List Write := [⟨0, 168, 8, .var 167⟩]

/-! ## The cuts' shape -/

/-- The regions of the allocations, then `xs`. -/
def rsB (xs : List (Nat × Nat)) : List (Nat × Nat) := rsS2 true true ++ xs

/-- A cut of the placements (R13 `2^steps` throughout): directive, regions past `rD + 1`, registers, words, the regions
past `rD + 1` born, read-only, dirty, its aliases past the dispatch's, bounds, `ret`. -/
def cutB (i : Nat) (xs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (born ro : List Nat := []) (dirty : List (Nat × Nat × Nat) := []) (al : List (Sym × Nat × Int) := [])
    (bounds : List (Sym × Nat) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rsB xs
  regs := (.rsp, .ptr 0 8) :: (.r13, .var 96) :: regs
  words := words
  bounds := boundsD ++ bounds
  aliases := aliasD ++ al
  dirty := dirtyS2 true true ++ dirty
  born := [rPool, rD, rD + 1] ++ born
  labels := labs1
  ro := roD ++ ro
  ret := ret

/-- **The scan's start** (829): `c829` with the placements' count `210`. -/
def c829P : Cut2 := { c829 with words := c829.words.map sub41 }

/-- The placements (region `rD + 2`, read-only). -/
def rsP : List (Nat × Nat) := [(171, 5040)]

/-- The scan's registers at placement `k`: RCX the placement, R14 `k`, R15 the placements' end. -/
def regsK (k : Nat) : List (Reg64 × Sym) := [(.rcx, .ptr (rD + 2) (24 * k)), (.r14, .lit k), (.r15, .ptr (rD + 2) 5040)]

/-- **The scan's head before the first stacked placement** (`.LBB325_125`, 839) at placement `k`: RAX the bytes
left. -/
def cA (k : Nat) : Cut2 := cutB 839 rsP ((.rax, .lit (24 * (210 - k))) :: regsK k) wB (ro := [rD + 2]) (ret := 853)

/-- **After the first block's `malloc`** (853) at placement `k`: RAX the block (ghost 166), null on a failed
`malloc`, RBX the next placement, R12 `k`, R14 `k + 1`. -/
def cM1 (k : Nat) : Cut2 :=
  cutB 853 rsP
    [(.rax, .var 166), (.rbx, .ptr (rD + 2) (24 * k + 24)), (.r12, .lit k), (.r14, .lit (k + 1)),
      (.r15, .ptr (rD + 2) 5040)]
    (ovr wB wFound) (ro := [rD + 2])

/-- **The first block not null** (855) at placement `k`: RAX region `rD + 3` (96 bytes, ghost 166). -/
def cM1b (k : Nat) : Cut2 :=
  cutB 855 (rsP ++ [(166, 96)])
    [(.rax, .ptr (rD + 3) 0), (.rbx, .ptr (rD + 2) (24 * k + 24)), (.r12, .lit k), (.r14, .lit (k + 1)),
      (.r15, .ptr (rD + 2) 5040)]
    (ovr wB wFound) (born := [rD + 3]) (ro := [rD + 2]) (dirty := [(rD + 3, 0, 96)])

/-- The pairs' registers in the scan: RAX the block, RBP the length, RDI the `Vec`'s buffer. -/
def regsV : List (Reg64 × Sym) := [(.rax, .var 166), (.rbp, .var 168), (.rdi, .ptr 0 1352)]

/-- **The scan's head after the first stacked placement** (`.LBB325_130`, 865) at placement `k`. -/
def cB (k : Nat) : Cut2 :=
  cutB 865 rsP (regsV ++ [(.rcx, .ptr (rD + 2) (24 * k)), (.r14, .lit k), (.r15, .ptr (rD + 2) 5040)]) (ovr wB wVec)
    (ro := [rD + 2]) (ret := 883)

/-- The next pair's address, `rax + 24 rbp` as the push computes it. -/
def slotS : Sym :=
  .bin .add .W64 (.var 166) (.bin .mul .W64 (.bin .add .W64 (.var 168) (.bin .mul .W64 (.var 168) (.lit 2))) (.lit 8))

/-- The registers at a push of placement `k - 1`: RBX the next placement, R12 `k - 1`. -/
def regsPush (k : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .ptr (rD + 2) (24 * k)), (.r12, .lit (k - 1)), (.r14, .lit k), (.r15, .ptr (rD + 2) 5040)]

/-- **After `do_reserve_and_handle`** (883), the push of placement `k - 1` next. -/
def cRv (k : Nat) : Cut2 :=
  cutB 883 rsP ([(.rbp, .var 168)] ++ regsPush k) (ovr (ovr wB wVec) wFound) (ro := [rD + 2])

/-- **The push** (`.LBB325_135`, 885) of placement `k - 1`: its pair's slot (region `rD + 3`, ghost 172, born) at
`slotS`. -/
def cP (k : Nat) : Cut2 :=
  cutB 885 (rsP ++ [(172, 24)]) (regsV ++ regsPush k) (ovr (ovr wB wVec) wFound) (born := [rD + 3]) (ro := [rD + 2])
    (dirty := [(rD + 3, 0, 24)]) (al := [(slotS, rD + 3, 0)])

/-- The words from the join on: the scan's, the pairs' capacity at `160(%rsp)`; the pairs' `Vec`, the chunk view
and the scan's scratch gone. -/
def wJn : List Write := ovr wB wCap

/-- The pairs' registers after the scan: R15 the block, RBP the length. -/
def regsJ : List (Reg64 × Sym) := [(.r15, .var 166), (.rbp, .var 168)]

/-- `.LCPI325_1` (region `rD + 2`, ghost 165): the words `8, 0`. -/
def rsC : List (Nat × Nat) := [(165, 16)]

/-- `.LCPI325_1`'s words. -/
def wC1 : List Write := [⟨rD + 2, 0, 8, .lit 8⟩, ⟨rD + 2, 8, 8, .lit 0⟩]

/-- `.LCPI325_1` at its label. -/
def alC : List (Sym × Nat × Int) := [(.label ".LCPI325_1", rD + 2, 0)]

/-- **The pairs sorted, or fewer than two** (`.LBB325_139`, 907): R12 the output words; `__rust_alloc` of the
windows next. -/
def c907 : Cut2 :=
  cutB 907 rsC ((.r12, .ptr rD 0) :: regsJ) (wJn ++ wC1) (ro := [rD + 2]) (al := alC) (ret := 916)

/-- `c907` as the edges from the scan and the sort give it: `.LCPI325_1`'s words are the edge's facts. -/
def c907b : Cut2 := { c907 with words := wJn }

/-- **The sort** (`.LBB325_227`, 1408): at least two pairs. -/
def cSort : Cut2 := cutB 1408 [] regsJ wJn (ret := 7873)

/-- **After `ipnsort`** (7873). -/
def c7873 : Cut2 := cutB 7873 [] ((.r12, .ptr rD 0) :: regsJ) wJn

/-! ## The insertion sort -/

/-- The insertion sort's registers: RAX the end, RCX `24 i`, R10 the length, R15 the block. -/
def regsI2 : List (Reg64 × Sym) :=
  [(.rax, .var 192), (.rcx, .var 191), (.r10, .var 168), (.r15, .var 166)]

/-- **The outer loop's head** (`.LBB325_232`, 1430): RDX pair `i - 1`, RDI pair `i` (region `rD + 2`, ghost 190, the two
pairs, born). -/
def cO : Cut2 :=
  cutB 1430 [(190, 48)] (regsI2 ++ [(.rdx, .ptr (rD + 2) 0), (.rdi, .ptr (rD + 2) 24)]) wJn (born := [rD + 2])
    (dirty := [(rD + 2, 0, 48)])

/-- The pair being inserted, at `1344(%rsp)`: its first two words. -/
def wIns : List Write := [⟨0, 1352, 8, .var 198⟩, ⟨0, 1360, 8, .var 199⟩]

/-- The inner loop's registers: R9 the block, RSI the key, RDX the pair being inserted's. -/
def regsIn : List (Reg64 × Sym) := regsI2 ++ [(.r9, .var 166), (.rsi, .var 194), (.rdx, .var 196)]

/-- `r9 + x`, as the inner loop computes it. -/
def at9 (x : Sym) : Sym := .bin .add .W64 (.var 166) x

/-- **The inner loop's head** (`.LBB325_234`, 1439) at `R8 = 24 j`: pairs `j - 1` and `j` (region `rD + 2`, ghost 195,
born). -/
def cI : Cut2 :=
  cutB 1439 [(195, 48)] (regsIn ++ [(.r8, .var 193)]) (ovr wJn wIns) (born := [rD + 2]) (dirty := [(rD + 2, 0, 48)])
    (al := [(at9 (.var 193), rD + 2, 24)])

/-- **Past `j = 1`** (1447), `RDI = 24 j`: pairs `j - 2` and `j - 1` (region `rD + 2`, ghost 197, born). -/
def cI2 : Cut2 :=
  cutB 1447 [(197, 48)] (regsIn ++ [(.rdi, .var 193)]) (ovr wJn wIns) (born := [rD + 2]) (dirty := [(rD + 2, 0, 48)])
    (al := [(at9 (.var 193), rD + 2, 48), (at9 (.bin .add .W64 (.var 193) (.lit (2 ^ 64 - 24))), rD + 2, 24)])

/-- **At `j = 1`** (`.LBB325_229`, 1418), `RDI = 24`: pairs `0` and `1` (region `rD + 2`, ghost 166, born). -/
def c1418 : Cut2 :=
  cutB 1418 [(166, 48)] (regsIn ++ [(.rdi, .var 193)]) (ovr wJn wIns) (born := [rD + 2]) (dirty := [(rD + 2, 0, 48)])
    (al := [(.var 166, rD + 2, 0), (at9 (.var 193), rD + 2, 24)])

/-! ## The windows -/

/-- The windows (region `rD + 3`, ghost 173, `210` slices, born). -/
def rsWin : List (Nat × Nat) := rsC ++ [(173, 3360)]

/-- **After the windows' `__rust_alloc`** (916): RAX the windows (ghost 173), null on a failed allocation, RBX their
bytes, R14 their count. -/
def c916 : Cut2 :=
  cutB 916 rsC ([(.rax, .var 173), (.rbx, .lit 3360), (.r14, .lit 210), (.r12, .ptr rD 0)] ++ regsJ)
    (wJn ++ wC1) (ro := [rD + 2]) (al := alC)

/-- **The windows not null** (919): RAX the windows (region `rD + 3`), at `80(%rsp)`. -/
def c919 : Cut2 :=
  cutB 919 rsWin ([(.rax, .ptr (rD + 3) 0), (.rbx, .lit 3360), (.r14, .lit 210), (.r12, .ptr rD 0)] ++ regsJ)
    (ovr (wJn ++ wC1) [⟨0, 88, 8, .ptr (rD + 3) 0⟩]) (born := [rD + 3]) (ro := [rD + 2])
    (dirty := [(rD + 3, 0, 3360)]) (al := alC) (ret := 1038)

/-- The windows' words before their loops: the windows at `80(%rsp)`. -/
def wWin : List Write := ovr (wJn ++ wC1) [⟨0, 88, 8, .ptr (rD + 3) 0⟩]

/-- The windows' first loop's registers: RAX `210 mod 16`, RCX and RSI `208`, RDX `192` into the windows. -/
def regsWin : List (Reg64 × Sym) :=
  [(.rax, .lit 2), (.rcx, .lit 208), (.rdx, .ptr (rD + 3) 192), (.r14, .lit 210), (.r12, .ptr rD 0)] ++ regsJ

/-- **Before `vbroadcasti128`** (940), which the executor does not run. -/
def c940 : Cut2 :=
  cutB 940 rsWin regsWin wWin (born := [rD + 3]) (ro := [rD + 2]) (dirty := [(rD + 3, 0, 3360)]) (al := alC)

/-- **After `vbroadcasti128`** (941): YMM0 `.LCPI325_1` twice. -/
def c941 : Cut2 :=
  { c940 with i := 941, vregs := [(.mm0, [.lit 8, .lit 0, .lit 8, .lit 0])], ret := 1038 }

/-- **The windows' vectorized loop's head** (`.LBB325_147`, 942) at turn `k` (`0` to `12`): RDX `192` past window `16 k`,
RSI the `208 - 16 k` windows left, YMM0 `.LCPI325_1` twice. -/
def cWinV (k : Nat) : Cut2 :=
  { cutB 942 rsWin ([(.rax, .lit 2), (.rcx, .lit 208), (.rdx, .ptr (rD + 3) (192 + 256 * k)), (.rsi, .lit (208 - 16 * k)),
      (.r14, .lit 210), (.r12, .ptr rD 0)] ++ regsJ) wWin (born := [rD + 3]) (ro := [rD + 2])
      (dirty := [(rD + 3, 0, 3360)]) (al := alC) (ret := 1038) with
    vregs := [(.mm0, [.lit 8, .lit 0, .lit 8, .lit 0])] }

/-- The placement loop's words: the windows at `80(%rsp)`, the count placed at `848(%rsp)`. -/
def wPl : List Write := ovr wJn [⟨0, 88, 8, .ptr (rD + 3) 0⟩, ⟨0, 856, 8, .var 178⟩]

/-- The placement loop's registers: RAX the pairs' end, RCX the count placed, RDX `1`, RSI `210`, R8 `q`'s cursor,
R14 `q`'s rest, RBP and R15 the block. -/
def regsPl : List (Reg64 × Sym) :=
  [(.r12, .ptr rD 0), (.rax, .var 177), (.rcx, .var 178), (.rdx, .lit 1), (.rsi, .lit 210), (.r8, .var 179),
    (.r14, .var 180), (.rbp, .var 166), (.r15, .var 166)]

/-- **The placement loop's head** (`.LBB325_157`, 1004): R11 the pair (region `rD + 4`, ghost 176, born). -/
def cL2 : Cut2 :=
  cutB 1004 (rsWin ++ [(176, 24)]) ((.r11, .ptr (rD + 4) 0) :: regsPl) wPl (born := [rD + 3, rD + 4]) (ro := [rD + 2])
    (dirty := [(rD + 3, 0, 3360), (rD + 4, 0, 24)]) (ret := 1038)

/-- The placement loop's words at a pair's window: the windows (ghost 173) at `80(%rsp)`, the count placed at
`848(%rsp)`. -/
def wPlW : List Write := ovr wJn [⟨0, 88, 8, .var 173⟩, ⟨0, 856, 8, .var 178⟩]

/-- The column's window's address, `r10 + rdi` as the loop computes it. -/
def winS : Sym := .bin .add .W64 (.var 173) (.bin .shl .W64 (.var 175) (.lit 4))

/-- **A pair's window** (1016): RDI its column (ghost 175, below `210`), R9 the window's length (ghost 181), R11 the
pair (ghost 176); the column's window (region `rD + 3`, ghost 184, born) at `winS`, the other windows no region. -/
def cW : Cut2 :=
  cutB 1016 (rsC ++ [(184, 16)]) ([(.rdi, .var 175), (.r9, .var 181), (.r11, .var 176)] ++ regsPl) wPlW
    (born := [rD + 3]) (ro := [rD + 2]) (dirty := [(rD + 3, 0, 16)]) (al := [(winS, rD + 3, 0)])
    (bounds := [(.var 175, 210)]) (ret := 1038)

/-- **The placements' end** (`.LBB325_164`, 1038), where the pad tail's dispatch (D2) begins: RBX `q`'s rest (ghost
182), R14 its length in words (ghost 183), the windows at `80(%rsp)`. -/
def c1038 : Cut2 :=
  cutB 1038 rsWin [(.rbx, .var 182), (.r14, .var 183), (.r12, .ptr rD 0)] (ovr wJn [⟨0, 88, 8, .ptr (rD + 3) 0⟩])
    (born := [rD + 3]) (ro := [rD + 2]) (dirty := [(rD + 3, 0, 3360)])

/-! ## The walks' targets -/

/-- The placements' cuts' directives. -/
def cutsB : List Nat :=
  [839, 853, 855, 865, 883, 885, 907, 916, 919, 940, 941, 942, 1004, 1016, 1038, 1408, 1418, 1430, 1439, 1447, 7873] ++
    stopSites

/-- A register of the leaf. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- To the scan's first head: the placements' base, R15 less their `5040` bytes. -/
def tgt829 : Nat → Option EdgeB
  | 839 => some { B := cA 0, extra := fun S => [(171, .bin .sub .W64 (rg S .r15) (.lit 5040))] }
  | _ => none

/-- To the push of placement `k - 1`: its slot. -/
def eP (k : Nat) : EdgeB := { B := cP k, extra := fun _ => [(172, slotS)] }

/-- To the join from the scan or the sort: `.LCPI325_1` new (region `rD + 2`) at its label. -/
def e907 : EdgeB := { B := c907b, extra := fun _ => [(165, .label ".LCPI325_1")] }

def tgtA (k : Nat) : Nat → Option EdgeB
  | 839 => some { B := cA (k + 1) }
  | 853 => some { B := cM1 k, call := some "malloc", res := [(.rax, 166)] }
  | 907 => some e907
  | _ => none

def tgtM1 (k : Nat) : Nat → Option EdgeB
  | 855 => some { B := cM1b k }
  | _ => none

def tgtM1b (k : Nat) : Nat → Option EdgeB
  | 865 => some { B := cB (k + 1) }
  | _ => none

/-- `do_reserve_and_handle`'s return to `cRv k`: the pairs' capacity and pointer, the `Vec`'s two words. -/
def eR (k : Nat) : EdgeB where
  B := cRv k
  call := some ProverAsm.Statement.RawVec.coreReserveSym
  resM := [(0, 1352, 167), (0, 1360, 166)]
  clim := [(0, 1352, 1368)]

def tgtB (k : Nat) : Nat → Option EdgeB
  | 865 => some { B := cB (k + 1) }
  | 883 => some (eR (k + 1))
  | 885 => some (eP (k + 1))
  | 907 => some e907
  | 1408 => some { B := cSort }
  | _ => none

def tgtRv (k : Nat) : Nat → Option EdgeB
  | 885 => some (eP k)
  | _ => none

def tgtP (k : Nat) : Nat → Option EdgeB
  | 865 => some { B := cB k }
  | _ => none

def tgt907 : Nat → Option EdgeB
  | 916 => some { B := c916, call := some ProverAsm.Runtime.rustAllocLabel, res := [(.rax, 173)] }
  | _ => none

/-- To the outer loop's head: pairs `i - 1` and `i`, RDI less `24`. -/
def eO : EdgeB := { B := cO, extra := fun S => [(190, .bin .sub .W64 (rg S .rdi) (.lit 24))] }

/-- To the inner loop's head: pairs `j - 1` and `j`, `r9 + r8` less `24`. -/
def eI : EdgeB :=
  { B := cI, extra := fun S => [(195, .bin .sub .W64 (.bin .add .W64 (rg S .r9) (rg S .r8)) (.lit 24))] }

def tgtSort : Nat → Option EdgeB
  | 7873 => some { B := c7873, call := some ProverAsm.Contract.Sort.ipnsortLabel }
  | 1430 => some eO
  | _ => none

def tgt7873 : Nat → Option EdgeB
  | 907 => some e907
  | _ => none

def tgtO : Nat → Option EdgeB
  | 1430 => some eO
  | 1439 => some eI
  | 907 => some e907
  | _ => none

def tgtI : Nat → Option EdgeB
  | 1418 => some { B := c1418 }
  | 1447 => some { B := cI2, extra := fun S =>
      [(197, .bin .sub .W64 (.bin .add .W64 (rg S .r9) (rg S .rdi)) (.lit 48))] }
  | _ => none

def tgtI2 : Nat → Option EdgeB
  | 1439 => some eI
  | 1430 => some eO
  | 907 => some e907
  | _ => none

def tgt1418 : Nat → Option EdgeB
  | 1430 => some eO
  | 907 => some e907
  | _ => none

def tgt916 : Nat → Option EdgeB
  | 919 => some { B := c919 }
  | _ => none

def tgt919 : Nat → Option EdgeB
  | 940 => some { B := c940 }
  | _ => none

def tgt941 : Nat → Option EdgeB
  | 942 => some { B := cWinV 0 }
  | _ => none

def tgtWinV (k : Nat) : Nat → Option EdgeB
  | 942 => some { B := cWinV (k + 1) }
  | 1038 => some { B := c1038, call := some "free" }
  | 1004 => some { B := cL2 }
  | _ => none

def tgtL2 : Nat → Option EdgeB
  | 1016 => some { B := cW, extra := fun _ => [(173, .ptr (rD + 3) 0),
      (184, .bin .add .W64 (.ptr (rD + 3) 0) (.bin .shl .W64 (.load (rD + 4) 0 8) (.lit 4)))] }
  | _ => none

def tgtW : Nat → Option EdgeB
  | 1004 => some { B := cL2 }
  | 1038 => some { B := c1038, call := some "free" }
  | _ => none

end

end ProverAsm.Layout.X64.Build
