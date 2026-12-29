module

public import ProverAsm.Bus.X64.LayoutOf.Body.CutsA
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverAsm.Bus.X64.LayoutOf.Body.CutsA
public meta import ProverX64V3Clmul.Field.Inv.Ops
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the cuts of the framework's blocks

The open blocks, by their ghosts: `41`, `45`, `48`, `76` hold the coordinates of the state's push and pull and of the
memory's push and pull; `44` and `47` are the buffers of `push` and `pull`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf

set_option Elab.async false

@[expose] public section

/-- A `Coord` of one word: its tag and the word, the `i`th from the start of region `r`. -/
def coW (r i t : Nat) (v : Sym) : List Write := [⟨r, 32 * i, 8, .lit t⟩, ⟨r, 32 * i + 8, 8, v⟩]

/-- The `Block` at offset `o` of region `r`: its coordinates' `Vec` (capacity `c`, pointer `q`, length `n`), `kappa` and
`rows`. -/
def blW (r o : Nat) (c q n ka ro : Sym) : List Write :=
  [⟨r, o, 8, c⟩, ⟨r, o + 8, 8, q⟩, ⟨r, o + 16, 8, n⟩, ⟨r, o + 24, 8, ka⟩, ⟨r, o + 32, 8, ro⟩]

/-- The header of a `Vec` in the frame. -/
def veW (o : Nat) (c q n : Sym) : List Write := [⟨0, o, 8, c⟩, ⟨0, o + 8, 8, q⟩, ⟨0, o + 16, 8, n⟩]

/-- The state's coordinates, their second word `v`. -/
def stW (r : Nat) (v : Sym) : List Write := coW r 0 0 (.lit 1) ++ coW r 1 0 v ++ coW r 2 0 (.lit 1)

/-- The memory's push. -/
def mpW (r : Nat) : List Write := coW r 0 0 (.lit 2) ++ [⟨r, 32, 8, .lit 4⟩] ++ coW r 2 0 (.lit 1) ++
  coW r 3 1 (.lit 0) ++ coW r 4 1 (.lit 1) ++ coW r 5 1 (.lit 2)

/-- The memory's pull. -/
def mqW (r : Nat) : List Write := coW r 0 0 (.lit 2) ++ [⟨r, 32, 8, .lit 4⟩] ++ coW r 2 1 (.lit 3) ++
  coW r 3 1 (.lit 0) ++ coW r 4 1 (.lit 1) ++ coW r 5 1 (.lit 2)

/-- The state's `Block`. -/
def sbW (r o q : Nat) : List Write := blW r o (.lit 3) (.ptr q 0) (.lit 3) (.lit 0) (.lit 1)

/-- The memory's `Block`. -/
def mbW (r o q : Nat) : List Write := blW r o (.lit 6) (.ptr q 0) (.lit 6) (.var 3) (.var 49)

/-- `pull` empty. -/
def pull0 : List Write := veW 160 (.lit 0) (.lit 8) (.lit 0)

/-- After `push`'s first `grow_one`. -/
def b103 : Cut2 := mkA 103 113 [(41, 96)] [] [] (wsT ++ stW 13 (.lit 1) ++ sbW 0 24 13 ++
  veW 136 (.var 43) (.var 44) (.lit 0) ++ pull0)

/-- Its buffer open. -/
def c103 : Cut2 := mkA 103 113 [(41, 96), (44, 160)] [] [] (wsT ++ stW 13 (.lit 1) ++ sbW 0 24 13 ++
  veW 136 (.var 43) (.ptr 14 0) (.lit 0) ++ pull0)

/-- What stays from here on: the first push. -/
def wsP (n : Nat) : List Write := wsT ++ stW 13 (.lit 1) ++ sbW 14 0 13 ++ veW 136 (.var 43) (.ptr 14 0) (.lit n)

/-- After the third block's `malloc`. -/
def b113 : Cut2 := mkA 113 1902 [(41, 96), (44, 160)] [(.r14, .ptr 14 0), (.rax, .var 45)] [] (wsP 1 ++ pull0)

/-- The third block open. -/
def b115 : Cut2 := mkA 115 0 [(41, 96), (44, 160), (45, 96)] [(.r14, .ptr 14 0), (.rax, .ptr 15 0)] [] (wsP 1 ++ pull0)

/-- The head of the loop of `g_pow`: the exponent left (ghost 50), the product (51) and the power (52). -/
def b154 : Cut2 := mkA 154 0 [(41, 96), (44, 160), (45, 96)] [(.r14, .ptr 14 0), (.rax, .ptr 15 0), (.rcx, .var 50),
  (.rdx, .var 51), (.r8, .var 52), (.rsi, .lit 0), (.rdi, .lit 6148914691236517205)]
  [(.mm0, [.lit 27]), (.mm1, [.lit 4709207666867968768, .lit 11061596826530399192])] (wsP 1 ++ pull0)

/-- Its end: the power is ghost 51. -/
def b169 : Cut2 := mkA 169 183 [(41, 96), (44, 160), (45, 96)] [(.r14, .ptr 14 0), (.rax, .ptr 15 0), (.rdx, .var 51)]
  [] (wsP 1 ++ pull0)

/-- After `pull`'s first `grow_one`. -/
def b183 : Cut2 := mkA 183 193 [(41, 96), (44, 160), (45, 96)] [(.r14, .ptr 14 0)] [] (wsP 1 ++ stW 15 (.var 51) ++
  sbW 0 24 15 ++ veW 160 (.var 46) (.var 47) (.lit 0))

/-- Its buffer open. -/
def c183 : Cut2 := mkA 183 193 [(41, 96), (44, 160), (45, 96), (47, 160)] [(.r14, .ptr 14 0)] [] (wsP 1 ++
  stW 15 (.var 51) ++ sbW 0 24 15 ++ veW 160 (.var 46) (.ptr 16 0) (.lit 0))

/-- What stays from here on: the first pull. -/
def wsQ (n : Nat) : List Write := stW 15 (.var 51) ++ sbW 16 0 15 ++ veW 160 (.var 46) (.ptr 16 0) (.lit n)

/-- The registers of the two buffers. -/
def rPQ : List (Reg64 × Sym) := [(.r14, .ptr 14 0), (.r15, .ptr 16 0)]

/-- After the `malloc` for the memory's push. -/
def b193 : Cut2 := mkA 193 1902 [(41, 96), (44, 160), (45, 96), (47, 160)] (rPQ ++ [(.rax, .var 48)]) []
    (wsP 1 ++ wsQ 1)

/-- Its block open. -/
def b195 : Cut2 := mkA 195 218 [(41, 96), (44, 160), (45, 96), (47, 160), (48, 192)] (rPQ ++ [(.rax, .ptr 17 0)]) []
  (wsP 1 ++ wsQ 1)

/-- The memory's push filled; `2^log_mem` is ghost 49. -/
def b219 : Cut2 := mkA 219 234 [(41, 96), (44, 160), (45, 96), (47, 160), (48, 192)] (rPQ ++ [(.r12, .var 49)]) []
  (wsP 1 ++ wsQ 1 ++ mpW 17 ++ mbW 0 24 17)

/-- What stays from here on: the memory's push. -/
def wsM : List Write := mpW 17 ++ mbW 14 40 17

/-- After the `malloc` for the memory's pull. -/
def b234 : Cut2 := mkA 234 1902 [(41, 96), (44, 160), (45, 96), (47, 160), (48, 192)]
  (rPQ ++ [(.r12, .var 49), (.rax, .var 76)]) [] (wsP 2 ++ wsQ 1 ++ wsM)

/-- The six open blocks. -/
def rs6 : List (Nat × Nat) := [(41, 96), (44, 160), (45, 96), (47, 160), (48, 192), (76, 192)]

/-- Its block open. -/
def b236 : Cut2 := mkA 236 257 rs6 (rPQ ++ [(.r12, .var 49), (.rax, .ptr 18 0)]) [] (wsP 2 ++ wsQ 1 ++ wsM)

/-- The memory's pull filled. -/
def b258 : Cut2 := mkA 258 276 rs6 rPQ [] (wsP 2 ++ wsQ 1 ++ wsM ++ mqW 18 ++ mbW 0 24 18)

/-- What stays from here on: the memory's pull. -/
def wsN : List Write := wsM ++ mqW 18 ++ mbW 16 40 18

/-- After the first `bytecode_block`: its `Block`'s words are ghosts 80 to 84. -/
def b276 : Cut2 := mkA 276 280 rs6 rPQ []
    (wsP 2 ++ wsQ 2 ++ wsN ++ blW 0 24 (.var 80) (.var 81) (.var 82) (.var 83) (.var 84))

/-- The same, `push` not grown. -/
def b281 : Cut2 := mkA 281 294 rs6 rPQ []
    (wsP 2 ++ wsQ 2 ++ wsN ++ blW 0 24 (.var 80) (.var 81) (.var 82) (.var 83) (.var 84))

/-- After the second `bytecode_block`: its `Block`'s words are ghosts 85 to 89. -/
def b294 : Cut2 := mkA 294 298 rs6 rPQ []
    (wsP 3 ++ wsQ 2 ++ wsN ++ blW 14 80 (.var 80) (.var 81) (.var 82) (.var 83) (.var 84) ++
  blW 0 24 (.var 85) (.var 86) (.var 87) (.var 88) (.var 89))

/-- The framework's blocks are complete and closed. -/
def d305 : Cut2 := mkA 305 0 [] [] []
    (wsT ++ veW 136 (.var 43) (.var 44) (.lit 3) ++ veW 160 (.var 46) (.var 47) (.lit 3))

/-- The words of the six open blocks at the end. -/
def wsE : List Write := stW 13 (.lit 1) ++ stW 15 (.var 51) ++ mpW 17 ++ mqW 18 ++
  sbW 14 0 13 ++ mbW 14 40 17 ++ blW 14 80 (.var 80) (.var 81) (.var 82) (.var 83) (.var 84) ++
  sbW 16 0 15 ++ mbW 16 40 18 ++ blW 16 80 (.var 85) (.var 86) (.var 87) (.var 88) (.var 89)

/-- The cuts of this part. -/
def cutsB : List Nat := [115, 154, 169, 195, 219, 236, 258, 281, 305]

sym_walk v090 := run code (jumpTable code) cutsB a90.i a90.S
sym_walk v103 := run code (jumpTable code) cutsB c103.i c103.S
sym_walk v113 := run code (jumpTable code) cutsB b113.i b113.S
sym_walk v115 := run code (jumpTable code) cutsB b115.i b115.S
sym_walk v154 := run code (jumpTable code) cutsB b154.i b154.S
sym_walk v169 := run code (jumpTable code) cutsB b169.i b169.S
sym_walk v183 := run code (jumpTable code) cutsB c183.i c183.S
sym_walk v193 := run code (jumpTable code) cutsB b193.i b193.S
sym_walk v195 := run code (jumpTable code) cutsB b195.i b195.S
sym_walk v219 := run code (jumpTable code) cutsB b219.i b219.S
sym_walk v234 := run code (jumpTable code) cutsB b234.i b234.S
sym_walk v236 := run code (jumpTable code) cutsB b236.i b236.S
sym_walk v258 := run code (jumpTable code) cutsB b258.i b258.S
sym_walk v276 := run code (jumpTable code) cutsB b276.i b276.S
sym_walk v281 := run code (jumpTable code) cutsB b281.i b281.S
sym_walk v294 := run code (jumpTable code) cutsB b294.i b294.S

/-! ## The checks -/

/-- The exponent `2^log_bytecode - 1`. -/
def expE : Sym := .un .not .W32 (.bin .shl .W32 (.lit 4294967295) (.bin .and .W32 (.var 4) (.lit 31)))

/-- The exponent halved. -/
def halfE : Sym := .tern .shrd .W64 (.var 50) (.lit 0) (.lit 1)

/-- The five words of the `Block` at the frame's `24`, from ghost `j` on. -/
def resBc (j : Nat) : List (Nat × Nat × Nat) :=
    [(0, 24, j), (0, 32, j + 1), (0, 40, j + 2), (0, 48, j + 3), (0, 56, j + 4)]

def limB1 : List (Nat × Nat × Nat) := [(0, 0, 912), (13, 0, 96)]

def limB2 : List (Nat × Nat × Nat) := [(0, 0, 912), (13, 0, 96), (14, 0, 160)]

def limB3 : List (Nat × Nat × Nat) := [(0, 0, 912), (13, 0, 96), (14, 0, 160), (15, 0, 96)]

def limB4 : List (Nat × Nat × Nat) := [(0, 0, 912), (13, 0, 96), (14, 0, 160), (15, 0, 96), (16, 0, 160)]

def limB5 : List (Nat × Nat × Nat) := [(0, 0, 912), (13, 0, 96), (14, 0, 160), (15, 0, 96), (16, 0, 160), (17, 0, 192)]

def limB6 : List (Nat × Nat × Nat) :=
    [(0, 0, 912), (13, 0, 96), (14, 0, 160), (15, 0, 96), (16, 0, 160), (17, 0, 192), (18, 0, 192)]

theorem ok90 : callOk2 [] [] [(0, 136, 43), (0, 144, 44)] a90 b103 b103.rs.length v090.S0 limB1 [(0, 136, 136 + 16)]
    [] = true := by decide +kernel

theorem ck90 : callCk 13 a90 b103 [] [] [(0, 136, 43), (0, 144, 44)] v090.S0 limB1 [(0, 136, 136 + 16)] = true :=
    by decide +kernel

theorem wd90 : ([⟨0, 136, 8, .lit 0⟩, ⟨0, 144, 8, .lit 8⟩] : List Write).all
    (wordOk [] [] a90.toCut a90.toCut v090.S0) = true := by decide +kernel

theorem r90 : v090.S0.reg .rdi = some (.ptr 0 136) := by decide +kernel

theorem okR103 : edgeOk2 [] b103 c103 14 b103.S [] = true := by decide +kernel

theorem ckR103 : edgeCk 13 b103 c103 [] 14 [] = true := by decide +kernel

theorem ok103 : callOk2 [] [(.rax, 45)] [] c103 b113 b113.rs.length v103.S0 limB2 [] [] = true := by decide +kernel

theorem ck103 : callCk 13 c103 b113 [] [(.rax, 45)] [] v103.S0 limB2 [] = true := by decide +kernel

theorem r103 : v103.S0.reg .rdi = some (.lit 96) := by decide +kernel

theorem ok113 : edgeOk2 [] b113 b115 15 v113.S1 [] = true := by decide +kernel

theorem ck113 : edgeCk 13 b113 b115 [] 15 [] = true := by decide +kernel

theorem ok115z : edgeOk2 [(51, .lit 1)] b115 b169 16 v115.S0 [] = true := by decide +kernel

theorem ck115z : edgeCk 13 b115 b169 [(51, .lit 1)] 16 [] = true := by decide +kernel

theorem ok115n : edgeOk2 [(50, expE), (51, .lit 1), (52, .lit 2)] b115 b154 16 v115.S1 [] = true := by decide +kernel

theorem ck115n : edgeCk 13 b115 b154 [(50, expE), (51, .lit 1), (52, .lit 2)] 16 [] = true := by decide +kernel

theorem ok154a : edgeOk2 [] b154 b169 16 v154.S0 [] = true := by decide +kernel

theorem ck154a : edgeCk 13 b154 b169 [] 16 [] = true := by decide +kernel

theorem ok154b : edgeOk2 [(50, halfE), (52, ProverX64V3Clmul.Field.Inv.sqT (.var 52))] b154 b154 16 v154.S0 [] = true :=
    by decide +kernel

theorem ck154b : edgeCk 13 b154 b154 [(50, halfE), (52, ProverX64V3Clmul.Field.Inv.sqT (.var 52))] 16 [] = true :=
    by decide +kernel

theorem ok154c : edgeOk2 [(51, ProverX64V3Clmul.Field.Inv.mulT (.var 51) (.var 52))] b154 b169 16 v154.S1 [] = true :=
    by decide +kernel

theorem ck154c : edgeCk 13 b154 b169 [(51, ProverX64V3Clmul.Field.Inv.mulT (.var 51) (.var 52))] 16 [] = true :=
    by decide +kernel

theorem ok154d : edgeOk2 [(50, halfE), (51, ProverX64V3Clmul.Field.Inv.mulT (.var 51) (.var 52)),
    (52, ProverX64V3Clmul.Field.Inv.sqT (.var 52))] b154 b154 16 v154.S1 [] = true := by decide +kernel

theorem ck154d : edgeCk 13 b154 b154
    [(50, halfE), (51, ProverX64V3Clmul.Field.Inv.mulT (.var 51) (.var 52)),
        (52, ProverX64V3Clmul.Field.Inv.sqT (.var 52))] 16 [] = true := by decide +kernel

theorem ok169 : callOk2 [] [] [(0, 160, 46), (0, 168, 47)] b169 b183 b183.rs.length v169.S0 limB3 [(0, 160, 160 + 16)]
    [] = true := by decide +kernel

theorem ck169 : callCk 13 b169 b183 [] [] [(0, 160, 46), (0, 168, 47)] v169.S0 limB3 [(0, 160, 160 + 16)] = true :=
    by decide +kernel

theorem wd169 : ([⟨0, 160, 8, .lit 0⟩, ⟨0, 168, 8, .lit 8⟩] : List Write).all
    (wordOk [] [] b169.toCut b169.toCut v169.S0) = true := by decide +kernel

theorem r169 : v169.S0.reg .rdi = some (.ptr 0 160) := by decide +kernel

theorem okR183 : edgeOk2 [] b183 c183 16 b183.S [] = true := by decide +kernel

theorem ckR183 : edgeCk 13 b183 c183 [] 16 [] = true := by decide +kernel

theorem ok183 : callOk2 [] [(.rax, 48)] [] c183 b193 b193.rs.length v183.S0 limB4 [] [] = true := by decide +kernel

theorem ck183 : callCk 13 c183 b193 [] [(.rax, 48)] [] v183.S0 limB4 [] = true := by decide +kernel

theorem r183 : v183.S0.reg .rdi = some (.lit 192) := by decide +kernel

theorem ok193 : edgeOk2 [] b193 b195 17 v193.S1 [] = true := by decide +kernel

theorem ck193 : edgeCk 13 b193 b195 [] 17 [] = true := by decide +kernel

theorem ok195 : edgeOk2 [(49, .bin .shl .W64 (.lit 1) (.var 3))] b195 b219 18 v195.S0 limB5 = true := by decide +kernel

theorem ck195 : edgeCk 13 b195 b219 [(49, .bin .shl .W64 (.lit 1) (.var 3))] 18 limB5 = true := by decide +kernel

theorem ok219 : callOk2 [] [(.rax, 76)] [] b219 b234 b234.rs.length v219.S0 limB5 [] [] = true := by decide +kernel

theorem ck219 : callCk 13 b219 b234 [] [(.rax, 76)] [] v219.S0 limB5 [] = true := by decide +kernel

theorem r219 : v219.S0.reg .rdi = some (.lit 192) := by decide +kernel

theorem ok234 : edgeOk2 [] b234 b236 18 v234.S1 [] = true := by decide +kernel

theorem ck234 : edgeCk 13 b234 b236 [] 18 [] = true := by decide +kernel

theorem ok236 : edgeOk2 [] b236 b258 19 v236.S0 limB6 = true := by decide +kernel

theorem ck236 : edgeCk 13 b236 b258 [] 19 limB6 = true := by decide +kernel

theorem ok258 : callOk2 [] [] (resBc 80) b258 b276 b276.rs.length v258.S0 limB6 [(0, 24, 24 + 40)] [] = true :=
    by decide +kernel

theorem ck258 : callCk 13 b258 b276 [] [] (resBc 80) v258.S0 limB6 [(0, 24, 24 + 40)] = true := by decide +kernel

theorem wd258 : ([⟨0, 248, 8, .lit 0⟩, ⟨0, 256, 8, .lit 1⟩] : List Write).all
    (wordOk [] [] b258.toCut b258.toCut v258.S0) = true := by decide +kernel

theorem r258a : v258.S0.reg .rdi = some (.ptr 0 24) := by decide +kernel

theorem r258b : v258.S0.reg .rdx = some (.ptr 0 248) := by decide +kernel

theorem r258c : v258.S0.reg .rsi = some (.var 4) := by decide +kernel

theorem ok281 : callOk2 [] [] (resBc 85) b281 b294 b294.rs.length v281.S0 limB6 [(0, 24, 24 + 40)] [] = true :=
    by decide +kernel

theorem ck281 : callCk 13 b281 b294 [] [] (resBc 85) v281.S0 limB6 [(0, 24, 24 + 40)] = true := by decide +kernel

theorem wd281 : ([⟨0, 248, 8, .lit 1⟩, ⟨0, 256, 8, .lit 4⟩] : List Write).all
    (wordOk [] [] b281.toCut b281.toCut v281.S0) = true := by decide +kernel

theorem r281a : v281.S0.reg .rdi = some (.ptr 0 24) := by decide +kernel

theorem r281b : v281.S0.reg .rdx = some (.ptr 0 248) := by decide +kernel

theorem r281c : v281.S0.reg .rsi = some (.var 4) := by decide +kernel

theorem ok276 : edgeOk2 [] b276 b281 19 v276.S0 [] = true := by decide +kernel

theorem ck276 : edgeCk 13 b276 b281 [] 19 [] = true := by decide +kernel

theorem ok294 : edgeOk2 [(44, .ptr 14 0), (47, .ptr 16 0)] b294 d305 13 v294.S0 limB6 = true := by decide +kernel

theorem ck294 : edgeCk 13 b294 d305 [(44, .ptr 14 0), (47, .ptr 16 0)] 13 limB6 = true := by decide +kernel

theorem wd294 : (wsE : List Write).all (wordOk [] [] b294.toCut b294.toCut v294.S0) = true := by decide +kernel

theorem ww281 : writesWithin v281.S0 limB6 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Body
