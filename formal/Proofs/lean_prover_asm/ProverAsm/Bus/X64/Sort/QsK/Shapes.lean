module

public import ProverAsm.Bus.X64.Sort.QsK.Cuts

/-!
# The two monomorphs' shapes

`(usize, usize)` (`uu`): the limit in EBP, the ancestor pivot in R15 and, from the partition on, at `8(%rsp)`; the
copy at `16(%rsp)`. `Range<usize>` (`rng`): the limit in R11D (R15 across `median3_rec`, EBX across the recursion), the
ancestor pivot in RBP; the copy at `32(%rsp)`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `n / 8`. -/
def q8 : Sym := .bin .shr .W64 (.var 21) (.lit 3)

/-- RSP, the frame's offset `8`. -/
def rspR : Reg64 × Sym := (.rsp, .ptr 0 8)

/-- `quicksort<(usize, usize)>`'s jump table, a literal (`jumpTable code`): a walk's check then reads no code. -/
def uuJt : List (Nat × Nat) :=
  [(11, 40), (14, 723), (18, 354), (38, 542), (39, 594), (44, 63), (62, 12), (65, 343), (74, 115), (97, 108),
    (112, 122), (113, 134), (121, 134), (133, 252), (154, 193), (188, 157), (191, 197), (222, 200), (224, 341),
    (249, 63), (250, 12), (271, 309), (305, 274), (308, 313), (338, 316), (340, 46), (356, 530), (528, 542),
    (529, 594), (541, 594), (547, 558), (557, 594), (573, 553), (580, 548), (590, 576), (593, 550), (600, 651),
    (604, 616), (615, 651), (631, 611), (638, 606), (648, 634), (650, 608), (660, 680), (679, 711), (692, 694),
    (708, 661), (710, 661), (715, 732), (719, 750), (722, 754), (749, 720), (753, 723), (756, 341)]

/-- `quicksort<Range<usize>>`'s jump table. -/
def rngJt : List (Nat × Nat) :=
  [(11, 40), (14, 557), (18, 282), (38, 400), (39, 442), (44, 62), (61, 12), (64, 271), (73, 94), (91, 104),
    (92, 108), (103, 108), (107, 202), (125, 152), (148, 128), (150, 155), (173, 158), (175, 269), (199, 62),
    (200, 12), (220, 245), (242, 223), (244, 248), (266, 251), (268, 46), (284, 388), (386, 400), (387, 442),
    (399, 442), (405, 417), (416, 442), (424, 412), (434, 407), (438, 430), (441, 409), (448, 487), (452, 464),
    (463, 487), (471, 459), (480, 454), (484, 476), (486, 456), (498, 520), (519, 544), (529, 531), (541, 500),
    (543, 500), (548, 566), (552, 584), (556, 589), (583, 553), (588, 557), (591, 269)]

/-- `quicksort<(usize, usize)>`. -/
def uu : Shape where
  F := 848
  copyO := 24
  iLp := 63
  iM3 := 118
  iAn := 122
  iPl := 134
  iPe := 252
  iM1 := 157
  iM2 := 172
  iT := 204
  iFs := 223
  iRq := 243
  iE1 := 274
  iE2 := 289
  iU := 320
  iFe := 46
  iSs := 12
  lpR := [rspR, (.rbx, .var 20), (.r14, .var 21), (.rbp, .var 22), (.r15, .var 23), (.r12, .ptr 0 24)]
  m3R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.rbp, .var 22), (.r15, .var 23), (.r12, .ptr 0 24),
    (.rax, .var 28)]
  anR := [rspR, (.rbx, .var 20), (.r14, .var 21), (.rbp, .var 22), (.r15, .var 23), (.r12, .ptr 0 24),
    (.rax, .var 24)]
  m1R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r12, .ptr 0 24), (.r15, .var 22), (.rax, vb),
    (.rdx, .var 44), (.rsi, .var 30), (.rdi, .var 33), (.r8, .var 34), (.r9, .var 32), (.rcx, .var 38)]
  m2R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r12, .ptr 0 24), (.r15, .var 22), (.rax, vb),
    (.rdx, .var 44), (.r10, .var 30), (.rdi, .var 33), (.r8, .var 34), (.r9, .var 32), (.rcx, .var 38)]
  tR := [rspR, (.rbx, .var 20), (.rbp, .var 21), (.r12, .ptr 0 24), (.r15, .var 22), (.rax, vb),
    (.rdx, .var 44), (.rcx, .var 39), (.r9, .var 31), (.r10, .var 37), (.rsi, .var 30), (.rdi, .var 33),
    (.r8, .var 34)]
  fsR := [rspR, (.rbx, .var 20), (.rbp, .var 21), (.r12, .ptr 0 24), (.r15, .var 22), (.rsi, .var 30)]
  rqR := [rspR, (.r12, .ptr 0 24), (.r14, .var 41), (.r13, .var 42), (.rbp, .var 43), (.r15, .var 22)]
  e1R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.rbp, .var 22), (.r12, .ptr 0 24), (.rax, vb),
    (.rdx, .var 44), (.r8, .var 30), (.rsi, .var 33), (.rdi, .var 34), (.r9, .var 32), (.rcx, .var 38)]
  e2R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.rbp, .var 22), (.r12, .ptr 0 24), (.rax, vb),
    (.rdx, .var 44), (.r10, .var 30), (.rsi, .var 33), (.rdi, .var 34), (.r9, .var 32), (.rcx, .var 38)]
  uR := [rspR, (.rbx, .var 20), (.rbp, .var 22), (.r12, .ptr 0 24), (.r13, .var 21), (.rax, vb),
    (.rdx, .var 44), (.rcx, .var 39), (.r9, .var 31), (.r10, .var 37), (.r8, .var 30), (.rsi, .var 33),
    (.rdi, .var 34)]
  feR := [rspR, (.rbx, .var 20), (.rbp, .var 22), (.r12, .ptr 0 24), (.r13, .var 21), (.r8, .var 30)]
  ssR := [rspR, (.rbx, .var 20), (.r14, .var 21)]
  ltW := [⟨0, 16, 8, .var 23⟩]
  k2 := .var 30
  k2e := .var 30
  vB := .bin .add .W64 (.var 20) (.bin .shl .W64 q8 (.lit 6))
  vC := .bin .add .W64 (.var 20) (.bin .mul .W64 q8 (.lit 112))

/-- `quicksort<Range<usize>>`. -/
def rng : Shape where
  F := 864
  copyO := 40
  iLp := 62
  iM3 := 99
  iAn := 104
  iPl := 108
  iPe := 202
  iM1 := 128
  iM2 := 138
  iT := 162
  iFs := 174
  iRq := 195
  iE1 := 223
  iE2 := 232
  iU := 255
  iFe := 46
  iSs := 12
  lpR := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r11, .var 22), (.rbp, .var 23), (.r12, .ptr 0 40)]
  m3R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r15, .var 22), (.rbp, .var 23), (.r12, .ptr 0 40),
    (.rax, .var 28)]
  anR := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r11, .var 22), (.rbp, .var 23), (.r12, .ptr 0 40),
    (.rax, .var 24)]
  m1R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r12, .ptr 0 40), (.r11, .var 22), (.rbp, .var 23),
    (.rax, vb), (.rdx, .var 44), (.rsi, .var 30), (.rdi, .var 33), (.r8, .var 32), (.rcx, .var 38)]
  m2R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r12, .ptr 0 40), (.r11, .var 22), (.rbp, .var 23),
    (.rax, vb), (.rdx, .var 44), (.rsi, .var 30), (.r9, .var 48), (.rdi, .var 33), (.r8, .var 32),
    (.rcx, .var 38)]
  tR := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r12, .ptr 0 40), (.r11, .var 22), (.rbp, .var 23),
    (.rax, vb), (.rdx, .var 44), (.rcx, .var 39), (.r8, .var 31), (.r9, .var 37), (.rsi, .var 30),
    (.rdi, .var 33)]
  fsR := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r12, .ptr 0 40), (.r11, .var 22), (.rbp, .var 23),
    (.rsi, .var 30)]
  rqR := [rspR, (.r12, .ptr 0 40), (.r15, .var 41), (.r13, .var 42), (.r14, .var 43), (.rbx, .var 22)]
  e1R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r11, .var 22), (.r12, .ptr 0 40), (.rcx, vb),
    (.rsi, .var 44), (.rax, .var 30), (.rdi, .var 33), (.r8, .var 32), (.rdx, .var 38)]
  e2R := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r11, .var 22), (.r12, .ptr 0 40), (.rcx, vb),
    (.rsi, .var 44), (.rax, .var 30), (.rdi, .var 33), (.r8, .var 32), (.rdx, .var 38)]
  uR := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r11, .var 22), (.r12, .ptr 0 40), (.rcx, vb),
    (.rsi, .var 44), (.rdx, .var 39), (.r8, .var 31), (.r9, .var 37), (.rax, .var 30), (.rdi, .var 33)]
  feR := [rspR, (.rbx, .var 20), (.r14, .var 21), (.r11, .var 22), (.r12, .ptr 0 40), (.rax, .var 30)]
  ssR := [rspR, (.rbx, .var 20), (.r14, .var 21)]
  ltW := []
  k2 := .bin .add .W64 (.var 30) (.var 48)
  k2e := .var 30
  vB := .bin .add .W64 (.var 20) (.bin .shl .W64 q8 (.lit 6))
  vC := .bin .add .W64 (.var 20) (.bin .mul .W64 q8 (.lit 112))

end

end ProverAsm.Bus.X64.Sort.QsK
