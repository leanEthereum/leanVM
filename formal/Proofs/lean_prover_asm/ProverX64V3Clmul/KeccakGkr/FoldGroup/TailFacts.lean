module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.TailExec
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColLoop
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup8
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup16
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup32
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup64

/-!
# `fold_group::<N>`'s tail blocks, per instance (x86-64)

`TailFacts N k`: the tail's eight blocks placed one after the other from the limb loop's head
(`head N`), the labels the loops jump back to, and the executor's checks of each block (`hdOk`,
`colOk`, `trOk`, `mvOk`, `f192Ok`, `epOk`). `tailFacts`: they hold for each instance placed at
`k`, the checks by `heavy_decide`.

| N | head | col 0 | tr 0 | col 1 | tr 1 | mov | F192 | epilogue |
|---|---|---|---|---|---|---|---|---|
| 8 | b6 | b7 | b8 | b9 | b10 | b11 | b12 | b13 |
| 16, 32, 64 | b9 | b10 | b11 | b12 | b13 | b14 | b15 | b16 |
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **The tail's blocks** of `fold_group::<N>` placed at `k`, consecutive from `head N`, with the
loops' labels and the blocks' checks. -/
structure TailFacts [Host] (N k : Nat) where
  hd : List Directive
  c0 : List Directive
  t0 : List Directive
  c1 : List Directive
  t1 : List Directive
  mv : List Directive
  fl : List Directive
  ep : List Directive
  lH : Label
  lC0 : Label
  lC1 : Label
  lF : Label
  in_hd : hd.IsInfixAt Host.prog (k + head N)
  in_c0 : c0.IsInfixAt Host.prog (k + head N + hd.length)
  in_t0 : t0.IsInfixAt Host.prog (k + head N + hd.length + c0.length)
  in_c1 : c1.IsInfixAt Host.prog (k + head N + hd.length + c0.length + t0.length)
  in_t1 : t1.IsInfixAt Host.prog (k + head N + hd.length + c0.length + t0.length + c1.length)
  in_mv : mv.IsInfixAt Host.prog
    (k + head N + hd.length + c0.length + t0.length + c1.length + t1.length)
  in_fl : fl.IsInfixAt Host.prog
    (k + head N + hd.length + c0.length + t0.length + c1.length + t1.length + mv.length)
  in_ep : ep.IsInfixAt Host.prog
    (k + head N + hd.length + c0.length + t0.length + c1.length + t1.length + mv.length +
      fl.length)
  lab_hd : Kraken.Labels.label! lH = Host.addrOf (k + head N)
  lab_c0 : Kraken.Labels.label! lC0 = Host.addrOf (k + head N + hd.length)
  lab_c1 : Kraken.Labels.label! lC1 =
    Host.addrOf (k + head N + hd.length + c0.length + t0.length)
  lab_fl : Kraken.Labels.label! lF =
    Host.addrOf (k + head N + hd.length + c0.length + t0.length + c1.length + t1.length + mv.length)
  ok_hd : hdOk hd (nibR N) = true
  ok_c0 : colOk c0 0 (colsOff N) (nibR N) (64 * N) lC0 = true
  ok_t0 : trOk t0 0 (wordsOff N) (limbR N) (halfR N) (nibR N) lH = true
  ok_c1 : colOk c1 1 (colsOff N) (nibR N) (1536 * N) lC1 = true
  ok_t1 : trOk t1 1 (wordsOff N) (limbR N) (halfR N) (nibR N) lH = true
  ok_mv : mvOk mv = true
  ok_fl : f192Ok fl (wordsOff N + 512) (outR N) lF = true
  ok_ep : epOk ep N = true

end

public section

theorem infixAt_congr [Host] {blk : List Directive} {a b : Nat} (h : blk.IsInfixAt Host.prog a)
    (e : a = b) : blk.IsInfixAt Host.prog b := e ▸ h

theorem addr_congr [Host] {l : Label} {a b : Nat} (h : Kraken.Labels.label! l = Host.addrOf a)
    (e : a = b) : Kraken.Labels.label! l = Host.addrOf b := e ▸ h

end

/-! ## The checks -/

section
open ProverX64V3Clmul.KeccakGkr.FoldGroup8

public theorem checks8 : hdOk b6 .r14 = true ∧ colOk b7 0 152 .r14 512 ".LFoldGroup8_6" = true ∧
    trOk b8 0 664 .r12 .r15 .r14 ".LFoldGroup8_5" = true ∧
    colOk b9 1 152 .r14 12288 ".LFoldGroup8_8" = true ∧
    trOk b10 1 664 .r12 .r15 .r14 ".LFoldGroup8_5" = true ∧ mvOk b11 = true ∧
    f192Ok b12 1176 .rbx ".LFoldGroup8_11" = true ∧ epOk b13 8 = true := by
  heavy_decide

end

section
open ProverX64V3Clmul.KeccakGkr.FoldGroup16

public theorem checks16 : hdOk b9 .rbx = true ∧ colOk b10 0 1704 .rbx 1024 ".LFoldGroup16_8" = true ∧
    trOk b11 0 168 .r15 .rdx .rbx ".LFoldGroup16_7" = true ∧
    colOk b12 1 1704 .rbx 24576 ".LFoldGroup16_10" = true ∧
    trOk b13 1 168 .r15 .rdx .rbx ".LFoldGroup16_7" = true ∧ mvOk b14 = true ∧
    f192Ok b15 680 .r14 ".LFoldGroup16_13" = true ∧ epOk b16 16 = true := by
  heavy_decide

end

section
open ProverX64V3Clmul.KeccakGkr.FoldGroup32

public theorem checks32 : hdOk b9 .r14 = true ∧ colOk b10 0 1704 .r14 2048 ".LFoldGroup32_8" = true ∧
    trOk b11 0 168 .r15 .rdx .r14 ".LFoldGroup32_7" = true ∧
    colOk b12 1 1704 .r14 49152 ".LFoldGroup32_10" = true ∧
    trOk b13 1 168 .r15 .rdx .r14 ".LFoldGroup32_7" = true ∧ mvOk b14 = true ∧
    f192Ok b15 680 .rbx ".LFoldGroup32_13" = true ∧ epOk b16 32 = true := by
  heavy_decide

end

section
open ProverX64V3Clmul.KeccakGkr.FoldGroup64

public theorem checks64 : hdOk b9 .r14 = true ∧ colOk b10 0 144 .r14 4096 ".LFoldGroup64_9" = true ∧
    trOk b11 0 4248 .r12 .r15 .r14 ".LFoldGroup64_8" = true ∧
    colOk b12 1 144 .r14 98304 ".LFoldGroup64_11" = true ∧
    trOk b13 1 4248 .r12 .r15 .r14 ".LFoldGroup64_8" = true ∧ mvOk b14 = true ∧
    f192Ok b15 4760 .rbx ".LFoldGroup64_14" = true ∧ epOk b16 64 = true := by
  heavy_decide

end

/-! ## The blocks placed -/

public section
variable [Host] {k : Nat}

open ProverX64V3Clmul.KeccakGkr.FoldGroup8 in
omit [Host] in
theorem offs8 :
    head 8 = b6Offset ∧
    head 8 + b6.length = b7Offset ∧
    head 8 + b6.length + b7.length = b8Offset ∧
    head 8 + b6.length + b7.length + b8.length = b9Offset ∧
    head 8 + b6.length + b7.length + b8.length + b9.length = b10Offset ∧
    head 8 + b6.length + b7.length + b8.length + b9.length + b10.length = b11Offset ∧
    head 8 + b6.length + b7.length + b8.length + b9.length + b10.length + b11.length = b12Offset ∧
    head 8 + b6.length + b7.length + b8.length + b9.length + b10.length + b11.length + b12.length = b13Offset := by
  decide

open ProverX64V3Clmul.KeccakGkr.FoldGroup8 in
/-- `fold_group::<8>`'s tail. -/
def tailFacts8 (hp : Placed ProverX64V3Clmul.KeccakGkr.FoldGroup8.code k) : TailFacts 8 k where
  hd := b6
  c0 := b7
  t0 := b8
  c1 := b9
  t1 := b10
  mv := b11
  fl := b12
  ep := b13
  lH := ".LFoldGroup8_5"
  lC0 := ".LFoldGroup8_6"
  lC1 := ".LFoldGroup8_8"
  lF := ".LFoldGroup8_11"
  in_hd := infixAt_congr (b6_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  in_c0 := infixAt_congr (b7_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  in_t0 := infixAt_congr (b8_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  in_c1 := infixAt_congr (b9_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  in_t1 := infixAt_congr (b10_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  in_mv := infixAt_congr (b11_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  in_fl := infixAt_congr (b12_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  in_ep := infixAt_congr (b13_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  lab_hd := addr_congr (hp.label (j := b6Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  lab_c0 := addr_congr (hp.label (j := b7Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  lab_c1 := addr_congr (hp.label (j := b9Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  lab_fl := addr_congr (hp.label (j := b12Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs8; omega)
  ok_hd := checks8.1
  ok_c0 := checks8.2.1
  ok_t0 := checks8.2.2.1
  ok_c1 := checks8.2.2.2.1
  ok_t1 := checks8.2.2.2.2.1
  ok_mv := checks8.2.2.2.2.2.1
  ok_fl := checks8.2.2.2.2.2.2.1
  ok_ep := checks8.2.2.2.2.2.2.2

open ProverX64V3Clmul.KeccakGkr.FoldGroup16 in
omit [Host] in
theorem offs16 :
    head 16 = b9Offset ∧
    head 16 + b9.length = b10Offset ∧
    head 16 + b9.length + b10.length = b11Offset ∧
    head 16 + b9.length + b10.length + b11.length = b12Offset ∧
    head 16 + b9.length + b10.length + b11.length + b12.length = b13Offset ∧
    head 16 + b9.length + b10.length + b11.length + b12.length + b13.length = b14Offset ∧
    head 16 + b9.length + b10.length + b11.length + b12.length + b13.length + b14.length = b15Offset ∧
    head 16 + b9.length + b10.length + b11.length + b12.length + b13.length + b14.length + b15.length = b16Offset := by
  decide

open ProverX64V3Clmul.KeccakGkr.FoldGroup16 in
/-- `fold_group::<16>`'s tail. -/
def tailFacts16 (hp : Placed ProverX64V3Clmul.KeccakGkr.FoldGroup16.code k) : TailFacts 16 k where
  hd := b9
  c0 := b10
  t0 := b11
  c1 := b12
  t1 := b13
  mv := b14
  fl := b15
  ep := b16
  lH := ".LFoldGroup16_7"
  lC0 := ".LFoldGroup16_8"
  lC1 := ".LFoldGroup16_10"
  lF := ".LFoldGroup16_13"
  in_hd := infixAt_congr (b9_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  in_c0 := infixAt_congr (b10_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  in_t0 := infixAt_congr (b11_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  in_c1 := infixAt_congr (b12_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  in_t1 := infixAt_congr (b13_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  in_mv := infixAt_congr (b14_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  in_fl := infixAt_congr (b15_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  in_ep := infixAt_congr (b16_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  lab_hd := addr_congr (hp.label (j := b9Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  lab_c0 := addr_congr (hp.label (j := b10Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  lab_c1 := addr_congr (hp.label (j := b12Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  lab_fl := addr_congr (hp.label (j := b15Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs16; omega)
  ok_hd := checks16.1
  ok_c0 := checks16.2.1
  ok_t0 := checks16.2.2.1
  ok_c1 := checks16.2.2.2.1
  ok_t1 := checks16.2.2.2.2.1
  ok_mv := checks16.2.2.2.2.2.1
  ok_fl := checks16.2.2.2.2.2.2.1
  ok_ep := checks16.2.2.2.2.2.2.2

open ProverX64V3Clmul.KeccakGkr.FoldGroup32 in
omit [Host] in
theorem offs32 :
    head 32 = b9Offset ∧
    head 32 + b9.length = b10Offset ∧
    head 32 + b9.length + b10.length = b11Offset ∧
    head 32 + b9.length + b10.length + b11.length = b12Offset ∧
    head 32 + b9.length + b10.length + b11.length + b12.length = b13Offset ∧
    head 32 + b9.length + b10.length + b11.length + b12.length + b13.length = b14Offset ∧
    head 32 + b9.length + b10.length + b11.length + b12.length + b13.length + b14.length = b15Offset ∧
    head 32 + b9.length + b10.length + b11.length + b12.length + b13.length + b14.length + b15.length = b16Offset := by
  decide

open ProverX64V3Clmul.KeccakGkr.FoldGroup32 in
/-- `fold_group::<32>`'s tail. -/
def tailFacts32 (hp : Placed ProverX64V3Clmul.KeccakGkr.FoldGroup32.code k) : TailFacts 32 k where
  hd := b9
  c0 := b10
  t0 := b11
  c1 := b12
  t1 := b13
  mv := b14
  fl := b15
  ep := b16
  lH := ".LFoldGroup32_7"
  lC0 := ".LFoldGroup32_8"
  lC1 := ".LFoldGroup32_10"
  lF := ".LFoldGroup32_13"
  in_hd := infixAt_congr (b9_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  in_c0 := infixAt_congr (b10_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  in_t0 := infixAt_congr (b11_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  in_c1 := infixAt_congr (b12_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  in_t1 := infixAt_congr (b13_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  in_mv := infixAt_congr (b14_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  in_fl := infixAt_congr (b15_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  in_ep := infixAt_congr (b16_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  lab_hd := addr_congr (hp.label (j := b9Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  lab_c0 := addr_congr (hp.label (j := b10Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  lab_c1 := addr_congr (hp.label (j := b12Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  lab_fl := addr_congr (hp.label (j := b15Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs32; omega)
  ok_hd := checks32.1
  ok_c0 := checks32.2.1
  ok_t0 := checks32.2.2.1
  ok_c1 := checks32.2.2.2.1
  ok_t1 := checks32.2.2.2.2.1
  ok_mv := checks32.2.2.2.2.2.1
  ok_fl := checks32.2.2.2.2.2.2.1
  ok_ep := checks32.2.2.2.2.2.2.2

open ProverX64V3Clmul.KeccakGkr.FoldGroup64 in
omit [Host] in
theorem offs64 :
    head 64 = b9Offset ∧
    head 64 + b9.length = b10Offset ∧
    head 64 + b9.length + b10.length = b11Offset ∧
    head 64 + b9.length + b10.length + b11.length = b12Offset ∧
    head 64 + b9.length + b10.length + b11.length + b12.length = b13Offset ∧
    head 64 + b9.length + b10.length + b11.length + b12.length + b13.length = b14Offset ∧
    head 64 + b9.length + b10.length + b11.length + b12.length + b13.length + b14.length = b15Offset ∧
    head 64 + b9.length + b10.length + b11.length + b12.length + b13.length + b14.length + b15.length = b16Offset := by
  decide

open ProverX64V3Clmul.KeccakGkr.FoldGroup64 in
/-- `fold_group::<64>`'s tail. -/
def tailFacts64 (hp : Placed ProverX64V3Clmul.KeccakGkr.FoldGroup64.code k) : TailFacts 64 k where
  hd := b9
  c0 := b10
  t0 := b11
  c1 := b12
  t1 := b13
  mv := b14
  fl := b15
  ep := b16
  lH := ".LFoldGroup64_8"
  lC0 := ".LFoldGroup64_9"
  lC1 := ".LFoldGroup64_11"
  lF := ".LFoldGroup64_14"
  in_hd := infixAt_congr (b9_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  in_c0 := infixAt_congr (b10_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  in_t0 := infixAt_congr (b11_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  in_c1 := infixAt_congr (b12_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  in_t1 := infixAt_congr (b13_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  in_mv := infixAt_congr (b14_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  in_fl := infixAt_congr (b15_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  in_ep := infixAt_congr (b16_in_code.trans hp.1 (by decide)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  lab_hd := addr_congr (hp.label (j := b9Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  lab_c0 := addr_congr (hp.label (j := b10Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  lab_c1 := addr_congr (hp.label (j := b12Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  lab_fl := addr_congr (hp.label (j := b15Offset) (by decide +kernel)) (by obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := offs64; omega)
  ok_hd := checks64.1
  ok_c0 := checks64.2.1
  ok_t0 := checks64.2.2.1
  ok_c1 := checks64.2.2.2.1
  ok_t1 := checks64.2.2.2.2.1
  ok_mv := checks64.2.2.2.2.2.1
  ok_fl := checks64.2.2.2.2.2.2.1
  ok_ep := checks64.2.2.2.2.2.2.2

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
