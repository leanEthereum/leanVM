/-
  LeanVM.Guest.CoreMode.Fam.RefCodeDefs

  The compiled guest's instructions kinded by its frames' token cells (generated, `Pack/CodeKinds.lean`) and the
  checks the kernel runs over them by ranges: every instruction (`fnsOk`) and the tables against the functions'
  token values (`Pack/Kinds.lean`), temporaries, frame sizes and fixed cells (`sndOk`).
-/

module

public import LeanVM.Guest.CoreMode.Pack.CodeKinds
public import LeanVM.Guest.CoreMode.Fam.RefTyped
public import LeanVM.Guest.CoreMode.Pack.Kinds
public import LeanVM.Guest.B2C.Defs
public import LeanVM.Guest.Memory.MemCheck
public import LeanVM.Guest.ListK

/-!
# The compiled code's kinds

Function `j`'s frame cells that may hold a token word on one of the two re-tokened images are the bits of `ckTj j`
(its token values' and temporaries' cells, a loop helper's next frame's too), its fixed cells holding `1` the bits of
`ckOj j`, and its code names words below `ckFj j + ckXj j` (its frame, and a loop helper's next frame's tail).
`insOk`: an instruction is `OpKinded` by those kinds (`kindsOf`), and a `KECCAK`'s token output, and its token when
linked, lie in the frame. `fnsOk` checks every instruction of a list of functions, `sndOk` the tables of a range of
functions against their token values (`tokJ`), temporaries, certificate cells, frame sizes and fixed cells.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-! ## One instruction -/

/-- **`OpKinded` in offset form.** -/
def OpKindedI (T O : ℕ → Bool) : OffsetInstruction → Bool
  | .xor a b c => !T a && !T b && !T c
  | .mul a b c => (!T a && !T b && !T c) || (!T b && O b) || (!T a && O a)
  | .set o _ _ => !T o
  | .deref a _ _ _ => !T a
  | .jump c d f => !T c && !T d && !T f
  | .keccak m0 m1 m2 m3 m4 m5 run b8 _ out _ fl =>
      (List.finRange 9).all (fun c => fl.skips c || !T (keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c.val)) &&
        (!(fl.sw.isSome || fl.w0) || !T out) && (!(fl.sw.isSome || fl.w1) || !T (out + 1))

/-- A `KECCAK`'s token output in a frame of `F` words, and its token cell when linked. -/
def kCellsIn (F : ℕ) : OffsetInstruction → Bool
  | .keccak _ _ _ _ _ _ _ _ tok out _ fl => Nat.blt (out + 2) F && (!fl.linked || Nat.blt tok F)
  | _ => true

/-- `Nat.testBit` in the kernel's own operations (`bitK_eq`). -/
def bitK (m n : ℕ) : Bool := !Nat.beq (Nat.land 1 (Nat.shiftRight m n)) 0

theorem bitK_eq (m n : ℕ) : bitK m n = Nat.testBit m n := by
  unfold bitK Nat.testBit
  cases h : Nat.beq (Nat.land 1 (Nat.shiftRight m n)) 0
  · have := Nat.ne_of_beq_eq_false h
    simp only [Bool.not_false]
    exact (bne_iff_ne.mpr this).symm
  · have := Nat.eq_of_beq_eq_true h
    simp only [Bool.not_true]
    exact (bne_eq_false_iff_eq.mpr this).symm

/-- The cells of a frame that may hold a token word: from `B` on, and the bits of `T`. -/
def kindsOf (T B x : ℕ) : Bool := Nat.ble B x || bitK T x

/-- `k n`, `n` evaluated first (by the recursor), so that the kernel hands on a number, not a sum. -/
def nseq (n : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (k 0) (fun m _ => k (Nat.succ m)) n

theorem nseq_eq (n : ℕ) (k : ℕ → Bool) : nseq n k = k n := by cases n <;> rfl

/-- **An instruction kinded by a frame's tables**, `B` the frame's words its code names. -/
def insOk (T O F B : ℕ) (ins : OffsetInstruction) : Bool :=
  OpKindedI (kindsOf T B) (bitK O) ins && kCellsIn F ins

/-- Every instruction of a function kinded by its tables. -/
noncomputable def fnOk (T O F X : ℕ) (f : CompiledFunction) : Bool :=
  nseq (Nat.add F X) fun B => ListK.allK f.chunks fun c => ListK.allK c (insOk T O F B)

/-- The heads and tails of four tables, `false` if one is empty: by the recursors, so that the kernel reads the
tables' own cells. -/
noncomputable def cases4 (Ts Os Fs Xs : List ℕ) (k : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    Bool :=
  List.rec (motive := fun _ => Bool) false (fun T Ts _ =>
    List.rec (motive := fun _ => Bool) false (fun O Os _ =>
      List.rec (motive := fun _ => Bool) false (fun F Fs _ =>
        List.rec (motive := fun _ => Bool) false (fun X Xs _ => k T O F X Ts Os Fs Xs) Xs) Fs) Os) Ts

/-- `fnOk` of each function with its tables, in order. -/
noncomputable def fnsOk (fs : List CompiledFunction) : List ℕ → List ℕ → List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → List ℕ → Bool) (fun _ _ _ _ => true)
    (fun f _ r Ts Os Fs Xs => cases4 Ts Os Fs Xs fun T O F X Ts Os Fs Xs => fnOk T O F X f && r Ts Os Fs Xs) fs

/-! ## The tables -/

/-- Function `j`'s cells that may hold a token word. -/
noncomputable def ckTj (j : ℕ) : ℕ := listElementOrDefault CoreMode.ckT j 0

/-- Function `j`'s fixed cells holding `1`. -/
noncomputable def ckOj (j : ℕ) : ℕ := listElementOrDefault CoreMode.ckO j 0

/-- Function `j`'s frame size. -/
noncomputable def ckFj (j : ℕ) : ℕ := listElementOrDefault CoreMode.ckF j 0

/-- The words of function `j`'s next frame its code names. -/
noncomputable def ckXj (j : ℕ) : ℕ := listElementOrDefault CoreMode.ckX j 0

/-- Function `j`'s token values, bit `k` for `V.n k`. -/
noncomputable def tokJ (j : ℕ) : ℕ := listElementOrDefault CoreMode.tokTable j 0

/-- **Function `j`'s frame kinds**: its cells that may hold a token word. -/
noncomputable def kindsJ (j : ℕ) : ℕ → Bool := kindsOf (ckTj j) (ckFj j + ckXj j)

/-! ## The tables' checks -/

/-- The bit set of indices. -/
noncomputable def idxsMask (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun i _ r => r ||| 1 <<< i) l

/-- A cell holds a kinded value: its bit in `T`, and for a loop helper (`X ≠ 0`) its next frame's. -/
def cellOk (T F X c : ℕ) : Bool := bitK T c && (Nat.beq X 0 || bitK T (Nat.add F c))

/-- Each value `i` of the mask `M`, at its cell `locs[i]` (`0` past the cells), kinded. -/
noncomputable def cellsOk (M T F X : ℕ) (locs : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun i => Nat.beq (M >>> i) 0 || cellOk T F X 0)
    (fun c _ r i => (!bitK M i || cellOk T F X c) && nseq (Nat.succ i) r) locs 0

/-- The fixed cells holding `1`. -/
noncomputable def onesOf (stat : List (ℕ × B2C.PC)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ r => r ||| match q.2 with
    | .k a b => if Nat.beq a 1 && Nat.beq b 0 then 1 <<< q.1 else 0
    | .fpg _ => 0) stat

/-- **Function `j`'s tables against its data**: its certificate `c`, plumbing `p`, compiler frame size `z`, token
values `t`, core function `fn` and tables `T`, `O`, `F`, `X`: the frame size; a next frame only for a loop helper,
within its tail; its token values' and temporaries' cells kinded; its cells holding `1` fixed. -/
noncomputable def sndFn (j : ℕ) (c : Check.Cert) (p : B2C.Plumb) (z t : ℕ) (fn : Fn) (T O F X : ℕ) : Bool :=
  Nat.beq F (bif Nat.beq j 1 then B2C.mainFrame else max 2 z) &&
    Nat.ble X (if fn.loop then min F (max (fn.params.length + 3) ((c.facts.env.map (·.1 + 1)).foldr max 0)) else 0) &&
    cellsOk (t ||| idxsMask (tmpsR fn.body)) T F X c.locs && Nat.beq O (onesOf p.stat)

/-- The head and tail of a list, `false` if it is empty, by the recursor. -/
noncomputable def uncons {α : Type} (l : List α) (k : α → List α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a l _ => k a l) l

/-- `sndFn` of `n` functions from `j`, their data and tables in order. -/
noncomputable def sndW (n : ℕ) : ℕ → List Check.Cert → List B2C.Plumb → List ℕ → List ℕ → List Fn → List ℕ →
    List ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Check.Cert → List B2C.Plumb → List ℕ → List ℕ → List Fn → List ℕ →
      List ℕ → List ℕ → List ℕ → Bool) (fun _ _ _ _ _ _ _ _ _ _ => true)
    (fun _ r j cs ps zs ts fns Ts Os Fs Xs =>
      uncons cs fun c cs => uncons ps fun p ps => uncons zs fun z zs => uncons ts fun t ts =>
        uncons fns fun fn fns => uncons Ts fun T Ts => uncons Os fun O Os => uncons Fs fun F Fs =>
          uncons Xs fun X Xs => sndFn j c p z t fn T O F X && nseq (Nat.succ j) fun j =>
            r j cs ps zs ts fns Ts Os Fs Xs) n

/-- `sndFn` of functions `a` to `a + n - 1`. -/
noncomputable def sndOk (a n : ℕ) : Bool :=
  sndW n a (B2C.dropR Data.certs a) (B2C.dropR Data.plumbs a) (B2C.dropR Data.frameSizes a)
    (B2C.dropR CoreMode.tokTable a) (B2C.dropR coreProgram (a - 1)) (B2C.dropR CoreMode.ckT a)
    (B2C.dropR CoreMode.ckO a) (B2C.dropR CoreMode.ckF a) (B2C.dropR CoreMode.ckX a)

end

end LeanVM.Guest.EndExec
