module

public import X86.Auto.Kit

/-!
# Location maps, inferred

A cut's template (`Cut2H`) from the leaf of a walk that reaches it and the cut's named values, each with its value at
that leaf (`named : List (ghost × term)`, the term over the source's environment). Each register and frame word gets
the named values' affine combination its value has (`nameLin`), so the template states where the compiler keeps each
Rust value, whatever registers, operand order or induction scheme it chose. Untrusted: every edge is then a kernel
decision (`edgeOk2H` after `relinE`).

- `inferAt`: a cut reached by a walk (a loop's head); `inferCall`: back from a call (callee-saved registers, results).
- `prune`: drop the entries another edge into the cut does not satisfy (a loop's back edge).
- `aliasCands`: the address terms the executor builds from the cut's registers (base, index, scale) that have an
  element's address's form, the element region's aliases.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- A term the target names as it is: literals, the caller's registers, its return address and frame base, the named
values `kept` by the edge, a pointer into the frame, and operations on them. -/
def nameable (kept : List Nat) : Sym → Bool
  | .lit _ => true
  | .var j => decide (j ≤ 17) || kept.contains j
  | .ptr r _ => r == 0
  | .bin _ _ a b => nameable kept a && nameable kept b
  | .un _ _ a => nameable kept a
  | _ => false

/-- A leaf value over the named values: each atom of its affine form a named value's form (that value), or nameable. -/
def nameLin (named : List (Nat × Sym)) (kept : List Nat) (v : Sym) : Option Sym :=
  match named.find? (fun p => linEq v p.2) with
  | some p => some (.var p.1)
  | none =>
    let l := lin v
    let ts := l.ts.map fun p => (match named.find? (fun q => lin q.2 == Lin.atom p.1) with
      | some q => some (Sym.var q.1, p.2)
      | none => if nameable kept p.1 then some p else none)
    if ts.all Option.isSome then some (ofLin ⟨l.c, ts.filterMap id⟩) else none

/-- The named values the edge keeps as they are. -/
def keptOf (named : List (Nat × Sym)) : List Nat := (named.filter fun p => p.2 == .var p.1).map (·.1)

/-- RSP, the callee-saved registers, the others: a named value's location is the first register holding it, one a
call keeps if any. -/
def regOrder : List Reg64 :=
  [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15, .rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- The template's registers from a leaf: RSP as a frame pointer, the others over the named values. -/
def inferRegsT (named : List (Nat × Sym)) (S : SState) (only : List Reg64 := regOrder) : List (Reg64 × Sym) :=
  only.filterMap fun r => (S.reg r).bind fun v =>
    if r == .rsp then (match v with
      | .ptr 0 _ => some (r, v)
      | _ => none)
    else (nameLin named (keptOf named) v).map (r, ·)

/-- The frame's words a leaf knows whole, over the named values: 8-byte words, and 4-byte ones no 8-byte word holds
(a `u32` spilled or a stack array of `u32`s). -/
def inferWordsT (named : List (Nat × Sym)) (S : SState) : List Write :=
  let ws := S.mem ++ S.known
  let offs := fun (n : Nat) => ((ws.filter fun w => w.r == 0 && w.n == n).map (·.off)).eraseDups
  let whole := fun (o n : Nat) => match findWrite 0 o ws with
    | some (v, 0) =>
      if (List.range n).all (fun i => findWrite 0 (o + i) ws == some (v, i)) then
        (nameLin named (keptOf named) v).map fun t => (⟨0, o, n, t⟩ : Write) else none
    | _ => none
  let w8 := (offs 8).filterMap fun o => whole o 8
  w8 ++ ((offs 4).filter fun o => !w8.any fun w => w.off ≤ o + 3 && o < w.off + 8).filterMap fun o => whole o 4

/-- A cut at directive `i` from a leaf `S`: the frame (`fsz` bytes below the return address, all dirty), extra
regions, heap ranges, element regions, aliases. -/
def inferAt (i fsz : Nat) (named : List (Nat × Sym)) (S : SState) (extra : List (Nat × Nat) := [])
    (heap : List (Sym × Sym) := []) : Cut2H :=
  { i, rs := (17, fsz + 8) :: extra, regs := inferRegsT named S, words := inferWordsT named S,
    dirty := [(0, 0, fsz)], heap }

/-- Back from a call at a leaf `S`: RSP 8 above, the callee-saved registers over the named values, the results. -/
def inferCall (i fsz : Nat) (named : List (Nat × Sym)) (S : SState) (res : List (Reg64 × Nat))
    (heap : List (Sym × Sym) := []) : Cut2H :=
  let rsp := match S.reg .rsp with
    | some (.ptr 0 o) => [(Reg64.rsp, Sym.ptr 0 (o + 8))]
    | _ => []
  { i, rs := [(17, fsz + 8)], regs := rsp ++ inferRegsT named S [.rbx, .rbp, .r12, .r13, .r14, .r15] ++
      res.map fun q => (q.1, .var q.2), words := inferWordsT named S, dirty := [(0, 0, fsz)], heap }

/-- `B` with only the registers and words an edge from `A` with leaf `S` satisfies. -/
def prune (σ0 : List (Nat × Sym)) (A B : Cut2H) (S : SState) : Cut2H :=
  let σ1 := solveσ σ0 A.toCut B.toCut S
  let S' := relinE σ1 A.toCut B.toCut S
  let σ := infer σ1 [] A.toCut B.toCut S'
  let rs := B.regs.filter (regOk σ [] A.toCut B.toCut S')
  let ws := B.words.filter (wordOk σ [] A.toCut B.toCut S')
  { B with regs := rs, words := ws }

/-- The registers' address forms (base, base plus scaled index) with the form of `x`. -/
def aliasCands (S : SState) (x : Sym) : List Sym :=
  let rs := allRegs.filter fun r => r != .rsp && (S.reg r).isSome
  let forms := rs.map (fun b => (⟨some (.reg b), none, .int64 0⟩ : AddrExpr)) ++
    rs.flatMap fun b => rs.flatMap fun i => [Width.W8, .W16, .W32, .W64].map fun sc =>
      (⟨some (.reg b), some ⟨i, sc⟩, .int64 0⟩ : AddrExpr)
  (forms.filterMap fun a => (S.addr a).bind fun t => if linEq t x then some t else none).eraseDups

/-- The directive after the first call a walk from `c` reaches, else 0. -/
def retOf (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (c : Cut2H) : Nat :=
  match run code jt cuts c.i c.toCut2.S with
  | some lv => (lv.findSome? fun lf => match lf.stop with
    | .call _ j => some j
    | _ => none).getD 0
  | none => 0

/-- The first leaf of a walk stopping at `stop`. -/
def leafAt (r : Option (List Leaf)) (p : Stop → Bool) : Option SState :=
  r.bind fun lv => (lv.find? fun lf => p lf.stop).map (·.S)

end

end X86.Auto
