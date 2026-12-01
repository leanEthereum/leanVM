/-
  LeanVM.Frontend.Lower.Compile

  The back end's driver: a parsed program to its `CompiledProgram`, and that program in the line
  format of `crates/isa/src/text.rs` (`crates/zkdsl_compiler/src/lib.rs` at leanVM `bf12670566`:
  `compile`, `lower_all`, `assemble`, `resolve`).
-/

module

public import LeanVM.Frontend.Lower.Lower
public import LeanVM.Frontend.Lower.Opt

/-!
# Compiling a program

`compile` lowers `main`, then the other functions in source order, then every specialization and
loop helper in the order the lowering asks for them (`lowerAll`); takes the copies out (`optimize`);
and lays the functions out after the jump tables' prologue, resolving every immediate and hint
(`assemble`).
-/

namespace LeanVM.Frontend.Lower

open LeanVM.Frontend.Source

@[expose] public section

/-- Lower every function, `main` first (`lower_all`), with each kept pass's `DBG_LOOPS` lines. -/
def lowerAll (p : Program) : Except String (Array Lowered × JumpTables × Array String) := do
  let some main := p.funcs.find? (·.name == "main") | throw "program needs a `main`"
  if main.hasConstParams then throw "main cannot take Const parameters"
  if main.inline then throw "main cannot be `@inline`"
  let queue := #[main] ++ (p.funcs.filter (·.name != "main")).toArray
  let defs := p.funcs.foldl (fun m f => m.insert f.name f) ({} : Std.HashMap String Func)
  let constArrays := p.constArrays.foldl (fun m (n, vs) =>
    m.insert n (vs.toArray.map fun (c0, c1) => (⟨c0.toUInt64, c1.toUInt64⟩ : W))) ({} : Std.HashMap String (Array W))
  let D : Defs := { defs, constArrays }
  let mut G : Global := { queue, loopBounds := {}, tables := {} }
  let mut lowered := #[]
  let mut dbg := #[]
  let mut i := 0
  while i < G.queue.size do
    let f := G.queue[i]!
    i := i + 1
    if f.hasConstParams || f.inline then continue
    let (l, lines, G') ← lowerFunc f D G
    G := G'
    lowered := lowered.push l
    dbg := dbg ++ lines
  return (lowered, G.tables, dbg)

/-- The value of a `SET` immediate (`resolve_kval`). -/
def resolveK (entry : Std.HashMap String Nat) (sentinel pc0 frameSize : Nat) : KVal → Except String W
  | .frameSize => pure (gPow frameSize)
  | .const c => pure c
  | .entry n => match entry[n]? with
    | some e => pure (gPow e)
    | none => throw s!"no entry found for key `{n}`"
  | .endSentinel => pure (gPow sentinel)
  | .local_ i => pure (gPow (pc0 + i))
  | .at_ n i => match entry[n]? with
    | some e => pure (gPow (e + i))
    | none => throw s!"no entry found for key `{n}`"

/-- An instruction resolved (`resolve`). -/
def resolve (op : LOp) (entry : Std.HashMap String Nat) (sentinel pc0 frameSize tables : Nat) :
    Except String Op := do
  match op with
  | .set o k => return .set o (← resolveK entry sentinel pc0 frameSize k)
  | .xor a b c => return .xor a b c
  | .mul a b c | .copy a b c => return .mul a b c
  | .solve x b c => return .mul b x c
  | .deref o1 o2 o3 mode => return .deref o1 o2 o3 mode
  | .slot x first dst => return .deref x (tables + first) dst .cell
  | .jump oc od of => return .jump oc od of
  | .keccak m tail b8 cap c i o oc => return .keccak m tail b8 cap c i o oc

/-- The least power of two at least `n` (`next_power_of_two`). -/
def nextPow2 (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

/-- Lay the functions and the jump tables out, and resolve them (`assemble`). -/
def assemble (lowered : Array Lowered) (tables : JumpTables) : Except String CompiledProgram := do
  let mut lowered := lowered
  let tablesBase := lowered[0]!.frameSize
  if !tables.slots.isEmpty then
    lowered := lowered.modify 0 fun l => { l with frameSize := l.frameSize + tables.slots.size }
    let code := tables.slots.toList.zipIdx.toArray.map fun (k, j) =>
      ({ op := .set (tablesBase + j) k, line := 0, hints := #[] } : LInstr)
    let frameSize := lowered[0]!.frameSize
    let jt : Lowered := {
      name := "__jump_tables"
      code := code
      frameSize := frameSize
      keep := frameSize
      retsLo := 0
      retsHi := 0
      fixed := true }
    lowered := #[jt] ++ lowered
  let mut entry : Std.HashMap String Nat := {}
  let mut frameSize : Std.HashMap String Nat := {}
  let mut pc := 0
  for l in lowered do
    entry := entry.insert l.name pc
    frameSize := frameSize.insert l.name l.frameSize
    pc := pc + l.code.size
  let total := (lowered.map (·.code.size)).foldl (· + ·) 0
  let bytecodeSize := nextPow2 (total + 1)
  let sentinel := bytecodeSize - 1
  let sizeOf (callee : String) : Except String Nat := match frameSize[callee]? with
    | some s => pure s
    | none => throw s!"no entry found for key `{callee}`"
  let mut prog : Array Op := #[]
  let mut srcLines : Array Nat := #[]
  let mut hints : Std.HashMap Nat (List RHint) := {}
  for l in lowered do
    let pc0 := entry[l.name]!
    for ins in l.code do
      let here := prog.size
      if !ins.hints.isEmpty then
        let rhs ← ins.hints.toList.mapM fun h => match h with
          | .nextFrameAddress => pure (RHint.frameAddress l.frameSize)
          | .allocLoopFrames ptr callee count tail => do
              let size ← sizeOf callee
              match count with
              | .constant n =>
                  let frames := size * (n - 1) + tail
                  if n - 1 ≥ u32Bound || frames ≥ u32Bound then throw "loop frames overflow"
                  pure (RHint.alloc ptr frames)
              | .bound cell start => pure (RHint.allocFrames ptr size cell (gPowInv start) tail)
          | .allocFrame ptr callee => do pure (RHint.alloc ptr (← sizeOf callee))
          | .allocArm ptr sel callees => do pure (RHint.allocArm ptr sel (← callees.mapM sizeOf))
          | .allocBuffer ptr size => pure (RHint.alloc ptr size)
          | .allocBufferDyn ptr size => pure (RHint.allocDyn ptr size)
          | .resolved r => pure r
        hints := hints.insert here rhs
      srcLines := srcLines.push ins.line
      prog := prog.push (← resolve ins.op entry sentinel pc0 l.frameSize tablesBase)
  prog := prog ++ Array.replicate (bytecodeSize - prog.size) (.set 0 W.zero)
  let some mainFrame := frameSize["main"]? | throw "no entry found for key `main`"
  return {
    prog := prog
    hints := hints
    mainFrame := mainFrame
    srcLines := srcLines
    fnRanges := lowered.map fun l => (l.name, entry[l.name]!, l.code.size) }

/-- Compile a parsed program (`compile`), with the `DBG_LOOPS` lines of its loops. -/
def compile (p : Program) : Except String (CompiledProgram × Array String) := do
  let (lowered, tables, dbg) ← lowerAll p
  let (lowered, tables) := optimize lowered tables
  return (← assemble lowered tables, dbg)

/-! ## The line format (`crates/isa/src/text.rs`) -/

/-- A hint's destination in the line format. -/
def bitsDestText : BitsDest → String
  | .stack base => s!"stack {base}"
  | .heap ptr => s!"heap {ptr}"

/-- A hint in the line format (`hint_line`). -/
def hintLine : RHint → String
  | .frameAddress offset => s!"frame {offset}"
  | .allocFrames ptr size e inv tail => s!"frames {ptr} {size} {e} {inv.toNat} {tail}"
  | .alloc ptr size => s!"alloc {ptr} {size}"
  | .allocDyn ptr size => s!"allocdyn {ptr} {size}"
  | .allocArm ptr sel sizes => s!"allocarm {ptr} {sel} {sizes.length}" ++ String.join (sizes.map (s!" {·}"))
  | .cellAddress ptr cell => s!"celladdr {ptr} {cell}"
  | .witnessStack name base len => s!"wstack {name} {base} {len}"
  | .witnessHeap name ptr lo len => s!"wheap {name} {ptr} {lo} {len}"
  | .log2Ceil bits dst nbits floor => s!"log2 {bitsDestText bits} {dst} {nbits} {floor}"
  | .bitDecompose v bits n => s!"bits {v} {bitsDestText bits} {n}"
  | .bitDecomposeExp v bits n => s!"bitsexp {v} {bitsDestText bits} {n}"
  | .digitDecomposeExp v d nbits nd db start sc =>
      s!"digits {v} {bitsDestText d} {nbits} {nd} {db} {start} {(sc.map toString).getD "-"}"
  | .windowsExp v d at_ start width count => s!"windows {v} {bitsDestText d} {at_} {start} {width} {count}"
  | .fieldLimbs v base len => s!"limbs {v} {base} {len}"
  | .inverse v d => s!"inverse {v} {d}"
  | .print label cell => s!"print {cell} {label}"

/-- An instruction in the line format. -/
def opLine : Op → String
  | .xor a b c => s!"X {a} {b} {c}"
  | .mul a b c => s!"M {a} {b} {c}"
  | .set o k => s!"S {o} {k.c0.toNat} {k.c1.toNat}"
  | .deref o1 o2 o3 mode => s!"D {o1} {o2} {o3} {mode.toNat}"
  | .jump oc od of => s!"J {oc} {od} {of}"
  | .keccak m tail b8 cap out i o oc =>
      s!"K {m[0]!} {m[1]!} {m[2]!} {m[3]!} {tail} {b8} {cap} {out} {if i then 1 else 0} {if o then 1 else 0} {oc.cells}"

/-- A compiled program in the line format (`CompiledProgram::__to_text`), its source lines with no
file. -/
def CompiledProgram.toText (c : CompiledProgram) : String := Id.run do
  let mut out := s!"size {c.prog.size}\nmain_frame {c.mainFrame}\n"
  for (name, entry, len) in c.fnRanges do out := out ++ s!"F {name} {entry} {len}\n"
  let codeLen := if c.fnRanges.isEmpty then c.prog.size else (c.fnRanges.map (·.2.2)).foldl (· + ·) 0
  for op in c.prog.extract 0 codeLen do out := out ++ opLine op ++ "\n"
  for pc in (c.hints.toList.map (·.1)).toArray.qsort (· < ·) do
    for h in c.hints[pc]! do out := out ++ s!"H {pc} {hintLine h}\n"
  for pc in [0:c.srcLines.size] do
    if pc == 0 || c.srcLines[pc - 1]! != c.srcLines[pc]! then out := out ++ s!"L {pc} {c.srcLines[pc]!}\n"
  return out

end
end LeanVM.Frontend.Lower
