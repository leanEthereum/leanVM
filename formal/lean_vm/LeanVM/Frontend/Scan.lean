/-
  LeanVM.Frontend.Scan

  The zkDSL parser's lexical layer: byte-indexed string operations, and the scans that read
  structure out of a line (where an operator sits, where a comment starts, what a name is).
-/

module

public import Init

/-!
# Scanning a line

There is no tokenizer: the parser (`LeanVM.Frontend.Parse`) works on lines, and splits a line at
the operators that sit at bracket depth zero. One rule governs every scan here: **a string literal
is one opaque token**. `depth0All` skips both bracketed and quoted text, so a `,` or a `]` spelled
inside a stream name never moves an argument boundary, and `stripComment` never truncates a line at
a `#` inside a string.

Positions are byte offsets into a `String`, every one at an ASCII byte, so every extracted piece is
whole characters. Whitespace is Unicode's (`Str.isWs`); a name is ASCII, since a line with other
characters outside its string literals is rejected before any name is read (`nonAsciiCode`).
-/

namespace LeanVM.Frontend

public section

namespace Str

/-- The byte at offset `i`, `0` past the end (a byte no accepted line holds). -/
@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0

/-- The bytes from `b` to `e`. -/
@[inline] def sub (s : String) (b e : Nat) : String :=
  String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩

/-- The bytes from `b` on. -/
@[inline] def drop (s : String) (b : Nat) : String :=
  sub s b s.utf8ByteSize

/-- The first `e` bytes. -/
@[inline] def take (s : String) (e : Nat) : String :=
  sub s 0 e

/-- Unicode's `White_Space`, as Rust's `char::is_whitespace`. -/
def isWs (c : Char) : Bool :=
  let v := c.val
  v == 32 || (9 ≤ v && v ≤ 13) || v == 0x85 || v == 0xA0 || v == 0x1680 ||
    (0x2000 ≤ v && v ≤ 0x200A) || v == 0x2028 || v == 0x2029 || v == 0x202F || v == 0x205F ||
    v == 0x3000

/-- The character starting at byte `i`. -/
@[inline] def charAt (s : String) (i : Nat) : Char :=
  String.Pos.Raw.get s ⟨i⟩

/-- The byte length of the whitespace character at `i`, or `0`. -/
@[inline] def wsAt (s : String) (i : Nat) : Nat :=
  let b := byteAt s i
  if b < 0x80 then (if b == 32 || (9 ≤ b && b ≤ 13) then 1 else 0)
  else
    let c := charAt s i
    if isWs c then c.utf8Size else 0

/-- The offset of the first character that is not whitespace. -/
def trimStartPos (s : String) : Nat := Id.run do
  let mut i := 0
  while i < s.utf8ByteSize do
    let n := wsAt s i
    if n == 0 then break
    i := i + n
  return i

/-- The offset past the last character that is not whitespace. -/
def trimEndPos (s : String) : Nat := Id.run do
  let mut e := s.utf8ByteSize
  while 0 < e do
    let mut j := e - 1
    while 0 < j && byteAt s j &&& 0xC0 == 0x80 do
      j := j - 1
    if wsAt s j == 0 then break
    e := j
  return e

/-- `s` without its leading whitespace. -/
def trimStart (s : String) : String := drop s (trimStartPos s)

/-- `s` without its trailing whitespace. -/
def trimEnd (s : String) : String := take s (trimEndPos s)

/-- `s` without its leading and trailing whitespace. -/
def trim (s : String) : String :=
  let b := trimStartPos s
  if b == s.utf8ByteSize then "" else sub s b (trimEndPos s)

/-- Whether `p`'s bytes occur in `s` at offset `i`. -/
def startsAt (s : String) (i : Nat) (p : String) : Bool := Id.run do
  if s.utf8ByteSize < i + p.utf8ByteSize then return false
  for j in [0:p.utf8ByteSize] do
    if byteAt s (i + j) != byteAt p j then return false
  return true

/-- Whether `s` starts with `p`. -/
@[inline] def startsWith (s p : String) : Bool := startsAt s 0 p

/-- Whether `s` ends with `p`. -/
@[inline] def endsWith (s p : String) : Bool :=
  p.utf8ByteSize ≤ s.utf8ByteSize && startsAt s (s.utf8ByteSize - p.utf8ByteSize) p

/-- `s` without the prefix `p`, if it has it. -/
def stripPrefix? (s p : String) : Option String :=
  if startsWith s p then some (drop s p.utf8ByteSize) else none

/-- `s` without the suffix `p`, if it has it. -/
def stripSuffix? (s p : String) : Option String :=
  if endsWith s p then some (take s (s.utf8ByteSize - p.utf8ByteSize)) else none

/-- The first offset of `p` in `s` (Rust's `str::find`). -/
def find? (s p : String) : Option Nat := Id.run do
  for i in [0:s.utf8ByteSize] do
    if startsAt s i p then return some i
  return none

/-- The last offset of the byte `c` in `s` (Rust's `str::rfind` of an ASCII character). -/
def rfindByte? (s : String) (c : UInt8) : Option Nat := Id.run do
  let mut i := s.utf8ByteSize
  while 0 < i do
    i := i - 1
    if byteAt s i == c then return some i
  return none

/-- `s` split around the first `p` (Rust's `str::split_once`, which ignores brackets and quotes). -/
def splitOnce? (s p : String) : Option (String × String) :=
  (find? s p).map fun i => (take s i, drop s (i + p.utf8ByteSize))

/-- `s` split at every byte `c` (Rust's `str::split`, which ignores brackets and quotes). -/
def splitByte (s : String) (c : UInt8) : List String := Id.run do
  let mut parts := #[]
  let mut start := 0
  for i in [0:s.utf8ByteSize] do
    if byteAt s i == c then
      parts := parts.push (sub s start i)
      start := i + 1
  return (parts.push (drop s start)).toList

/-- The whitespace-separated words of `s` (Rust's `str::split_whitespace`). -/
def words (s : String) : List String := Id.run do
  let mut out := #[]
  let mut i := 0
  let mut start := 0
  while i < s.utf8ByteSize do
    let n := wsAt s i
    if n == 0 then
      i := i + (charAt s i).utf8Size
    else
      if start < i then out := out.push (sub s start i)
      i := i + n
      start := i
  if start < s.utf8ByteSize then out := out.push (drop s start)
  return out.toList

/-- Whether `s` holds a whitespace character. -/
def hasWs (s : String) : Bool := Id.run do
  let mut i := 0
  while i < s.utf8ByteSize do
    if wsAt s i != 0 then return true
    i := i + (charAt s i).utf8Size
  return false

/-- Whether every byte of `s` satisfies `p`. -/
def allBytes (s : String) (p : UInt8 → Bool) : Bool := Id.run do
  for i in [0:s.utf8ByteSize] do
    if !p (byteAt s i) then return false
  return true

/-- Whether the byte `c` is one of `cs`'s. -/
def oneOf (c : UInt8) (cs : String) : Bool := Id.run do
  for i in [0:cs.utf8ByteSize] do
    if byteAt cs i == c then return true
  return false

/-- An ASCII letter or digit. -/
@[inline] def isAlnum (c : UInt8) : Bool :=
  ('0'.toUInt8 ≤ c && c ≤ '9'.toUInt8) || ('a'.toUInt8 ≤ c && c ≤ 'z'.toUInt8) ||
    ('A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8)

/-- An ASCII letter. -/
@[inline] def isAlpha (c : UInt8) : Bool :=
  ('a'.toUInt8 ≤ c && c ≤ 'z'.toUInt8) || ('A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8)

/-- An ASCII digit. -/
@[inline] def isDigit (c : UInt8) : Bool := '0'.toUInt8 ≤ c && c ≤ '9'.toUInt8

/-- A name's character: an ASCII letter or digit, or `_`. -/
@[inline] def isWordByte (c : UInt8) : Bool := isAlnum c || c == '_'.toUInt8

/-- `s` as a string literal of Rust's `Debug`: quoted, with quotes, backslashes and control
characters escaped. -/
def debug (s : String) : String :=
  let esc (acc : String) (c : Char) : String :=
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\t' => acc ++ "\\t"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | c =>
      if c.val == 0 then acc ++ "\\0"
      else if c.val < 32 || c.val == 127 then
        acc ++ "\\u{" ++ String.ofList (Nat.toDigits 16 c.val.toNat) ++ "}"
      else acc.push c
  s.foldl esc "\"" ++ "\""

/-- A control character as Rust's `Debug` of a `char` prints it. -/
def debugChar (c : Char) : String :=
  match c with
  | '\n' => "'\\n'"
  | '\r' => "'\\r'"
  | '\t' => "'\\t'"
  | c =>
    if c.val == 0 then "'\\0'" else "'\\u{" ++ String.ofList (Nat.toDigits 16 c.val.toNat) ++ "}'"

end Str

open Str

/-- The offsets of `s` at bracket depth zero and outside every string literal where `p` holds, in
order (`depth0`). Brackets and quotes themselves never satisfy it. -/
def depth0All (s : String) (p : Nat → UInt8 → Bool) : Array Nat := Id.run do
  let mut depth : Int := 0
  let mut inStr := false
  let mut out := #[]
  for i in [0:s.utf8ByteSize] do
    let c := byteAt s i
    if inStr then
      inStr := c != '"'.toUInt8
    else if c == '"'.toUInt8 then
      inStr := true
    else if c == '('.toUInt8 || c == '['.toUInt8 then
      depth := depth + 1
    else if c == ')'.toUInt8 || c == ']'.toUInt8 then
      depth := depth - 1
    else if depth == 0 && p i c then
      out := out.push i
  return out

/-- The first offset `depth0All` gives. -/
def depth0Find (s : String) (p : Nat → UInt8 → Bool) : Option Nat :=
  (depth0All s p)[0]?

/-- `s` cut at the offsets `cuts`, each cut `width` bytes wide. -/
def cutAt (s : String) (cuts : Array Nat) (width : Nat := 1) : Array String := Id.run do
  let mut segs := #[]
  let mut start := 0
  for i in cuts do
    segs := segs.push (sub s start i)
    start := i + width
  return segs.push (drop s start)

/-- The top-level additive tier: the operands and the `+`/`-` between them (`split_add`). -/
def splitAdd (s : String) : Array String × Array Char :=
  let cuts := depth0All s fun _ c => c == '+'.toUInt8 || c == '-'.toUInt8
  (cutAt s cuts, cuts.map fun i => Char.ofUInt8 (byteAt s i))

/-- The top-level multiplicative tier (`split_mul`): the operands and their operators, `*`, `/`
for `//` (floor division), `d` for `/` (field division) and `%`. A `**` is left whole. -/
def splitMul (s : String) : Array String × Array Char := Id.run do
  let cands := depth0All s fun _ c => c == '*'.toUInt8 || c == '/'.toUInt8 || c == '%'.toUInt8
  let mut segs := #[]
  let mut ops := #[]
  let mut start := 0
  let mut next := 0
  for i in cands do
    if i < next then continue
    let c := byteAt s i
    let power := byteAt s (i + 1) == '*'.toUInt8 || (0 < i && byteAt s (i - 1) == '*'.toUInt8)
    if c == '*'.toUInt8 && power then continue
    let (op, len) :=
      if c == '*'.toUInt8 then ('*', 1)
      else if c == '/'.toUInt8 then (if byteAt s (i + 1) == '/'.toUInt8 then ('/', 2) else ('d', 1))
      else ('%', 1)
    segs := segs.push (sub s start i)
    ops := ops.push op
    next := i + len
    start := next
  return (segs.push (drop s start), ops)

/-- `s` split once at the first top-level `op` (`split_once_top`). -/
def splitOnceTop (s op : String) : Option (String × String) :=
  (depth0Find s fun i _ => startsAt s i op).map fun i => (take s i, drop s (i + op.utf8ByteSize))

/-- `s` split at every top-level byte `sep` (`split_top`). -/
def splitTop (s : String) (sep : Char) : List String :=
  (cutAt s (depth0All s fun _ c => c == sep.toUInt8)).toList

/-- `s` split at its first top-level bare `=` (`split_assign`): not part of `==`, and not the tail
of a comparison or of a compound assignment. -/
def splitAssign (s : String) : Option (String × String) :=
  let bare (i : Nat) (c : UInt8) : Bool :=
    c == '='.toUInt8 && byteAt s (i + 1) != '='.toUInt8 &&
      !(0 < i && oneOf (byteAt s (i - 1)) "=<>!+-*/%")
  (depth0Find s bare).map fun i => (take s i, drop s (i + 1))

/-- A top-level augmented assignment `lhs OP= rhs` as `(lhs, OP, rhs)` for `OP` in `+ - * // %`
(`split_aug`): `none` for a plain `=` or a comparison, an error for `**=` and `/=`. -/
def splitAug (s : String) : Except String (Option (String × String × String)) := do
  let some i := depth0Find s fun _ c => c == '='.toUInt8 | return none
  if i == 0 then return none
  let prev := byteAt s (i - 1)
  if byteAt s (i + 1) == '='.toUInt8 || prev == '='.toUInt8 || prev == '<'.toUInt8 ||
      prev == '>'.toUInt8 || prev == '!'.toUInt8 then
    return none
  let prev2 := if 2 ≤ i then some (byteAt s (i - 2)) else none
  let opOf : Except String (Option (String × Nat)) :=
    if prev == '+'.toUInt8 then .ok (some ("+", 1))
    else if prev == '-'.toUInt8 then .ok (some ("-", 1))
    else if prev == '%'.toUInt8 then .ok (some ("%", 1))
    else if prev == '*'.toUInt8 then
      if prev2 == some '*'.toUInt8 then .error "`**=` is not supported; write `x = x ** k`"
      else .ok (some ("*", 1))
    else if prev == '/'.toUInt8 then
      if prev2 == some '/'.toUInt8 then .ok (some ("//", 2))
      else .error "`/=` is not supported; `/` is runtime field division, so write `x = x / y` (or \
          `//=` for the compile-time floor division)"
    else .ok none
  let some (op, plen) ← opOf | return none
  return some (trim (take s (i - plen)), op, trim (drop s (i + 1)))

/-- The top-level arguments of a call `name(a, b, …)` spanning `line`, or `none` (`call_args`).
No argument is one empty string. -/
def callArgs (line name : String) : Option (List String) := do
  let r ← stripPrefix? (trim line) name
  let r ← stripPrefix? r "("
  let inner ← stripSuffix? r ")"
  return splitTop inner ','

/-- The contents of a `"…"` string literal (`string_lit`). -/
def stringLit (s : String) : Option String := do
  stripSuffix? (← stripPrefix? (trim s) "\"") "\""

/-- `raw` without its trailing comment, a `#` inside a string literal being part of the string
(`strip_comment`). -/
def stripComment (raw : String) : String := Id.run do
  let mut inStr := false
  for i in [0:raw.utf8ByteSize] do
    let c := byteAt raw i
    if c == '"'.toUInt8 then inStr := !inStr
    else if c == '#'.toUInt8 && !inStr then return take raw i
  return raw

/-- The first thing on a comment-free line that Python reads as string syntax other than this
parser's, which runs a string literal from one `"` to the next (`python_string_mismatch`). -/
def pythonStringMismatch (line : String) : Option String := Id.run do
  let mut inStr := false
  for i in [0:line.utf8ByteSize] do
    let c := byteAt line i
    if c == '\\'.toUInt8 then return some "a backslash, which Python reads as an escape"
    if inStr then
      inStr := c != '"'.toUInt8
      continue
    if c == '\''.toUInt8 then return some "a `'`, which opens a string in Python"
    if c == '"'.toUInt8 then
      if endsWith (trimEnd (take line i)) "\"" then
        return some "two string literals in a row, which Python reads as one (`\"\"\"` opens a \
            triple-quoted one)"
      if 0 < i && isWordByte (byteAt line (i - 1)) then
        return some "a string prefix, which changes how Python reads the string (`f\"{e}\"` \
            evaluates `e`)"
      inStr := true
  return none

/-- The first non-ASCII character of a comment-free line outside its string literals
(`non_ascii_code`). -/
def nonAsciiCode (line : String) : Option Char := Id.run do
  let mut inStr := false
  for i in [0:line.utf8ByteSize] do
    let c := byteAt line i
    if c == '"'.toUInt8 then inStr := !inStr
    else if !inStr && 0x80 ≤ c then return some (charAt line i)
  return none

/-- The first top-level comparison operator of `s` (`top_level_cmp`). -/
def topLevelCmp (s : String) : Option String :=
  let eqAfter (i : Nat) := byteAt s (i + 1) == '='.toUInt8
  let isCmp (i : Nat) (c : UInt8) : Bool :=
    ((c == '='.toUInt8 || c == '!'.toUInt8) && eqAfter i) || c == '<'.toUInt8 || c == '>'.toUInt8
  (depth0Find s isCmp).map fun i =>
    let c := byteAt s i
    if c == '='.toUInt8 then "=="
    else if c == '!'.toUInt8 then "!="
    else if c == '<'.toUInt8 then (if eqAfter i then "<=" else "<")
    else if eqAfter i then ">=" else ">"

/-- A plain identifier: a letter or `_`, then letters, digits and `_` (`is_ident`). -/
def isIdent (s : String) : Bool :=
  0 < s.utf8ByteSize && (isAlpha (byteAt s 0) || byteAt s 0 == '_'.toUInt8) && allBytes s isWordByte

/-- A program's name may not begin with `__`, the compiler's own names' prefix (`not_reserved`). -/
def notReserved (name : String) : Except String Unit :=
  if startsWith name "__" then
    throw s!"`{name}`: a name may not begin with `__`, which is reserved for the names the \
        compiler generates"
  else pure ()

/-- A binding or parameter name, validated (`binding_name`): a plain identifier, not reserved, and
not `GEN`. -/
def bindingName (raw what : String) : Except String String := do
  let n := trim raw
  if isIdent n then
    notReserved n
    if n == "GEN" then
      throw s!"`GEN` is the generator wherever it stands, so a {what} called `GEN` would never be \
          read, where Python reads it from then on. Rename it"
    return n
  throw s!"`{n}` is not a valid {what}: a name must be a plain identifier. A top-level constant's \
      name is reserved, and is substituted before parsing, so a parameter or local may not reuse \
      one."

/-- The inside of a `const(...)` wrapping the whole of `s` (`strip_const_wrapper`). -/
def stripConstWrapper (s : String) : Option String := do
  let inner ← stripSuffix? (← stripPrefix? (trim s) "const(") ")"
  let mut depth : Int := 0
  for i in [0:inner.utf8ByteSize] do
    let c := byteAt inner i
    if c == '('.toUInt8 || c == '['.toUInt8 then depth := depth + 1
    else if c == ')'.toUInt8 || c == ']'.toUInt8 then
      depth := depth - 1
      if depth < 0 then failure
  return inner

/-- Whether the leading call spans the whole of `s` (`whole_call`): the `)` closing its `(` is
the last byte. -/
def wholeCall (s : String) : Bool := Id.run do
  let some o := find? s "(" | return false
  let inner := drop s (o + 1)
  let mut depth : Int := 0
  let mut inStr := false
  for i in [0:inner.utf8ByteSize] do
    let c := byteAt inner i
    if inStr then
      inStr := c != '"'.toUInt8
      continue
    if c == '"'.toUInt8 then inStr := true
    else if c == '('.toUInt8 || c == '['.toUInt8 then depth := depth + 1
    else if c == ')'.toUInt8 || c == ']'.toUInt8 then
      depth := depth - 1
      if depth < 0 then return i + 1 == inner.utf8ByteSize
  return false

end
end LeanVM.Frontend
