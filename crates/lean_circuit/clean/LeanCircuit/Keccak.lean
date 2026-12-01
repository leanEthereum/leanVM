/-
  LeanCircuit.Keccak

  Executable Keccak-f[1600] over 25 `UInt64` lanes for witness generation of Clean circuits.
-/

module

@[expose] public section

namespace LeanCircuit.Keccak

def rc : Array UInt64 :=
  #[ 0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000
   , 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009
   , 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a
   , 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003
   , 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a
   , 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008 ]

def rho : Array UInt64 :=
  #[  0,  1, 62, 28, 27
   , 36, 44,  6, 55, 20
   ,  3, 10, 43, 25, 39
   , 41, 45, 15, 21,  8
   , 18,  2, 61, 56, 14 ]

def rotl64 (x n : UInt64) : UInt64 :=
  if n == 0 then x else (x <<< n) ||| (x >>> (64 - n))

/-- Standard 24-round Keccak-f[1600] permutation on 25 little-endian 64-bit lanes. -/
def keccakF (state : Array UInt64) : Array UInt64 := Id.run do
  let mut a := state
  for r in [:24] do
    let mut c : Array UInt64 := Array.replicate 5 0
    for x in [:5] do
      c := c.set! x (a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!)
    let mut d : Array UInt64 := Array.replicate 5 0
    for x in [:5] do
      d := d.set! x (c[(x + 4) % 5]! ^^^ rotl64 c[(x + 1) % 5]! 1)
    for x in [:5] do
      for y in [:5] do
        let idx := x + 5 * y
        a := a.set! idx (a[idx]! ^^^ d[x]!)
    let mut b : Array UInt64 := Array.replicate 25 0
    for x in [:5] do
      for y in [:5] do
        let idx := x + 5 * y
        let dst := y + 5 * ((2 * x + 3 * y) % 5)
        b := b.set! dst (rotl64 a[idx]! rho[idx]!)
    for y in [:5] do
      for x in [:5] do
        let idx := x + 5 * y
        let b1 := b[((x + 1) % 5) + 5 * y]!
        let b2 := b[((x + 2) % 5) + 5 * y]!
        a := a.set! idx (b[idx]! ^^^ ((~~~b1) &&& b2))
    a := a.set! 0 (a[0]! ^^^ rc[r]!)
  return a

/-- Pack the first four output lanes of a Keccak state as 32 little-endian digest bytes. -/
def digestBytes (state : Array UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [:4] do
    let w := state[i]!
    for b in [:8] do
      out := out.push ((w >>> (b * 8).toUInt64) &&& 0xFF).toUInt8
  return out

/-- Keccak-256 (Ethereum padding `0x01 .. 0x80`, rate 136 bytes) returning the four 64-bit LE digest lanes. -/
def keccak256Lanes (bytes : ByteArray) : Array UInt64 := Id.run do
  let rate := 136
  let n := bytes.size
  let blocks := n / rate + 1
  let mut padded := ByteArray.emptyWithCapacity (blocks * rate)
  padded := padded ++ bytes
  for _ in [n : blocks * rate] do
    padded := padded.push 0
  padded := padded.set! n (padded.get! n ^^^ 0x01)
  padded := padded.set! (blocks * rate - 1) (padded.get! (blocks * rate - 1) ^^^ 0x80)
  let mut state : Array UInt64 := Array.replicate 25 0
  for b in [:blocks] do
    for l in [:17] do
      let base := b * rate + 8 * l
      let mut word : UInt64 := 0
      for k in [:8] do
        word := word ||| ((padded.get! (base + k)).toUInt64 <<< (8 * k).toUInt64)
      state := state.set! l (state[l]! ^^^ word)
    state := keccakF state
  return state.extract 0 4

#guard (keccakF (Array.replicate 25 0))[0]! == 0xf1258f7940e1dde7
#guard (keccak256Lanes ByteArray.empty)[0]! == 0x3c23f7860146d2c5

end LeanCircuit.Keccak
