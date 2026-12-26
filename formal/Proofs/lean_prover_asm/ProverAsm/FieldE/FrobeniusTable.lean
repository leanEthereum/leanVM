module

public import ProverAsm.FieldE.F64
public meta import ProverAsm.FieldE.F64
public meta import ProverAsm.Field.Reduce
public meta import Common.Clmul.Rust
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The words of `FROBENIUS`

`gf2_64.rs`'s static `FROBENIUS` holds `frobenius_table(k)` for `k = 6, 12, 24`, which the compiler
evaluates: the binary holds the 3 × 256 words here (`frobeniusLit6`, `frobeniusLit12`,
`frobeniusLit24`, each flattened as `frobenius` reads it). Each is the model's `frobeniusTable k`,
which builds the table as the Rust's `const fn` does (`frobeniusTable_6`, `frobeniusTable_12`,
`frobeniusTable_24`), so a machine proof that reads the static's bytes reads `frobeniusTable k`.

A table is checked in two steps: its 64 basis words (`frobeniusBasisLit6`, …, checked by
`frobeniusBasis_6`, …), then its 256 entries as `xor`s of those words (`frobeniusEntryOf_6`, …),
joined by `frobeniusTable_of_basis`. Only the 6 squarings of the first basis run: `m + k` squarings
are a lookup in the table for `k` of the word squared `m` times (`frobeniusBasis_add`), so the basis
for 12 is read from the table for 6 and the basis for 24 from the table for 12, by `xor`s. The checks
sit in this module alone, so their cost does not reach the proofs.
-/

namespace ProverAsm.FieldE

@[expose] public section

/-- An entry reads the basis at words `4p + b`, `b < 4`, only. -/
theorem frobeniusEntryOf_congr {B B' : Nat → BitVec 64} (h : ∀ j < 64, B j = B' j) {p : Nat}
    (hp : p < 16) (n : Nat) : frobeniusEntryOf B p n = frobeniusEntryOf B' p n := by
  simp only [frobeniusEntryOf, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons,
    List.foldl_nil, h (4 * p + 0) (by omega), h (4 * p + 1) (by omega), h (4 * p + 2) (by omega),
    h (4 * p + 3) (by omega)]

/-- A table entry from the checked basis words and the checked `xor`s of them. -/
theorem frobeniusTable_of_basis {k : Nat} {basis : List (BitVec 64)} {i : Fin 256}
    {w : BitVec 64} (hb : ∀ j < 64, frobeniusBasis k j = basis.getD j 0#64)
    (he : frobeniusEntryOf (fun j ↦ basis.getD j 0#64) (i.val / 16) (i.val % 16) = w) :
    frobeniusTable k i.val = w := by
  rw [frobeniusTable, frobeniusEntry, frobeniusEntryOf_congr hb (by omega)]
  exact he

/-- `m + k` squarings: `frobenius` with the table for `k`, on the word squared `m` times. -/
theorem frobeniusBasis_add (m k i : Nat) :
    frobeniusBasis (m + k) i = frobenius64 (frobeniusBasis m i) (frobeniusTable k) := by
  have h : kOf (frobeniusBasis (m + k) i) = kOf (frobenius64 (frobeniusBasis m i) (frobeniusTable k)) := by
    rw [kOf_frobenius64, kOf_frobeniusBasis, kOf_frobeniusBasis, ← pow_mul, ← pow_add]
  exact congrArg (fun x : LeanVM.Parameters.K ↦ x.lane.toBitVec) h

/-- `frobenius` reads its table at the 256 entries only. -/
theorem frobenius64_congr {f g : Nat → BitVec 64} (h : ∀ i < 256, f i = g i) (v : BitVec 64) :
    frobenius64 v f = frobenius64 v g := by
  have hk : kOf (frobenius64 v f) = kOf (frobenius64 v g) := by
    rw [kOf_frobenius64_sum, kOf_frobenius64_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp := Finset.mem_range.mp hp
    have hn : (v >>> (4 * p)).toNat &&& 15 ≤ 15 := Nat.and_le_right
    rw [h _ (by omega)]
  exact congrArg (fun x : LeanVM.Parameters.K ↦ x.lane.toBitVec) hk

/-- The basis for `m + k` squarings from the checked basis for `m`, the checked table for `k` and
the checked lookups. -/
theorem frobeniusBasis_of_table {m k : Nat} {basis table : List (BitVec 64)} {i : Nat} {w : BitVec 64}
    (hb : frobeniusBasis m i = basis.getD i 0#64)
    (ht : ∀ j : Fin 256, frobeniusTable k j = table.getD j 0#64)
    (hw : frobenius64 (basis.getD i 0#64) (fun j ↦ table.getD j 0#64) = w) :
    frobeniusBasis (m + k) i = w := by
  rw [frobeniusBasis_add, hb, frobenius64_congr (g := fun j ↦ table.getD j 0#64) fun j hj ↦ ht ⟨j, hj⟩]
  exact hw

/-- `frobenius_table(6)`'s `basis`: word `i` is `x^i` squared 6 times. -/
def frobeniusBasisLit6 : List (BitVec 64) := [
  0x0000000000000001#64, 0x000000000000001b#64, 0x0000000000000145#64, 0x0000000000001db7#64,
  0x0000000000011011#64, 0x00000000001ab1ab#64, 0x0000000001514515#64, 0x000000001c6db6c7#64,
  0x0000000101000101#64, 0x0000001b1b001b1b#64, 0x0000014445014445#64, 0x00001daab71daab7#64,
  0x0001110110110111#64, 0x001aab1ab1ab1aab#64, 0x0150145145145015#64, 0x1c71db6db6db71c7#64,
  0x000100000001001a#64, 0x001b0000001b015e#64, 0x0145000001451cf2#64, 0x1db700001db60da6#64,
  0x10110001100aa1a1#64, 0xb1ab001ab0e0f5e0#64, 0x451501515829efb9#64, 0xb6c71c6cababb6c9#64,
  0x0100011a1b1a011a#64, 0x1b001a5f445e1a5e#64, 0x450159efabf359e9#64, 0xb71cbbb71cbabbb9#64,
  0x100baa100bb1aa0a#64, 0xb0fb0fb0fa450ef5#64, 0x5965965978b78b7e#64, 0xb6db6db7c71c71d3#64,
  0x0000001a00000144#64, 0x0000015e00001dac#64, 0x00001cf200011154#64, 0x00010da6001aac1c#64,
  0x001ba1ba01505504#64, 0x014bf4be1c77076c#64, 0x1d3cf3d300514414#64, 0x1d6db7dd076dadc7#64,
  0x1a001b5f4401441a#64, 0x5e0142efac1dad45#64, 0xf21dfeb7551149f6#64, 0xa7161d1606ad0a09#64,
  0xa0eb1eea544fee41#64, 0xe8d43ac91a51a459#64, 0xf29e358259658b6b#64, 0xaab0aab1b6da7096#64,
  0x015e0144001a1ce8#64, 0x1cf21dac015f0cf8#64, 0x0da711541ce9bd53#64, 0xa1a0ac1d0cecf85d#64,
  0xf5ee551fbc9d4f5d#64, 0xefa50626e8995e1c#64, 0xb7975932f4f4f3dc#64, 0x1d76b1eff5f5b7dd#64,
  0x1b4543b0eee81b44#64, 0x43b1e258aaf943b7#64, 0xe24311a60755e24b#64, 0x10eca5ba460f10ed#64,
  0xb89a98b89a98b894#64, 0x84d2e784d2e784c5#64, 0xe6ce6ce6ce6ce798#64, 0x71c71c71c71c6d30#64]

/-- `FROBENIUS[0]`, `frobenius_table(6)` flattened: word `16 p + n` is the image under
`v ↦ v^(2^6)` of the nibble value `n` at nibble `p`. -/
def frobeniusLit6 : List (BitVec 64) := [
  0x0000000000000000#64, 0x0000000000000001#64, 0x000000000000001b#64, 0x000000000000001a#64,
  0x0000000000000145#64, 0x0000000000000144#64, 0x000000000000015e#64, 0x000000000000015f#64,
  0x0000000000001db7#64, 0x0000000000001db6#64, 0x0000000000001dac#64, 0x0000000000001dad#64,
  0x0000000000001cf2#64, 0x0000000000001cf3#64, 0x0000000000001ce9#64, 0x0000000000001ce8#64,
  0x0000000000000000#64, 0x0000000000011011#64, 0x00000000001ab1ab#64, 0x00000000001ba1ba#64,
  0x0000000001514515#64, 0x0000000001505504#64, 0x00000000014bf4be#64, 0x00000000014ae4af#64,
  0x000000001c6db6c7#64, 0x000000001c6ca6d6#64, 0x000000001c77076c#64, 0x000000001c76177d#64,
  0x000000001d3cf3d2#64, 0x000000001d3de3c3#64, 0x000000001d264279#64, 0x000000001d275268#64,
  0x0000000000000000#64, 0x0000000101000101#64, 0x0000001b1b001b1b#64, 0x0000001a1a001a1a#64,
  0x0000014445014445#64, 0x0000014544014544#64, 0x0000015f5e015f5e#64, 0x0000015e5f015e5f#64,
  0x00001daab71daab7#64, 0x00001dabb61dabb6#64, 0x00001db1ac1db1ac#64, 0x00001db0ad1db0ad#64,
  0x00001ceef21ceef2#64, 0x00001ceff31ceff3#64, 0x00001cf5e91cf5e9#64, 0x00001cf4e81cf4e8#64,
  0x0000000000000000#64, 0x0001110110110111#64, 0x001aab1ab1ab1aab#64, 0x001bba1ba1ba1bba#64,
  0x0150145145145015#64, 0x0151055055055104#64, 0x014abf4bf4bf4abe#64, 0x014bae4ae4ae4baf#64,
  0x1c71db6db6db71c7#64, 0x1c70ca6ca6ca70d6#64, 0x1c6b707707706b6c#64, 0x1c6a617617616a7d#64,
  0x1d21cf3cf3cf21d2#64, 0x1d20de3de3de20c3#64, 0x1d3b642642643b79#64, 0x1d3a752752753a68#64,
  0x0000000000000000#64, 0x000100000001001a#64, 0x001b0000001b015e#64, 0x001a0000001a0144#64,
  0x0145000001451cf2#64, 0x0144000001441ce8#64, 0x015e0000015e1dac#64, 0x015f0000015f1db6#64,
  0x1db700001db60da6#64, 0x1db600001db70dbc#64, 0x1dac00001dad0cf8#64, 0x1dad00001dac0ce2#64,
  0x1cf200001cf31154#64, 0x1cf300001cf2114e#64, 0x1ce900001ce8100a#64, 0x1ce800001ce91010#64,
  0x0000000000000000#64, 0x10110001100aa1a1#64, 0xb1ab001ab0e0f5e0#64, 0xa1ba001ba0ea5441#64,
  0x451501515829efb9#64, 0x5504015048234e18#64, 0xf4be014be8c91a59#64, 0xe4af014af8c3bbf8#64,
  0xb6c71c6cababb6c9#64, 0xa6d61c6dbba11768#64, 0x076c1c761b4b4329#64, 0x177d1c770b41e288#64,
  0xf3d21d3df3825970#64, 0xe3c31d3ce388f8d1#64, 0x42791d274362ac90#64, 0x52681d2653680d31#64,
  0x0000000000000000#64, 0x0100011a1b1a011a#64, 0x1b001a5f445e1a5e#64, 0x1a001b455f441b44#64,
  0x450159efabf359e9#64, 0x440158f5b0e958f3#64, 0x5e0143b0efad43b7#64, 0x5f0142aaf4b742ad#64,
  0xb71cbbb71cbabbb9#64, 0xb61cbaad07a0baa3#64, 0xac1ca1e858e4a1e7#64, 0xad1ca0f243fea0fd#64,
  0xf21de258b749e250#64, 0xf31de342ac53e34a#64, 0xe91df807f317f80e#64, 0xe81df91de80df914#64,
  0x0000000000000000#64, 0x100baa100bb1aa0a#64, 0xb0fb0fb0fa450ef5#64, 0xa0f0a5a0f1f4a4ff#64,
  0x5965965978b78b7e#64, 0x496e3c4973062174#64, 0xe99e99e982f2858b#64, 0xf99533f989432f81#64,
  0xb6db6db7c71c71d3#64, 0xa6d0c7a7ccaddbd9#64, 0x062062073d597f26#64, 0x162bc81736e8d52c#64,
  0xefbefbeebfabfaad#64, 0xffb551feb41a50a7#64, 0x5f45f45e45eef458#64, 0x4f4e5e4e4e5f5e52#64,
  0x0000000000000000#64, 0x0000001a00000144#64, 0x0000015e00001dac#64, 0x0000014400001ce8#64,
  0x00001cf200011154#64, 0x00001ce800011010#64, 0x00001dac00010cf8#64, 0x00001db600010dbc#64,
  0x00010da6001aac1c#64, 0x00010dbc001aad58#64, 0x00010cf8001ab1b0#64, 0x00010ce2001ab0f4#64,
  0x00011154001bbd48#64, 0x0001114e001bbc0c#64, 0x0001100a001ba0e4#64, 0x00011010001ba1a0#64,
  0x0000000000000000#64, 0x001ba1ba01505504#64, 0x014bf4be1c77076c#64, 0x015055041d275268#64,
  0x1d3cf3d300514414#64, 0x1d27526901011110#64, 0x1c77076d1c264378#64, 0x1c6ca6d71d76167c#64,
  0x1d6db7dd076dadc7#64, 0x1d761667063df8c3#64, 0x1c2643631b1aaaab#64, 0x1c3de2d91a4affaf#64,
  0x0051440e073ce9d3#64, 0x004ae5b4066cbcd7#64, 0x011ab0b01b4beebf#64, 0x0101110a1a1bbbbb#64,
  0x0000000000000000#64, 0x1a001b5f4401441a#64, 0x5e0142efac1dad45#64, 0x440159b0e81ce95f#64,
  0xf21dfeb7551149f6#64, 0xe81de5e811100dec#64, 0xac1cbc58f90ce4b3#64, 0xb61ca707bd0da0a9#64,
  0xa7161d1606ad0a09#64, 0xbd16064942ac4e13#64, 0xf9175ff9aab0a74c#64, 0xe31744a6eeb1e356#64,
  0x550be3a153bc43ff#64, 0x4f0bf8fe17bd07e5#64, 0x0b0aa14effa1eeba#64, 0x110aba11bba0aaa0#64,
  0x0000000000000000#64, 0xa0eb1eea544fee41#64, 0xe8d43ac91a51a459#64, 0x483f24234e1e4a18#64,
  0xf29e358259658b6b#64, 0x52752b680d2a652a#64, 0x1a4a0f4b43342f32#64, 0xbaa111a1177bc173#64,
  0xaab0aab1b6da7096#64, 0x0a5bb45be2959ed7#64, 0x42649078ac8bd4cf#64, 0xe28f8e92f8c43a8e#64,
  0x582e9f33efbffbfd#64, 0xf8c581d9bbf015bc#64, 0xb0faa5faf5ee5fa4#64, 0x1011bb10a1a1b1e5#64,
  0x0000000000000000#64, 0x015e0144001a1ce8#64, 0x1cf21dac015f0cf8#64, 0x1dac1ce801451010#64,
  0x0da711541ce9bd53#64, 0x0cf910101cf3a1bb#64, 0x11550cf81db6b1ab#64, 0x100b0dbc1dacad43#64,
  0xa1a0ac1d0cecf85d#64, 0xa0fead590cf6e4b5#64, 0xbd52b1b10db3f4a5#64, 0xbc0cb0f50da9e84d#64,
  0xac07bd491005450e#64, 0xad59bc0d101f59e6#64, 0xb0f5a0e5115a49f6#64, 0xb1aba1a11140551e#64,
  0x0000000000000000#64, 0xf5ee551fbc9d4f5d#64, 0xefa50626e8995e1c#64, 0x1a4b533954041141#64,
  0xb7975932f4f4f3dc#64, 0x42790c2d4869bc81#64, 0x58325f141c6dadc0#64, 0xaddc0a0ba0f0e29d#64,
  0x1d76b1eff5f5b7dd#64, 0xe898e4f04968f880#64, 0xf2d3b7c91d6ce9c1#64, 0x073de2d6a1f1a69c#64,
  0xaae1e8dd01014401#64, 0x5f0fbdc2bd9c0b5c#64, 0x4544eefbe9981a1d#64, 0xb0aabbe455055540#64,
  0x0000000000000000#64, 0x1b4543b0eee81b44#64, 0x43b1e258aaf943b7#64, 0x58f4a1e8441158f3#64,
  0xe24311a60755e24b#64, 0xf9065216e9bdf90f#64, 0xa1f2f3feadaca1fc#64, 0xbab7b04e4344bab8#64,
  0x10eca5ba460f10ed#64, 0x0ba9e60aa8e70ba9#64, 0x535d47e2ecf6535a#64, 0x48180452021e481e#64,
  0xf2afb41c415af2a6#64, 0xe9eaf7acafb2e9e2#64, 0xb11e5644eba3b111#64, 0xaa5b15f4054baa55#64,
  0x0000000000000000#64, 0xb89a98b89a98b894#64, 0x84d2e784d2e784c5#64, 0x3c487f3c487f3c51#64,
  0xe6ce6ce6ce6ce798#64, 0x5e54f45e54f45f0c#64, 0x621c8b621c8b635d#64, 0xda8613da8613dbc9#64,
  0x71c71c71c71c6d30#64, 0xc95d84c95d84d5a4#64, 0xf515fbf515fbe9f5#64, 0x4d8f634d8f635161#64,
  0x9709709709708aa8#64, 0x2f93e82f93e8323c#64, 0x13db9713db970e6d#64, 0xab410fab410fb6f9#64]

/-- The 6 squarings of each basis word, evaluated once. -/
theorem frobeniusBasis_6 :
    ∀ i : Fin 64, frobeniusBasis 6 i = frobeniusBasisLit6.getD i 0#64 := by
  decide +kernel

/-- The 256 words from the basis words, by `xor` alone. -/
theorem frobeniusEntryOf_6 : ∀ i : Fin 256,
    frobeniusEntryOf (fun j ↦ frobeniusBasisLit6.getD j 0#64) (i.val / 16) (i.val % 16) =
      frobeniusLit6.getD i 0#64 := by
  decide +kernel

/-- **`FROBENIUS[0]` holds these words.** -/
theorem frobeniusTable_6 (i : Fin 256) : frobeniusTable 6 i = frobeniusLit6.getD i 0#64 :=
  frobeniusTable_of_basis (fun j hj ↦ frobeniusBasis_6 ⟨j, hj⟩) (frobeniusEntryOf_6 i)

/-- `frobenius_table(12)`'s `basis`: word `i` is `x^i` squared 12 times. -/
def frobeniusBasisLit12 : List (BitVec 64) := [
  0x0000000000000001#64, 0x0000000000010dbc#64, 0x0000000100514550#64, 0x00010deeff7bf8c0#64,
  0x000011011011111b#64, 0x11d7617607b1dce4#64, 0x5555155e522c4b1c#64, 0x1631292a1c9f84e3#64,
  0x010001011a1a015e#64, 0xbd0cab0bf4085307#64, 0x1b092fc78d4a92cc#64, 0xaa644ef5214e1933#64,
  0xbbaeaefb0aefad57#64, 0xe43e44f979305954#64, 0x1b8c364e2acb3ea9#64, 0x561ccc67eda76752#64,
  0x015f0144001a114f#64, 0x445ee5eabcc242bf#64, 0xe57b0736bbb206f8#64, 0xb373c9b4cbe1050c#64,
  0x5de6169f2a042197#64, 0x51672bd10edcebf4#64, 0xaeaccde5b65a03f4#64, 0x1296200a09b00106#64,
  0xb1f5ff4fef4a10f8#64, 0xe1d05dd65db07ce2#64, 0x08f1751da0f6108a#64, 0x47d926f7609fbc70#64,
  0x19f597357389f35d#64, 0xeb1dd296cdc81342#64, 0xfe8d58626364ccd8#64, 0xfb158250634e68ca#64,
  0x001aad43011ba1e5#64, 0x072754d2ba610092#64, 0xf4e1fc1f0da85fe2#64, 0x43a5cbedf476997a#64,
  0x58ef84b301d323dd#64, 0xe908555fe27aff8a#64, 0xe733937176ccb6ba#64, 0x5be47e1b933a0004#64,
  0xa8281dcc1edb9d09#64, 0xa724985522b07693#64, 0xab4e8c973ef53e10#64, 0x017c0a29f13ea029#64,
  0xee0eba33776948e1#64, 0x159ed7cc87332324#64, 0x1b2b9fdc6c0106b8#64, 0xb1354b529b2f1fce#64,
  0xe34916e80106e21d#64, 0x5d46226b778013f2#64, 0x0d4d2e01b93c3e99#64, 0xba5a5b5314e3e3f4#64,
  0x42c7520ec7ab5c2f#64, 0xb8953a557963fe5e#64, 0xa5c02c8e288b13dc#64, 0x5064273fd63eefa1#64,
  0x08d946ec8fc267fa#64, 0xaf365cc41b7ec893#64, 0x4ae64c2c6a6fca99#64, 0xfc119453420af7f9#64,
  0x141fd37afd918d6d#64, 0x701088c46f9af78a#64, 0x15b20af9d42dfb05#64, 0x2fb3f46c2e8e9f4b#64]

/-- `FROBENIUS[1]`, `frobenius_table(12)` flattened: word `16 p + n` is the image under
`v ↦ v^(2^12)` of the nibble value `n` at nibble `p`. -/
def frobeniusLit12 : List (BitVec 64) := [
  0x0000000000000000#64, 0x0000000000000001#64, 0x0000000000010dbc#64, 0x0000000000010dbd#64,
  0x0000000100514550#64, 0x0000000100514551#64, 0x00000001005048ec#64, 0x00000001005048ed#64,
  0x00010deeff7bf8c0#64, 0x00010deeff7bf8c1#64, 0x00010deeff7af57c#64, 0x00010deeff7af57d#64,
  0x00010defff2abd90#64, 0x00010defff2abd91#64, 0x00010defff2bb02c#64, 0x00010defff2bb02d#64,
  0x0000000000000000#64, 0x000011011011111b#64, 0x11d7617607b1dce4#64, 0x11d7707717a0cdff#64,
  0x5555155e522c4b1c#64, 0x5555045f423d5a07#64, 0x44827428559d97f8#64, 0x44826529458c86e3#64,
  0x1631292a1c9f84e3#64, 0x1631382b0c8e95f8#64, 0x07e6485c1b2e5807#64, 0x07e6595d0b3f491c#64,
  0x43643c744eb3cfff#64, 0x43642d755ea2dee4#64, 0x52b35d024902131b#64, 0x52b34c0359130200#64,
  0x0000000000000000#64, 0x010001011a1a015e#64, 0xbd0cab0bf4085307#64, 0xbc0caa0aee125259#64,
  0x1b092fc78d4a92cc#64, 0x1a092ec697509392#64, 0xa60584cc7942c1cb#64, 0xa70585cd6358c095#64,
  0xaa644ef5214e1933#64, 0xab644ff43b54186d#64, 0x1768e5fed5464a34#64, 0x1668e4ffcf5c4b6a#64,
  0xb16d6132ac048bff#64, 0xb06d6033b61e8aa1#64, 0x0c61ca39580cd8f8#64, 0x0d61cb384216d9a6#64,
  0x0000000000000000#64, 0xbbaeaefb0aefad57#64, 0xe43e44f979305954#64, 0x5f90ea0273dff403#64,
  0x1b8c364e2acb3ea9#64, 0xa02298b5202493fe#64, 0xffb272b753fb67fd#64, 0x441cdc4c5914caaa#64,
  0x561ccc67eda76752#64, 0xedb2629ce748ca05#64, 0xb222889e94973e06#64, 0x098c26659e789351#64,
  0x4d90fa29c76c59fb#64, 0xf63e54d2cd83f4ac#64, 0xa9aebed0be5c00af#64, 0x1200102bb4b3adf8#64,
  0x0000000000000000#64, 0x015f0144001a114f#64, 0x445ee5eabcc242bf#64, 0x4501e4aebcd853f0#64,
  0xe57b0736bbb206f8#64, 0xe4240672bba817b7#64, 0xa125e2dc07704447#64, 0xa07ae398076a5508#64,
  0xb373c9b4cbe1050c#64, 0xb22cc8f0cbfb1443#64, 0xf72d2c5e772347b3#64, 0xf6722d1a773956fc#64,
  0x5608ce82705303f4#64, 0x5757cfc6704912bb#64, 0x12562b68cc91414b#64, 0x13092a2ccc8b5004#64,
  0x0000000000000000#64, 0x5de6169f2a042197#64, 0x51672bd10edcebf4#64, 0x0c813d4e24d8ca63#64,
  0xaeaccde5b65a03f4#64, 0xf34adb7a9c5e2263#64, 0xffcbe634b886e800#64, 0xa22df0ab9282c997#64,
  0x1296200a09b00106#64, 0x4f70369523b42091#64, 0x43f10bdb076ceaf2#64, 0x1e171d442d68cb65#64,
  0xbc3aedefbfea02f2#64, 0xe1dcfb7095ee2365#64, 0xed5dc63eb136e906#64, 0xb0bbd0a19b32c891#64,
  0x0000000000000000#64, 0xb1f5ff4fef4a10f8#64, 0xe1d05dd65db07ce2#64, 0x5025a299b2fa6c1a#64,
  0x08f1751da0f6108a#64, 0xb9048a524fbc0072#64, 0xe92128cbfd466c68#64, 0x58d4d784120c7c90#64,
  0x47d926f7609fbc70#64, 0xf62cd9b88fd5ac88#64, 0xa6097b213d2fc092#64, 0x17fc846ed265d06a#64,
  0x4f2853eac069acfa#64, 0xfeddaca52f23bc02#64, 0xaef80e3c9dd9d018#64, 0x1f0df1737293c0e0#64,
  0x0000000000000000#64, 0x19f597357389f35d#64, 0xeb1dd296cdc81342#64, 0xf2e845a3be41e01f#64,
  0xfe8d58626364ccd8#64, 0xe778cf5710ed3f85#64, 0x15908af4aeacdf9a#64, 0x0c651dc1dd252cc7#64,
  0xfb158250634e68ca#64, 0xe2e0156510c79b97#64, 0x100850c6ae867b88#64, 0x09fdc7f3dd0f88d5#64,
  0x0598da32002aa412#64, 0x1c6d4d0773a3574f#64, 0xee8508a4cde2b750#64, 0xf7709f91be6b440d#64,
  0x0000000000000000#64, 0x001aad43011ba1e5#64, 0x072754d2ba610092#64, 0x073df991bb7aa177#64,
  0xf4e1fc1f0da85fe2#64, 0xf4fb515c0cb3fe07#64, 0xf3c6a8cdb7c95f70#64, 0xf3dc058eb6d2fe95#64,
  0x43a5cbedf476997a#64, 0x43bf66aef56d389f#64, 0x44829f3f4e1799e8#64, 0x4498327c4f0c380d#64,
  0xb74437f2f9dec698#64, 0xb75e9ab1f8c5677d#64, 0xb063632043bfc60a#64, 0xb079ce6342a467ef#64,
  0x0000000000000000#64, 0x58ef84b301d323dd#64, 0xe908555fe27aff8a#64, 0xb1e7d1ece3a9dc57#64,
  0xe733937176ccb6ba#64, 0xbfdc17c2771f9567#64, 0x0e3bc62e94b64930#64, 0x56d4429d95656aed#64,
  0x5be47e1b933a0004#64, 0x030bfaa892e923d9#64, 0xb2ec2b447140ff8e#64, 0xea03aff77093dc53#64,
  0xbcd7ed6ae5f6b6be#64, 0xe43869d9e4259563#64, 0x55dfb835078c4934#64, 0x0d303c86065f6ae9#64,
  0x0000000000000000#64, 0xa8281dcc1edb9d09#64, 0xa724985522b07693#64, 0x0f0c85993c6beb9a#64,
  0xab4e8c973ef53e10#64, 0x0366915b202ea319#64, 0x0c6a14c21c454883#64, 0xa442090e029ed58a#64,
  0x017c0a29f13ea029#64, 0xa95417e5efe53d20#64, 0xa658927cd38ed6ba#64, 0x0e708fb0cd554bb3#64,
  0xaa3286becfcb9e39#64, 0x021a9b72d1100330#64, 0x0d161eebed7be8aa#64, 0xa53e0327f3a075a3#64,
  0x0000000000000000#64, 0xee0eba33776948e1#64, 0x159ed7cc87332324#64, 0xfb906dfff05a6bc5#64,
  0x1b2b9fdc6c0106b8#64, 0xf52525ef1b684e59#64, 0x0eb54810eb32259c#64, 0xe0bbf2239c5b6d7d#64,
  0xb1354b529b2f1fce#64, 0x5f3bf161ec46572f#64, 0xa4ab9c9e1c1c3cea#64, 0x4aa526ad6b75740b#64,
  0xaa1ed48ef72e1976#64, 0x44106ebd80475197#64, 0xbf800342701d3a52#64, 0x518eb971077472b3#64,
  0x0000000000000000#64, 0xe34916e80106e21d#64, 0x5d46226b778013f2#64, 0xbe0f34837686f1ef#64,
  0x0d4d2e01b93c3e99#64, 0xee0438e9b83adc84#64, 0x500b0c6acebc2d6b#64, 0xb3421a82cfbacf76#64,
  0xba5a5b5314e3e3f4#64, 0x59134dbb15e501e9#64, 0xe71c79386363f006#64, 0x04556fd06265121b#64,
  0xb7177552addfdd6d#64, 0x545e63baacd93f70#64, 0xea515739da5fce9f#64, 0x091841d1db592c82#64,
  0x0000000000000000#64, 0x42c7520ec7ab5c2f#64, 0xb8953a557963fe5e#64, 0xfa52685bbec8a271#64,
  0xa5c02c8e288b13dc#64, 0xe7077e80ef204ff3#64, 0x1d5516db51e8ed82#64, 0x5f9244d59643b1ad#64,
  0x5064273fd63eefa1#64, 0x12a375311195b38e#64, 0xe8f11d6aaf5d11ff#64, 0xaa364f6468f64dd0#64,
  0xf5a40bb1feb5fc7d#64, 0xb76359bf391ea052#64, 0x4d3131e487d60223#64, 0x0ff663ea407d5e0c#64,
  0x0000000000000000#64, 0x08d946ec8fc267fa#64, 0xaf365cc41b7ec893#64, 0xa7ef1a2894bcaf69#64,
  0x4ae64c2c6a6fca99#64, 0x423f0ac0e5adad63#64, 0xe5d010e87111020a#64, 0xed095604fed365f0#64,
  0xfc119453420af7f9#64, 0xf4c8d2bfcdc89003#64, 0x5327c89759743f6a#64, 0x5bfe8e7bd6b65890#64,
  0xb6f7d87f28653d60#64, 0xbe2e9e93a7a75a9a#64, 0x19c184bb331bf5f3#64, 0x1118c257bcd99209#64,
  0x0000000000000000#64, 0x141fd37afd918d6d#64, 0x701088c46f9af78a#64, 0x640f5bbe920b7ae7#64,
  0x15b20af9d42dfb05#64, 0x01add98329bc7668#64, 0x65a2823dbbb70c8f#64, 0x71bd5147462681e2#64,
  0x2fb3f46c2e8e9f4b#64, 0x3bac2716d31f1226#64, 0x5fa37ca8411468c1#64, 0x4bbcafd2bc85e5ac#64,
  0x3a01fe95faa3644e#64, 0x2e1e2def0732e923#64, 0x4a117651953993c4#64, 0x5e0ea52b68a81ea9#64]

/-- The words squared 6 times, looked up in the table for 6. -/
theorem frobeniusLookup_12 : ∀ i : Fin 64,
    frobenius64 (frobeniusBasisLit6.getD i 0#64) (fun j ↦ frobeniusLit6.getD j 0#64) =
      frobeniusBasisLit12.getD i 0#64 := by
  decide +kernel

/-- The 12 squarings of each basis word. -/
theorem frobeniusBasis_12 (i : Fin 64) :
    frobeniusBasis 12 i = frobeniusBasisLit12.getD i 0#64 :=
  frobeniusBasis_of_table (m := 6) (k := 6) (frobeniusBasis_6 i) frobeniusTable_6 (frobeniusLookup_12 i)

/-- The 256 words from the basis words, by `xor` alone. -/
theorem frobeniusEntryOf_12 : ∀ i : Fin 256,
    frobeniusEntryOf (fun j ↦ frobeniusBasisLit12.getD j 0#64) (i.val / 16) (i.val % 16) =
      frobeniusLit12.getD i 0#64 := by
  decide +kernel

/-- **`FROBENIUS[1]` holds these words.** -/
theorem frobeniusTable_12 (i : Fin 256) : frobeniusTable 12 i = frobeniusLit12.getD i 0#64 :=
  frobeniusTable_of_basis (fun j hj ↦ frobeniusBasis_12 ⟨j, hj⟩) (frobeniusEntryOf_12 i)

/-- `frobenius_table(24)`'s `basis`: word `i` is `x^i` squared 24 times. -/
def frobeniusBasisLit24 : List (BitVec 64) := [
  0x0000000000000001#64, 0xb6d535c542116f62#64, 0xa6df6baa62f965f5#64, 0x43cd877666280ea1#64,
  0xb9df3947cea0ffe7#64, 0x4914ca4044188719#64, 0xa464732dc19282c6#64, 0xec96d1ac82c47367#64,
  0xe1882807248fe588#64, 0xfc1a74c733a2f5ce#64, 0xa6cb1bf736b8b15a#64, 0x14653a240571ca31#64,
  0xfdb09cb587733b25#64, 0x46c5665415338185#64, 0x5b728acb7e18bf24#64, 0x1257c0c0b80081b1#64,
  0x180d86953ed141c6#64, 0xe06f8f94a60c099a#64, 0x057559a993a621d2#64, 0xf408ef20a6150f53#64,
  0xa8cf33f758b117d9#64, 0xacf62233c752936b#64, 0x1aa0c8aa21e868b1#64, 0x41a67bea48154f88#64,
  0x4078a203d933b2fb#64, 0xb51a884114c4c406#64, 0xb0ca74af9ddceaba#64, 0x445906cc1b9df1d7#64,
  0xb8e2c62a83fe72bc#64, 0xb2742e7042f855e6#64, 0x5e2daac030063501#64, 0xef02464aaaee8fda#64,
  0x1894566cd1db8abf#64, 0x1cfb812967e0982c#64, 0x5815db51c7409bb5#64, 0x0c9bf1bc7f419d3b#64,
  0x40af82bea9dcfbdf#64, 0xae61e4f8225cbfac#64, 0x42a407d61b527d44#64, 0xa29cb4f70f88b348#64,
  0xbb873206766557dc#64, 0xf2e0718188856671#64, 0xfb6217d82d696368#64, 0x17154418a5f2df6b#64,
  0x19abf8476286efad#64, 0xe6b745293487b654#64, 0xa05dacccd1e55af7#64, 0xb84b2e5ea00bdf72#64,
  0xe140c4c3e9685529#64, 0xa1677e826d63972c#64, 0xb7bb4dba96d1b055#64, 0xa57dbc91a477184e#64,
  0xf65627fd92f2ee19#64, 0x5653da05085f0fd4#64, 0xb0f4ec8a54da267e#64, 0xe9456e4a6400d965#64,
  0xf1c2493f64d82fa6#64, 0xbc742c85a4163f88#64, 0xa76993f07a0c934e#64, 0x0a2457f6a0c2a0f1#64,
  0xa91c6b79afba701a#64, 0xdaf08329bf64efdc#64, 0x5f435439f188e7a9#64, 0xc62c939204e23462#64]

/-- `FROBENIUS[2]`, `frobenius_table(24)` flattened: word `16 p + n` is the image under
`v ↦ v^(2^24)` of the nibble value `n` at nibble `p`. -/
def frobeniusLit24 : List (BitVec 64) := [
  0x0000000000000000#64, 0x0000000000000001#64, 0xb6d535c542116f62#64, 0xb6d535c542116f63#64,
  0xa6df6baa62f965f5#64, 0xa6df6baa62f965f4#64, 0x100a5e6f20e80a97#64, 0x100a5e6f20e80a96#64,
  0x43cd877666280ea1#64, 0x43cd877666280ea0#64, 0xf518b2b3243961c3#64, 0xf518b2b3243961c2#64,
  0xe512ecdc04d16b54#64, 0xe512ecdc04d16b55#64, 0x53c7d91946c00436#64, 0x53c7d91946c00437#64,
  0x0000000000000000#64, 0xb9df3947cea0ffe7#64, 0x4914ca4044188719#64, 0xf0cbf3078ab878fe#64,
  0xa464732dc19282c6#64, 0x1dbb4a6a0f327d21#64, 0xed70b96d858a05df#64, 0x54af802a4b2afa38#64,
  0xec96d1ac82c47367#64, 0x5549e8eb4c648c80#64, 0xa5821becc6dcf47e#64, 0x1c5d22ab087c0b99#64,
  0x48f2a2814356f1a1#64, 0xf12d9bc68df60e46#64, 0x01e668c1074e76b8#64, 0xb8395186c9ee895f#64,
  0x0000000000000000#64, 0xe1882807248fe588#64, 0xfc1a74c733a2f5ce#64, 0x1d925cc0172d1046#64,
  0xa6cb1bf736b8b15a#64, 0x474333f0123754d2#64, 0x5ad16f30051a4494#64, 0xbb5947372195a11c#64,
  0x14653a240571ca31#64, 0xf5ed122321fe2fb9#64, 0xe87f4ee336d33fff#64, 0x09f766e4125cda77#64,
  0xb2ae21d333c97b6b#64, 0x532609d417469ee3#64, 0x4eb45514006b8ea5#64, 0xaf3c7d1324e46b2d#64,
  0x0000000000000000#64, 0xfdb09cb587733b25#64, 0x46c5665415338185#64, 0xbb75fae19240baa0#64,
  0x5b728acb7e18bf24#64, 0xa6c2167ef96b8401#64, 0x1db7ec9f6b2b3ea1#64, 0xe007702aec580584#64,
  0x1257c0c0b80081b1#64, 0xefe75c753f73ba94#64, 0x5492a694ad330034#64, 0xa9223a212a403b11#64,
  0x49254a0bc6183e95#64, 0xb495d6be416b05b0#64, 0x0fe02c5fd32bbf10#64, 0xf250b0ea54588435#64,
  0x0000000000000000#64, 0x180d86953ed141c6#64, 0xe06f8f94a60c099a#64, 0xf862090198dd485c#64,
  0x057559a993a621d2#64, 0x1d78df3cad776014#64, 0xe51ad63d35aa2848#64, 0xfd1750a80b7b698e#64,
  0xf408ef20a6150f53#64, 0xec0569b598c44e95#64, 0x146760b4001906c9#64, 0x0c6ae6213ec8470f#64,
  0xf17db68935b32e81#64, 0xe970301c0b626f47#64, 0x1112391d93bf271b#64, 0x091fbf88ad6e66dd#64,
  0x0000000000000000#64, 0xa8cf33f758b117d9#64, 0xacf62233c752936b#64, 0x043911c49fe384b2#64,
  0x1aa0c8aa21e868b1#64, 0xb26ffb5d79597f68#64, 0xb656ea99e6bafbda#64, 0x1e99d96ebe0bec03#64,
  0x41a67bea48154f88#64, 0xe969481d10a45851#64, 0xed5059d98f47dce3#64, 0x459f6a2ed7f6cb3a#64,
  0x5b06b34069fd2739#64, 0xf3c980b7314c30e0#64, 0xf7f09173aeafb452#64, 0x5f3fa284f61ea38b#64,
  0x0000000000000000#64, 0x4078a203d933b2fb#64, 0xb51a884114c4c406#64, 0xf5622a42cdf776fd#64,
  0xb0ca74af9ddceaba#64, 0xf0b2d6ac44ef5841#64, 0x05d0fcee89182ebc#64, 0x45a85eed502b9c47#64,
  0x445906cc1b9df1d7#64, 0x0421a4cfc2ae432c#64, 0xf1438e8d0f5935d1#64, 0xb13b2c8ed66a872a#64,
  0xf493726386411b6d#64, 0xb4ebd0605f72a996#64, 0x4189fa229285df6b#64, 0x01f158214bb66d90#64,
  0x0000000000000000#64, 0xb8e2c62a83fe72bc#64, 0xb2742e7042f855e6#64, 0x0a96e85ac106275a#64,
  0x5e2daac030063501#64, 0xe6cf6ceab3f847bd#64, 0xec5984b072fe60e7#64, 0x54bb429af100125b#64,
  0xef02464aaaee8fda#64, 0x57e080602910fd66#64, 0x5d76683ae816da3c#64, 0xe594ae106be8a880#64,
  0xb12fec8a9ae8badb#64, 0x09cd2aa01916c867#64, 0x035bc2fad810ef3d#64, 0xbbb904d05bee9d81#64,
  0x0000000000000000#64, 0x1894566cd1db8abf#64, 0x1cfb812967e0982c#64, 0x046fd745b63b1293#64,
  0x5815db51c7409bb5#64, 0x40818d3d169b110a#64, 0x44ee5a78a0a00399#64, 0x5c7a0c14717b8926#64,
  0x0c9bf1bc7f419d3b#64, 0x140fa7d0ae9a1784#64, 0x1060709518a10517#64, 0x08f426f9c97a8fa8#64,
  0x548e2aedb801068e#64, 0x4c1a7c8169da8c31#64, 0x4875abc4dfe19ea2#64, 0x50e1fda80e3a141d#64,
  0x0000000000000000#64, 0x40af82bea9dcfbdf#64, 0xae61e4f8225cbfac#64, 0xeece66468b804473#64,
  0x42a407d61b527d44#64, 0x020b8568b28e869b#64, 0xecc5e32e390ec2e8#64, 0xac6a619090d23937#64,
  0xa29cb4f70f88b348#64, 0xe2333649a6544897#64, 0x0cfd500f2dd40ce4#64, 0x4c52d2b18408f73b#64,
  0xe038b32114dace0c#64, 0xa097319fbd0635d3#64, 0x4e5957d9368671a0#64, 0x0ef6d5679f5a8a7f#64,
  0x0000000000000000#64, 0xbb873206766557dc#64, 0xf2e0718188856671#64, 0x49674387fee031ad#64,
  0xfb6217d82d696368#64, 0x40e525de5b0c34b4#64, 0x09826659a5ec0519#64, 0xb205545fd38952c5#64,
  0x17154418a5f2df6b#64, 0xac92761ed39788b7#64, 0xe5f535992d77b91a#64, 0x5e72079f5b12eec6#64,
  0xec7753c0889bbc03#64, 0x57f061c6fefeebdf#64, 0x1e972241001eda72#64, 0xa5101047767b8dae#64,
  0x0000000000000000#64, 0x19abf8476286efad#64, 0xe6b745293487b654#64, 0xff1cbd6e560159f9#64,
  0xa05dacccd1e55af7#64, 0xb9f6548bb363b55a#64, 0x46eae9e5e562eca3#64, 0x5f4111a287e4030e#64,
  0xb84b2e5ea00bdf72#64, 0xa1e0d619c28d30df#64, 0x5efc6b77948c6926#64, 0x47579330f60a868b#64,
  0x1816829271ee8585#64, 0x01bd7ad513686a28#64, 0xfea1c7bb456933d1#64, 0xe70a3ffc27efdc7c#64,
  0x0000000000000000#64, 0xe140c4c3e9685529#64, 0xa1677e826d63972c#64, 0x4027ba41840bc205#64,
  0xb7bb4dba96d1b055#64, 0x56fb89797fb9e57c#64, 0x16dc3338fbb22779#64, 0xf79cf7fb12da7250#64,
  0xa57dbc91a477184e#64, 0x443d78524d1f4d67#64, 0x041ac213c9148f62#64, 0xe55a06d0207cda4b#64,
  0x12c6f12b32a6a81b#64, 0xf38635e8dbcefd32#64, 0xb3a18fa95fc53f37#64, 0x52e14b6ab6ad6a1e#64,
  0x0000000000000000#64, 0xf65627fd92f2ee19#64, 0x5653da05085f0fd4#64, 0xa005fdf89aade1cd#64,
  0xb0f4ec8a54da267e#64, 0x46a2cb77c628c867#64, 0xe6a7368f5c8529aa#64, 0x10f11172ce77c7b3#64,
  0xe9456e4a6400d965#64, 0x1f1349b7f6f2377c#64, 0xbf16b44f6c5fd6b1#64, 0x494093b2fead38a8#64,
  0x59b182c030daff1b#64, 0xafe7a53da2281102#64, 0x0fe258c53885f0cf#64, 0xf9b47f38aa771ed6#64,
  0x0000000000000000#64, 0xf1c2493f64d82fa6#64, 0xbc742c85a4163f88#64, 0x4db665bac0ce102e#64,
  0xa76993f07a0c934e#64, 0x56abdacf1ed4bce8#64, 0x1b1dbf75de1aacc6#64, 0xeadff64abac28360#64,
  0x0a2457f6a0c2a0f1#64, 0xfbe61ec9c41a8f57#64, 0xb6507b7304d49f79#64, 0x4792324c600cb0df#64,
  0xad4dc406dace33bf#64, 0x5c8f8d39be161c19#64, 0x1139e8837ed80c37#64, 0xe0fba1bc1a002391#64,
  0x0000000000000000#64, 0xa91c6b79afba701a#64, 0xdaf08329bf64efdc#64, 0x73ece85010de9fc6#64,
  0x5f435439f188e7a9#64, 0xf65f3f405e3297b3#64, 0x85b3d7104eec0875#64, 0x2cafbc69e156786f#64,
  0xc62c939204e23462#64, 0x6f30f8ebab584478#64, 0x1cdc10bbbb86dbbe#64, 0xb5c07bc2143caba4#64,
  0x996fc7abf56ad3cb#64, 0x3073acd25ad0a3d1#64, 0x439f44824a0e3c17#64, 0xea832ffbe5b44c0d#64]

/-- The words squared 12 times, looked up in the table for 12. -/
theorem frobeniusLookup_24 : ∀ i : Fin 64,
    frobenius64 (frobeniusBasisLit12.getD i 0#64) (fun j ↦ frobeniusLit12.getD j 0#64) =
      frobeniusBasisLit24.getD i 0#64 := by
  decide +kernel

/-- The 24 squarings of each basis word. -/
theorem frobeniusBasis_24 (i : Fin 64) :
    frobeniusBasis 24 i = frobeniusBasisLit24.getD i 0#64 :=
  frobeniusBasis_of_table (m := 12) (k := 12) (frobeniusBasis_12 i) frobeniusTable_12 (frobeniusLookup_24 i)

/-- The 256 words from the basis words, by `xor` alone. -/
theorem frobeniusEntryOf_24 : ∀ i : Fin 256,
    frobeniusEntryOf (fun j ↦ frobeniusBasisLit24.getD j 0#64) (i.val / 16) (i.val % 16) =
      frobeniusLit24.getD i 0#64 := by
  decide +kernel

/-- **`FROBENIUS[2]` holds these words.** -/
theorem frobeniusTable_24 (i : Fin 256) : frobeniusTable 24 i = frobeniusLit24.getD i 0#64 :=
  frobeniusTable_of_basis (fun j hj ↦ frobeniusBasis_24 ⟨j, hj⟩) (frobeniusEntryOf_24 i)

end

end ProverAsm.FieldE
