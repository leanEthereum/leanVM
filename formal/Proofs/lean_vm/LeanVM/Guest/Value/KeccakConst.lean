/-
  LeanVM.Guest.Value.KeccakConst

  The guest's baked constants that are Keccak-f[1600] or Keccak-256 of fixed inputs, checked by
  kernel evaluation.
-/

module

public import LeanVM.Core.Value.KeccakSponge
public import LeanVM.Guest.Batch.Def
import LeanVM.Core.Value.KeccakEval
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases

/-!
# Baked Keccak constants

The host bakes into the guest (`placeholder_map`, `crates/aggregation/src/placeholders.rs`)
constants that are permutations or hashes of fixed inputs. Each is an equation between closed
terms, checked here by `decide +kernel` through the evaluator of `KeccakEval` (`keccakF_eq_iff`,
`keccak256_eq_iff`): no compiled code is trusted.

* `keccakF_zero`: Keccak-f[1600] of the zero state, the `KECCAK` table's padding row
  (`Table.padding`, the guest's `COORD_PADDING`);
* `keccak256_batchLabel`: the batching transcript's label digest, whose two cells
  are `AGG_LABEL_0/1` (`crates/aggregation/src/placeholders.rs`).
-/

namespace LeanVM.Guest.Value.Keccak

open LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.KeccakEval

@[expose] public section

/-! ## Keccak-f of the zero state -/

/-- Keccak-f[1600] of the zero state. -/
def keccakFZero : KeccakState :=
  #v[17376452488221285863, 9571781953733019530, 15391093639620504046, 13624874521033984333,
    10027350355371872343, 18417369716475457492, 10448040663659726788, 10113917136857017974,
    12479658147685402012, 3500241080921619556, 16959053435453822517, 12224711289652453635,
    9342009439668884831, 4879704952849025062, 140226327413610143, 424854978622500449,
    7259519967065370866, 7004910057750291985, 13293599522548616907, 10105770293752443592,
    10668034807192757780, 1747952066141424100, 1654286879329379778, 8500057116360352059,
    16929593379567477321]

/-- **Keccak-f[1600] of the zero state**, the `KECCAK` table's padding row's output. -/
theorem keccakF_zero : keccakF1600 zeroState = keccakFZero := by
  rw [keccakF_eq_iff]; decide +kernel

/-! ## The batching seed (`AGG_SEED_*`) -/

/-- Keccak-256 of the batching label. -/
def batchLabelDigest : Digest256 :=
  #v[3225554803577962359, 10440387594429029835, 3141269080130101615, 2858618447650156248]

/-- The batching label's bytes. -/
theorem batchLabel_eq : Node.batchingLabel = [108, 101, 97, 110, 118, 109, 47, 114, 101, 99, 117, 114,
    115, 105, 111, 110, 45, 97, 103, 103, 114, 101, 103, 97, 116, 105, 111, 110, 47, 118, 49] := by
  rw [Node.batchingLabel, show "leanvm/recursion-aggregation/v1" = String.ofList ['l', 'e', 'a', 'n',
      'v', 'm', '/', 'r', 'e', 'c', 'u', 'r', 's', 'i', 'o', 'n', '-', 'a', 'g', 'g', 'r', 'e', 'g',
      'a', 't', 'i', 'o', 'n', '/', 'v', '1'] from rfl,
    String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  decide +kernel

theorem keccak256_batchLabel : keccak256 Node.batchingLabel = batchLabelDigest := by
  rw [batchLabel_eq, keccak256_eq_iff]; decide +kernel

/-- The seed input of two digests, lane by lane. -/
theorem seedInput_eq (iv pi : Digest256) :
    Compile.seedInput iv pi = #v[iv[0], iv[1], iv[2], iv[3], pi[0], pi[1], pi[2], pi[3],
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> simp [Compile.seedInput]

/-- The batching transcript's initial state. -/
def batchSeedValue : KeccakState :=
  #v[9731470080330201434, 13021276346064953969, 17641262088094796327, 15385747579934674281,
    16767942838229146784, 1929300249522848364, 2670637271811230429, 15973221218815429819,
    3410770349630169017, 12695776346224436678, 784848704834098333, 12002339076772184942,
    14464553134880188447, 12612206758652206804, 18205192014848753121, 1589440240854800282,
    1562680967124014521, 7666384441264927334, 11925545048015809408, 14528471851986820829,
    15194020773630548750, 6704907289165917069, 10885225211858021658, 10587785389206534793,
    159208925504336485]

end
end LeanVM.Guest.Value.Keccak
