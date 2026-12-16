//! The decision stream decodes any bytes, and both codecs round-trip every seed recipe.

use leanvm_fuzz::codec::{Codec, decode, encode};
use leanvm_fuzz::recipe::*;
use leanvm_fuzz::seeds::{aggregate_seeds, isa_seeds};
use rand::rngs::SmallRng;
use rand::{Rng, SeedableRng};
use serde::Serialize;
use serde::de::DeserializeOwned;
use std::fmt::Debug;

fn decodes_any<R: DeserializeOwned + Serialize + Clamp + Debug + PartialEq>() {
    let mut rng = SmallRng::seed_from_u64(1);
    for _ in 0..10_000 {
        let len = rng.random_range(0..4096);
        let bytes: Vec<u8> = (0..len).map(|_| rng.random()).collect();
        let recipe: R = decode(Codec::Bin, &bytes).expect("any bytes decode");
        // The re-encoding of a decoded recipe is a fixed point.
        let again: R = decode(Codec::Bin, &encode(Codec::Bin, &recipe)).unwrap();
        assert_eq!(again, recipe);
    }
}

#[test]
fn any_bytes_decode_to_every_recipe() {
    decodes_any::<IsaRecipe>();
    decodes_any::<AggRecipe>();
    decodes_any::<ChildRecipe>();
    decodes_any::<GuestRecipe>();
}

fn round_trips<R: DeserializeOwned + Serialize + Clamp + Debug + PartialEq>(seeds: Vec<R>) {
    for mut seed in seeds {
        seed.clamp();
        for codec in [Codec::Bin, Codec::Json] {
            assert_eq!(
                decode::<R>(codec, &encode(codec, &seed)).as_ref(),
                Some(&seed),
                "{codec:?}"
            );
        }
    }
}

#[test]
fn seeds_round_trip_in_both_codecs() {
    round_trips(isa_seeds());
    round_trips(aggregate_seeds());
    let child = ChildRecipe {
        exec: Exec { prover: 3, rate: 2 },
        base: 7,
        claim_edits: vec![
            ClaimEdit::FlipMsgBit { which: 1, bit: 200 },
            ClaimEdit::SetDa(Some([9; 32])),
        ],
        proof_edits: vec![
            ProofEdit::Resize {
                field: AnnouncedField::Rows(5),
                value: ScalarVal::Pow2Plus1(4),
                pad: -3,
            },
            ProofEdit::Raw {
                at: 99,
                bytes: vec![1, 2],
            },
        ],
        siblings: vec![1, 20],
        xmss: vec![XmssSel {
            key: 2,
            leaf: 15,
            msg: MsgSel::Raw([3; 32]),
        }],
    };
    round_trips(vec![child]);
    round_trips(vec![GuestRecipe {
        exec: Exec { prover: 0, rate: 0 },
        base: 5,
        edits: leanvm_fuzz::seeds::every_witness_edit(Value::Full(u128::MAX)),
    }]);
}
