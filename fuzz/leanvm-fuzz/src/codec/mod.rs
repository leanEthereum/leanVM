//! The two encodings of a recipe: the compact decision stream (`bin`), where any bytes decode, and JSON.

pub mod bin;

use crate::Target;
use crate::recipe::Clamp;
use serde::Serialize;
use serde::de::DeserializeOwned;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Codec {
    Bin,
    Json,
}

impl Codec {
    pub fn parse(name: &str) -> Option<Codec> {
        match name {
            "bin" => Some(Codec::Bin),
            "json" => Some(Codec::Json),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Codec::Bin => "bin",
            Codec::Json => "json",
        }
    }
}

/// `LEANVM_FUZZ_CODEC`, else the target's codec in `campaign.toml`.
pub fn from_env(target: Target) -> Codec {
    let name = std::env::var("LEANVM_FUZZ_CODEC")
        .ok()
        .filter(|name| !name.is_empty())
        .unwrap_or_else(|| crate::config::codec(target));
    Codec::parse(&name).unwrap_or_else(|| crate::fail_setup(&format!("unknown codec `{name}`: bin or json")))
}

/// The recipe `bytes` encode, clamped; `None` only for JSON that does not parse.
pub fn decode<R: DeserializeOwned + Clamp>(codec: Codec, bytes: &[u8]) -> Option<R> {
    let mut recipe: R = match codec {
        Codec::Bin => R::deserialize(&mut bin::Deserializer::new(bytes)).ok()?,
        Codec::Json => serde_json::from_slice(bytes).ok()?,
    };
    recipe.clamp();
    Some(recipe)
}

/// The bytes of a clamped recipe.
pub fn encode<R: Serialize>(codec: Codec, recipe: &R) -> Vec<u8> {
    match codec {
        Codec::Bin => {
            let mut serializer = bin::Serializer::default();
            recipe
                .serialize(&mut serializer)
                .expect("recipes hold only what the decision stream encodes");
            serializer.out
        }
        Codec::Json => serde_json::to_vec(recipe).expect("recipes serialize to JSON"),
    }
}
