//! The signer pools: 8 pruned leanXMSS keys at leaf ranges near index boundaries, 4 leanSPHINCS keys, their
//! signatures made on demand and cached.

use crate::recipe::{SphincsSel, XmssSel, common::fixed_message};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_xmss::{LeanXmssExpandedSecretKey, LeanXmssPublicKey, LeanXmssSignature};
use std::collections::HashMap;
use std::sync::Mutex;

/// The first leaf index of each leanXMSS key's 16.
pub const XMSS_STARTS: [u32; 8] = [
    0,
    248,
    65_528,
    16_777_208,
    4_294_967_280,
    0xB2D0_5EF8,
    1_000,
    2_147_483_640,
];

pub const SPHINCS_KEYS: usize = 4;

pub type XmssSigner = (LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature);
pub type SphincsSigner = (LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature);

/// A cached leanXMSS signature: key, leaf, message.
type XmssKey = (u8, u8, [u8; 32]);

/// Above this many cached leanXMSS signatures (raw messages make the key space unbounded), the cache starts over.
const XMSS_CACHE: usize = 4096;

pub struct Signers {
    xmss: Vec<(LeanXmssExpandedSecretKey, LeanXmssPublicKey)>,
    sphincs: Vec<(lean_sphincs::SecretKey, LeanSphincsPublicKey)>,
    xmss_signatures: Mutex<HashMap<XmssKey, LeanXmssSignature>>,
    sphincs_signatures: Mutex<HashMap<(u8, u8), LeanSphincsSignature>>,
}

impl Default for Signers {
    fn default() -> Self {
        Self::new()
    }
}

impl Signers {
    pub fn new() -> Self {
        let xmss = (0..8u8)
            .map(|k| {
                let mut seed = [0; lean_xmss::SECRET_KEY_LEN];
                seed[..2].copy_from_slice(&[0x58, k]);
                let start = XMSS_STARTS[usize::from(k)];
                let sk = LeanXmssExpandedSecretKey::pruned(&seed, start..=start + 15).expect("a range of leaf indices");
                let pk = sk.public_key();
                (sk, pk)
            })
            .collect();
        let sphincs = (0..SPHINCS_KEYS as u8)
            .map(|k| {
                let mut sk = [0; lean_sphincs::SECRET_KEY_LEN];
                sk[..2].copy_from_slice(&[0x53, k]);
                (sk, lean_sphincs::key_gen(&sk))
            })
            .collect();
        Self {
            xmss,
            sphincs,
            xmss_signatures: Mutex::default(),
            sphincs_signatures: Mutex::default(),
        }
    }

    pub fn xmss(&self, sel: &XmssSel) -> XmssSigner {
        let (key, leaf, message) = (sel.key % 8, sel.leaf % 16, sel.msg.message());
        let (sk, pk) = &self.xmss[usize::from(key)];
        let mut cache = self.xmss_signatures.lock().unwrap();
        if cache.len() >= XMSS_CACHE {
            cache.clear();
        }
        let signature = cache
            .entry((key, leaf, message))
            .or_insert_with(|| lean_xmss::sign(sk, &message, XMSS_STARTS[usize::from(key)] + u32::from(leaf)));
        (*pk, message, signature.clone())
    }

    /// Every leanSPHINCS signature a recipe can ask for, so that a process forked after this has them all: one costs
    /// more than most proofs.
    pub fn presign_sphincs(&self) {
        for key in 0..SPHINCS_KEYS as u8 {
            for msg in 0..16 {
                self.sphincs(&SphincsSel { key, msg });
            }
        }
    }

    pub fn sphincs(&self, sel: &SphincsSel) -> SphincsSigner {
        let (key, m) = (sel.key % SPHINCS_KEYS as u8, sel.msg % 16);
        let (sk, pk) = &self.sphincs[usize::from(key)];
        let message = fixed_message(m);
        let mut cache = self.sphincs_signatures.lock().unwrap();
        let signature = cache
            .entry((key, m))
            .or_insert_with(|| lean_sphincs::sign(sk, &message));
        (*pk, message, signature.clone())
    }
}
