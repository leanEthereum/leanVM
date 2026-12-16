//! The `aggregate` target's recipe: raw signatures, blobs and stored children, and which claims to publish.

use super::Clamp;
use super::common::{Exec, SphincsSel, XmssSel};
use serde::{Deserialize, Serialize};

/// Children per recipe: `aggregate` takes up to 16, but a node of 16 deep children takes minutes to prove, which a
/// campaign spends better on many smaller inputs.
pub const MAX_CHILDREN: usize = 4;

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct AggRecipe {
    pub exec: Exec,
    /// At most 8.
    pub xmss: Vec<XmssSel>,
    /// At most 3.
    pub sphincs: Vec<SphincsSel>,
    pub blobs: Option<Blobs>,
    /// Store indices, modulo the store's size; at most [`MAX_CHILDREN`].
    pub children: Vec<u16>,
    pub output: OutputSel,
}

/// `1 + count % 32` blobs, at most 4 unless `big`, their contents cycling through `patterns`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Blobs {
    pub count: u8,
    pub big: bool,
    /// 1 to 4.
    pub patterns: Vec<BlobPattern>,
}

impl Blobs {
    pub fn n(&self) -> usize {
        let n = 1 + usize::from(self.count % 32);
        if self.big { n } else { n.min(4) }
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq, Hash)]
pub enum BlobPattern {
    Zero,
    Ones,
    Counter,
    Seeded(u64),
    Sparse { seed: u64, nonzero: u8 },
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum OutputSel {
    All,
    /// Bit `j` of `keep_xmss` keeps position `j` of the covered leanXMSS claims, `keep_sphincs` likewise.
    Only {
        keep_xmss: u64,
        keep_sphincs: u64,
        da: DaSel,
        unsorted: bool,
    },
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum DaSel {
    None,
    Own,
    Child(u8),
    Wrong([u8; 32]),
}

impl Clamp for AggRecipe {
    fn clamp(&mut self) {
        self.xmss.truncate(8);
        self.sphincs.truncate(3);
        self.children.truncate(MAX_CHILDREN);
        if let Some(blobs) = &mut self.blobs {
            blobs.clamp();
        }
    }
}

impl Blobs {
    pub fn clamp(&mut self) {
        self.patterns.truncate(4);
        if self.patterns.is_empty() {
            self.patterns.push(BlobPattern::Zero);
        }
    }
}
