//! The `child` target's recipe: a stored child with its claims and proof bytes edited, beside siblings and raw
//! signatures.

use super::Clamp;
use super::common::{Exec, XmssSel};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct ChildRecipe {
    pub exec: Exec,
    /// The store index of the edited child, modulo the store's size.
    pub base: u16,
    /// At most 4.
    pub claim_edits: Vec<ClaimEdit>,
    /// At most 8.
    pub proof_edits: Vec<ProofEdit>,
    /// At most 3 store indices.
    pub siblings: Vec<u16>,
    /// At most 2.
    pub xmss: Vec<XmssSel>,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum ClaimEdit {
    DropXmss(u8),
    DropSphincs(u8),
    SwapXmss(u8, u8),
    DupXmss(u8),
    FlipMsgBit { which: u8, bit: u8 },
    SetDa(Option<[u8; 32]>),
}

/// A part of a child's bytes (`proofmap`): scalar regions count 16-byte scalars, the others bytes.
#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Region {
    Defer,
    Announced,
    Root,
    PreKeccak,
    Keccak,
    PostKeccak,
    Openings,
}

impl Region {
    pub const ALL: [Region; 7] = [
        Region::Defer,
        Region::Announced,
        Region::Root,
        Region::PreKeccak,
        Region::Keccak,
        Region::PostKeccak,
        Region::Openings,
    ];

    pub fn index(self) -> usize {
        self as usize
    }

    /// Whether the region counts scalars rather than bytes.
    pub fn is_scalars(self) -> bool {
        !matches!(self, Region::Defer | Region::Openings)
    }
}

/// A scalar, written little-endian. `Pow2*(k)` take `k % 64`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum ScalarVal {
    Zero,
    One,
    Small(u16),
    Pow2(u8),
    Pow2Minus1(u8),
    Pow2Plus1(u8),
    Full(u128),
}

impl ScalarVal {
    pub fn value(&self) -> u128 {
        let pow = |k: u8| 1u128 << (k % 64);
        match self {
            ScalarVal::Zero => 0,
            ScalarVal::One => 1,
            ScalarVal::Small(v) => u128::from(*v),
            ScalarVal::Pow2(k) => pow(*k),
            ScalarVal::Pow2Minus1(k) => pow(*k) - 1,
            ScalarVal::Pow2Plus1(k) => pow(*k) + 1,
            ScalarVal::Full(v) => *v,
        }
    }
}

/// An announced size: scalar 0, `1 + t % 6`, or 7.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum AnnouncedField {
    LogMemory,
    Rows(u8),
    Rate,
}

impl AnnouncedField {
    pub fn scalar(&self) -> usize {
        match self {
            AnnouncedField::LogMemory => 0,
            AnnouncedField::Rows(t) => 1 + usize::from(t % 6),
            AnnouncedField::Rate => 7,
        }
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum ProofEdit {
    FlipBit {
        region: Region,
        at: u32,
        bit: u8,
    },
    SetScalar {
        region: Region,
        at: u32,
        value: ScalarVal,
    },
    SwapScalars {
        region: Region,
        a: u32,
        b: u32,
    },
    ZeroRun {
        region: Region,
        at: u32,
        len: u16,
    },
    /// An absolute offset into the child's bytes, modulo their length.
    Truncate {
        at: u32,
    },
    /// At most 64 bytes.
    Append {
        bytes: Vec<u8>,
    },
    /// An announced size and `pad` scalars inserted (removed if negative) at the end of the scalars.
    Resize {
        field: AnnouncedField,
        value: ScalarVal,
        pad: i32,
    },
    /// An absolute offset, at most 16 bytes.
    Raw {
        at: u32,
        bytes: Vec<u8>,
    },
}

impl Clamp for ChildRecipe {
    fn clamp(&mut self) {
        self.claim_edits.truncate(4);
        self.proof_edits.truncate(8);
        self.siblings.truncate(3);
        self.xmss.truncate(2);
        for edit in &mut self.proof_edits {
            match edit {
                ProofEdit::Append { bytes } => bytes.truncate(64),
                ProofEdit::Raw { bytes, .. } => bytes.truncate(16),
                _ => {}
            }
        }
    }
}
