//! An AFL++ custom mutator (`AFL_CUSTOM_MUTATOR_LIBRARY`): decodes the input as the target's recipe, applies the
//! structure-aware operators of `leanvm_fuzz::mutate`, and encodes it back. AFL++'s own mutations run beside it.

use leanvm_fuzz::Target;
use leanvm_fuzz::codec::{self, Codec};
use leanvm_fuzz::mutate::{self, Ctx, Mutate, Streams};
use leanvm_fuzz::recipe::{AggRecipe, ChildRecipe, GuestRecipe, IsaRecipe};
use leanvm_fuzz::store::StoreEntry;
use leanvm_fuzz::targets::Recipe;
use rand::rngs::SmallRng;
use rand::{Rng, SeedableRng};
use std::ffi::{CString, c_char, c_uint, c_void};

struct MutatorState {
    target: Target,
    codec: Codec,
    rng: SmallRng,
    store: Vec<StoreEntry>,
    bases: Vec<Streams>,
    out: Vec<u8>,
    last: CString,
}

fn env_target() -> Target {
    let name = std::env::var("LEANVM_FUZZ_TARGET").unwrap_or_default();
    Target::parse(&name).unwrap_or_else(|| {
        leanvm_fuzz::fail_setup(&format!("LEANVM_FUZZ_TARGET=`{name}`: isa, aggregate, child or guest"))
    })
}

/// AFL++ calls it once, before the other entry points.
#[unsafe(no_mangle)]
pub extern "C" fn afl_custom_init(_afl: *mut c_void, seed: c_uint) -> *mut c_void {
    let target = env_target();
    let codec = codec::from_env(target);
    let (store, bases) = mutate::load(target);
    let state = MutatorState {
        target,
        codec,
        rng: SmallRng::seed_from_u64(u64::from(seed)),
        store,
        bases,
        out: Vec::new(),
        last: CString::default(),
    };
    Box::into_raw(Box::new(state)).cast()
}

/// Mutates `buf` as a recipe into `state.out`; `None` when it does not decode.
fn mutate_as<R: Recipe + Mutate>(state: &mut MutatorState, buf: &[u8], add: &[u8]) -> Option<()> {
    let mut recipe: R = codec::decode(state.codec, buf)?;
    let other: Option<R> = if add.is_empty() {
        None
    } else {
        codec::decode(state.codec, add)
    };
    let ctx = Ctx {
        store: &state.store,
        bases: std::mem::take(&mut state.bases),
    };
    let mut log = Vec::new();
    mutate::mutate(&mut recipe, other.as_ref(), &ctx, &mut state.rng, &mut log);
    state.bases = ctx.bases;
    recipe.clamp();
    state.out = codec::encode(state.codec, &recipe);
    state.last = CString::new(log.join(",")).unwrap_or_default();
    Some(())
}

/// # Safety
/// `data` is what `afl_custom_init` returned; `buf` holds `buf_size` bytes and `add_buf` `add_buf_size`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn afl_custom_fuzz(
    data: *mut c_void,
    buf: *mut u8,
    buf_size: usize,
    out_buf: *mut *mut u8,
    add_buf: *mut u8,
    add_buf_size: usize,
    max_size: usize,
) -> usize {
    // SAFETY: the caller's contract.
    let state = unsafe { &mut *data.cast::<MutatorState>() };
    let buf = if buf_size == 0 {
        &[][..]
    } else {
        unsafe { std::slice::from_raw_parts(buf, buf_size) }
    };
    let add = if add_buf.is_null() || add_buf_size == 0 {
        &[][..]
    } else {
        unsafe { std::slice::from_raw_parts(add_buf, add_buf_size) }
    };
    let decoded = match state.target {
        Target::Isa => mutate_as::<IsaRecipe>(state, buf, add),
        Target::Aggregate => mutate_as::<AggRecipe>(state, buf, add),
        Target::Child => mutate_as::<ChildRecipe>(state, buf, add),
        Target::Guest => mutate_as::<GuestRecipe>(state, buf, add),
    };
    if decoded.is_none() {
        // JSON that does not parse: one random byte flipped.
        state.out = buf.to_vec();
        if !state.out.is_empty() {
            let i = state.rng.random_range(0..state.out.len());
            state.out[i] ^= 1 << state.rng.random_range(0..8);
        }
        state.last = c"byte_flip".into();
    }
    if state.out.len() > max_size {
        state.out = buf.to_vec();
        state.out.truncate(max_size);
    }
    // SAFETY: the caller's contract; `out` lives until the next call.
    unsafe { *out_buf = state.out.as_mut_ptr() };
    state.out.len()
}

/// # Safety
/// `data` is what `afl_custom_init` returned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn afl_custom_describe(data: *mut c_void, _max_len: usize) -> *const c_char {
    // SAFETY: the caller's contract.
    let state = unsafe { &*data.cast::<MutatorState>() };
    state.last.as_ptr()
}

/// # Safety
/// `data` is what `afl_custom_init` returned; it is not used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn afl_custom_deinit(data: *mut c_void) {
    // SAFETY: the caller's contract.
    drop(unsafe { Box::from_raw(data.cast::<MutatorState>()) });
}
