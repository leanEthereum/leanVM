module

public import ProverX64V3Clmul.Ntt.Deep.Callees
public import ProverX64V3Clmul.Ntt.Deep.Budget
public import ProverX64V3Clmul.Ntt.Deep.DeferLines
public import ProverX64V3Clmul.Ntt.Transpose.ReserveSym
public import ProverX64V3Clmul.Ntt.Scratch.Regrow
public import ProverX64V3Clmul.Ntt.Transpose.Head

/-!
# `DeepPass::in_place`'s closure: `pcs`'s `do_reserve_and_handle` from the allocator

The deep closure's callees (`DeepCallees`) take `pcs`'s `do_reserve_and_handle` on `Vec<Line>` as a contract,
`ReserveSpecFor pcsReserveSym lineBytes lineBytes true rt Sc`. Its machine proof (`ReservePcs.reserve_pcs_spec`, through
`Transpose.reserve_spec` and `pcsReserveSym_eq`) gives it from the allocator's contracts (`posix_memalign`, `memcpy`,
`free`, each with `Salloc` bytes of stack) when the reserve's budget `Sres Salloc Rf` fits in `Sc`, with `Rf` its own
frames (`ReservePcs.Rf`, 128 bytes):

- `hres_of_alloc`: the contract at any `Sc` with `Salloc + Rf ≤ Sc`;
- `hres_deep`: at the instance's `deepSc S0 Ss`, under `deep_budget`'s `hres`;
- `DeepCallees.ofAlloc`: the callees' bundle with that component discharged.

The lines' regrow (`DeferGrow.c233_c240`) calls it with `len` lines (RSI), `need - len` more (RDX) and the capacity
`cap`, both below `need` (`P233`). `regrow_bounds` gives the caller bounds of `ReservePcs.reserve_pcs_alloc` (whose only
stop is an allocation failure, `handle_error` with RDI not zero) from `need ≤ 2^56`: `len + additional = need` fits in
64 bits, and the new capacity, at most `max (2 · (need - 1)) 4` lines of 64 bytes, plus the alignment fits in `2^63`.
`need ≤ 2^56` follows from `chunk ≤ 2^59` (`need_le_of_chunk`). `DCtx.Ok` bounds the chunk only by the window
(`8 · len ≤ 2^64`, so `chunk ≤ 2^61`); the plan bounds it far lower. The deep job's `log_task` is the plan's
(`Call.DpAt`: ghost `156` is `c.plan.logTask c.T`, `c.plan = Plan.new c.T N num_ntts start`), and it is at most
`18` (`logTask_new_le`): its `log_sub = log_d - deep_start` is at most the deep pass's
sub-block, `fit(L3_WORDS) ≤ 18` or `fit(L2_WORDS) ≤ 17`, and its other arm at most `max_g = fit(L2_WORDS) ≤ 17`.
With `TransformPre`'s `num_ntts ≤ 4096`, the chunk is at most `2^12 · 2^18 = 2^30` (`chunk_le_of_plan`), so
`need ≤ 2^56` (`DCtx.need_le_of_plan`) and the regrow's bounds hold (`regrow_bounds_deep`). The caller (the
transform's deep site, `DArgs.jobSpec`'s consumer) passes the plan, `lt = p.logTask T` and `num_ntts ≤ 4096`.

The transpose closure's regrow (`Transpose.c98_c379`, with `hs : len · 8 < chunk` and
`hcap : l.2 < needOf chunk`, which `c98_lane` passes from `c98_step`'s `kRes`) needs the same with
`needOf chunk = ⌈chunk / 8⌉`, `chunk = tile_rows · row_words` (`regrow_bounds_tile`). The plan says nothing there; the
tile is `transpose_lane_major`'s, at most `TILE_WORDS = 4096` words: `TCapture.Geometry`'s `chunk ≤ 4096` (produced
by `Call.TpCap.chunk_le`), inside the closure `Transpose.Ok.chunk_le` (`regrow_bounds_tlm`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverAsm.Runtime.X64.Reserve (newCap)

public section

/-- **`pcs`'s `do_reserve_and_handle` on `Vec<Line>` at a budget `Sc`**, from the allocator's contracts with
`Salloc` bytes each, its code and its `finish_grow`'s placed, when the reserve's budget fits in `Sc`. -/
theorem hres_of_alloc [Host] {k kf : Nat} (hp : Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {rt : Runtime} {Salloc Sc : Nat}
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hS : Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Sc) :
    ReserveSpecFor pcsReserveSym lineBytes lineBytes true rt Sc :=
  Transpose.reserve_spec hp hpf hpm hcpy hfree hS

/-- **The reserve's contract at the instance's `deepSc`**, under `deep_budget`'s `hres` with `Rf` the copy's frames. -/
theorem hres_deep [Host] {k kf : Nat} (hp : Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {rt : Runtime} {Salloc S0 Ss : Nat}
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hres : Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ deepSc S0 Ss) :
    ReserveSpecFor pcsReserveSym lineBytes lineBytes true rt (deepSc S0 Ss) :=
  hres_of_alloc hp hpf hpm hcpy hfree hres

/-- **The callees' bundle**, `DeepCallees.of` with the reserve's component from the allocator's contracts. -/
theorem DeepCallees.ofAlloc [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {Sc Sr Srg kr k kf Salloc : Nat}
    (hSc : Sc + 160 ≤ S) (hSr : Sr + 208 ≤ S) (hSrg : Srg + 56 ≤ Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hset : MemsetSpec Sc)
    (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr) (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt Srg)
    (hp : Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hS : Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Sc) (hrl : RunLayersSpecD Sr) :
    DeepCallees rt S tb :=
  DeepCallees.of hSc hSr hSrg htls hplt hset hpr hdk hcxa (hres_of_alloc hp hpf hpm hcpy hfree hS) hrl

/-- **The regrow's caller bounds** (`ReservePcs.reserve_pcs_alloc`'s `hB1`, `hB2`): with `len` lines, `need - len`
more and a capacity `cap`, both below `need ≤ 2^56`, the sum fits in 64 bits and the new capacity's 64-byte lines plus
the alignment fit in `2^63`. -/
theorem regrow_bounds {len cap need : Nat} (hl : len < need) (hc : cap < need) (hn : need ≤ 2 ^ 56) :
    len + (need - len) < 2 ^ 64 ∧ lineBytes * newCap len (need - len) cap lineBytes + lineBytes ≤ 2 ^ 63 := by
  have hs : len + (need - len) = need := by omega
  have h64 : 2 ^ 56 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h63 : 2 ^ 63 = 128 * 2 ^ 56 := by
    rw [show (128 : Nat) = 2 ^ 7 by decide, ← Nat.pow_add]
  have h4 : 4 ≤ 2 ^ 56 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide))
  -- the arithmetic over `N := 2^56`, no large literal under `omega`
  have hm : (if lineBytes = 1 then 8 else 4) = 4 := rfl
  rw [hs, h63]
  unfold newCap
  rw [hm]
  unfold lineBytes
  generalize 2 ^ 56 = N at hn h64 h4 ⊢
  generalize 2 ^ 64 = W at h64 ⊢
  exact ⟨by omega, by omega⟩

/-- `fit(words, num_ntts) < k` for `2 ≤ words < 2^k` (`num_ntts = 0` gives `words / 0 = 0`, so `fit = 1`). -/
theorem fit_lt {w n k : Nat} (hw : 2 ≤ w) (hk : w < 2 ^ k) : ProverAsm.Model.Ntt.fit w n < k := by
  unfold ProverAsm.Model.Ntt.fit
  have hd := Nat.div_le_self w n
  have h0 : max (w / n) 2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_max_right _ _))
  refine (Nat.log2_lt h0).mpr ?_
  generalize w / n = d at hd ⊢
  generalize 2 ^ k = P at hk ⊢
  omega

/-- **The plan's `log_task` is at most `18`**: `log_sub` at most the deep pass's sub-block
(`fit(L3_WORDS)` or `fit(L2_WORDS)`), the other arm at most `max_g = fit(L2_WORDS)`. -/
theorem logTask_new_le (T N n s : Nat) :
    (ProverAsm.Model.Ntt.Plan.new T N n s).logTask T ≤ 18 := by
  have hw3 : 2 ≤ ProverAsm.Model.Ntt.l3Words := by
    unfold ProverAsm.Model.Ntt.l3Words
    exact Nat.le_trans (show 2 ≤ 2 ^ 1 by decide) (Nat.pow_le_pow_right (by decide) (by decide))
  have hk3 : ProverAsm.Model.Ntt.l3Words < 2 ^ 19 := by
    unfold ProverAsm.Model.Ntt.l3Words
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hw2 : 2 ≤ ProverAsm.Model.Ntt.l2Words := by
    unfold ProverAsm.Model.Ntt.l2Words
    exact Nat.le_trans (show 2 ≤ 2 ^ 1 by decide) (Nat.pow_le_pow_right (by decide) (by decide))
  have hk2 : ProverAsm.Model.Ntt.l2Words < 2 ^ 18 := by
    unfold ProverAsm.Model.Ntt.l2Words
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have h3 : ProverAsm.Model.Ntt.fit ProverAsm.Model.Ntt.l3Words n < 19 := fit_lt hw3 hk3
  have h2 : ProverAsm.Model.Ntt.fit ProverAsm.Model.Ntt.l2Words n < 18 := fit_lt hw2 hk2
  unfold ProverAsm.Model.Ntt.Plan.logTask ProverAsm.Model.Ntt.Plan.logSub ProverAsm.Model.Ntt.Plan.new
    ProverAsm.Model.Ntt.deepStart
  dsimp only
  generalize ProverAsm.Model.Ntt.fit ProverAsm.Model.Ntt.l3Words n = a at h3 ⊢
  generalize ProverAsm.Model.Ntt.fit ProverAsm.Model.Ntt.l2Words n = b at h2 ⊢
  generalize ProverAsm.Model.Ntt.parLog T N = q
  split <;> omega

/-- **A deep task's words**, `num_ntts · 2^log_task` with the plan's `log_task`, are at most `2^30` for
`num_ntts ≤ 4096`. -/
theorem chunk_le_of_plan (T N n s : Nat) (h4096 : n ≤ 4096) :
    n * 2 ^ (ProverAsm.Model.Ntt.Plan.new T N n s).logTask T ≤ 2 ^ 30 := by
  have hp : 2 ^ (ProverAsm.Model.Ntt.Plan.new T N n s).logTask T ≤ 2 ^ 18 :=
    Nat.pow_le_pow_right (by decide) (logTask_new_le T N n s)
  have e : 2 ^ 30 = 4096 * 2 ^ 18 := by rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.pow_add]
  rw [e]
  exact Nat.mul_le_mul h4096 hp

/-- The lines a task needs are at most `2^56` when its chunk is at most `2^59` words. -/
theorem need_le_of_chunk (x : DCtx) (h : x.chunk ≤ 2 ^ 59) : x.need ≤ 2 ^ 56 := by
  have e : 2 ^ 59 = 8 * 2 ^ 56 := by rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]
  rw [e] at h
  unfold DCtx.need
  generalize 2 ^ 56 = N at h ⊢
  omega

/-- **The lines a deep task needs are at most `2^56`**, its `log_task` the plan's and `num_ntts ≤ 4096`
(the caller's facts: `Call.DpAt`'s ghost `156`, `TransformPre`'s `num_ntts ≤ 4096`). -/
theorem DCtx.need_le_of_plan (x : DCtx) {T N n s : Nat} (hp : x.p = ProverAsm.Model.Ntt.Plan.new T N n s)
    (hlt : x.lt = x.p.logTask T) (h4096 : n ≤ 4096) : x.need ≤ 2 ^ 56 := by
  refine need_le_of_chunk x ?_
  have hc : x.chunk ≤ 2 ^ 30 := by
    unfold DCtx.chunk
    rw [hlt, hp]
    exact chunk_le_of_plan T N n s h4096
  exact Nat.le_trans hc (Nat.pow_le_pow_right (by decide) (by decide))

/-- **The transpose regrow's caller bounds** (`c98_c379`: `len` lines and the capacity below `needOf chunk`), for a
tile of at most `2^59` words. -/
theorem regrow_bounds_tile {chunk len cap : Nat} (hl : len < ProverX64V3Clmul.Ntt.needOf chunk)
    (hc : cap < ProverX64V3Clmul.Ntt.needOf chunk) (hch : chunk ≤ 2 ^ 59) :
    len + (ProverX64V3Clmul.Ntt.needOf chunk - len) < 2 ^ 64 ∧
      lineBytes * newCap len (ProverX64V3Clmul.Ntt.needOf chunk - len) cap lineBytes + lineBytes ≤ 2 ^ 63 := by
  refine regrow_bounds hl hc ?_
  have e : 2 ^ 59 = 8 * 2 ^ 56 := by rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]
  rw [e] at hch
  unfold ProverX64V3Clmul.Ntt.needOf
  generalize 2 ^ 56 = N at hch ⊢
  omega

/-- **The transpose regrow's caller bounds** at `c98_c379`'s arguments: the old length `len` with `len · 8` below the
tile (`hs`), the capacity `l.2` below `needOf chunk` (`hcap`), the tile at most `4096` words (`Ok.chunk_le`). No
user yet: `c98_c379`'s reserve call (`Transpose/Grow.lean`, `hres σ1 (hdrOf l)`) takes `ReserveSpecFor` with the
stop set `AtStop`, which needs no caller bounds; it applies there once the allocation failure stops with RDI not
zero (`ReservePcs.reserve_pcs_alloc`'s `hB1`, `hB2`). -/
theorem regrow_bounds_tlm [Kraken.Labels] {x : Transpose.Ctx} (hx : Transpose.Ok x) {l : BitVec 64 × Nat}
    {len : Nat} (hs : len * 8 < x.c.chunk) (hcap : l.2 < ProverX64V3Clmul.Ntt.needOf x.c.chunk) :
    len + (ProverX64V3Clmul.Ntt.needOf x.c.chunk - len) < 2 ^ 64 ∧
      lineBytes * newCap len (ProverX64V3Clmul.Ntt.needOf x.c.chunk - len) l.2 lineBytes + lineBytes ≤
        2 ^ 63 := by
  have hl : len < ProverX64V3Clmul.Ntt.needOf x.c.chunk := by
    unfold ProverX64V3Clmul.Ntt.needOf
    omega
  have h59 : (4096 : Nat) ≤ 2 ^ 59 :=
    Nat.le_trans (show (4096 : Nat) ≤ 2 ^ 12 by decide) (Nat.pow_le_pow_right (by decide) (by decide))
  exact regrow_bounds_tile hl hcap (Nat.le_trans hx.chunk_le h59)

/-- **The deep regrow's caller bounds** (`c233_c240`: `len` lines and the capacity below `need`), from the plan. No
user yet, as `regrow_bounds_tlm`: `DeferGrow.c233_c240`'s `hres σ (hdrOf l)` takes `ReserveSpecFor` with `AtStop`;
it applies there once the allocation failure stops with RDI not zero, `hp`, `hlt`, `h4096` from the job's arguments
(`Call.dpArgs`: `Call.DpAt`'s ghost `156`, `TransformPre`'s `num_ntts ≤ 4096`). -/
theorem regrow_bounds_deep (x : DCtx) {T N n s len cap : Nat}
    (hp : x.p = ProverAsm.Model.Ntt.Plan.new T N n s) (hlt : x.lt = x.p.logTask T)
    (h4096 : n ≤ 4096) (hl : len < x.need) (hc : cap < x.need) :
    len + (x.need - len) < 2 ^ 64 ∧
      lineBytes * newCap len (x.need - len) cap lineBytes + lineBytes ≤ 2 ^ 63 :=
  regrow_bounds hl hc (x.need_le_of_plan hp hlt h4096)

end

end ProverX64V3Clmul.Ntt.Deep
