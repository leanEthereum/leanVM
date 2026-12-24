module

public import ProverX64V3Clmul.Ntt.Deep.Ctx
public import ProverAsm.Model.Ntt.Drivers.View
public import ProverAsm.Runtime.Sites.Commit.Ntt
public import ProverX64V3Clmul.Ntt.HandOver.Rows
public import ProverAsm.Runtime.Bytes

/-!
# `DeepPass::in_place`'s closure: the window's words and the tasks' rows

The window's words are `len = held · num_ntts`, task `i`'s the `chunk = num_ntts · 2^lt` from word
`i · chunk`; byte `b` of the window is task `b / 8 / chunk`'s.

- `rows_congr`: task `i`'s rows (`deepRows` of the window as the model's buffer) read only its bytes (the deep
  layers read a row's block of `2^lt` rows, `layers_congr`);
- `writeWin_get`: the non-deferred task's write (`writeWin` of `ownEff`) sets task `i`'s bytes to its layers'
  and keeps the window's other bytes, where the window is data memory.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.HandOver (byte_of_wordOf toBytes_ofLane_getElem?)

public section

/-- Word `(i · m + y) · N + l` of a run of blocks of `m` rows of `N` words is block `i`'s. -/
theorem idx_div {N m i y l : Nat} (hN : 0 < N) (hy : y < m) (hl : l < N) :
    ((i * m + y) * N + l) / (N * m) = i := by
  have hlt : y * N + l < N * m := by
    have : (y + 1) * N ≤ m * N := Nat.mul_le_mul_right _ hy
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm N m]
    omega
  rw [show (i * m + y) * N + l = (y * N + l) + N * m * i by ring,
    Nat.add_mul_div_left _ _ (by have := Nat.mul_pos hN (show 0 < m by omega); omega),
    Nat.div_eq_of_lt hlt, Nat.zero_add]

namespace DCtx

variable {x : DCtx}

section
variable [Host]

theorem Ok.firstRow_eq (hx : x.Ok) : x.firstRow = x.k0 * 2 ^ x.lt :=
  (Nat.div_mul_cancel hx.dvdFirst).symm

/-- A row of task `i`'s block: its index in the window's words. -/
theorem Ok.row_idx (hx : x.Ok) {i q : Nat} (hq : q / 2 ^ x.lt = x.k0 + i) :
    q - x.firstRow = i * 2 ^ x.lt + q % 2 ^ x.lt := by
  have h1 := Nat.div_add_mod q (2 ^ x.lt)
  rw [hx.firstRow_eq, hq] at *
  rw [Nat.mul_comm (2 ^ x.lt) (x.k0 + i), Nat.add_mul] at h1
  omega

/-- **Task `i`'s rows read only its bytes.** -/
theorem rows_congr (hx : x.Ok) {d d' : DataMem} {i : Nat}
    (h : ∀ b < 8 * x.chunk, d.get? (x.w + BitVec.ofNat 64 (8 * (i * x.chunk) + b)) =
      d'.get? (x.w + BitVec.ofNat 64 (8 * (i * x.chunk) + b))) : x.rows d i = x.rows d' i := by
  unfold rows deepRows
  refine List.map_congr_left fun y _ ↦ ?_
  refine layers_congr _ _ _ _ _ _ _ _ (by have := hx.dsLe; omega) fun q hq ↦ ?_
  -- `q` lies in task `i`'s block of `2^lt` rows
  have hq' : q / 2 ^ x.lt = x.k0 + i := by
    have hs : SameBlock (x.p.logD - x.p.deepStart + (x.lt - (x.p.logD - x.p.deepStart))) _ q := hq.mono
    rw [show x.p.logD - x.p.deepStart + (x.lt - (x.p.logD - x.p.deepStart)) = x.lt by
      have := hx.ltGe; omega] at hs
    unfold SameBlock at hs
    rw [hs, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (by
        have := List.mem_range.mp ‹_›; rwa [Nat.mul_comm] at this)), Nat.zero_add]
  have hr := hx.row_idx hq'
  have hm : q % 2 ^ x.lt < 2 ^ x.lt := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hl : y % x.p.numNtts < x.p.numNtts := Nat.mod_lt _ hx.nPos
  unfold winBuf winAddr Commit.off wordOf
  congr 3
  refine List.map_congr_left fun u hu ↦ ?_
  have hu' : u < 8 := List.mem_range.mp hu
  rw [NativeRustcX64.Sym.addr_add, hr]
  generalize q % 2 ^ x.lt = y' at hm
  generalize y % x.p.numNtts = l at hl
  have e : 8 * ((i * 2 ^ x.lt + y') * x.p.numNtts + l) + u =
      8 * (i * x.chunk) + (8 * (y' * x.p.numNtts + l) + u) := by
    unfold chunk; rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ x.lt) x.p.numNtts]; ring
  have hb : 8 * (y' * x.p.numNtts + l) + u < 8 * x.chunk := by
    have : (y' + 1) * x.p.numNtts ≤ 2 ^ x.lt * x.p.numNtts := Nat.mul_le_mul_right _ hm
    rw [Nat.succ_mul] at this
    unfold chunk; rw [Nat.mul_comm x.p.numNtts]; omega
  rw [e, h _ hb]

theorem Ok.win_nw (hx : x.Ok) : x.w.toNat + 8 * x.len ≤ 2 ^ 64 :=
  hx.nw x.win (List.mem_append_right _ (List.mem_singleton_self _))

omit [Host] in
/-- The window's byte `b` is word `b / 8`'s byte `b % 8`, of row `firstRow + b / 8 / N` and lane `b / 8 % N`. -/
theorem win_byte (b : Nat) :
    winAddr x.w x.p.numNtts x.firstRow (x.firstRow + b / 8 / x.p.numNtts) (b / 8 % x.p.numNtts) +
      BitVec.ofNat 64 (b % 8) = x.w + BitVec.ofNat 64 b := by
  unfold winAddr Commit.off
  rw [NativeRustcX64.Sym.addr_add, Nat.add_sub_cancel_left, Nat.div_add_mod', Nat.div_add_mod]

/-- Row `firstRow + b / 8 / N`'s task in the domain: the window's first task plus byte `b`'s task. -/
theorem Ok.win_task (hx : x.Ok) (b : Nat) :
    (x.firstRow + b / 8 / x.p.numNtts) / 2 ^ x.lt = x.k0 + b / 8 / x.chunk := by
  rw [hx.firstRow_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_div_eq_div_mul,
    Nat.add_comm]
  rfl

/-- **The non-deferred task's write**: task `i`'s bytes its layers' (`G`), the window's others kept, where the
window is data memory. -/
theorem Ok.writeWin_get (hx : x.Ok) {d : DataMem} (hmap : Mapped d x.w (8 * x.len)) (G : Buf → Buf) (i : Nat)
    {b : Nat} (hb : b < 8 * x.len) :
    (writeWin d x.w x.p.numNtts x.firstRow x.held
      (ownEff (deepOwn x.lt x.k0) G i (winBuf d x.w x.p.numNtts x.firstRow))).get? (x.w + BitVec.ofNat 64 b) =
      if b / 8 / x.chunk = i then
        some ((G (winBuf d x.w x.p.numNtts x.firstRow) (x.firstRow + b / 8 / x.p.numNtts)
          (b / 8 % x.p.numNtts)).toBytes.getD (b % 8) 0)
      else d.get? (x.w + BitVec.ofNat 64 b) := by
  have hnw := hx.win_nw
  have hb' : (x.w + BitVec.ofNat 64 b - x.w).toNat = b := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ (by unfold len at hnw; omega), hb', ite_eq_left (by unfold len at hb; exact hb)]
  unfold ownEff deepOwn
  rw [hx.win_task b, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  by_cases hi : b / 8 / x.chunk = i
  · rw [ite_eq_left (by rw [hi]), ite_eq_left hi]
  · rw [ite_eq_right (by intro h; exact hi (Option.some.inj h)), ite_eq_right hi]
    have hu : b % 8 < 8 := Nat.mod_lt _ (by decide)
    have hm : Mapped d (winAddr x.w x.p.numNtts x.firstRow (x.firstRow + b / 8 / x.p.numNtts)
        (b / 8 % x.p.numNtts)) 8 := fun u hu8 ↦ by
      have e : winAddr x.w x.p.numNtts x.firstRow (x.firstRow + b / 8 / x.p.numNtts) (b / 8 % x.p.numNtts) +
          BitVec.ofNat 64 u = x.w + BitVec.ofNat 64 (8 * (b / 8) + u) := by
        unfold winAddr Commit.off
        rw [NativeRustcX64.Sym.addr_add, Nat.add_sub_cancel_left, Nat.div_add_mod']
      rw [e]
      exact hmap _ (by omega)
    rw [← win_byte (x := x) b, byte_of_wordOf hm hu]
    unfold winBuf
    rw [List.getD_eq_getElem?_getD, toBytes_ofLane_getElem? _ hu, Option.getD_some]

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
