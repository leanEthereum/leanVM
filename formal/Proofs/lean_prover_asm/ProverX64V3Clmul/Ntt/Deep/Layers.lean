module

public import ProverX64V3Clmul.Ntt.Deep.Run
public import ProverAsm.Contract.Commit.Equiv
public import ProverAsm.Model.Ntt.Drivers.Deep

/-!
# `DeepPass::in_place`'s closure: a task's `run_layers` on the window

Task `t`'s words are the `chunk` from word `chunk · t` of the window (`taddr t`); `run_layers` reads them as
`taskKs d t` (`2^lt` rows of `num_ntts`), and its contract's rows (`runLayersAt` with `N = log_d`, `first =
deep_start`, `outer = log_d - lt`, `sub = k0 + t`) are the task's rows the sink is handed (`runLayersAt_task`:
`Equiv.runLayersSub_eq` and `Drivers.Deep.deep_block`), which the non-deferred task's write `W t` leaves in the
window (`ksAt_rows_W`).

`run_write`: the non-deferred `run_layers`' write keeps the claim (`RunE`), the effects now `W t (E t)`: the
window's write through `acc_write` (on the memory that is the call's on the task's words and the entry's
elsewhere), then the call's stack through `acc_stack`.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Contract.Commit.Equiv (runLayersSub_eq)
open ProverX64V3Clmul.Ntt.HandOver (Acc Safe acc_stack inRange_base inRange_add' byte_of_wordOf getElem?_flatMap_toBytes
  some_none)

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- Task `t`'s words' address. -/
def taddr (t : Nat) : BitVec 64 := x.w + BitVec.ofNat 64 (8 * (x.chunk * t))

/-- Task `t`'s words in `d`, as `run_layers` reads them: `2^lt` rows of `num_ntts`. -/
def taskKs (d : DataMem) (t : Nat) : List K :=
  handRows x.p.numNtts x.firstRow x.lt t (winBuf d x.w x.p.numNtts x.firstRow)

end DCtx

end

public section

namespace DCtx

variable {x : DCtx}

theorem length_taskKs (d : DataMem) (t : Nat) : (x.taskKs d t).length = 2 ^ x.lt * x.p.numNtts := by
  simp [taskKs, handRows]

theorem taskKs_getD {d : DataMem} {t y : Nat} (hy : y < 2 ^ x.lt * x.p.numNtts) :
    (x.taskKs d t).getD y 0 =
      winBuf d x.w x.p.numNtts x.firstRow (x.firstRow + t * 2 ^ x.lt + y / x.p.numNtts) (y % x.p.numNtts) := by
  simp [taskKs, handRows, List.getD_eq_getElem?_getD, hy]

theorem rows_getD {d : DataMem} {t y : Nat} (hy : y < 2 ^ x.lt * x.p.numNtts) :
    (x.rows d t).getD y 0 =
      layers (AdditiveNtt.standard x.p.logD).twiddle x.p.logD x.p.deepStart (x.p.logD - x.p.deepStart)
        (winBuf d x.w x.p.numNtts x.firstRow) ((x.k0 + t) * 2 ^ x.lt + y / x.p.numNtts) (y % x.p.numNtts) := by
  simp [rows, deepRows, List.getD_eq_getElem?_getD, hy]

/-- Row `r`, lane `l` of a block of rows of `N` words: word `r · N + l`. -/
theorem rowLane {N r l : Nat} (hl : l < N) : (r * N + l) / N = r ∧ (r * N + l) % N = l := by
  have hN : 0 < N := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hl, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

section
variable [Host] (hx : x.Ok)
include hx

/-- The task's first row in the domain, as the window's row. -/
theorem Ok.task_row (t i : Nat) : x.firstRow + t * 2 ^ x.lt + i = (x.k0 + t) * 2 ^ x.lt + i := by
  rw [hx.firstRow_eq, Nat.add_mul]

/-- A task of the claim's is a sub-block of the domain's: `k0 + t < 2^(log_d - lt)`. -/
theorem Ok.sub_lt {t : Nat} (htk : t < x.held / 2 ^ x.lt) : x.k0 + t < 2 ^ (x.p.logD - x.lt) := by
  have hpos := Nat.two_pow_pos x.lt
  have h1 : (t + 1) * 2 ^ x.lt ≤ x.held :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt htk)).trans (Nat.div_mul_le_self _ _)
  have h2 : x.k0 * 2 ^ x.lt = x.firstRow := hx.firstRow_eq.symm
  have hfr := hx.fr
  have h3 : (x.k0 + t + 1) * 2 ^ x.lt ≤ 2 ^ (x.p.logD - x.lt) * 2 ^ x.lt := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hx.ltLe, Nat.add_mul, Nat.add_mul, h2]
    rw [Nat.add_mul] at h1
    omega
  exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right h3 hpos)

/-- **`run_layers`' rows are the task's rows** the sink is handed: the deep layers on the window's buffer. -/
theorem Ok.runLayersAt_task {d : DataMem} {t r l : Nat} (htk : t < x.held / 2 ^ x.lt) (hr : r < 2 ^ x.lt)
    (hl : l < x.p.numNtts) :
    runLayersAt x.p.logD x.p.logD x.p.numNtts x.p.deepStart (x.p.logD - x.lt) (x.k0 + t) (x.taskKs d t) r l =
      (x.rows d t).getD (r * x.p.numNtts + l) 0 := by
  have hD : x.p.logD - (x.p.logD - x.lt) = x.lt := by have := hx.ltLe; omega
  have hge := hx.ltGe
  let G := winBuf d x.w x.p.numNtts x.firstRow
  let bufF : ProverAsm.Model.Ntt.Buf := fun i j ↦ G ((x.k0 + t) * 2 ^ x.lt + i) j
  have hrl := rowLane (r := r) hl
  have hy : r * x.p.numNtts + l < 2 ^ x.lt * x.p.numNtts := by
    have : (r + 1) * x.p.numNtts ≤ 2 ^ x.lt * x.p.numNtts := Nat.mul_le_mul_right _ hr
    rw [Nat.succ_mul] at this
    omega
  rw [← runLayersSub_eq x.p.logD x.p.logD x.p.numNtts x.p.deepStart (x.p.logD - x.lt) (x.k0 + t) hx.logD le_rfl
      (by omega) hx.dsLe (hx.sub_lt htk) bufF none (x.taskKs d t) (fun i hi j hj ↦ ?_) r (by rw [hD]; exact hr) l hl,
    deep_block x.p x.lt (by unfold Plan.logSub; exact hge) hx.ltLe hx.dsLe bufF none (x.k0 + t) G
      (fun _ _ _ ↦ rfl) r hr l, rows_getD hy, hrl.1, hrl.2]
  rw [hD] at hi
  have hrl' := rowLane (r := i) hj
  have hy' : i * x.p.numNtts + j < 2 ^ x.lt * x.p.numNtts := by
    have : (i + 1) * x.p.numNtts ≤ 2 ^ x.lt * x.p.numNtts := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    omega
  rw [taskKs_getD hy', hrl'.1, hrl'.2, hx.task_row]
  rfl

/-- The window's byte `8 · (chunk · t) + b` of task `t`'s, as its row and lane. -/
theorem Ok.task_word {t y u : Nat} (hu : u < 8) :
    (8 * (x.chunk * t) + (8 * y + u)) / 8 = x.chunk * t + y ∧ (8 * (x.chunk * t) + (8 * y + u)) % 8 = u ∧
      (x.chunk * t + y) / x.p.numNtts = t * 2 ^ x.lt + y / x.p.numNtts ∧
      (x.chunk * t + y) % x.p.numNtts = y % x.p.numNtts := by
  have hN := hx.nPos
  have e : 8 * (x.chunk * t) + (8 * y + u) = u + 8 * (x.chunk * t + y) := by ring
  refine ⟨by rw [e, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu, Nat.zero_add], by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu], ?_, ?_⟩
  · unfold chunk
    rw [show x.p.numNtts * 2 ^ x.lt * t + y = y + x.p.numNtts * (t * 2 ^ x.lt) by ring,
      Nat.add_mul_div_left _ _ hN, Nat.add_comm]
  · unfold chunk
    rw [show x.p.numNtts * 2 ^ x.lt * t + y = y + x.p.numNtts * (t * 2 ^ x.lt) by ring, Nat.add_mul_mod_self_left]

theorem Ok.taddr_toNat {t : Nat} (htk : t < x.held / 2 ^ x.lt) :
    (x.taddr t).toNat = x.w.toNat + 8 * (x.chunk * t) ∧ x.w.toNat + 8 * (x.chunk * t) + 8 * x.chunk ≤ 2 ^ 64 := by
  have hnw := hx.win_nw
  have hlt := hx.task_lt htk (b := 8 * x.chunk - 1)
  have hc : 0 < x.chunk := Nat.mul_pos hx.nPos (Nat.two_pow_pos _)
  have hle : 8 * (t * x.chunk) + 8 * x.chunk ≤ 8 * x.len := by have := hlt (by omega); omega
  rw [Nat.mul_comm t] at hle
  refine ⟨?_, by omega⟩
  unfold taddr
  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

/-- **Every task's words are at a nonzero address** when the window's are: the window does not wrap. -/
theorem Ok.taddr_ne (hw : x.w ≠ 0) {t : Nat} (htk : t < x.held / 2 ^ x.lt) : x.taddr t ≠ 0 := by
  obtain ⟨hta, -⟩ := hx.taddr_toNat htk
  have hw0 : 0 < x.w.toNat := by
    rcases Nat.eq_zero_or_pos x.w.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hw
    · exact h
  intro h0
  rw [h0] at hta
  simp at hta
  omega

/-- **Task `t`'s words in `d`**, where the window is the effects' `Em`. -/
theorem Ok.ksAt_task {d Em : DataMem} (hw : x.WinEq d Em) (hmap : Mapped Em x.w (8 * x.len)) {t : Nat}
    (htk : t < x.held / 2 ^ x.lt) : KsAt d (x.taddr t) (x.taskKs Em t) := by
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  have hlen := length_taskKs (x := x) Em t
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  refine ⟨by unfold NoWrap; rw [hta, hlen, hch]; exact hle, fun b hb ↦ ?_⟩
  have hb2 : b < 8 * x.chunk := by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen, hch] at hb; exact hb
  obtain ⟨y, u, hu, rfl⟩ : ∃ y u, u < 8 ∧ b = 8 * y + u :=
    ⟨b / 8, b % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod b 8).symm⟩
  have hy : y < 2 ^ x.lt * x.p.numNtts := by rw [hch]; omega
  have htl := hx.task_lt htk hb2
  rw [Nat.mul_comm t] at htl
  rw [← List.getElem?_eq_getElem, getElem?_flatMap_toBytes _ y u (by rw [hlen]; exact hy) hu, taskKs_getD hy]
  obtain ⟨e8, -, eN, eM⟩ := hx.task_word (t := t) (y := y) hu
  have hb' : 8 * (x.chunk * t + y) + u < 8 * x.len := by
    rw [show 8 * (x.chunk * t + y) + u = 8 * (x.chunk * t) + (8 * y + u) by ring]; exact htl
  unfold taddr
  rw [NativeRustcX64.Sym.addr_add, show 8 * (x.chunk * t) + (8 * y + u) = 8 * (x.chunk * t + y) + u by ring,
    hw _ hb', ← NativeRustcX64.Sym.addr_add]
  have ea : winAddr x.w x.p.numNtts x.firstRow (x.firstRow + t * 2 ^ x.lt + y / x.p.numNtts) (y % x.p.numNtts) =
      x.w + BitVec.ofNat 64 (8 * (x.chunk * t + y)) := by
    unfold winAddr Commit.off
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, ← eN, ← eM, Nat.div_add_mod']
  unfold winBuf
  rw [ea]
  exact byte_of_wordOf (fun v hv ↦ by rw [NativeRustcX64.Sym.addr_add]; exact hmap _ (by omega)) hu

/-- **The non-deferred task's write leaves its rows in task `t`'s words.** -/
theorem Ok.ksAt_rows_W (hdef : x.defer = false) {d : DataMem} (hmap : Mapped d x.w (8 * x.len)) {t : Nat}
    (htk : t < x.held / 2 ^ x.lt) : KsAt (x.W t d) (x.taddr t) (x.rows d t) := by
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  have hlen := length_rows (x := x) d t
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  refine ⟨by unfold NoWrap; rw [hta, hlen, hch]; exact hle, fun b hb ↦ ?_⟩
  have hb2 : b < 8 * x.chunk := by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen, hch] at hb; exact hb
  obtain ⟨y, u, hu, rfl⟩ : ∃ y u, u < 8 ∧ b = 8 * y + u :=
    ⟨b / 8, b % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod b 8).symm⟩
  have hy : y < 2 ^ x.lt * x.p.numNtts := by rw [hch]; omega
  have htl := hx.task_lt htk hb2
  rw [Nat.mul_comm t] at htl
  rw [← List.getElem?_eq_getElem, getElem?_flatMap_toBytes _ y u (by rw [hlen]; exact hy) hu, rows_getD hy]
  obtain ⟨e8, e8', eN, eM⟩ := hx.task_word (t := t) (y := y) hu
  have hb' : 8 * (x.chunk * t) + (8 * y + u) < 8 * x.len := htl
  have htb : (8 * (x.chunk * t) + (8 * y + u)) / 8 / x.chunk = t := by
    rw [Nat.mul_comm x.chunk t]; exact task_byte (by omega)
  rw [W_def]
  unfold taddr
  rw [NativeRustcX64.Sym.addr_add, ite_eq_right (by rw [hdef]; decide), hx.writeWin_get hmap _ t hb', ite_eq_left htb,
    e8, e8',
    eN, eM, ← Nat.add_assoc, hx.task_row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega), Option.getD_some]

/-- The window's byte `i` is task `t`'s exactly when its word is. -/
theorem Ok.taskB_iff {t i : Nat} (hi : i < 8 * x.len) : x.TaskB t (x.w + BitVec.ofNat 64 i) ↔ i / 8 / x.chunk = t := by
  have hnw := hx.win_nw
  rw [taskB_def]
  refine ⟨fun ⟨b, hb, hbt, eb⟩ ↦ ?_, fun h ↦ ⟨i, hi, h, rfl⟩⟩
  have := congrArg (fun q ↦ (q - x.w).toNat) eb
  simp only [BitVec.add_comm x.w, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  subst this
  exact hbt

/-- Task `t`'s bytes are its words' range. -/
theorem Ok.taskB_range {t : Nat} (htk : t < x.held / 2 ^ x.lt) {p : BitVec 64} (hp : x.TaskB t p) :
    InRange (x.taddr t) (8 * x.chunk) p := by
  obtain ⟨b, hb, hbt, rfl⟩ : ∃ b < 8 * x.len, b / 8 / x.chunk = t ∧ p = x.w + BitVec.ofNat 64 b := taskB_def.mp hp
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  have hc : 0 < x.chunk := Nat.mul_pos hx.nPos (Nat.two_pow_pos _)
  have h3 : b / 8 < t * x.chunk + x.chunk := by
    have := (Nat.div_lt_iff_lt_mul hc).mp (show b / 8 / x.chunk < t + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have h4 : t * x.chunk ≤ b / 8 := by rw [← hbt]; exact Nat.div_mul_le_self _ _
  have hnw := hx.win_nw
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hta, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega),
    Nat.mul_comm x.chunk t]
  omega

/-- A byte of task `t`'s range is a byte of the window. -/
theorem Ok.task_win {t : Nat} (htk : t < x.held / 2 ^ x.lt) {p : BitVec 64} (hp : InRange (x.taddr t) (8 * x.chunk) p) :
    InRange x.w (8 * x.len) p ∧ x.TaskB t p := by
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  obtain ⟨e, hi⟩ := inRange_base hp
  have hc : 0 < x.chunk := Nat.mul_pos hx.nPos (Nat.two_pow_pos _)
  have hlt := hx.task_lt htk (b := (p - x.taddr t).toNat) hi
  rw [Nat.mul_comm t] at hlt
  have ep : p = x.w + BitVec.ofNat 64 (8 * (x.chunk * t) + (p - x.taddr t).toNat) := by
    rw [← NativeRustcX64.Sym.addr_add]; exact e.symm
  refine ⟨?_, ?_⟩
  · rw [ep]; exact inRange_add' hlt
  · rw [ep, hx.taskB_iff hlt, Nat.mul_comm x.chunk t]
    exact task_byte hi

/-- No sink: `Same` (equality) survives a write of both sides. -/
theorem Ok.jsamew : x.j.SameWrite x.Jx x.H := by
  cases hs : x.sink with
  | some s => rw [j_some hs, jx_some hs]; exact (hx.ctx hs).2
  | none =>
    rw [j_none hs]
    intro R d e d' e' hde hd he hR _
    show d' = e'
    subst hde
    apply Std.ExtHashMap.ext_getElem?
    intro p
    show d'.get? p = e'.get? p
    by_cases hp : R p
    · exact hR p hp
    · rw [hd p hp, he p hp]

/-- **The non-deferred `run_layers`' write** keeps the claim, the effects now `W t (E t)`: the call wrote task
`t`'s words (to its rows) and its stack. -/
theorem Ok.run_write {t : Nat} {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat} {d1 d2 : MachineData}
    {Sr : Nat} (h : x.RunAt t G σ l d1) (hdef : x.defer = false) (htk : t < x.held / 2 ^ x.lt) (hR : x.ReadyE t)
    (hs : SameOutside d1.dmem d2.dmem fun p ↦ InRange (x.taddr t) (8 * x.chunk) p ∨ scratch d1 Sr p)
    (hstk : ∀ p, scratch d1 Sr p → scratch x.m0 x.S p) (hk : Kept d1.dmem d2.dmem)
    (hks : KsAt d2.dmem (x.taddr t) (x.rows (x.E t) t)) (hdf : d2.df = false) :
    x.RunE (x.W t (x.E t)) (fun p ↦ G p ∨ x.Stk p) σ l d2 := by
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  have hn : 8 * x.chunk ≤ 2 ^ 64 := by omega
  let a := x.taddr t
  let n := 8 * x.chunk
  have hmapE : Mapped (x.E t) x.w (8 * x.len) := hR.2.2.2.1
  have hlen : 8 * (x.rows (x.E t) t).length = n := by
    rw [length_rows]; unfold n chunk; rw [Nat.mul_comm (2 ^ x.lt)]
  -- the call's bytes of task `t`
  have hd2 : ∀ p, InRange a n p → d2.dmem.get? p = (x.W t (x.E t)).get? p := fun p hp ↦ by
    obtain ⟨e, hi⟩ := inRange_base hp
    have hi' : (p - a).toNat < (x.rows (x.E t) t |>.flatMap K.toBytes).length := by
      rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen]; exact hi
    rw [← e, hks.2 _ hi', (hx.ksAt_rows_W hdef hmapE htk).2 _ hi']
  have hmap2 : ∀ p, InRange a n p → (d2.dmem.get? p).isSome := fun p hp ↦ by
    obtain ⟨e, hi⟩ := inRange_base hp
    have hi' : (p - a).toNat < (x.rows (x.E t) t |>.flatMap K.toBytes).length := by
      rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen]; exact hi
    rw [← e, hks.2 _ hi']; rfl
  -- the memory that is the call's on task `t`'s words and `d1`'s elsewhere
  let mid := writeBytes d1.dmem a (fun i ↦ (d2.dmem.get? (a + BitVec.ofNat 64 i)).getD 0) n
  have hmid : ∀ p, mid.get? p = if (p - a).toNat < n then d2.dmem.get? p else d1.dmem.get? p := fun p ↦ by
    show (writeBytes d1.dmem a _ n).get? p = _
    rw [get?_writeBytes _ _ _ _ _ hn]
    by_cases hr : (p - a).toNat < n
    · rw [ite_eq_left hr, ite_eq_left hr, (inRange_base (n := n) hr).1]
      cases hm : d2.dmem.get? p with
      | none => have := hmap2 p hr; rw [hm] at this; cases this
      | some v => rfl
    · rw [ite_eq_right hr, ite_eq_right hr]
  have hs1 : SameOutside d1.dmem mid (InRange a n) := fun p hp ↦ by rw [hmid, ite_eq_right (show ¬ (p - a).toNat < n from hp)]
  have hk1 : Kept d1.dmem mid := fun p hp ↦ by
    rw [hmid]; split
    · exact hmap2 p ‹_›
    · exact hp
  have hs2 : SameOutside mid d2.dmem x.Stk := fun p hp ↦ by
    rw [hmid]; split
    · rfl
    · exact hs p fun hw ↦ hw.elim ‹_› fun hsc ↦ hp (.inl (hstk p hsc))
  have hk2 : Kept mid d2.dmem := fun p hp ↦ by
    rw [hmid] at hp; split at hp
    · exact hmap2 p ‹_›
    · exact hk p hp
  -- task `t`'s bytes: the window's, `Safe`, apart from the GOT
  have hwinB : ∀ p, InRange a n p → InRange x.w (8 * x.len) p ∧ x.TaskB t p := fun p hp ↦ hx.task_win htk hp
  have hsafe : ∀ p, InRange a n p → Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p := fun p hp ↦
    hx.jb_safe (win_mem (hwinB p hp).1)
  have hHm : x.H mid = x.H d1.dmem := (hx.heapReads d1.dmem mid fun p hp ↦ (hs1 p fun hr ↦ hp.elim (hsafe p hr).1
    fun ⟨b, hb, hin⟩ ↦ h.acc.safe_not_heap (hsafe p hr) b hb hin).symm).symm
  have hgot : ∀ p, InRange a n p → GotApart p 1 := fun p hp ↦
    (hx.offRt p (.inl (.inl (win_mem (hwinB p hp).1)))).2.1
  have hWs := hx.W_same hmapE t
  have acc1 := acc_write h.acc hx.jsamew hx.heapReads hn hsafe hgot hs1
    (fun p hp ↦ hWs.1 p fun hb ↦ hp (hx.taskB_range htk hb))
    (fun p hp ↦ by rw [hmid, ite_eq_left (show (p - a).toNat < n from hp)]; exact hd2 p hp)
    (fun p hp ↦ by rw [hmid, ite_eq_left (show (p - a).toNat < n from hp)]; exact hmap2 p hp)
    (fun p hp ⟨b, hb, hin⟩ ↦ by
      obtain ⟨e, hi⟩ := inRange_base (hwinB p hp).1
      exact hR.2.2.2.2 _ hi b hb (by rw [e]; exact hin)) hk1
  obtain ⟨acc2, hH2⟩ := acc_stack acc1 hx.heapReads (fun p hp ↦ hx.stk_safe hp) (fun p hp ↦ hx.stk_got hp) hs2 hk2
  refine ⟨acc2, h.scr.of_sameOutside hk hs fun i hi _ hw ↦ ?_, fun i hi ↦ ?_,
    (h.wr.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ ?_, hdf,
    fun b hb ↦ h.lineHeap b (by rw [← hHm, ← hH2]; exact hb),
    fun hl ↦ (h.lineOld hl).imp_right fun hb ↦ by rw [hH2, hHm]; exact hb⟩
  · rcases hw with hw | hw
    · exact (hx.offRt _ (.inl (.inl (win_mem (hwinB _ hw).1)))).2.2 0 hx.T_pos (.inl (inRange_add' hi))
    · exact (hx.offRt _ (.inr (hx.scratch_ret (hstk _ hw)))).2.2 0 hx.T_pos (.inl (inRange_add' hi))
  · by_cases hb : InRange a n (x.w + BitVec.ofNat 64 i)
    · exact hd2 _ hb
    · rw [hs _ fun hw ↦ hw.elim hb fun hsc ↦ hx.stackJ _ (hx.scratch_ret (hstk _ hsc)) (.inl (win_mem (inRange_add' hi))),
        h.win i hi]
      exact (hWs.1 _ fun htb ↦ hb (hx.taskB_range htk htb)).symm
  · rcases hw with hw | hw
    · exact .inr (.inl (hwinB p hw).1)
    · exact .inl (.inl (hstk p hw))

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
