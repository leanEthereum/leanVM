module

public import ProverX64V3Clmul.Ntt.Transform.ValGaHin
public import ProverX64V3Clmul.Ntt.HandOver.Inl

/-!
# The hand-over's job at its dispatch's head (`c1231`)

`Call.hoArgs`: `HandOverSpec`'s arguments for `transform`'s hand-over: the job's words in `transform`'s frame
(`hoEnvW`: the environment at region `0`'s `176`, the closure at `88`, the captures' word at `296`, the captures at
`328`, the view at `216`, `first_row` at `128`, `log_rows` at `152`), the window, `log_handover_rows` (`kL` when the
plan does not fuse rows), the sink.

- `Pre.win_dom`: when the plan does not fuse rows, the window is the domain, `2^log_d` rows.
- `Pre.ho_nums`: the job's numbers (`HoJobAt`'s `lr`, `dvdHeld`, `dvdFirst`, `fh`).
- `Call.ho_env`: at the head, the frame holds the job's environment, its captures, `first_row` and `log_rows` (the
  first four clauses of the job's invariant), from `c1231`'s words and `Call.HoAt`.
- `Call.ho_tasks`: the kit's task count at the head is the job's, `held / 2^lr` (`HoJobAt`'s `tasks`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

namespace Call
variable [Kraken.Labels] (c : Call)

/-- **The hand-over's job's arguments** (`HandOverSpec`'s), in `transform`'s frame at `tpB`. -/
def hoArgs : HandOver.HoArgs where
  rt := c.rt
  Ss := c.Ss
  T := c.T
  tbs := c.sc.tbs
  off := c.sc.off
  numNtts := c.a.numNtts
  firstRow := c.a.firstRow
  held := c.a.windowRows
  lr := c.plan.logHandoverRows c.T
  env := c.tpB + BitVec.ofNat 64 176
  e := c.tpB + BitVec.ofNat 64 88
  clp := c.tpB + BitVec.ofNat 64 296
  hs := c.tpB + BitVec.ofNat 64 328
  view := c.tpB + BitVec.ofNat 64 216
  w := c.a.w
  pf := c.tpB + BitVec.ofNat 64 128
  pl := c.tpB + BitVec.ofNat 64 152
  s := c.a.sink
  j := c.j
  J := c.J
  H := c.H

end Call

section
variable [Kraken.Labels] {c : Call}

/-- **Not fusing rows, the window is the domain**: `2^log_d` rows (a window of half the domain fuses rows). -/
theorem Pre.win_dom (h : Pre c) (hnf : c.plan.fusesRows = false) : c.a.windowRows = 2 ^ c.a.N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, hs1, hsN, -, hrows, -⟩ := h.pre
  rcases hrows with he | ⟨he, -⟩
  · exact he
  · have hlt : c.a.windowRows < 2 ^ c.a.N := by
      rw [he]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [h.fuses_of_half hlt] at hnf
    cases hnf

/-- **The hand-over's job's numbers**, the plan not fusing rows: `log_rows` at most `log_d`, `2^log_rows` dividing
the window's rows and its first row, the window's last row below `2^64`. -/
theorem Pre.ho_nums (h : Pre c) (hnf : c.plan.fusesRows = false) :
    c.hoArgs.lr ≤ c.a.N ∧ c.hoArgs.lr ≤ 63 ∧ 2 ^ c.hoArgs.lr ∣ c.hoArgs.held ∧
      2 ^ c.hoArgs.lr ∣ c.hoArgs.firstRow ∧ c.hoArgs.firstRow + c.hoArgs.held < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, hN63, -, hfm, hfl, -⟩ := h.pre
  have hw := h.win_dom hnf
  have hle : c.hoArgs.lr ≤ c.a.N := by
    show c.plan.logHandoverRows c.T ≤ c.a.N
    unfold ProverAsm.Model.Ntt.Plan.logHandoverRows
    show c.a.N - _ ≤ c.a.N
    omega
  have hd : 2 ^ c.hoArgs.lr ∣ 2 ^ c.a.N := Nat.pow_dvd_pow 2 hle
  refine ⟨hle, by omega, by show 2 ^ _ ∣ c.a.windowRows; rw [hw]; exact hd, ?_, ?_⟩
  · show 2 ^ _ ∣ c.a.firstRow
    rw [hw] at hfm
    exact Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hfm)
  · show c.a.firstRow + c.a.windowRows < 2 ^ 64
    have : 2 ^ c.a.N ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hN63
    omega

end

section
variable [Host] {c : Call}

/-- **The hand-over's job's frame words at the head**, `c1231`'s (`hoEnvW`): the environment, the closure, the
captures' word, the view of the window's words, the captures (the sink's words, the addresses of `first_row` and
`log_rows`), `first_row` and `log_rows`; in memory `d` that agrees with the head's on the frame. -/
theorem Call.ho_env {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st) (h17 : g 17 = c.tpB) (hho : c.HoAt g)
    {d : DataMem} (hag : ∀ q, InRange c.tpB 632 q → d.get? q = st.data.dmem.get? q) :
    ChunksEnvAt d c.hoArgs.env c.hoArgs.e c.hoArgs.clp c.hoArgs.hs c.hoArgs.view c.hoArgs.w
        (c.hoArgs.numNtts * 2 ^ c.hoArgs.lr) (c.hoArgs.held * c.hoArgs.numNtts) ∧
      WordsAt d c.hoArgs.hs [(0, c.hoArgs.s.data.toNat), (8, c.hoArgs.s.vtable.toNat), (16, c.hoArgs.pf.toNat),
        (24, c.hoArgs.pl.toNat)] ∧
      UsizeAt d c.hoArgs.pf c.hoArgs.firstRow ∧ BytesAt d c.hoArgs.pl [UInt8.ofNat c.hoArgs.lr] := by
  obtain ⟨w140, w141, w142, w143, w144, w145, w146, -, -⟩ := hho
  let E := c1231.envAt k g st.data
  have hb0 : E.base 0 = g 17 := Env.base_eq (n := fsz + 8) (by
    show (c1231.regions g)[0]? = _
    rw [Cut.regions_get]
    rfl)
  -- a frame word of `c1231` at region `0`'s `o`
  have hword : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ c1231.words → o + 8 ≤ 632 →
      WordAt d (c.tpB + BitVec.ofNat 64 o) 8 (v.eval E).toNat := fun hw ho ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, add_add_ofNat, hag _ (ProverAsm.Commit.X64.inRange_add _ (by omega)),
        ← h17]
      exact hA.m.known _ hw i hi
  have usz : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, (⟨0, o, 8, v⟩ : Write) ∈ c1231.words → o + 8 ≤ 632 →
      v.eval E = x → UsizeAt d (c.tpB + BitVec.ofNat 64 o) x.toNat := fun hw ho he ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt (he ▸ hword hw ho) (BitVec.isLt _)
  -- a pointer into the frame
  have hptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval E = c.tpB + BitVec.ofNat 64 o := fun o ↦ by
    show E.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [hb0, h17, BitVec.ofInt_natCast]
  have eo : ∀ a o : Nat, ProverAsm.Statement.Commit.off (c.tpB + BitVec.ofNat 64 a) o =
      c.tpB + BitVec.ofNat 64 (a + o) := fun a o ↦ add_add_ofNat _ _ _
  have u141 := usz (o := 224) (v := .var 141) (by decide) (by decide) rfl
  have u142 := usz (o := 232) (v := .var 142) (by decide) (by decide) rfl
  have u145 := usz (o := 128) (v := .var 145) (by decide) (by decide) rfl
  simp only [Sym.eval] at u141 u142 u145
  rw [show E.vars 141 = g 141 from rfl, w141, w146] at u141
  rw [show E.vars 142 = g 142 from rfl, w142] at u142
  rw [show E.vars 145 = g 145 from rfl, w145] at u145
  refine ⟨⟨usz (o := 176) (v := .ptr 0 88) (by decide) (by decide) (hptr 88),
      usz (o := 88) (v := .ptr 0 296) (by decide) (by decide) (hptr 296),
      by show UsizeAt d (ProverAsm.Statement.Commit.off (c.tpB + BitVec.ofNat 64 88) 8) _
         rw [eo]; exact usz (o := 96) (v := .ptr 0 216) (by decide) (by decide) (hptr 216),
      usz (o := 296) (v := .ptr 0 328) (by decide) (by decide) (hptr 328),
      usz (o := 216) (v := .var 140) (by decide) (by decide) w140,
      by show UsizeAt d (ProverAsm.Statement.Commit.off (c.tpB + BitVec.ofNat 64 216) 8) _
         rw [eo]; exact u141,
      by show UsizeAt d (ProverAsm.Statement.Commit.off (c.tpB + BitVec.ofNat 64 216) 16) _
         rw [eo]; exact u142⟩, ?_, u145, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · show UsizeAt d (ProverAsm.Statement.Commit.off (c.tpB + BitVec.ofNat 64 328) 0) _
      rw [eo]
      exact usz (o := 328) (v := .var 143) (by decide) (by decide) w143
    · show UsizeAt d (ProverAsm.Statement.Commit.off (c.tpB + BitVec.ofNat 64 328) 8) _
      rw [eo]
      exact usz (o := 336) (v := .var 144) (by decide) (by decide) w144
    · show UsizeAt d (ProverAsm.Statement.Commit.off (c.tpB + BitVec.ofNat 64 328) 16) _
      rw [eo]
      exact usz (o := 344) (v := .ptr 0 128) (by decide) (by decide) (hptr 128)
    · show UsizeAt d (ProverAsm.Statement.Commit.off (c.tpB + BitVec.ofNat 64 328) 24) _
      rw [eo]
      exact usz (o := 352) (v := .ptr 0 152) (by decide) (by decide) (hptr 152)
  · -- `log_rows`'s byte, at region `0`'s `152`
    intro i hi
    simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    have hk := hA.m.known (⟨0, 152, 8, .var 146⟩ : Write) (by decide) 0 (by decide)
    rw [show c.hoArgs.pl + BitVec.ofNat 64 0 = c.tpB + BitVec.ofNat 64 (152 + 0) from add_add_ofNat _ _ _,
      hag _ (ProverAsm.Commit.X64.inRange_add _ (by decide)), ← h17]
    refine hk.trans ?_
    simp only [List.getElem_singleton]
    congr 1
    show UInt8.ofNat ((g 146).toNat / 2 ^ (8 * 0)) = _
    rw [show 8 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one]
    exact congrArg UInt8.ofNat w146

/-- **The kit's task count at the hand-over's head** (R14, ghost `31`): the job's, the window's rows by
`2^log_rows`. -/
theorem Call.ho_tasks {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st) (hho : c.HoAt g) {kc : DispCtx}
    {n : Nat} (hcnt : hoK.nS.eval (hoK.headEnv kc st.data) = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    n = c.hoArgs.held / 2 ^ c.hoArgs.lr := by
  obtain ⟨-, -, -, -, -, -, w146, -, w31, -⟩ := hho
  have hr14 : st.data.regs.get64 .r14 = g 31 := hA.m.regs .r14 _ rfl
  have e : BitVec.ofNat 64 n = g 31 := hcnt.symm.trans hr14
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, w31, w146] at this
  exact this

end

end

end ProverX64V3Clmul.Ntt.Transform
