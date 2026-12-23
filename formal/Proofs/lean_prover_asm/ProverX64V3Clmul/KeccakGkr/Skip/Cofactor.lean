module

public import ProverX64V3Clmul.KeccakGkr.Skip.CofactorExec
public import ProverX64V3Clmul.Pool.Basic

/-!
# `run_group`'s cofactor loop (x86-64)

`cof_loop`: from `.LBB236_114` (`b91`) with RAX `-512`, the machine reaches `b92` with RAX `0`,
the other general registers, the weights' words in YMM12 and YMM14 and every byte outside
`SkipBlock.cofactors` as they were, and `cofactors[c][k][q]` the model's
(`cofactor(e[1][q], w[0], e[3][q], w[1])`, `cofactor(e[3][q], w[2], e[0][q], w[3])`, `cofVal`), for
the group's values `e x q` and the row's weights `w x k` on the stack (`CofIn`).

One iteration (`cof_iter`) is the executor's run `cof` (`CofactorExec.lean`) in an environment of
three regions: the values `e[x][q]` from `eBase + 32 q`, the weights' stack words from `wBase`, and
the cofactors from `cBase + 32 q`. It writes chunk `q` of the cofactors (`Chunk`): the 32 bytes at
`512 (4 c + k) + 32 q`, for each cofactor `c` and word `k`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt wordOf)
open ProverX64V3Clmul.Pool (load_eq_wordOf exec_at_ro)

@[expose] public section

/-- `run_group`'s values `e`, from `RSP + 3744`: `e[x][q]` at `512 x + 32 q`. -/
def eBase (m : MachineData) : BitVec 64 := reg m .rsp + 3744#64

/-- The weights' stack words, from `RSP + 3360` (`wOff`). -/
def wBase (m : MachineData) : BitVec 64 := reg m .rsp + 3360#64

/-- `SkipBlock.cofactors`, at byte `21760` of the box at R15: word `k` of cofactor `c` at
`512 (4 c + k)`, its pack `q` at `32 q` in it. -/
def cBase (m : MachineData) : BitVec 64 := reg m .r15 + 21760#64

/-- The byte at offset `o` of the cofactors: byte `o % 8` of lane `o % 32 / 8` of word
`o / 512 % 4` of cofactor `o / 2048` at pack `o % 512 / 32`. -/
def cofByte (e : Nat → Nat → Ymm) (w : Nat → Nat → Ymm) (o : Nat) : UInt8 :=
  byteOf (cofVal (fun x ↦ e x (o % 512 / 32)) w (o / 2048) (o / 512 % 4)
    ⟨o % 32 / 8, by omega⟩) (o % 8)

/-- Offset `o` of the cofactors is in pack `q`'s chunk. -/
abbrev Chunk (q o : Nat) : Prop := o < 4096 ∧ o % 512 / 32 = q

/-- **The loop's inputs** in `m`: the values `e x q` (for `x ≠ 2`, `q < 16`) and the weights
`w x k` on the stack, words `0` and `2` of `w 0` in YMM12 and YMM14; the stack and the box
32-aligned; the cofactors, the values and the weights mapped and not wrapping around, the cofactors
apart from the other two. -/
structure CofIn [Kraken.Labels] (m : MachineData) (e : Nat → Nat → Ymm) (w : Nat → Nat → Ymm) :
    Prop where
  eAt : ∀ x < 4, x ≠ 2 → ∀ q < 16, ∀ j : Fin 4,
    WordAt m.dmem (eBase m + BitVec.ofNat 64 (512 * x + 32 * q + 8 * j)) 8 (e x q j).toNat
  wAt : ∀ x < 4, ∀ k < 3, (x, k) ≠ (0, 0) → (x, k) ≠ (0, 2) → ∀ j : Fin 4,
    WordAt m.dmem (wBase m + BitVec.ofNat 64 (wOff x k + 8 * j)) 8 (w x k j).toNat
  z12 : ∀ j : Fin 4, lane64 (m.zmms.get512 .mm12) j = w 0 0 j
  z14 : ∀ j : Fin 4, lane64 (m.zmms.get512 .mm14) j = w 0 2 j
  rsp : (reg m .rsp).toNat % 32 = 0
  r15 : (reg m .r15).toNat % 32 = 0
  eMap : Mapped m.dmem (eBase m) 2048
  wMap : Mapped m.dmem (wBase m) 320
  cMap : Mapped m.dmem (cBase m) 4096
  eNw : NoWrap (eBase m) 2048
  wNw : NoWrap (wBase m) 320
  cNw : NoWrap (cBase m) 4096
  ceAp : Apart (cBase m) 4096 (eBase m) 2048
  cwAp : Apart (cBase m) 4096 (wBase m) 320

/-- RAX at iteration `n`, `32 n - 512`. -/
def raxAt (n : Nat) : BitVec 64 := BitVec.ofNat 64 (32 * n) - 512#64

end

public section

/-- A 32-aligned base of a region meets the executor's `alignFact`. -/
theorem alignFact_ok [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) (ha : b.toNat % 32 = 0) :
    ((alignFact r 32).1.eval env).toNat < (alignFact r 32).2 := by
  have : env.base r = b := by simp [Env.base, hb]
  simp only [alignFact, Sym.eval, BinOp.apply, this]
  simp [ext, low, Width.bits]
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Bytes equal where it reads: a word kept. -/
theorem wordAt_congr {d d' : DataMem} {a : BitVec 64} {n v : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hw : WordAt d a n v) : WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [h i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2, wordOf, wordOf]
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

theorem mapped_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hm : Mapped d a n) : Mapped d' a n := fun i hi ↦ by rw [h i hi]; exact hm i hi

/-- A byte of a region apart from the cofactors is outside them. -/
theorem not_inC {c b : BitVec 64} {l j : Nat} (hc : NoWrap c 4096) (hb : NoWrap b l)
    (hap : Apart c 4096 b l) (hj : j < l) : ¬ (b + BitVec.ofNat 64 j - c).toNat < 4096 := by
  unfold NoWrap at hc hb
  unfold Apart at hap
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)]
  omega

theorem raxAt_succ (n : Nat) : BitVec.ofNat 64 32 + raxAt n = raxAt (n + 1) := by
  simp only [raxAt, show 32 * (n + 1) = 32 * n + 32 by ring, BitVec.ofNat_add]
  bv_omega

variable [Host] {k : Nat}

theorem b91_at (hp : Placed code k) : b91.IsInfixAt Host.prog (k + b91Offset) :=
  b91_in_code.trans hp.1 (by decide)

theorem label_114_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_114" = Host.addrOf (k + b91Offset) :=
  hp.label (j := b91Offset) (by decide +kernel)

omit [Host] in
/-- The cofactor loop's inputs in a later state: RSP, R15, YMM12, YMM14 and every byte outside
the cofactors as in `m`, the cofactors still mapped. -/
theorem CofIn.congr [Kraken.Labels] {m m' : MachineData} {e w : Nat → Nat → Ymm}
    (h : CofIn m e w) (hrsp : reg m' .rsp = reg m .rsp) (hr15 : reg m' .r15 = reg m .r15)
    (h12 : ∀ j : Fin 4, lane64 (m'.zmms.get512 .mm12) j = lane64 (m.zmms.get512 .mm12) j)
    (h14 : ∀ j : Fin 4, lane64 (m'.zmms.get512 .mm14) j = lane64 (m.zmms.get512 .mm14) j)
    (hout : ∀ a, ¬ (a - cBase m).toNat < 4096 → m'.dmem.get? a = m.dmem.get? a)
    (hmap : Mapped m'.dmem (cBase m) 4096) : CofIn m' e w := by
  have he : eBase m' = eBase m := by simp only [eBase, hrsp]
  have hw : wBase m' = wBase m := by simp only [wBase, hrsp]
  have hc : cBase m' = cBase m := by simp only [cBase, hr15]
  have hE : ∀ j < 2048, m'.dmem.get? (eBase m + BitVec.ofNat 64 j) =
      m.dmem.get? (eBase m + BitVec.ofNat 64 j) := fun j hj ↦
    hout _ (not_inC h.cNw h.eNw h.ceAp hj)
  have hW : ∀ j < 320, m'.dmem.get? (wBase m + BitVec.ofNat 64 j) =
      m.dmem.get? (wBase m + BitVec.ofNat 64 j) := fun j hj ↦
    hout _ (not_inC h.cNw h.wNw h.cwAp hj)
  refine ⟨fun x hx h2 q hq j ↦ ?_, fun x hx k hk h0 h2 j ↦ ?_,
    fun j ↦ (h12 j).trans (h.z12 j), fun j ↦ (h14 j).trans (h.z14 j), by rw [hrsp]; exact h.rsp,
    by rw [hr15]; exact h.r15, by rw [he]; exact mapped_congr hE h.eMap,
    by rw [hw]; exact mapped_congr hW h.wMap, by rw [hc]; exact hmap, by rw [he]; exact h.eNw,
    by rw [hw]; exact h.wNw, by rw [hc]; exact h.cNw, by rw [he, hc]; exact h.ceAp,
    by rw [hw, hc]; exact h.cwAp⟩
  · rw [he]
    refine wordAt_congr (fun i hi ↦ ?_) (h.eAt x hx h2 q hq j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hE _ (by have := j.isLt; omega)
  · rw [hw]
    refine wordAt_congr (fun i hi ↦ ?_) (h.wAt x hx k hk h0 h2 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hW _ ?_
    have := j.isLt
    have : wOff x k ≤ 288 := by unfold wOff; split <;> omega
    omega

/-- **One iteration of the cofactor loop**, at pack `n`. -/
theorem cof_iter (hp : Placed code k) {e w : Nat → Nat → Ymm} {n : Nat} (hn : n < 16)
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + b91Offset)) (hin : CofIn st.data e w)
    (hrax : reg st.data .rax = raxAt n) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if n + 1 = 16 then Host.addrOf (k + b92Offset) else Host.addrOf (k + b91Offset)) ∧
      reg st'.data .rax = raxAt (n + 1) ∧ (∀ r, r ≠ .rax → reg st'.data r = reg st.data r) ∧
      (∀ j : Fin 4, lane64 (st'.data.zmms.get512 .mm12) j = lane64 (st.data.zmms.get512 .mm12) j) ∧
      (∀ j : Fin 4, lane64 (st'.data.zmms.get512 .mm14) j = lane64 (st.data.zmms.get512 .mm14) j) ∧
      ∀ a, st'.data.dmem.get? a = if Chunk n (a - cBase st.data).toNat
        then some (cofByte e w (a - cBase st.data).toNat) else st.data.dmem.get? a) st := by
  set m := st.data with hmdef
  set b0 := eBase m + BitVec.ofNat 64 (32 * n) with hb0
  set b2 := cBase m + BitVec.ofNat 64 (32 * n) with hb2
  let env : Env := { Env.ofMachine m [(b0, 1568), (wBase m, 320), (b2, 3616)] with roRegions := [0, 1] }
  -- The regions: the values' and the weights' read-only, the cofactors' apart from both.
  have hmap0 : Mapped m.dmem b0 1568 := fun i hi ↦ by
    have := hin.eMap (32 * n + i) (by omega)
    rwa [hb0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmap2 : Mapped m.dmem b2 3616 := fun i hi ↦ by
    have := hin.cMap (32 * n + i) (by omega)
    rwa [hb2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have he0 : b0.toNat = (eBase m).toNat + 32 * n := by
    rw [hb0, toNat_add_ofNat _ _ (by have := hin.eNw; unfold NoWrap at this; omega)]
  have he2 : b2.toNat = (cBase m).toNat + 32 * n := by
    rw [hb2, toNat_add_ofNat _ _ (by have := hin.cNw; unfold NoWrap at this; omega)]
  have hnw0 : NoWrap b0 1568 := by have := hin.eNw; unfold NoWrap at this ⊢; omega
  have hnw2 : NoWrap b2 3616 := by have := hin.cNw; unfold NoWrap at this ⊢; omega
  have hap0 : Apart b2 3616 b0 1568 := by have := hin.ceAp; unfold Apart at this ⊢; omega
  have hap1 : Apart b2 3616 (wBase m) 320 := by have := hin.cwAp; unfold Apart at this ⊢; omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmap0, hnw0⟩, ⟨hin.wMap, hin.wNw⟩, ⟨hmap2, hnw2⟩, trivial⟩ ?_
    intro r r' b b' l l' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr2 : r = 2 := by simp only [env, List.mem_cons, List.not_mem_nil] at hr; omega
    subst hr2
    simp only [env, Env.ofMachine] at h1 h2
    obtain ⟨rfl, rfl⟩ := Option.some.inj h1 |> Prod.mk.inj
    interval_cases r'
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj; exact hap0
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj; exact hap1
    · exact absurd rfl hne
  -- The match at `.LBB236_114`: the aliases, the bases' alignment, YMM12 and YMM14 their atoms.
  have hrsp32 := hin.rsp
  have hr1532 := hin.r15
  have hal0 : b0.toNat % 32 = 0 := by
    rw [he0]; simp only [eBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hal1 : (wBase m).toNat % 32 = 0 := by
    simp only [wBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hal2 : b2.toNat % 32 = 0 := by
    rw [he2]; simp only [cBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hm0 : Match env (initRo [0, 1] [1568, 320, 3616] [] []
      [alignFact 0 32, alignFact 1 32, alignFact 2 32]
      [(stackIdxS, 0, -4256), (.reg .rsp, 1, -3360), (boxIdxS, 2, -22272)]) m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
      ⟨alignFact_ok (env := env) rfl hal0, alignFact_ok (env := env) rfl hal1,
        alignFact_ok (env := env) rfl hal2, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
    · show stackIdxS.eval env = b0 + BitVec.ofInt 64 (-4256)
      rw [stackIdxS, eval_mkAdd64, eval_mkBin]
      show reg m .rsp + BinOp.apply .mul .W64 (reg m .rax) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one, hrax, raxAt, hb0, eBase]
      bv_omega
    · show reg m .rsp = wBase m + BitVec.ofInt 64 (-3360)
      simp only [wBase]
      bv_omega
    · show boxIdxS.eval env = b2 + BitVec.ofInt 64 (-22272)
      rw [boxIdxS, eval_mkAdd64, eval_mkBin]
      show reg m .r15 + BinOp.apply .mul .W64 (reg m .rax) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one, hrax, raxAt, hb2, cBase]
      bv_omega
  have hm : Match env cofS m :=
    (hm0.withVReg .mm12 (vecOk_vreg .mm12)).withVReg .mm14 (vecOk_vreg .mm14)
  -- What the run reads: the values at pack `n` and the weights.
  have hld : ∀ (r : Nat) (b : BitVec 64) (l o : Nat) (x : BitVec 64),
      env.regions[r]? = some (b, l) → WordAt m.dmem (b + BitVec.ofNat 64 o) 8 x.toNat →
      env.load r o 8 = x := by
    intro r b l o x hb hw
    have hbase : env.base r = b := by simp [Env.base, hb]
    rw [load_eq_wordOf, hbase]
    rw [show env.mem0 = m.dmem from rfl, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ha : CofAtoms env (fun x ↦ e x n) w :=
    { ld := fun x hx h2 j ↦ hld 0 b0 1568 _ _ rfl (by
        have := hin.eAt x hx h2 n hn j
        rwa [hb0, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 32 * n + (512 * x + 8 * j) = 512 * x + 32 * n + 8 * j by omega])
      wld := fun x hx k hk h0 h2 j ↦ hld 1 (wBase m) 320 _ _ rfl (hin.wAt x hx k hk h0 h2 j)
      r12 := hin.z12
      r14 := hin.z14 }
  -- The run.
  obtain ⟨hx, hrx, hregs, hz12, hz14⟩ := cof_out
  refine exec_at_ro (b91_at hp) cof.run hwf (fun _ h ↦ by rw [hx] at h; cases h) hpc hm
    fun st' hm' hpc' ↦ .done _ ⟨?_, ?_, fun r hr ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun a ↦ ?_⟩
  -- Where it goes: back to `.LBB236_114` unless RAX reaches `0`.
  · rw [hx, Nat.add_assoc, b91_next] at hpc'
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] at hpc'
    have hr : env.regs .rax = raxAt n := hrax
    have hc : (32#64 + raxAt n == 0#64) = (n + 1 == 16) := by
      unfold raxAt; interval_cases n <;> decide
    simp only [low_W64, ext_W64, hr, hc, label_114_eq hp] at hpc'
    rw [hpc']
    by_cases h : n + 1 = 16
    · simp [h]
    · simp [h]; omega
  -- RAX `32` higher, the other registers kept.
  · rw [NativeRustcX64.reg, hm'.regs .rax _ hrx]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env.regs .rax = raxAt n from hrax]
    exact raxAt_succ n
  · exact hm'.regs r _ (hregs r (mem_allRegs r) hr)
  -- YMM12 and YMM14 kept.
  · rw [hm'.vregs .mm12 _ hz12 j (by show 64 * j.val < 512; omega)]
    simp only [atomsL, vlaneAt_mkLanes, show j.val < 8 by omega, ite_true]
    rfl
  · rw [hm'.vregs .mm14 _ hz14 j (by show 64 * j.val < 512; omega)]
    simp only [atomsL, vlaneAt_mkLanes, show j.val < 8 by omega, ite_true]
    rfl
  -- Memory: chunk `n` of the cofactors written, the rest kept.
  · have hcb : (cBase m).toNat + 4096 ≤ 2 ^ 64 := hin.cNw
    have ho : (a - cBase m).toNat = ((a - b2).toNat + 32 * n) % 2 ^ 64 := by
      rw [show a - cBase m = (a - b2) + BitVec.ofNat 64 (32 * n) by rw [hb2]; bv_omega,
        BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 32 * n < 2 ^ 64 by omega)]
    by_cases hi : (a - b2).toNat < 3616
    · -- In region 2, at offset `i`.
      set i := (a - b2).toNat with hidef
      have hai : a = b2 + BitVec.ofNat 64 i := by
        rw [hidef, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      have hoi : (a - cBase m).toNat = i + 32 * n := by rw [ho, Nat.mod_eq_of_lt (by omega)]
      rw [hoi, hai, hm'.mem 2 b2 3616 rfl i hi, memByte]
      by_cases hc : i % 512 < 32
      · -- Written: lane `i % 512 / 8` of word `i / 512 % 4` of cofactor `i / 2048`.
        have hch : Chunk n (i + 32 * n) := ⟨by omega, by omega⟩
        have hw := cof_writes (i / 2048) (by omega) (i / 512 % 4) (by omega) (i % 512) hc
        rw [show 512 * (4 * (i / 2048) + i / 512 % 4) + i % 512 = i by omega] at hw
        have hv := cofLane_eval ha (c := i / 2048) (n := i / 512 % 4) (by omega) (by omega)
          ⟨i % 512 / 8, by omega⟩
        rw [← cof_sym _ (by omega) _ (by omega) _ (by omega)] at hv
        rw [ite_eq_left hch]
        simp only [hw, hv, cofByte]
        have h1 : (i + 32 * n) % 512 / 32 = n := by omega
        have h2 : (i + 32 * n) / 2048 = i / 2048 := by omega
        have h3 : (i + 32 * n) / 512 % 4 = i / 512 % 4 := by omega
        have h4 : (i + 32 * n) % 8 = i % 512 % 8 := by omega
        have h5 : (⟨(i + 32 * n) % 32 / 8, by omega⟩ : Fin 4) = ⟨i % 512 / 8, by omega⟩ :=
          Fin.ext (by simp only; omega)
        simp only [h1, h2, h3, h4, h5]
      · -- Not written.
        have hnc : ¬ Chunk n (i + 32 * n) := fun h ↦ hc (by omega)
        rw [ite_eq_right hnc]
        cases hf : findWrite 2 i cof.out.mem with
        | none => rfl
        | some vt =>
          obtain ⟨wr, hwr, hr2, hoff, hlt⟩ := mem_of_findWrite hf
          obtain ⟨-, hn8, hmod, -⟩ := cof_written wr hwr
          omega
    · -- Outside region 2: kept.
      have hnc : ¬ Chunk n (a - cBase m).toNat := by
        rw [ho]; rintro ⟨h1, h2⟩; omega
      rw [ite_eq_right hnc]
      refine hm'.get?_mem0_ro hwf fun ⟨wr, hwr, b, sz, hb, h1, h2⟩ ↦ hi ?_
      obtain ⟨hr2, hn8, -, hend⟩ := cof_written wr hwr
      rw [hr2] at hb
      simp only [env, Env.ofMachine] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega

/-- **The cofactor loop**: from `.LBB236_114` with RAX `-512` to `b92` with RAX `0`, the other
general registers, YMM12 and YMM14 kept, the cofactors (`cofByte`) written, every other byte kept. -/
theorem cof_loop (hp : Placed code k) {e w : Nat → Nat → Ymm} (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b91Offset)) (hin : CofIn st.data e w)
    (hrax : reg st.data .rax = raxAt 0) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b92Offset) ∧
      reg st'.data .rax = raxAt 16 ∧ (∀ r, r ≠ .rax → reg st'.data r = reg st.data r) ∧
      (∀ j : Fin 4, lane64 (st'.data.zmms.get512 .mm12) j = lane64 (st.data.zmms.get512 .mm12) j) ∧
      (∀ j : Fin 4, lane64 (st'.data.zmms.get512 .mm14) j = lane64 (st.data.zmms.get512 .mm14) j) ∧
      ∀ a, st'.data.dmem.get? a = if (a - cBase st.data).toNat < 4096
        then some (cofByte e w (a - cBase st.data).toNat) else st.data.dmem.get? a) st := by
  set m0 := st.data with hm0
  -- After `n` iterations: packs below `n` written.
  let I : Nat → MachineState → Prop := fun t s ↦ ∃ n, t = 16 - n ∧ n < 16 ∧
    s.pc = Host.addrOf (k + b91Offset) ∧ reg s.data .rax = raxAt n ∧
    (∀ r, r ≠ .rax → reg s.data r = reg m0 r) ∧
    (∀ j : Fin 4, lane64 (s.data.zmms.get512 .mm12) j = lane64 (m0.zmms.get512 .mm12) j) ∧
    (∀ j : Fin 4, lane64 (s.data.zmms.get512 .mm14) j = lane64 (m0.zmms.get512 .mm14) j) ∧
    ∀ a, s.data.dmem.get? a = if (a - cBase m0).toNat < 4096 ∧ (a - cBase m0).toNat % 512 / 32 < n
      then some (cofByte e w (a - cBase m0).toNat) else m0.dmem.get? a
  refine loop I (fun t s ⟨n, ht, hn, hpc, hrax, hregs, h12, h14, hmem⟩ ↦ ?_)
    ⟨0, rfl, by omega, hpc, hrax, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun a ↦ by simp [hm0]⟩
  have hcB : cBase s.data = cBase m0 := by simp only [cBase, hregs .r15 (by decide)]
  have hin' : CofIn s.data e w := by
    refine hin.congr (hregs .rsp (by decide)) (hregs .r15 (by decide)) h12 h14
      (fun a ha ↦ by rw [hmem a, ite_eq_right (fun h ↦ ha h.1)]) fun i hi ↦ ?_
    rw [hmem]
    split
    · rfl
    · exact hin.cMap i hi
  refine (cof_iter hp hn s hpc hin' hrax).mono fun s' ⟨hpc', hrax', hregs', h12', h14', hmem'⟩ ↦ ?_
  have hcomb : ∀ a, s'.data.dmem.get? a = if (a - cBase m0).toNat < 4096 ∧
      (a - cBase m0).toNat % 512 / 32 < n + 1
      then some (cofByte e w (a - cBase m0).toNat) else m0.dmem.get? a := by
    intro a
    rw [hmem', hcB, hmem a]
    split_ifs <;> first | rfl | omega
  have hregs'' : ∀ r, r ≠ .rax → reg s'.data r = reg m0 r := fun r hr ↦
    (hregs' r hr).trans (hregs r hr)
  by_cases h16 : n + 1 = 16
  · refine .inl ⟨by rw [hpc', ite_eq_left h16], by rw [hrax', h16], hregs'',
      fun j ↦ (h12' j).trans (h12 j), fun j ↦ (h14' j).trans (h14 j), fun a ↦ ?_⟩
    rw [hcomb a]
    split_ifs <;> first | rfl | omega
  · exact .inr ⟨t - 1, by omega, n + 1, by omega, by omega, by rw [hpc', ite_eq_right h16],
      hrax', hregs'', fun j ↦ (h12' j).trans (h12 j), fun j ↦ (h14' j).trans (h14 j), hcomb⟩

end

end ProverX64V3Clmul.KeccakGkr.Skip
