module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Exec
public import ProverX64V3Clmul.Mle.FillDbl.LevelStep
public import ProverX64V3Clmul.Mle.EqTabSer.Facts
public import ProverX64V3Clmul.Calib.Run
public import ProverAsm.Contract.Commit.MleEvalPar

/-!
# `mle_eval`'s entry (x86-64)

The entry's walk (`wEntry`, region 0 the frame's `168` bytes from `fb m0`, `160` below the entry's
RSP, to the entry's return address): the six pushes and `subq $104`, the length's spill, then

- `|table| ≠ 2^|point|`: the assert's panic, a stop (`wP287`);
- `|point| = 0`: to `L43` (56);
- `|point| ∈ {1, 2}`: to `L33` (165); the capacity check before it (`|table| ≥ 2^64 / 24`, to
  `capacity_overflow`) never fails, the table holding at most four words;
- `|point| ≥ 3`: to `L11` (25).

`head` takes the machine from the entry to a stop or to one of the three (`AtHead`), RSP the
frame's base plus `8`, the callee-saved registers pushed, `|point|` in RBX, the table in R12, its
length in R15.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Field.MultilinearMleEval
open ProverX64V3Clmul.Mle.FoldLadder (pushedAt)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_sub_of Mapped.sub)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- The frame's base: `160` below the entry's RSP. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 160

/-- **Past the entry's checks**, at directive `i`: RSP the frame's base plus `8`; `|point|` in RBX,
the table in R12, its length in R15; RCX, RDI, RBP, R13, R14 the entry's; the pushes at
`fb + 112 + 8 j`; memory the entry's but the frame below RSP; and `|table| = 2^|point|`. -/
structure AtHead [Host] (k : Nat) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : reg st.data .rsp = fb m0 + 8#64
  rbx : reg st.data .rbx = reg m0 .r8
  r12 : reg st.data .r12 = reg m0 .rsi
  r15 : reg st.data .r15 = reg m0 .rdx
  regs : ∀ r ∈ [Reg64.rcx, .rdi, .rbp, .r13, .r14], reg st.data r = reg m0 r
  df : st.data.df = m0.df
  push : ∀ j < 6, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat
  same : SameOutside m0.dmem st.data.dmem (InRange (fb m0) 160)
  kept : Kept m0.dmem st.data.dmem
  len : (reg m0 .rdx).toNat = 2 ^ (reg m0 .r8).toNat

end

public section

/-- `1 << n` for `n < 64`. -/
theorem shl_one_toNat {x : BitVec 64} (hx : x.toNat < 64) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) x).toNat = 2 ^ x.toNat := by
  have h : ∀ n < 64, (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n)).toNat = 2 ^ n := by
    decide +kernel
  have hx' : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hx', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h _ hx

end

public section

variable [Host] {k : Nat}

/-- **A walk to a call of a stop entry** ends at the stop. -/
theorem stop_of_walk (hp : Placed code k) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩])
    (hl : l ∈ stopEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8)
    (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop}
    (hR : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env stopS st.data :=
    match_ofMachine (m := st.data) (regions := [(reg st.data .rsp - 8#64, 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + j)).toBitVec) (sregions := [8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel], trivial⟩
      trivial trivial trivial
  exact walk_then hp hw hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
    ⟨fun st' h ↦ .done _ (hR _ (h.2.2.call_stop fun st hpc ↦ ⟨l, hl, hpc⟩)), trivial⟩

/-- **A stop from a state of the frame**: RSP `fb + 8`, the walk from `i` a call of a stop entry. -/
theorem stop_at_frame (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 160) {i j : Nat}
    {l : Label} {S' : SState} (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩])
    (hl : l ∈ stopEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hrsp : reg st.data .rsp = fb m0 + 8#64) (hk : Mapped st.data.dmem (fb m0) 168) {R : MachineState → Prop}
    (hR : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  have hfnw := ProverX64V3Clmul.Calib.frame_noWrap hst
  refine stop_of_walk hp hw hl hpc ?_ ?_ hR <;> rw [hrsp, BitVec.add_sub_cancel]
  · exact fun t ht ↦ hk t (by omega)
  · exact ProverX64V3Clmul.Mle.FillDbl.noWrap_mono hfnw (by omega)

/-- **`mle_eval`'s entry**: a stop, or past the checks at `L43` (`|point| = 0`), `L33`
(`|point| ∈ {1, 2}`) or `L11` (`|point| ≥ 3`). -/
theorem head (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 160)
    (hal : (rspOf m0).toNat % 16 = 8) (h63 : (reg m0 .r8).toNat ≤ 63) {R : MachineState → Prop}
    (hR : ∀ st, AtStop st → R st)
    (cA : ∀ st, AtHead k m0 56 st → (reg m0 .r8).toNat = 0 → Eventually (step1 Host.exe) R st)
    (cB : ∀ st, AtHead k m0 165 st → 1 ≤ (reg m0 .r8).toNat → (reg m0 .r8).toNat ≤ 2 →
      Eventually (step1 Host.exe) R st)
    (cC : ∀ st, AtHead k m0 25 st → 3 ≤ (reg m0 .r8).toNat → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R
      ⟨m0, Kraken.label! ProverAsm.Contract.Commit.MleEvalPar.mleEvalLabel⟩ := by
  rw [show ProverAsm.Contract.Commit.MleEvalPar.mleEvalLabel = entryLabel from rfl, hp.label entry_at,
    show entryOffset = 0 from rfl]
  have hR8 := hst.2.1
  have hS0 := hst.1
  have hfnw : NoWrap (fb m0) 168 := ProverX64V3Clmul.Calib.frame_noWrap hst
  have hfnw' : (fb m0).toNat + 168 ≤ 2 ^ 64 := hfnw
  have hfbN : (fb m0).toNat = (rspOf m0).toNat - 160 := toNat_sub_of hS0
  have hfmap : Mapped m0.dmem (fb m0) 168 := hst.2.2
  let env : Env := Env.ofMachine m0 [(fb m0, 168)] (fun _ ↦ 0) (Host.addrOf (k + 25)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hfmap, hfnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm0 : Match env entryS m0 :=
    match_ofMachine (m := m0) (regions := [(fb m0, 168)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 25)).toBitVec)
      (sregions := [168]) (known := [(.rsp, .ptr 0 160)]) (labels := [])
      (bounds := [alignFactAt 0 56 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg m0 .rsp = rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofInt 64 160
        rw [show BitVec.ofInt 64 160 = BitVec.ofNat 64 160 from rfl, BitVec.sub_add_cancel]
        rfl, trivial⟩ trivial ⟨by
        simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          ProverX64V3Clmul.Mle.EqTabSer.toNat_add (by omega), hfbN]
        omega, trivial⟩ trivial
  have hlt : (reg m0 .r8).toNat < 64 := by omega
  have hshl := shl_one_toNat hlt
  have hc0 : ∀ (b : Bool), (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .shl .W64 (.lit 1) (.reg .r8)))).eval env = b →
      (b = false ↔ (reg m0 .rdx).toNat = 2 ^ (reg m0 .r8).toNat) := by
    intro b hb
    rw [← hb]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq]
    show reg m0 .rdx = BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m0 .r8) ↔ _
    rw [← hshl]
    exact ⟨fun h ↦ by rw [h], fun h ↦ BitVec.eq_of_toNat_eq h⟩
  have hr8 : ∀ n < 64, ((reg m0 .r8).toNat = n ↔ reg m0 .r8 = BitVec.ofNat 64 n) := fun n hn ↦
    ⟨fun h ↦ BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]),
      fun h ↦ by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
  obtain ⟨hmS0, hmS1, hmS2, hmS3, hsp0, hsp4⟩ := entry_mem
  -- What each leaf past the checks holds.
  have leaf : ∀ (S : SState) (i : Nat) (st : MachineState), S ∈ [wEntry.S1, wEntry.S2, wEntry.S3] →
      S.mem = entryWrites → Match env S st.data → st.pc = Host.addrOf (k + i) →
      (reg m0 .rdx).toNat = 2 ^ (reg m0 .r8).toNat → AtHead k m0 i st := by
    intro S i st hS hmem hm hpc hlen
    obtain ⟨hsp, hbx, h12, h15, hkeep⟩ := entry_regs S hS
    have hreg : ∀ r v, S.reg r = some v → reg st.data r = v.eval env := fun r v hv ↦ hm.regs r v hv
    refine ⟨hpc, (hreg _ _ hsp).trans rfl, hreg _ _ hbx, hreg _ _ h12, hreg _ _ h15,
      fun r hr ↦ reg_of_keepsAll hreg hkeep hr, hm.df, fun j hj ↦ ?_, fun q hq ↦ ?_,
      hm.kept_ro hwf, hlen⟩
    · exact ProverX64V3Clmul.Mle.FillDbl.wordAt_of_find (q := 0) (b := fb m0) (sz := 168) (o := 112 + 8 * j) hm rfl (by omega)
        fun t ht ↦ by rw [hmem]; exact entryWrites_pushed j hj t ht
    · refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq ?_
      rw [hmem] at hw
      obtain ⟨hr, hoff, hn⟩ := entryWrites_in w hw
      rw [hr] at hb
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩
  refine walk_then hp wEntry hwf (by simp [AllOf, Stop.RetOk, env]) rfl hm0
    ⟨fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, trivial⟩
  · -- `|table| ≠ 2^|point|`: the assert's panic.
    obtain ⟨hm, -, hpc⟩ := h
    exact stop_at_frame hp hst wP287 (by simp [stopEntries]) hpc ((hm.regs _ _ hsp0).trans rfl)
      (fun i hi ↦ hm.kept_ro hwf _ (hst.2.2 i (by omega))) hR
  · -- `|point| ≥ 3`.
    obtain ⟨hm, hc, hpc⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨c1, c2⟩ := hc
    have hlen := (hc0 _ c2).mp rfl
    change (!(CmpOp.apply .ult .W64 (reg m0 .r8) (BitVec.ofNat 64 2)) &&
      !(CmpOp.apply .eq .W64 (reg m0 .r8) (BitVec.ofNat 64 2))) = true at c1
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, BitVec.toNat_ofNat] at c1
    have h2 : (reg m0 .r8).toNat ≠ 2 := fun h ↦ c1.2 ((hr8 2 (by decide)).mp h)
    exact cC st (leaf _ 25 st (by simp) hmS1 hm hpc hlen) (by
      have := c1.1; simp [Width.bits] at this; omega)
  · -- `|point| = 0`.
    obtain ⟨hm, hc, hpc⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨c1, -, c3⟩ := hc
    have hlen := (hc0 _ c3).mp rfl
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m0 .r8) (reg m0 .r8))
      (BitVec.ofNat 64 0) = true at c1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at c1
    exact cA st (leaf _ 56 st (by simp) hmS2 hm hpc hlen) ((hr8 0 (by decide)).mpr c1)
  · -- `|point| ∈ {1, 2}`.
    obtain ⟨hm, hc, hpc⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨-, c2, c3, c4⟩ := hc
    have hlen := (hc0 _ c4).mp rfl
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m0 .r8) (reg m0 .r8))
      (BitVec.ofNat 64 0) = false at c2
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne] at c2
    change (!(CmpOp.apply .ult .W64 (reg m0 .r8) (BitVec.ofNat 64 2)) &&
      !(CmpOp.apply .eq .W64 (reg m0 .r8) (BitVec.ofNat 64 2))) = false at c3
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat] at c3
    have h0 : (reg m0 .r8).toNat ≠ 0 := fun h ↦ c2 ((hr8 0 (by decide)).mp h)
    exact cB st (leaf _ 165 st (by simp) hmS3 hm hpc hlen) (by omega) (by
      rcases c3 with h | h
      · simp [Width.bits] at h; omega
      · rw [h]; rfl)
  · -- `|table| ≥ 2^64 / 24`: never, the table has at most four words.
    obtain ⟨-, hc, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨c1, -, c3, c4⟩ := hc
    have hlen := (hc0 _ c4).mp rfl
    change CmpOp.apply .ult .W64 (reg m0 .rdx) (BitVec.ofNat 64 768614336404564652) = false at c1
    change (!(CmpOp.apply .ult .W64 (reg m0 .r8) (BitVec.ofNat 64 2)) &&
      !(CmpOp.apply .eq .W64 (reg m0 .r8) (BitVec.ofNat 64 2))) = false at c3
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat, decide_eq_false_iff_not] at c1 c3
    have hle : (reg m0 .r8).toNat ≤ 2 := by
      rcases c3 with h | h
      · simp [Width.bits] at h; omega
      · rw [h]; rfl
    have : 2 ^ (reg m0 .r8).toNat ≤ 4 := by
      calc 2 ^ (reg m0 .r8).toNat ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hle
        _ = 4 := rfl
    simp [Width.bits] at c1
    omega

end

end ProverX64V3Clmul.Mle.MleEval
