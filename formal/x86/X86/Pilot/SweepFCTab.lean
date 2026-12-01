module

public import X86.Pilot.SweepFCBus
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: a table's head

`tabHead`: `w50` reads `GLOBAL_COLUMN_BASES[t]` and `TABLE_WIDTHS[t]` (regions 1 and 2, the tables' words from the
precondition's bytes, `baseW`, `widthW`) and goes to the table's first column (`At56` at 0). The tests a column's walk
takes: the KECCAK output lanes (`skipTest`), the width's countdown (`downTest`).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

/-- A word over known bytes: their first eight, little-endian. -/
theorem word_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (hl : 8 ≤ bs.length) :
    word d a = BitVec.ofNat 64 (Nat.ofBytes (bs.take 8)) := by
  rw [word_eq fun i hi => by rw [h i (by omega)]; rfl]
  congr 2
  refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [h i (by omega)]
  rfl

theorem tab_facts {t : Nat} (ht : t < 6) : 0 < widthT t ∧ baseT t + widthT t ≤ 158 ∧ 5 ≤ baseT t := by
  unfold widthT baseT tableWidths globalColumnBases
  rcases t with _ | _ | _ | _ | _ | _ | t <;> first | decide | omega

theorem baseW [Labels] {d : DataMem} (h : BytesAt d (tb t8L) basesBytes) {t : Nat} (ht : t < 6) :
    word d (tb t8L + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (baseT t) := by
  rw [word_bytesAt (h.drop (8 * t)) (by unfold basesBytes wordBytes globalColumnBases; simp; omega)]
  rcases t with _ | _ | _ | _ | _ | _ | t
  all_goals first | decide | omega

theorem widthW [Labels] {d : DataMem} (h : BytesAt d (tb t9L) widthsBytes) {t : Nat} (ht : t < 6) :
    word d (tb t9L + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (widthT t) := by
  rw [word_bytesAt (h.drop (8 * t)) (by unfold widthsBytes wordBytes tableWidths; simp; omega)]
  rcases t with _ | _ | _ | _ | _ | _ | t
  all_goals first | decide | omega

/-- A table's entry at `t` as the walk addresses it. -/
theorem tab_addr [Labels] (l : Label) (t : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 8)) (Labels.label l).toBitVec =
      (Labels.label l).toBitVec + BitVec.ofNat 64 (8 * t) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

/-- The KECCAK output lanes' test on column `c`. -/
theorem skipTest [Labels] {E : Env} {c : Nat} (h : E.regs .rbx = BitVec.ofNat 64 c) (hc : c < 2 ^ 63) :
    (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551485))
      (.lit 18446744073709551591))).eval E = skipC c := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h, BitVec.ult]
  unfold skipC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    show 18446744073709551485 % 2 ^ 64 = 2 ^ 64 - 131 from rfl,
    show 18446744073709551591 % 2 ^ 64 = 2 ^ 64 - 25 from rfl]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h1
    omega
  · intro h1
    omega

/-- The width's countdown: `rbp - 1 ≠ 0`. -/
theorem downTest [Labels] {E : Env} {n : Nat} (h : E.regs .rbp = BitVec.ofNat 64 n) (hn : 1 ≤ n) (hn' : n < 2 ^ 64) :
    (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbp) (.lit 1)) (.lit 0))).eval E = !decide (n = 1) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

variable [AllocModel] [XHostV]

/-- Table `t`'s head's environment: the frame, the two tables' entries. -/
abbrev E50 (m0 : MachineData) (t : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m0, 192), (tb t8L + BitVec.ofNat 64 (8 * t), 8), (tb t9L + BitVec.ofNat 64 (8 * t), 8)]
    (fun _ => 0) 0

/-- **Table `t`'s head**: its first column. -/
theorem tabHead {k : Nat} (hp : Placed code k) {m0 : MachineData} (hpre : Pre m0) {t : Nat} {st : MachineState}
    (hA : At50 k m0 t st) : Eventually (stepX) (At56 k m0 t 0) st := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  obtain ⟨ps, hps, hM⟩ := hA.mem
  have hk := hA.cf.kept
  have ht := hA.lt
  obtain ⟨tw, tb158, tb5⟩ := tab_facts ht
  have bM : Mapped m0.dmem (tb t8L) 48 := by
    intro i hi
    have hl : i < basesBytes.length := by simp [basesBytes, wordBytes, globalColumnBases]; omega
    rw [hpre.bAt i hl]
    rfl
  have wM : Mapped m0.dmem (tb t9L) 48 := by
    intro i hi
    have hl : i < widthsBytes.length := by simp [widthsBytes, wordBytes, tableWidths]; omega
    rw [hpre.tAt i hl]
    rfl
  have bN := hpre.bN
  have tN := hpre.tN
  have bW := hpre.bW
  have tW := hpre.tW
  have bt := hpre.bt
  unfold NoWrap at bN tN
  unfold Apart at bW tW bt
  have e1 : (tb t8L + BitVec.ofNat 64 (8 * t)).toNat = (tb t8L).toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
  have e2 : (tb t9L + BitVec.ofNat 64 (8 * t)).toNat = (tb t9L).toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
  have m1 : Mapped st.data.dmem (tb t8L + BitVec.ofNat 64 (8 * t)) 8 := (bM.of_kept hk).shift (by omega)
  have m2 : Mapped st.data.dmem (tb t9L + BitVec.ofNat 64 (8 * t)) 8 := (wM.of_kept hk).shift (by omega)
  have n1 : NoWrap (tb t8L + BitVec.ofNat 64 (8 * t)) 8 := by unfold NoWrap; omega
  have n2 : NoWrap (tb t9L + BitVec.ofNat 64 (8 * t)) 8 := by unfold NoWrap; omega
  have hwf : (E50 m0 t st.data).WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨m1, n1⟩, ⟨m2, n2⟩] [e1, e2, bW, tW, bt, hW, hB, h0, w0, ht]
  have hrsp := hA.rsp
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 t := hA.r13
  have hm : Match (E50 m0 t st.data) S50 st.data := by
    match_with using [S50] [hrsp] []
    · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 8))
        (Labels.label t8L).toBitVec = _
      rw [hr13, tab_addr, Env.base_eq (show (E50 m0 t st.data).regions[1]? = some (tb t8L + BitVec.ofNat 64 (8 * t),
        8) from rfl), show BitVec.ofInt 64 0 = 0 from rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 8))
        (Labels.label t9L).toBitVec = _
      rw [hr13, tab_addr, Env.base_eq (show (E50 m0 t st.data).regions[2]? = some (tb t9L + BitVec.ofNat 64 (8 * t),
        8) from rfl), show BitVec.ofInt 64 0 = 0 from rfl]
      exact (BitVec.add_zero _).symm
  have hbase : (E50 m0 t st.data).load 1 0 8 = BitVec.ofNat 64 (baseT t) := by
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_zero,
      in_word hpre hM bM hpre.bN hpre.bW hpre.bG (o := 8 * t) (by omega)]
    exact baseW hpre.bAt ht
  have hwid : (E50 m0 t st.data).load 2 0 8 = BitVec.ofNat 64 (widthT t) := by
    rw [load_eq (r := 2) rfl m2 (by decide), BitVec.add_zero,
      in_word hpre hM wM hpre.tN hpre.tW hpre.tG (o := 8 * t) (by omega)]
    exact widthW hpre.tAt ht
  ok_split w50_ok with a1 a2 a3 a4 a5
  walk_open hp w50 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.load 1 0 8) (.bin .add .W64 (.load 1 0 8) (.load 2 0 8)))).eval
      (E50 m0 t st.data) = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.ult] at h
    rw [show (E50 m0 t st.data).load 1 0 8 = _ from hbase, show (E50 m0 t st.data).load 2 0 8 = _ from hwid,
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
    simp only [Width.bits] at h
    rw [Nat.mod_eq_of_lt (show baseT t < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show widthT t < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show baseT t + widthT t < 2 ^ 64 by omega)] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    refine .done _ ⟨hpc1, (hm1.regs .rsp _ a3).trans (eval_ptr rfl 8), (hm1.regs .rbx _ a1).trans hbase,
      (hm1.regs .rbp _ a2).trans hwid, (reg_all hm1 a4 (q := .r12) (by simp)).trans hA.r12,
      (reg_all hm1 a4 (q := .r13) (by simp)).trans hA.r13, (reg_all hm1 a4 (q := .r14) (by simp)).trans hA.r14,
      (reg_all hm1 a4 (q := .r15) (by simp)).trans hA.r15, ht, tw,
      ⟨by rw [hd]; exact hA.cf.words, hm1.df.trans hA.cf.df, by rw [hd]; exact hk⟩, by rw [hd]; exact hA.wt,
      ⟨ps, by rw [hps]; simp [rowL], by rw [hd]; exact hM⟩⟩

end

end X86.Pilot.SweepFC
