module

public import X86.Pilot.WdcKit
public meta import Lean.Elab.Tactic

/-!
# `derive_config`'s entry: its arithmetic, the error leaf, the leaf at the table's read
-/

namespace X86.Pilot.WdcEntryKit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config
open X86.Pilot.WdcWalks X86.Pilot.WdcModel X86.Pilot.WdcKit

@[expose] public section

/-- `log_n - 16` shifted to an entry's offset. -/
theorem shl4 : ∀ a : Fin 15, BinOp.apply .shl .W64 (BitVec.ofNat 64 a.val) (BitVec.ofNat 64 4) =
    BitVec.ofNat 64 (16 * a.val) := by
  decide +kernel

/-- A sum one modulus past `b` is `b` modulo it. -/
theorem mod_shift {a b M : Nat} (h : a = b + M) : a % M = b % M := by rw [h, Nat.add_mod_right]

/-- The table's row as the binary computes it, from a number. -/
theorem row_eval' (n : Nat) (T : BitVec 64) (h1 : 1 ≤ n) (h2 : n ≤ 4) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 240)) (BinOp.apply .sub .W64 T
      (BitVec.ofNat 64 240)) = T + BitVec.ofNat 64 (240 * (n - 1)) := by
  rw [mulN, show n * 240 = 240 * (n - 1) + 240 by omega, BitVec.ofNat_add]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 240), BitVec.sub_add_cancel, BitVec.add_comm]

/-- The table's row as the binary computes it. -/
theorem row_eval (x T : BitVec 64) (h1 : 1 ≤ x.toNat) (h2 : x.toNat ≤ 4) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 240)) (BinOp.apply .sub .W64 T
      (BitVec.ofNat 64 240)) = T + BitVec.ofNat 64 (240 * (x.toNat - 1)) := by
  have := row_eval' x.toNat T h1 h2
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- A leaf's conditions on registers as numbers. -/
macro "cnd " h:ident : tactic => `(tactic| simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval,
  Env.ofMachine_regs, andZ, eqN, ultN, Bool.and_eq_true, Bool.and_eq_false_iff, Bool.not_eq_true', Bool.not_eq_false',
  decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, true_and, and_true]
  at $h:ident)

/-- `log_n - 16`, from a number. -/
theorem sub16' (n : Nat) (h : 16 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551600) = BitVec.ofNat 64 (n - 16) := by
  rw [addN]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact mod_shift (by omega)

/-- `log_n - 16`. -/
theorem sub16 (x : BitVec 64) (h : 16 ≤ x.toNat) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551600) = BitVec.ofNat 64 (x.toNat - 16) := by
  have := sub16' x.toNat h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

section
variable [AllocModel] [XHost]

omit [AllocModel] in
theorem lblT : (Labels.label ".Lanon.3825c34f5a8ce124acc549245dc313b3.65").toBitVec = T := rfl

/-- A frame word's byte: data memory, outside the registry, at its offset. -/
theorem frameByte {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o i : Nat} (ho : o + 8 ≤ 208)
    (hi : i < 8) : (d.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome ∧
      ¬InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
  obtain ⟨hB, -, h0, h8, -⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have e : B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i = B m + BitVec.ofNat 64 (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  refine ⟨hk _ (fm _ (by omega)), not_inRange_of_apart fg fn base_nw (by omega), ?_⟩
  rw [toNat_add_ofNat _ _ (show (B m).toNat + (o + i) < 2 ^ 64 by omega)]
  omega

/-- The frame's first 200 bytes lie in the stack window. -/
theorem b_win {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : InRange (B m) 200 p) : Wr m p := by
  obtain ⟨hB, hW, h0, h8, -⟩ := geo hpre
  have n1 : NoWrap (B m) 200 := by unfold NoWrap; omega
  have n2 : NoWrap (W 408 m) (stack + 408) := hpre.stk.wNw.mono (by omega)
  rw [inRange_iff n1] at h
  exact .inr (.inr (.inl ((inRange_iff n2).mpr (by omega))))

/-- The table's read (directive 36): the shape checked, RAX the row, RCX `log_n - 16`. -/
structure AtT (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  sh : Shape m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rax : reg st.data .rax = T + BitVec.ofNat 64 (240 * (rOf m - 1))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (nOf m - 16)
  rbx : reg st.data .rbx = outOf m
  r13 : reg st.data .r13 = reg m .rdx
  r14 : reg st.data .r14 = reg m .rsi
  cs : ∀ q ∈ [Reg64.rbp, .r12, .r15], reg st.data q = reg m q
  cf : CallFrame m (B m) (ws0 m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr m)

/-- An `Err(WhirShape)` leaf of the entry's walk. -/
theorem errLeaf {k : Nat} {m : MachineData} (hpre : Pre m) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m [(B m, 208), (outOf m, 16)] (fun _ => 0) 0) S st.data)
    (hwf : (Env.ofMachine m [(B m, 208), (outOf m, 16)] (fun _ => 0) 0).WF) (hok : errOk S = true)
    (hpc : Stop.Ok (Env.ofMachine m [(B m, 208), (outOf m, 16)] (fun _ => 0) 0) k st (.ret (.load 0 200 8)))
    (hns : ¬Shape m) : Ret m st := by
  unfold errOk at hok
  ok_split hok with hcs hsp h0 h8 hww hrg
  obtain ⟨hB, hW, h0', h8', -⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have oN := hpre.oNw
  unfold NoWrap at oN
  have hb200 : B m + BitVec.ofNat 64 200 = rspOf m := r_add 200 m
  have w1 := hm.word hwf (r := 1) (o := 0) (by rw [hrg]; rfl) rfl (by decide)
  have w2 := hm.word hwf (r := 1) (o := 8) (by rw [hrg]; rfl) rfl (by decide)
  rw [h0, add_ofNat_zero] at w1
  rw [h8] at w2
  refine ⟨exit_ret (r := 0) rfl fm (by decide) (by rw [hb200]) hpc,
    exit_rsp hm rfl hsp (by rw [← hb200, BitVec.add_assoc]; rfl), fun _ => ⟨w1.trans rfl, w2⟩,
    fun h => absurd h hns, fun h => absurd h hns, ?_, fun r hr => hm.calleeSaved hcs r hr, hm.kept hwf, hm.df⟩
  refine (hm.sameOutside_within hwf hww).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> cases hb <;> simp only at h1 h2
  · exact b_win hpre ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · exact .inl ((inRange_iff oN).mpr ⟨by omega, by omega⟩)

/-- The entry's walk's environment. -/
abbrev EE (m : MachineData) : Env := Env.ofMachine m [(B m, 208), (outOf m, 16)] (fun _ => 0) 0

/-- The entry's leaf at the table's read. -/
theorem leafT {k : Nat} {m : MachineData} (hpre : Pre m) (hwf : (EE m).WF) {st1 : MachineState}
    (hm1 : Match (EE m) wE.S2 st1.data) (hpc1 : Stop.Ok (EE m) k st1 (.at 36)) (sh : Shape m) : AtT k m st1 := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨s1, s2, s3, s4⟩ := sh
  simp only [rOf, nOf, reg] at s1 s2 s3 s4
  ok_split wE_ok with e0 e1 e3 sbx scx sax ssp s13 s14 skp ssv sww srg
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (B m) 200) := by
    frame_only [hm1.sameOutside_within hwf sww] [hB, h0, h8]
  have h200 : WordsAt st1.data.dmem (B m) [(200, word m.dmem (rspOf m))] := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    show word st1.data.dmem (B m + BitVec.ofNat 64 200) = word m.dmem (rspOf m)
    refine (hf1.word fun i hi h => ?_).trans (by unfold B; rw [r_add 200 m])
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hsv := words_walk hm1 hwf (r := 0) (sz' := 208) (by rw [srg]; rfl) rfl ssv
  have hws : ws0 m = savesS.map (fun p => (p.1, p.2.eval (EE m))) ++ [(200, word m.dmem (rspOf m))] := rfl
  refine ⟨hpc1, ⟨s1, s2, s3, s4⟩, by show st1.data.regs.get64 .rsp = _; reg_fast [] [], ?_, ?_,
    by show st1.data.regs.get64 .rbx = _; reg_fast [outOf] [], by show st1.data.regs.get64 .r13 = _; reg_fast [] [],
    by show st1.data.regs.get64 .r14 = _; reg_fast [] [], fun q hq => reg_all hm1 skp hq,
    ⟨by rw [hws]; exact WordsAt.append hsv h200, hm1.df, hk1⟩, hf1.mono fun p h => b_win hpre h⟩
  · refine (reg_of hm1 sax).trans ?_
    simp only [rowS, Sym.eval, Env.ofMachine_regs, lblT]
    exact row_eval _ _ s1 s2
  · refine (reg_of hm1 scx).trans ?_
    simp only [Sym.eval, Env.ofMachine_regs]
    exact sub16 _ s3

theorem EE_wf {m : MachineData} (hpre : Pre m) : (EE m).WF := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have oW := hpre.oW
  unfold Apart at oW
  env_with [⟨fm, fn⟩, ⟨hpre.oMap.mono (by decide), hpre.oNw.mono (by decide)⟩] [hB, hW, h0, oW]

theorem EE_match {m : MachineData} (hpre : Pre m) : Match (EE m) SE m := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  have hrsp : m.regs.get64 .rsp = B m + BitVec.ofNat 64 200 := (r_add 200 m).symm
  match_with using [SE] [hrsp, outOf] [hB, hal]

end

end

end X86.Pilot.WdcEntryKit
