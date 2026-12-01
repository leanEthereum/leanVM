module

public import X86.Pilot.ExecScalarsKDefs
public import X86.Pilot.ExecScalarsKWalks
public import X86.Pilot.ExecScalarsXorKit
public import X86.Pilot.ExecScalarsHead
public import X86.Pilot.ExecScalarsFetchEnv
public import X86.Pilot.ExecScalarsSetStep1
public import X86.Sym.ByteChain
public meta import X86.Pilot.ExecScalarsKWalks

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's kit

`op_k`: a `KECCAK`'s record and its bytes' bounds. `offs`: the operands as the arm's registers hold them
(`offSym`), `cell_eval`: a cell's address (`cellSym`). The tables' entries (`swKnown_ok`, `kcKnown_ok`,
`lcKnown_ok`); `tab_at`: a table of `JtOk` as the loop sees it.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKW X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsSetStep1 (add_ofNat)

/-- `walk_open`, a leaf refuted by its newest condition alone (for walks whose leaves carry many conditions). -/
syntax "walk_open1 " term:max term:max term:max term:max term:max " [" Lean.Parser.Tactic.simpLemma,* "]"
  " [" term,* "]" " as " ident ident ident ident : tactic

macro_rules
  | `(tactic| walk_open1 $hp $w $hwf $hpc $hm [$ts,*] [$fs,*] as $st $hm' $hc $hpc') =>
    `(tactic| (
      refine walk_then $hp $w $hwf ?_ $hpc $hm ?_
      · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and]
        all_goals first | exact trivial | with_reducible rfl | rfl
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp -failIfUnchanged only at $hm':ident $hc:ident $hpc':ident
      all_goals try (exfalso; leaf_only ($hc).1 [$ts,*] [$fs,*])))

@[expose] public section

theorem kcOp_eq : kcOp = KOp.cellOp := rfl

theorem swBytes_length : swBytes.length = 3 := rfl
theorem kcBytes_length : kcBytes.length = 416 := by decide +kernel

theorem swKnown_ok : knownOk 1 swBytes swKnown = true := by decide +kernel
theorem kcKnown_ok : knownOk 2 kcBytes kcKnown = true := by decide +kernel
theorem lcKnown_ok : knownOk 1 LanesOfCells.cellBytes lcKnown = true := by decide +kernel

/-- A word's bytes `t .. t + n` are the narrow load there. -/
theorem bytes_wd {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {t n : Nat} (h : t + n ≤ 8) :
    UnOp.apply (.bytes t n) .W64 (word d a) = wordN d (a + BitVec.ofNat 64 t) n := by
  unfold wordN
  rw [loadInt_of_get? _ _ n (fun i => byteOf (word d a) (t + i)) fun i hi => by
    rw [← add_ofNat_add]; exact get?_of_word hm (by omega), Option.getD_some, ofBytes_byteOf, BitVec.ofInt_natCast]
  rfl

theorem ofNat_u32 (d : DataMem) (a : BitVec 64) : BitVec.ofNat 64 (u32 d a) = wordN d a 4 :=
  BitVec.eq_of_toNat_eq (by simp [u32])

section
variable [AllocModel]

/-- **A `KECCAK`'s record**: `kopOf`'s, its `OutCells` and flags valid. -/
theorem op_k {m : MachineData} (hP : ProgOk m) {pc : Nat} (hlt : pc < (ctx m).nops) {k : KOp}
    (hop : (ctx m).op pc = .keccak k) :
    k = kopOf m.dmem (opA m pc) ∧ k.oc < 3 ∧ k.inOdd < 2 ∧ k.outOdd < 2 := by
  obtain ⟨h5, hk⟩ := opOf_keccak (d := m.dmem) (a := opA m pc) hop
  have ht := hP.tag pc hlt
  obtain ⟨b1, b2, b3⟩ := hP.kb pc hlt (by omega)
  subst hk
  exact ⟨rfl, b1, b2, b3⟩

end

theorem rec_map {m : MachineData} {a : BitVec 64} (h : Mapped m.dmem a 40) {o : Nat} (ho : o + 8 ≤ 40) :
    Mapped m.dmem (at' a o) 8 := fun i hi => by
  have := h (o + i) (by omega)
  unfold at'
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

variable [AllocModel] [XHostV] {S : Sem} {GR : GRep S}

/-- **The operands** as the arm's registers hold them. -/
theorem offs {kk : Nat} {m : MachineData} {s : StW S.G} {st : MachineState} (hA : ArmAt GR kk m s st) {k : KOp}
    (hk : k = kopOf m.dmem (opA m s.pc)) {rs : List (BitVec 64 × Nat)} {v : Nat → BitVec 64} {ret : BitVec 64} :
    ∀ o < 8, (offSym o).eval (Env.ofMachine st.data rs v ret) = BitVec.ofNat 64 (k.off o) := by
  have hrec := (hA.bd.prog.recs s.pc hA.lt).1
  subst hk
  intro o ho
  have hrax : st.data.regs.get64 .rax = _ := hA.rax
  have hr12 : st.data.regs.get64 .r12 = _ := hA.r12
  have hrcx : st.data.regs.get64 .rcx = _ := hA.rcx
  have hrsi : st.data.regs.get64 .rsi = _ := hA.rsi
  have hrdi : st.data.regs.get64 .rdi = _ := hA.rdi
  have hr8 : st.data.regs.get64 .r8 = _ := hA.r8
  have h4 : ∀ o', o' + 4 ≤ 40 → u32 m.dmem (at' (opA m s.pc) o') < 2 ^ 32 := fun o' h =>
    u32_lt fun i hi => by
      have := hrec (o' + i) (by omega)
      unfold at'
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  match o, ho with
  | 0, _ =>
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rax) = _
    rw [hrax, trunc_ofNat (h4 4 (by decide))]
    rfl
  | 1, _ =>
    show UnOp.apply (.bytes 0 4) .W64 (st.data.regs.get64 .r12) = _
    rw [hr12, bytes_wd (rec_map hrec (o := 8) (by decide)) (by decide), BitVec.add_zero]
    exact (ofNat_u32 _ _).symm
  | 2, _ =>
    show UnOp.apply (.bytes 4 4) .W64 (st.data.regs.get64 .r12) = _
    rw [hr12, bytes_wd (rec_map hrec (o := 8) (by decide)) (by decide)]
    exact ((ofNat_u32 _ _).trans (by rw [show 4 + 4 * 2 = 8 + 4 from rfl, ← at_at]; rfl)).symm
  | 3, _ =>
    show UnOp.apply (.bytes 0 4) .W64 (st.data.regs.get64 .rcx) = _
    rw [hrcx, bytes_wd (rec_map hrec (o := 16) (by decide)) (by decide), BitVec.add_zero]
    exact (ofNat_u32 _ _).symm
  | 4, _ =>
    show UnOp.apply (.bytes 4 4) .W64 (st.data.regs.get64 .rcx) = _
    rw [hrcx, bytes_wd (rec_map hrec (o := 16) (by decide)) (by decide)]
    exact ((ofNat_u32 _ _).trans (by rw [show 4 + 4 * 4 = 16 + 4 from rfl, ← at_at]; rfl)).symm
  | 5, _ =>
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rsi) = _
    rw [hrsi, trunc_ofNat (h4 24 (by decide))]
    rfl
  | 6, _ =>
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rdi) = _
    rw [hrdi, trunc_ofNat (h4 28 (by decide))]
    rfl
  | 7, _ =>
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r8) = _
    rw [hr8, trunc_ofNat (h4 32 (by decide))]
    rfl

omit [AllocModel] [XHostV] in
theorem kcOp_lt (c : Nat) : (kcOp c).1 < 8 := by
  unfold kcOp
  repeat' split
  all_goals simp only
  all_goals omega

omit [AllocModel] in
/-- **A cell's address**: `fp` plus its operand plus its step, all below `MAX_CELLS`. -/
theorem cell_eval {E : Env} {k : KOp} {fp c : Nat} (hoff : ∀ o < 8, (offSym o).eval E = BitVec.ofNat 64 (k.off o))
    (hrbp : (Sym.reg .rbp).eval E = BitVec.ofNat 64 fp) (hc : k.cellOk fp c) :
    (cellSym c).eval E = BitVec.ofNat 64 (k.cell fp c) := by
  have ho := hoff _ (kcOp_lt c)
  obtain ⟨h1, h2⟩ := hc
  unfold KOp.cell at h2 ⊢
  rw [← kcOp_eq] at h1 h2 ⊢
  have hm : maxCells = 268435456 := rfl
  unfold cellSym
  split
  · rename_i h0
    show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 ((Sym.reg .rbp).eval E) ((offSym (kcOp c).1).eval E)) = _
    rw [hrbp, ho, add_ofNat, trunc_ofNat (by omega), h0]
    congr 1
    omega
  · show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 (kcOp c).2)
      (BinOp.apply .add .W64 ((Sym.reg .rbp).eval E) ((offSym (kcOp c).1).eval E))) = _
    rw [hrbp, ho, add_ofNat, add_ofNat, trunc_ofNat (by omega)]
    congr 1
    omega

end

end X86.Pilot.ExecScalarsK
