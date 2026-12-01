module

public import X86.Pilot.ExecScalarsKeep
public import X86.Pilot.ExecScalarsHeadWalks
public import X86.Cfg.Tac2
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the head's step (`HeadOk`)

The walk `wH` from the loop head: `HaltOutsideMain` and `StepLimit` refuted by the turn's checks, the table's bounds
check by `pc < B`; with no hints at `pc` the hints done, else the first hint's call.
-/

namespace X86.Pilot.ExecScalarsHeadStep

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsHead X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem wordN4_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

theorem trunc_ofNat {a : Nat} (h : a < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

theorem mul40 (x : BitVec 64) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 3)) (BitVec.ofNat 64 4)) =
      BitVec.ofNat 64 (40 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem getD_hintList {p : BitVec 64} {n : Nat} (hn : n ≠ 0) : (hintList p n).getD 0 0 = p := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [hintList, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero, at', Nat.mul_zero,
    BitVec.add_zero]

theorem shl16 {a : Nat} (h : a < 2 ^ 32) :
    BinOp.apply .shl .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 4) = 
    BitVec.ofNat 64 (16 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

variable [AllocModel] [XHostV]

/-- What the hints done and the first hint's call share: `Body`, the structures, RBX, R14, the saved words. -/
theorem post_wH {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {st : MachineState}
    (hH : Head GR k m s st) {R : List (BitVec 64 × Nat)} (hR0 : R[0]? = some (Fr m, 1744))
    (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) {S' : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) 0) S' st1.data) (g1 : S'.reg .rsp = some (.ptr 0 0))
    (g2 : S'.regions = [1744, 16]) (g3 : writesWithin S' [(0, 424, 432), (0, 504, 512)] = true)
    (g4 : loadSym S'.mem 0 424 8 = .reg .rdx) (g5 : loadSym S'.mem 0 504 8 = .reg .r12)
    (g6 : S'.reg .rbx = some pcS) (g7 : S'.reg .r14 = some (.reg .r14)) :
    Body GR m st1 ∧ DecAt GR m st1.data.dmem (s.mem, s.g, s.adv) s.tr ∧ reg st1.data .rbx = BitVec.ofNat 64 s.pc ∧
      reg st1.data .r14 = BitVec.ofNat 64 s.fp ∧ Saved2 m s st1.data.dmem := by
  have bd := hH.bd
  have hs := bd.stk
  have hf : SameOutside st.data.dmem st1.data.dmem (Scr m) :=
    (frR hm1 hwf g3 (r := 0) hR0 (by decide)).mono fun q hq => scr_of hs (by decide) hq
  have hrsp : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr hR0 0).trans (BitVec.add_zero _))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hH.dec hf (hm1.kept hwf) hm1.df hrsp
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 s.pc := hH.rdx
  have hw : ∀ o, o + 8 ≤ 1744 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) =
      (loadSym S'.mem 0 o 8).eval (Env.ofMachine st.data R (fun _ => 0) 0) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 1744) (by rw [g2]; rfl) hR0 ho
  refine ⟨b1, d1, (reg_of hm1 g6).trans ?_, (reg_of hm1 g7).trans hH.r14, ?_, ?_⟩
  · show UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx) = _
    rw [hrdx, trunc_ofNat hH.ok.pc]
  · exact (hw 424 (by decide)).trans (by rw [g4]; exact hrdx)
  · exact (hw 504 (by decide)).trans (by rw [g5]; exact hH.r12)

end

end X86.Pilot.ExecScalarsHeadStep
