module

public import X86.Pilot.FvPGOpStoreKit

/-!
# `leanvm_fv_prove`'s guest: the store's environment and its element

`E2`: region 0 the stack from 16 below the frame, region 1 the record's slot `i` in the instructions' block (`E2_wf`,
`mS119`: RBP + R12 the slot's end, as `w119`'s alias). `elemOk`: after `w119`, the slot decodes to the record's kept
words (`opM_dec`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-- A narrow load of region `r` at a leaf. -/
theorem wN_r [Labels] {env : Sym.Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {o n : Nat} (ho : o + n ≤ sz) (hn : n ≤ 8) :
    wordN d.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  obtain ⟨h1, h2⟩ := Match.loadSym hm hwf hb ho hn
  unfold wordN
  rw [h1, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- The record's slot `i`. -/
def slot (d : MachineData) (i : Nat) : BitVec 64 := ptrAt d.dmem (fa m 480) + BitVec.ofNat 64 (40 * i)

/-- The store's environment. -/
def E2 (m d : MachineData) (i : Nat) (ret : BitVec 64) : Sym.Env :=
  Sym.Env.ofMachine d [(G m - 16#64, 19680), (slot (m := m) d i, 40)] (fun _ => 0) ret

omit [XHost] in
/-- The slot: mapped, not wrapping, not data memory at the entry. -/
theorem slot_ok {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {d : MachineData}
    (hls : LS m i hd ops rest d) (hlt : i < capAt d.dmem (fa m 480)) :
    Mapped d.dmem (slot (m := m) d i) 40 ∧ NoWrap (slot (m := m) d i) 40 ∧
      (∀ j < 40, m.dmem.get? (slot (m := m) d i + BitVec.ofNat 64 j) = none) ∧
      Apart (slot (m := m) d i) 40 base size := by
  have hc0 : capAt d.dmem (fa m 480) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, o5, -⟩ := hls.ops.vec.own hc0
  have hle : 40 * i + 40 ≤ capAt d.dmem (fa m 480) * 40 := by omega
  refine ⟨o3.shift hle, o4.shift hle (by decide), fun j hj => ?_, ?_⟩
  · unfold slot
    rw [← add_ofNat_add]
    exact hls.fr hc0 _ (by omega)
  · have := o4
    unfold NoWrap at this
    unfold Apart at o5 ⊢
    unfold slot
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

theorem E2_wf (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {d : MachineData} (hls : LS m i hd ops rest d) (hk : Kept m.dmem d.dmem) (hlt : i < capAt d.dmem (fa m 480))
    (ret : BitVec 64) : (E2 m d i ret).WF := by
  obtain ⟨h1, h2, h3, -⟩ := slot_ok hls hlt
  have r0 := reg0 hpre (Kept.refl m.dmem)
  refine Env.wf_of ⟨reg0 hpre hk, ⟨h1, h2⟩, trivial⟩ (List.Pairwise.cons (fun e he => ?_) (List.pairwise_singleton _ _))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact (ByteVecKit.fresh_apart h3 h2 r0.1 (by decide) (by decide)).symm

omit [AllocModel] in
theorem E2_base (m d : MachineData) (i : Nat) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (E2 m d i ret) = G m - 16#64 + BitVec.ofNat 64 o := eval_ptr rfl o

omit [AllocModel] in
/-- **The store's match** at 119: RBP + R12 the slot's end (32 into it). -/
theorem mS119 {i : Nat} {st : MachineState} (hsp : rspOf st.data = G m)
    (hbp : reg st.data .rbp = ptrAt st.data.dmem (fa m 480)) (h12 : reg st.data .r12 = BitVec.ofNat 64 (32 + 40 * i))
    (ret : BitVec 64) : Match (E2 m st.data i ret) S119 st.data := by
  have h0 : Match (E2 m st.data i ret) (init [19680, 40] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans ((BitVec.sub_add_cancel _ _).symm.trans
      (E2_base m st.data i ret 16).symm), trivial⟩ trivial trivial trivial
  refine h0.withAlias ?_
  show BinOp.apply .add .W64 (reg st.data .rbp) (reg st.data .r12) = slot (m := m) st.data i + BitVec.ofInt 64 32
  rw [hbp, h12]
  simp only [BinOp.apply, low_W64, ext_W64, slot]
  rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.add_comm (40 * i)]

end

end

end X86.Pilot.FvPG
