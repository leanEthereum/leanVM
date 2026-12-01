module

public import X86.Pilot.LayoutBuildMalloc

/-!
# `cpu::layout::build`: the entry to block 6 (`MallocOk`)

`wE` from the entry (region 0 the stack at `B0 m`, region 1 the execution, region 2 the program): the count's trap
refuted by `Checks.gp`; a zero count to block 6 with the dangling buffer; else `malloc(8 count)` (`call_leaf`,
`afterMalloc`) and `wM` to block 6, the null trap refuted by the nonnull result.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildWalks
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

/-- The frame's words the entry writes: the caller's, then the program at 16 and `cells` at 592. -/
def wsx (m : MachineData) : List (Nat × BitVec 64) :=
  ws m ++ [(16, progP m), (592, BitVec.ofNat 64 (cells m))]

theorem ult_lit {x c : Nat} (hx : x < c) (hc : c < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 c) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hx hc), Nat.mod_eq_of_lt hc,
    decide_eq_true_eq]
  exact hx

theorem andz {x : BitVec 64} :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = (x == 0#64) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem ofNat_eq0 {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x == 0#64) = decide (x = 0) := by
  by_cases h : x = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 x ≠ 0#64 := fun e => h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this)
    simp [this, h]

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem f_off {D : Nat} {m : MachineData} (hN : Nums D m) (o : Nat) (ho : o < 752) :
    F m + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 (o + 8) := by
  have r0 := hN.r0
  have big := hN.big
  have top := hN.top
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by rw [hN.f]; omega_only [r0, big, top, ho]),
    toNat_add_ofNat _ _ (by rw [hN.b0]; omega_only [r0, big, top, ho]), hN.f, hN.b0]
  omega_only [r0, big]

/-- **The frame after the entry walk**: from a state whose region 0 holds the words `frameOk` checks. -/
theorem cfOf {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {ret : BitVec 64}
    {S : SState} {d : MachineData}
    (hm : Match (Env.ofMachine m [(B0 m, 760), (execP m, 248), (progP m, 24)] (fun _ => 0) ret) S d)
    (hwf : (Env.ofMachine m [(B0 m, 760), (execP m, 248), (progP m, 24)] (fun _ => 0) ret).WF)
    (hf : frameOk S = true) (hr : S.regions = [760, 248, 24]) (em : Mapped m.dmem (execP m) 248) :
    CallFrame m (F m) (wsx m) d := by
  have hN := nums h
  have b0m := (reg0 h).1
  unfold frameOk at hf
  ok_split hf with f24 f600 f704 f712 f720 f728 f736 f744 f752
  have hw : ∀ o, o + 8 ≤ 752 → word d.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 (o + 8) 8).eval
        (Env.ofMachine m [(B0 m, 760), (execP m, 248), (progP m, 24)] (fun _ => 0) ret) := fun o ho => by
    rw [f_off hN o (by omega)]
    exact hm.word hwf (r := 0) (sz := 760) (by rw [hr]; rfl) rfl (by omega)
  refine ⟨fun w hw' => ?_, hm.df, hm.kept hwf⟩
  simp only [wsx, ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
  · rw [hw 696 (by decide), f704]; rfl
  · rw [hw 704 (by decide), f712]; rfl
  · rw [hw 712 (by decide), f720]; rfl
  · rw [hw 720 (by decide), f728]; rfl
  · rw [hw 728 (by decide), f736]; rfl
  · rw [hw 736 (by decide), f744]; rfl
  · have e := hN.f
    rw [show F m + BitVec.ofNat 64 744 = B0 m + BitVec.ofNat 64 752 from f_off hN 744 (by decide), hm.word hwf
      (r := 0) (sz := 760) (by rw [hr]; rfl) rfl (by decide), f752]
    show (Env.ofMachine m [(B0 m, 760), (execP m, 248), (progP m, 24)] (fun _ => 0) ret).load 0 752 8 = _
    rw [load_eq (r := 0) rfl b0m (by decide)]
    unfold B0
    rw [below_add]
  · rw [hw 16 (by decide), f24]
    exact ptr0 rfl
  · rw [hw 592 (by decide), f600]
    show (Env.ofMachine m [(B0 m, 760), (execP m, 248), (progP m, 24)] (fun _ => 0) ret).load 1 24 8 = _
    rw [load_eq (r := 1) rfl em (by decide)]
    unfold cells ew
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end

end X86.Pilot.LayoutBuild
