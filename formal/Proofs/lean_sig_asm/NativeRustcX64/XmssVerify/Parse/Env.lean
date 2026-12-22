module

public import NativeRustcX64.XmssVerify.Parse.Glue
public import NativeRustcX64.XmssVerify.Parse.State

/-!
# The parse's environments (x86-64)

- `envIn`: the frame's regions (`Run.frameRegs`) and the input buffers, region 4 the public key,
  region 5 the raw signature, read-only with the GOT slots (`wfIn`); `entryS` at the entry
  (`match_entry`), `sigS` in a state of the frame (`match_sig`).
- `envTurn j`: turn `j` of the chain values' copy loop, region 0 the signature's 80 bytes at
  `24 + 80 j`, region 1 the frame's at `2736 + 80 j` (`wfTurn`, `match_turn`).
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustc NativeRustcX64.Sym

@[expose] public section

/-- The frame's regions and the input buffers: the public key, the raw signature. -/
abbrev regsIn (r : Run) [Kraken.Labels] : List (BitVec 64 × Nat) :=
  r.frameRegs ++ [(r.pkPtr, 40), (r.sigPtr, 2264)]

/-- The environment of the frame and the input buffers, regions 2 to 5 read-only. -/
abbrev envIn (r : Run) [Kraken.Labels] (m : MachineData) (vars : Nat → BitVec 64 := fun _ ↦ 0)
    (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine m (regsIn r) vars ret with roRegions := [2, 3, 4, 5] }

/-- The environment of turn `j` of the copy loop. -/
abbrev envTurn (r : Run) (m : MachineData) (j : Nat) : Env :=
  Env.ofMachine m [(r.sigPtr + BitVec.ofNat 64 (24 + 80 * j), 80), (r.off (2736 + 80 * j), 80)]

end

public section

variable (r : Run) [Kraken.Labels]

/-- An input buffer apart from the stack is apart from the frame and from the slots below it. -/
theorem apart_in (hpre : r.Pre) {p : BitVec 64} {len : Nat}
    (hA : Apart p len (stackBelow r.m0 xmssStack) (xmssStack + 8)) :
    Apart r.base frameRegion p len ∧ Apart (r.base - 16#64) 16 p len := by
  have hb := r.base_toNat hpre
  have hbl := r.below_toNat hpre
  have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
  simp only [Apart, Run.xmssStack_eq, Run.frameRegion_eq] at hA hbl ⊢
  omega

/-- **The frame's regions and the input buffers** are a well-formed environment. -/
theorem wfIn (hpre : r.Pre) {m : MachineData} (hk : Kept r.m0.dmem m.dmem)
    (hS : SameOutside r.m0.dmem m.dmem r.StackArea) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (envIn r m vars ret).WFRo := by
  have hw := r.frame_wf hpre hk vars ret
  obtain ⟨hpk, hpw, hpA⟩ := r.pk_pre hpre
  obtain ⟨-, hsw, hsA⟩ := r.sig_pre hpre
  have hpm : Mapped m.dmem r.pkPtr 40 := fun i hi ↦ by
    rw [r.bytesAt_entry hpre hS hpk (r.hpk ▸ hpA) (r.hpk ▸ hpw) i (by rw [r.hpk]; exact hi)]
    rfl
  have hsm : Mapped m.dmem r.sigPtr 2264 := fun i hi ↦ by
    rw [r.sig_at hpre hS i (by rw [r.hsig]; exact hi)]
    rfl
  have ⟨p0, p1⟩ := apart_in r hpre hpA
  have ⟨s0, s1⟩ := apart_in r hpre hsA
  refine Sym.Env.wf_of_ro ⟨⟨hw.mapped 0 _ _ rfl, hw.noWrap 0 _ _ rfl⟩,
    ⟨hw.mapped 1 _ _ rfl, hw.noWrap 1 _ _ rfl⟩, ⟨hw.mapped 2 _ _ rfl, hw.noWrap 2 _ _ rfl⟩,
    ⟨hw.mapped 3 _ _ rfl, hw.noWrap 3 _ _ rfl⟩, ⟨hpm, hpw⟩, ⟨hsm, hsw⟩, trivial⟩ ?_
  intro i j b b' n n' hro hne hi hj
  have hi6 : i < 6 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa using this
  have hj6 : j < 6 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simpa using this
  have hi2 : i < 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
    omega
  interval_cases i <;> interval_cases j <;> simp at hi hj <;> obtain ⟨rfl, rfl⟩ := hi <;>
    obtain ⟨rfl, rfl⟩ := hj
  all_goals first
    | exact absurd rfl hne
    | exact hw.disjoint 0 1 _ _ _ _ (by decide) rfl rfl
    | exact (hw.disjoint 0 1 _ _ _ _ (by decide) rfl rfl).symm
    | exact (r.got_apart_frame hpre (by simp)).symm
    | exact (r.got_apart_below hpre (by simp)).symm
    | assumption

/-- The GOT slots' bytes, as the symbolic states seed them. -/
theorem got_known (hpre : r.Pre) {m : MachineData} (hS : SameOutside r.m0.dmem m.dmem r.StackArea)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {l : Label} (hl : l ∈ ["memcpy", "memset"])
    {k : Nat} (hk : (envIn r m vars ret).base k = gotAddr l) :
    ∀ i < 8, (envIn r m vars ret).mem0.get?
        ((envIn r m vars ret).base k + BitVec.ofNat 64 (0 + i)) =
      some (byteOf ((Sym.label l).eval (envIn r m vars ret)) i) := by
  intro i hi
  rw [hk, Nat.zero_add]
  simpa [Sym.eval] using r.got_byte hpre hS hl hi

/-- The aliases of the frame's slots and the GOT slots hold in `envIn`. -/
theorem aliases_in {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    AllOf (fun p ↦ p.1.eval (envIn r m vars ret) =
      (envIn r m vars ret).base p.2.1 + BitVec.ofInt 64 p.2.2)
      (Run.frameAliases ++ [(.label "memcpy@GOTPCREL", 2, 0), (.label "memset@GOTPCREL", 3, 0)]) :=
  ⟨r.alias8, by
    show r.base + BitVec.ofInt 64 (-16) = (r.base - 16#64) + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 (-16) = -16#64 by decide, show BitVec.ofInt 64 0 = 0#64 by decide]
    bv_omega,
  by simp [Sym.eval, Env.base, gotAddr, gotLabel], by simp [Sym.eval, Env.base, gotAddr, gotLabel], trivial⟩

/-- **The entry's state** in the frame's and the input buffers' environment. -/
theorem match_entry (hpre : r.Pre) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    Match (envIn r r.m0 vars ret) entryS r.m0 := by
  have hS0 : SameOutside r.m0.dmem r.m0.dmem r.StackArea := fun _ _ ↦ rfl
  apply Match.withKnownBytes _ (got_known r hpre hS0 (by simp) rfl)
  apply Match.withKnownBytes _ (got_known r hpre hS0 (by simp) rfl)
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial
    trivial (aliases_in r)
  · show rspOf r.m0 = r.base + BitVec.ofInt 64 ((6648 : Nat) : Int)
    rw [BitVec.ofInt_natCast]
    exact (r.base_add_frame hpre).symm
  · show reg r.m0 .rdi = r.pkPtr + BitVec.ofInt 64 0
    simp [Run.pkPtr]
  · show reg r.m0 .rdx = r.sigPtr + BitVec.ofInt 64 0
    simp [Run.sigPtr]

/-- **A state of the frame** in the frame's and the input buffers' environment, the registers
`k` known. -/
theorem match_sig (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {k : List (Reg64 × Sym)}
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envIn r m vars ret)) k) :
    Match (envIn r m vars ret) (sigS k) m := by
  apply Match.withKnownBytes _ (got_known r hpre hF.2.2.1 (by simp) rfl)
  apply Match.withKnownBytes _ (got_known r hpre hF.2.2.1 (by simp) rfl)
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, hk⟩ trivial trivial
    (aliases_in r)
  show rspOf m = r.base + BitVec.ofInt 64 0
  simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hF.1

/-- **Turn `j` of the copy loop**: the signature's and the frame's 80 bytes are a well-formed
environment. -/
theorem wfTurn (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {j : Nat} (hj : j < 20) :
    (envTurn r m j).WF := by
  obtain ⟨_, hnw, hA⟩ := r.sig_pre hpre
  have hbl := r.below_toNat hpre
  have hb := r.base_toNat hpre
  have ho := r.off_toNat hpre (a := 2736 + 80 * j) (by omega)
  have hs : (r.sigPtr + BitVec.ofNat 64 (24 + 80 * j)).toNat = r.sigPtr.toNat + (24 + 80 * j) :=
    Sym.toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  have hmap : Mapped m.dmem (r.sigPtr + BitVec.ofNat 64 (24 + 80 * j)) 80 := fun i hi ↦ by
    rw [addr_add, r.sig_at hpre hF.2.2.1 _ (by rw [r.hsig]; omega)]
    rfl
  refine Sym.Env.wf_of ⟨⟨hmap, by dsimp only; unfold NoWrap at hnw ⊢; omega⟩,
    r.frame_mapped hpre hF.2.2.2 (by omega), trivial⟩ (List.pairwise_pair.mpr ?_)
  show Apart _ 80 _ 80
  simp only [Apart, Run.xmssStack_eq] at hA hbl ⊢
  omega

/-- **Turn `j` of the copy loop** in its environment: RDX the signature's `24 + 80 j`, RCX
`84 + 80 j`: RDX is the signature's 80 bytes, `RSP + RCX` is `2652` below the frame's. -/
theorem match_turn (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {j : Nat}
    (h2 : Run.RegIs m .rdx (r.sigPtr + BitVec.ofNat 64 (24 + 80 * j)))
    (hcx : Run.RegIs m .rcx (BitVec.ofNat 64 (84 + 80 * j))) :
    Match (envTurn r m j) turnS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
    ⟨by
      show reg m .rdx = r.sigPtr + BitVec.ofNat 64 (24 + 80 * j) + BitVec.ofInt 64 0
      rw [show reg m .rdx = _ from h2, show BitVec.ofInt 64 0 = 0#64 by decide]
      bv_omega, by
      show reg m .rsp + reg m .rcx = r.off (2736 + 80 * j) + BitVec.ofInt 64 (-((2652 : Nat) : Int))
      rw [show reg m .rsp = r.base from hF.1, show reg m .rcx = _ from hcx]
      refine alias_neg 2652 ?_
      have := r.base_toNat hpre
      bv_lin, trivial⟩

end

end NativeRustcX64.XmssVerifyProof.Parse
