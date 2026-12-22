module

public import ProverAsm.Layout.X64.Frag.Cuts
public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Contract.Layout.X64

/-!
# The `layout_of` fragment's start: `LayoutOfFragPre` is at the cut `c0`

At the fragment's start `m` (`proveLayoutOfLoc`, directive 69), the machine is at `c0` (`start_at`), as a
function entered from `m` with `fsz = 8`: ghost 17, region 0's base, is RSP − 8, so that frame slot `o(%rsp)` is
offset `o + 8` of region 0. The ghosts (`startG`): below 18 the fixed ones (`fixedG`); 18 to 20 the bases of the
program's word, the execution's bytes `24` to `248` (`execReads`) and the result.

The regions (`lfRegions`) are what `LayoutOfFragPre` states of them: the frame (`FragmentFrame`, its return slot
from the stack), the bytes read and the result (mapped, `Regions`, apart from the frame). The outer memory `Out`
is a parameter, apart from them.
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (word_frameAt inRange_add)

@[expose] public section

/-- The ghosts at the start `m`: the fixed ones, the bases of the program's word, the execution's bytes read and
the result. -/
def startG (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 8 j else
  match j with
  | 18 => off (reg m .rsi) 16
  | 19 => (execReads m).1
  | 20 => reg m .r14
  | _ => 0

/-- The regions of every cut at the start `m`: the frame from RSP − 8, the program's word, the execution's bytes
read, the result. -/
def lfRegions (m : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m - BitVec.ofNat 64 8, 2896), (off (reg m .rsi) 16, 8), execReads m, (reg m .r14, 16)]

theorem c0_regions (m : MachineData) : c0.regions (startG m) = lfRegions m := rfl

/-- The regions other than the frame: the bytes read and the result. -/
theorem lfRegions_tail (m : MachineData) :
    (lfRegions m).tail = proveLayoutOfLoc.reads m ++ [(proveLayoutOfLoc.result m, 16)] := rfl

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {pool wp cell : BitVec 64} {T : Nat}
  {sc : Scratches} {m : MachineData}

/-- **A region of `LayoutOfFragPre` apart from the frame** with its return slot: apart from the frame's bytes
(`RegionsApart`) and off the stack (`OffStack`, which holds the return slot). -/
theorem frame_apart (h : LayoutOfFragPre rt S σ pool wp cell T sc proveLayoutOfLoc m) (hS : 8 ≤ S)
    {r : BitVec 64 × Nat} (hr : r ∈ (proveLayoutOfLoc.result m, 16) :: proveLayoutOfLoc.reads m) (hn : 0 < r.2) :
    Apart (rspOf m - BitVec.ofNat 64 8) 2896 r.1 r.2 := by
  obtain ⟨-, -, hF, hRt, -, -, ⟨hreg, -⟩, hap, -⟩ := h
  have hoff : OffStack m S r.1 r.2 := (hreg r (by
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact List.mem_append_right _ hr)).1
  have hstk := hRt.1
  have h8 := hF.1
  have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hfb := Fragment.fragBase_toNat (m := m) h8
  have hsub := Fragment.sub_toNat hstk.1
  refine Fragment.apart_of_disjoint (by decide) hn (by unfold NoWrap; rw [hfb]; omega) hoff.1 fun p h1 h2 => ?_
  rw [inRange_iff (by rw [hfb]; omega), hfb] at h1
  by_cases hp : (rspOf m).toNat ≤ p.toNat
  · have hin : InRange (rspOf m) 2888 p := (inRange_iff (by omega)).mpr ⟨hp, by omega⟩
    exact hap p ⟨r, hr, h2⟩ ⟨_, List.mem_singleton_self _, hin⟩
  · have hap2 := hoff.2
    rw [inRange_iff hoff.1] at h2
    unfold Apart at hap2
    rw [hsub] at hap2
    omega

end

/-! ## The start -/

section
variable [Host]

theorem c0_env_regions (m d : MachineData) (k : Nat) :
    (c0.envAt k (startG m) d).regions = lfRegions m := rfl

/-- **The fragment's start is at `c0`**: from `LayoutOfFragPre` (with at least 8 bytes of stack, the return slot
below RSP), at directive 69 of code placed at `k`, as a function entered from `m` with `fsz = 8`, the ghosts
`startG m`, an outer memory `Out` apart from the cut's regions, any heap part `H` and facts `P` that hold at the
start. -/
theorem start_at {rt : Runtime} {S : Nat} {σ : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches}
    {m : MachineData} {k : Nat} (h : LayoutOfFragPre rt S σ pool wp cell T sc proveLayoutOfLoc m) (hS : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hOut : ∀ p, Out p → ¬ InRegions (lfRegions m) p) (hP : P (startG m) m) :
    At2 k m 8 Out H c0 P (startG m) ⟨m, Host.addrOf (k + c0.i)⟩ := by
  have hap0 := fun r hr hn => frame_apart h hS (r := r) hr hn
  obtain ⟨-, -, hF, hRt, hrm, hresm, ⟨hreg, hpw⟩, -⟩ := h
  have hstk := hRt.1
  have hfm : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 2896 := hF.mapped hstk hS
  have hmap : Mapped m.dmem (rspOf m) 2888 := hF.2.2.1
  have h8 := hF.1
  have hnw0 : NoWrap (rspOf m - BitVec.ofNat 64 8) 2896 := hF.noWrap
  -- the regions but the frame: in `Regions`, so not wrapping and pairwise apart
  have hrs : ∀ r ∈ (proveLayoutOfLoc.result m, 16) :: proveLayoutOfLoc.reads m,
      r ∈ [(proveLayoutOfLoc.layout m, 208), (proveLayoutOfLoc.rowsArg m, 48), (proveLayoutOfLoc.result m, 16)] ++
        proveLayoutOfLoc.reads m := fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact List.mem_append_right _ hr
  have hreg' : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (lfRegions m)[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m - BitVec.ofNat 64 8 ∧ n = 2896) ∨
        (0 < r ∧ (b, n) ∈ (proveLayoutOfLoc.result m, 16) :: proveLayoutOfLoc.reads m ∧ 0 < n) := by
    intro r b n hr
    match r, hr with
    | 0, hr => cases hr; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, hr => cases hr; exact .inr ⟨by omega, List.mem_cons_of_mem _ List.mem_cons_self, by omega⟩
    | 2, hr => cases hr; exact .inr ⟨by omega,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by decide⟩
    | 3, hr => cases hr; exact .inr ⟨by omega, List.mem_cons_self, by omega⟩
    | _ + 4, hr => cases hr
  -- the result apart from the bytes read (`Regions`' list: layout, rows, result, program word, execution)
  have hrp : Apart (reg m .r14) 16 (off (reg m .rsi) 16) 8 :=
    List.pairwise_iff_getElem.mp hpw 2 3 (by simp [proveLayoutOfLoc]) (by simp [proveLayoutOfLoc]) (by decide)
  have hre : Apart (reg m .r14) 16 (execReads m).1 (execReads m).2 :=
    List.pairwise_iff_getElem.mp hpw 2 4 (by simp [proveLayoutOfLoc]) (by simp [proveLayoutOfLoc]) (by decide)
  have hsym : ∀ {a b : BitVec 64} {n n' : Nat}, Apart a n b n' → Apart b n' a n := fun h => by
    unfold Apart at h ⊢; omega
  have hwf : (c0.envAt k (startG m) m).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    · rw [c0_env_regions] at hr
      rcases hreg' r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, hm, -⟩
      · exact hnw0
      · exact (hreg _ (hrs _ hm)).1.1
    · rw [c0_env_regions] at hr
      rcases hreg' r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, hm, -⟩
      · exact hfm i hi
      · rcases List.mem_cons.mp hm with he | hm
        · cases he; exact hresm i hi
        · exact hrm _ hm i hi
    · rw [c0_env_regions] at hr hr'
      have hro : r ∉ [1, 2] := hro
      have hfr : ∀ (r' : Nat) (b' : BitVec 64) (n' : Nat), (lfRegions m)[r']? = some (b', n') → r' ≠ 0 →
          Apart (rspOf m - BitVec.ofNat 64 8) 2896 b' n' := fun r' b' n' hr' h0 => by
        rcases hreg' r' b' n' hr' with ⟨rfl, -⟩ | ⟨-, hm', hn'⟩
        · exact absurd rfl h0
        · exact hap0 _ hm' hn'
      match r, r', hr, hr' with
      | 0, r', hr, hr' => cases hr; exact hfr r' b' n' hr' (Ne.symm hne)
      | 1, _, _, _ => exact absurd (by simp) hro
      | 2, _, _, _ => exact absurd (by simp) hro
      | 3, 0, hr, hr' => cases hr; cases hr'; exact hsym (hfr 3 _ _ rfl (by decide))
      | 3, 1, hr, hr' => cases hr; cases hr'; exact hrp
      | 3, 2, hr, hr' => cases hr; cases hr'; exact hre
      | 3, 3, _, _ => exact absurd rfl hne
      | 3, _ + 4, _, hr' => cases hr'
      | _ + 4, _, hr, _ => cases hr
  have hb : ∀ r b n, (c0.envAt k (startG m) m).regions[r]? = some (b, n) →
      (c0.envAt k (startG m) m).base r = b := fun r b n hr => by
    show (((c0.envAt k (startG m) m).regions[r]?).map (·.1)).getD 0 = b
    rw [hr]; rfl
  have hb0 : (c0.envAt k (startG m) m).base 0 = rspOf m - BitVec.ofNat 64 8 := hb 0 _ 2896 rfl
  have hb1 : (c0.envAt k (startG m) m).base 1 = off (reg m .rsi) 16 := hb 1 _ 8 rfl
  have hb2 : (c0.envAt k (startG m) m).base 2 = (execReads m).1 := hb 2 _ 224 rfl
  have hb3 : (c0.envAt k (startG m) m).base 3 = reg m .r14 := hb 3 _ 16 rfl
  have hfix : Fixed m 8 (startG m) :=
    ⟨fun r => by
      show (if r.idx < 18 then fixedG m 8 r.idx else _) = _
      simp only [show r.idx < 18 by cases r <;> decide, ↓reduceIte]
      exact fixedG_reg m 8 r, rfl, BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => by simp [c0] at hq)
    (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq),
    Kept.refl _, SameOutside.refl _ _, fun r b n hr _ i hi hO => ?_, fun r hr => by simp [c0] at hr, hP⟩
  · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m = (c0.envAt k (startG m) m).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .rsi = (c0.envAt k (startG m) m).base 1 + BitVec.ofInt 64 (-16)
      rw [hb1]
      show reg m .rsi = reg m .rsi + BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16)
      bv_omega
    · show reg m .r14 = (c0.envAt k (startG m) m).base 3 + BitVec.ofInt 64 0
      rw [hb3]
      exact (BitVec.add_zero _).symm
    all_goals exact (hfix.regs _).symm
  · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    show m.dmem.get? ((c0.envAt k (startG m) m).base 0 + BitVec.ofNat 64 (200 + i)) =
      some (byteOf ((c0.envAt k (startG m) m).base 2 + BitVec.ofInt 64 (-24)) i)
    rw [hb0, hb2, Fragment.fragBase_add m (by omega), show 200 + i - 8 = 192 + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    have hex : (execReads m).1 + BitVec.ofInt 64 (-24) = word m.dmem (frameAt m 192) := by
      show execAt m + BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = _
      rw [show execAt m + BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = execAt m by bv_omega]
      show BitVec.ofNat 64 (frameWord m 192) = _
      rw [← word_frameAt hmap (o := 192) (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hex]
    exact get?_of_word (hmap.shift (o := 192) (n' := 8) (by omega)) hi
  · rw [c0_regions] at hr
    have hn : n ≤ 2896 := by
      rcases hreg' r b n hr with ⟨-, -, rfl⟩ | ⟨-, hm, -⟩
      · omega
      · simp only [proveLayoutOfLoc, execReads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        omega
    exact hOut _ hO ⟨(b, n), List.mem_of_getElem? hr, inRange_add b hi (by omega)⟩

end

end

end ProverAsm.Layout.X64.Frag
