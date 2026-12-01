module

public import X86.Auto.HintsPushV
public import X86.Pilot.NewCall0XPacked

/-!
# `Hints::push_packed` as views

`push_packed(name, bytes)` (`Push_packed`): `self.push(name, vec![pack_16_bytes(bytes)])`. `PreV`: the hints at RDI
as views over the window (`push_packed`'s 64 bytes, `Hints::push`'s 328 and the allocator's, with the return slot)
and the hints' header, the 16 bytes at RCX and the name read-only; pure facts. `PostV`: the push's effect
(`HintsEff`, nothing moved in from the caller: `B = (base, 0)`), the callee-saved registers and DF. `specV` bridges
from the streams-level contract (`NewCall0XPacked.Pre`/`Post`); a caller crosses the call by `HintsV.callE`.
-/

namespace X86.Auto.HintsPacked

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
open X86.Pilot.ADCallees (Strm HintsAt hBlksOf InAny)
open X86.Pilot.NewCall0XPacked (KW Fit hsP hR)
open X86.Pilot.MallocKit (W Stk)

@[expose] public section

section
variable [AllocModel]

/-- The owned cells: the window with the return slot, the hints' header. -/
def own (m : MachineData) : List Rng := [(W KW m, stack + KW + 8), (reg m .rdi, 24)]

/-- The read-only cells: the 16 bytes, the name. -/
def ro (m : MachineData) : List Rng := [(reg m .rcx, 16), (reg m .rsi, (reg m .rdx).toNat)]

/-- **`push_packed`'s precondition as views.** -/
structure PreV (hs : List Strm) (m : MachineData) : Prop where
  hv : HintsV m.dmem (own m) (ro m) (reg m .rdi) hs
  sp : stack + KW ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  fit : (reg m .rdx).toNat < 2 ^ 32 ∧ Fit 1 hs

/-- **`push_packed`'s postcondition as views**: the 16 bytes pushed onto stream `name` as one element. -/
def PostV (hs : List Strm) (m m' : MachineData) : Prop :=
  HintsEff m.dmem m'.dmem (reg m .rdi) hs (base, 0) [(W KW m, stack + KW)] (hsP hs m) ∧
    (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

/-- **The streams-level precondition from the views.** -/
theorem preV {hs : List Strm} {m : MachineData} (h : PreV hs m) : NewCall0XPacked.Pre hs m := by
  have hS := h.hv.sep
  have hpw := hS.pw
  rw [List.pairwise_append] at hpw
  obtain ⟨pO, pC, pOC⟩ := hpw
  have mW : (W KW m, stack + KW + 8) ∈ own m ++ hintsCells m.dmem (reg m .rdi) hs := by simp [own]
  have mH : (reg m .rdi, 24) ∈ own m ++ hintsCells m.dmem (reg m .rdi) hs := by simp [own]
  have mS : (reg m .rcx, 16) ∈ ro m := by simp [ro]
  have mN : (reg m .rsi, (reg m .rdx).toNat) ∈ ro m := by simp [ro]
  have c0 := hS.cell (List.mem_append_left _ mW)
  have cH := hS.cell (List.mem_append_left _ mH)
  have cS := hS.cell (List.mem_append_right _ mS)
  have cN := hS.cell (List.mem_append_right _ mN)
  have hWH : Ap (W KW m, stack + KW + 8) (reg m .rdi, 24) :=
    (List.pairwise_cons.mp pO).1 _ (List.mem_singleton_self _)
  -- every range of `hR` that holds bytes is an owned cell other than the window
  have hmem : ∀ x ∈ hR m hs, x.2 ≠ 0 → x = (reg m .rdi, 24) ∨ x ∈ hintsCells m.dmem (reg m .rdi) hs := by
    intro x hx h0
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl rfl
    · exact .inr (mem_hintsCells.mpr ⟨hx, h0⟩)
  have hin : ∀ x ∈ hR m hs, x.2 ≠ 0 → x ∈ own m ++ hintsCells m.dmem (reg m .rdi) hs := fun x hx h0 => by
    rcases hmem x hx h0 with rfl | hc
    · exact mH
    · exact List.mem_append_right _ hc
  have hWx : ∀ x ∈ hR m hs, x.2 ≠ 0 → Ap (W KW m, stack + KW + 8) x := fun x hx h0 => by
    rcases hmem x hx h0 with rfl | hc
    · exact hWH
    · exact pOC _ (by simp [own]) x hc
  have w0 : 0 < stack + KW + 8 := by omega
  have aWS : Ap (W KW m, stack + KW + 8) (reg m .rcx, 16) := hS.ro _ mW _ mS
  have aWN : Ap (W KW m, stack + KW + 8) (reg m .rsi, (reg m .rdx).toNat) :=
    hS.ro _ mW _ mN
  refine ⟨⟨h.sp, c0.1, c0.2.1, c0.2.2, h.df⟩, h.al, cS.1, cS.2.1, (aWS.apart w0 (Nat.succ_pos _)).symm, cS.2.2,
    h.hv.hat, ⟨cH.1, cH.2.1⟩, ?_, fun x hx h0 => hS.nw x (List.mem_append_left _ (hin x hx h0)),
    fun x hx h0 => ((hWx x hx h0).apart w0 (Nat.pos_of_ne_zero h0)).symm,
    fun x hx h0 _ => hS.reg x (List.mem_append_left _ (hin x hx h0)), ⟨cN.1, cN.2.1⟩,
    fun hn x hx h0 => ((hS.ro x (hin x hx h0) _ mN).apart (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero hn)).symm,
    fun hn => (aWN.apart w0 (Nat.pos_of_ne_zero hn)).symm, fun _ _ => cN.2.2, h.fit⟩
  -- the header and the blocks
  have s1 : ADCallees.Sep ([(reg m .rdi, 24)] ++ (hBlksOf m.dmem (reg m .rdi) hs).filter (fun b => b.2 != 0) ++
      []) := by
    rw [List.append_nil]
    refine adSep_of ?_
    have : ([(reg m .rdi, 24)] ++ hintsCells m.dmem (reg m .rdi) hs).Pairwise Ap :=
      List.pairwise_append.mpr ⟨List.pairwise_singleton _ _, pC, fun a ha b hb =>
        pOC a (by rw [List.mem_singleton.mp ha]; simp [own]) b hb⟩
    exact this.sublist List.filter_sublist
  have := adSep_unfilter s1
  simp only [List.append_nil, List.singleton_append] at this
  exact this

/-- **The views' postcondition from the streams-level one.** -/
theorem postV {hs : List Strm} {m m' : MachineData} (q : NewCall0XPacked.Post hs m m') : PostV hs m m' := by
  obtain ⟨hat, hsep, hnew, hlv, hsame, hsv⟩ := q
  refine ⟨⟨hat, (List.pairwise_cons.mp hsep).2, hsame.mono fun a ha => ?_, fun r hr i hi => ?_,
    fun a ha hs => hsv.2.1 a ha hs, fun a hs ha => hlv a hs ha⟩, hsv.1, hsv.2.2⟩
  · rcases ha with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inl ⟨_, List.mem_singleton_self _, h⟩)))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  · obtain ⟨hr, h0⟩ := mem_hintsCells.mp hr
    rcases (hnew r hr h0).2.2.2.2 i hi with h | h
    · exact .inl h
    · exact .inr (.inr h)

/-- **The contract as views**, from the streams-level one. -/
theorem specV [XHostV] {e : Int64} {hs : List Strm}
    (h : Spec e (NewCall0XPacked.Pre hs) (NewCall0XPacked.Post hs)) : Spec e (PreV hs) (PostV hs) :=
  (h.pre fun _ hp => preV hp).post fun _ _ _ q => postV q

end

end

end X86.Auto.HintsPacked
