module

public import X86.Auto.KOf
public import X86.Auto.ViewEntry
public import X86.Auto.ViewSpec
public meta import X86.Auto.KOfWalks
public meta import X86.Sym

/-!
# `KeccakOp::of` from a view-stated precondition

`KOf.spec` again as views: its precondition the three cells separated (`PreV`), its postcondition `PostN` over the
record's slot (`PostV`): the entry is one `At2H.entryV`, the leaf reads
the generic `V.copy_wordN`/`V.ev_loadN`.
-/

namespace X86.Auto.KOf

open X86 X86.Sym X86.Cfg X86.Code.F.Of_6f595a76 X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsModel

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat}

/-- **The precondition as views**: an `Op::Keccak` (tag 5) at RSI; the return slot, the `Op`, the `KeccakOp` slot
separated. -/
structure PreV (m : MachineData) : Prop where
  tag : (wordN m.dmem (opOf m) 1).toNat = 5
  sep : V.Sep m.dmem [(B m, 8), (opOf m, 40), (outOf m, 36)] []

/-- **The postcondition as views**: the record holds `kopOf` of the `Op`; only its 36 bytes written; `Saved`. -/
def PostV (m m' : MachineData) : Prop :=
  KRec m'.dmem (outOf m) (kopOf m.dmem (opOf m)) ∧ V.PostN m m' [(outOf m, 36)]

theorem specV (hp : Placed code k) : Spec (Host.addrOf k) PreV PostV := fun m hpre => by
  have hE : At2H k m 0 [] cE (fun _ _ => True) (entryG m 0 []) ⟨m, Host.addrOf k⟩ :=
    V.At2H.entryV hpre.sep (by decide) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)
  have hom : Mapped m.dmem (opOf m) 40 := hpre.sep.map (opOf m, 40) (by simp)
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves
    ret
    (auto_retW hE [2]
     have hS : ∀ o w, o + w ≤ 32 → wordN st'.data.dmem (outOf m + BitVec.ofNat 64 (0 + o)) w =
         wordN m.dmem (opOf m + BitVec.ofNat 64 (4 + o)) w := fun o w h =>
       V.copy_wordN hm copyA rfl (by decide) rfl hom (by omega) (by omega)
     have hF : ∀ o w, o + w ≤ 3 → wordN st'.data.dmem (outOf m + BitVec.ofNat 64 (32 + o)) w =
         wordN m.dmem (opOf m + BitVec.ofNat 64 (1 + o)) w := fun o w h =>
       V.copy_wordN hm copyB rfl (by decide) rfl hom (by omega) (by omega)
     refine ⟨h1, h2, ⟨fun i hi => ?_, ?_, ?_, ?_⟩, ?_, h3⟩
     · have := congrArg BitVec.toNat (hS (4 * i) 4 (by omega))
       rw [Nat.zero_add] at this
       exact this
     · exact congrArg BitVec.toNat (hF 0 1 (by omega))
     · exact congrArg BitVec.toNat (hF 1 1 (by omega))
     · exact congrArg BitVec.toNat (hF 2 1 (by omega))
     · refine h4.mono fun a h => ?_
       rcases h with h | ⟨r, hr, b, n, hb, h⟩
       · exact absurd (foot_nil h) (by unfold InRange; omega)
       · rw [List.mem_singleton] at hr
         subst hr
         have hb' : some (outOf m, 36) = some (b, n) := hb
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
         exact ⟨_, List.mem_singleton_self _, h⟩)
    trap
    (have ht : (Sym.load 1 0 1).eval (cE.envAt k (entryG m 0 []) m) = 5#64 := by
       rw [V.ev_loadN (b := opOf m) rfl hom (by omega), BitVec.add_zero]
       apply BitVec.eq_of_toNat_eq
       simpa using hpre.tag
     auto_no [ht]
     rw [ht] at hc
     revert hc
     decide +kernel)

end

end

end X86.Auto.KOf
