module

public import X86.Auto.ApMS9
public meta import X86.Auto.ApMS9
public meta import X86.Sym

/-!
# `apply_map`: the end of turn 1's coefficient
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem xor_ev [Labels] (env : Env) (a b : Sym) :
    (Sym.bin BinOp.xor Width.W64 a b).eval env = a.eval env ^^^ b.eval env := by
  simp [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- The next coefficient of turn 1: no wrap, the index plus one, still below 8. -/
theorem nxt1 (hpre : PreV m) {g18 g21 : BitVec 64} (h18 : g18 = chA m)
    (h1 : g21.toNat = (chA m).toNat + 16 * (0 + ((g21.toNat - (chA m).toNat) / 16)))
    (h2 : (g21.toNat - (chA m).toNat) / 16 < 8)
    (hne : ¬(16 + g21.toNat) % 18446744073709551616 = (g18.toNat + 128) % 18446744073709551616) :
    (16#64 + g21).toNat = 16 + g21.toNat ∧ ((16#64 + g21).toNat - (chA m).toNat) / 16 =
      (g21.toNat - (chA m).toNat) / 16 + 1 ∧ (g21.toNat - (chA m).toNat) / 16 + 1 < 8 := by
  have hnw := chNw hpre
  subst h18
  have e : (16#64 + g21).toNat = 16 + g21.toNat := by
    rw [BitVec.toNat_add]
    have : (16#64).toNat = 16 := rfl
    omega
  exact ⟨e, by rw [e]; omega, by omega⟩

/-- Turn 1's last coefficient: the index is 7. -/
theorem end17 (hpre : PreV m) {g18 g21 : BitVec 64} (h18 : g18 = chA m)
    (h1 : g21.toNat = (chA m).toNat + 16 * (0 + ((g21.toNat - (chA m).toNat) / 16)))
    (h2 : (g21.toNat - (chA m).toNat) / 16 < 8)
    (heq : (16 + g21.toNat) % 18446744073709551616 = (g18.toNat + 128) % 18446744073709551616) :
    (g21.toNat - (chA m).toNat) / 16 = 7 := by
  have hnw := chNw hpre
  subst h18
  omega

theorem s10 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 280 [] c10 (fun g' d => IQ m g' d ∧ IZ m g' d) g st) :
    Eventually stepX (fun st' => Ret m st' ∨
      (∃ g', At2H k m 280 [] c9 (IQ m) g' st' ∧ (g' 30).toNat = (g 30).toNat + 1 ∧ g' 21 = g 21) ∨
      ∃ g', At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g' st' ∧ jN m 1 g' = jN m 1 g + 1) st := by
  obtain ⟨⟨hK, hW, h21, hj, hacc, hprod, hk30, hbase, hfl⟩, hz0, hz1⟩ := id hA.p
  have hnw := chNw hpre
  have hh1 := h21
  have hh2 := hj
  rw [jN1] at hh1 hh2
  rw [oT1] at hh1
  have hg18 : (g 18).toNat = (chA m).toNat := by rw [hK.1]
  have hcn : (BinOp.add.apply Width.W32 (g 30) 1#64).toNat = (g 30).toNat + 1 := add32 _ hk30
  refine At2H.walkA hp hA rfl (halF hpre) w10 (by walk_ret) ?_
  auto_leaves ret (
    auto_retW hA []
    have hcc := hc
    conds hc []
    have e7 : jN m 1 g = 7 := by
      rw [jN1]
      exact end17 hpre hK.1 hh1 hh2 (by assumption)
    have a7 : (g 22, g 23) = (stg m 0 8 (mid m) 7).1 := by
      have := hacc; rw [e7] at this; exact this
    have p7 : (g 40, g 41) = mulP (chP m (0 + 7)).1 (chP m (0 + 7)).2 (stg m 0 8 (mid m) 7).2.1
        (stg m 0 8 (mid m) 7).2.2 := by
      have := hprod; rw [e7] at this; exact this
    have hfin := accS m 0 8 (mid m) 7 (stg m 0 8 (mid m) 7).2.1 (stg m 0 8 (mid m) 7).2.2 a7 rfl p7
    refine .inl ⟨h1, h2, ⟨⟨Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel)), h3⟩, ?_, ?_⟩⟩
    · have e := hm.regs .rax (.bin .xor .W64 (.var 22) (.var 40)) (by decide +kernel)
      rw [xor_ev, ev_var, ev_var] at e
      exact e.trans (congrArg Prod.fst hfin)
    · have e := hm.regs .rdx (.bin .xor .W64 (.var 23) (.var 41)) (by decide +kernel)
      rw [xor_ev, ev_var, ev_var] at e
      exact e.trans (congrArg Prod.snd hfin)) cut (
    cut_to [c9 => (
        auto_toH hA c9 (IQ m) [] with k7 pre (
          have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel)))
        · generalize hG : edgeG k7 c10 c9 w10.S0 (c10.envAt k g st.data) = G
          have e18 : G 18 = g 18 := by rw [← hG]; rfl
          have e19 : G 19 = g 19 := by rw [← hG]; rfl
          have e20 : G 20 = g 20 := by rw [← hG]; rfl
          have e21 : G 21 = g 21 := by rw [← hG]; rfl
          have e22 : G 22 = g 22 := by rw [← hG]; rfl
          have e23 : G 23 = g 23 := by rw [← hG]; rfl
          have e32 : G 32 = g 32 := by rw [← hG]; rfl
          have e40 : G 40 = g 40 := by rw [← hG]; rfl
          have e41 : G 41 = g 41 := by rw [← hG]; rfl
          have e24 : G 24 = word st.data.dmem (W m + BitVec.ofNat 64 32) := by
            rw [← hG]; exact ldF hpre hA rfl (by decide)
          have e25 : G 25 = word st.data.dmem (W m + BitVec.ofNat 64 40) := by
            rw [← hG]; exact ldF hpre hA rfl (by decide)
          have e30 : G 30 = BinOp.add.apply Width.W32 (g 30) 1#64 := by rw [← hG]; rfl
          have hcnt := add32 (g 30) hk30
          have hj1 : jN m 1 G = jN m 1 g := by unfold jN; rw [e21]
          have hc8 : ¬ (g 30).toNat + 1 = 8 := by
            intro h; apply hc; rw [hcnt]; omega
          refine ⟨⟨by rw [e18]; exact hK.1, by rw [e19]; exact hK.2.1, by rw [e20]; exact hK.2.2⟩, hW', ?_, ?_, ?_,
            ?_, ?_, ?_, ?_⟩
          · rw [e21, hj1]; exact h21
          · rw [hj1]; exact hj
          · rw [hj1, e22, e23]; exact hacc
          · rw [hj1, e40, e41]; exact hprod
          · rw [e30, hcnt]; omega
          · rw [e24, e25, e30, hcnt, hj1]
            show _ = sqP (sqn (g 30).toNat _)
            rw [← hbase]
            exact Prod.ext hz0 hz1
          · unfold FlagOK; rw [e32]; exact hfl
        · exact fun q hq => nomatch hq),
      c7 => (
        auto_toH hA c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') [jN1, BitVec.toNat_add] with k0' pre (
          have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))
          conds hc []
          obtain ⟨ea, ej, hlt⟩ := nxt1 hpre hK.1 hh1 hh2 (by assumption)
          have hk7 : (g 30).toNat = 7 := by have := add32 (g 30) hk30; omega)
        · generalize hG : edgeG k0' c10 c7 w10.S3 (c10.envAt k g st.data) = G
          have e18 : G 18 = g 18 := by rw [← hG]; rfl
          have e19 : G 19 = g 19 := by rw [← hG]; rfl
          have e20 : G 20 = g 20 := by rw [← hG]; rfl
          have e21 : G 21 = 16#64 + g 21 := by rw [← hG]; rfl
          have e22 : G 22 = BinOp.xor.apply Width.W64 (g 22) (g 40) := by rw [← hG]; rfl
          have e23 : G 23 = BinOp.xor.apply Width.W64 (g 23) (g 41) := by rw [← hG]; rfl
          have e24 : G 24 = word st.data.dmem (W m + BitVec.ofNat 64 32) := by
            rw [← hG]; exact ldF hpre hA rfl (by decide)
          have e25 : G 25 = word st.data.dmem (W m + BitVec.ofNat 64 40) := by
            rw [← hG]; exact ldF hpre hA rfl (by decide)
          obtain ⟨ea2, ej2, hlt2⟩ := nxt1 hpre hK.1 hh1 hh2 (by assumption)
          have hj1 : jN m 1 G = jN m 1 g + 1 := by rw [jN1, jN1, e21]; exact ej2
          rw [xor_apply] at e22 e23
          rw [hk7] at hbase
          have hbase' : (g 24, g 25) = sqn 7 (stg m 0 8 (mid m) (jN m 1 g)).2 := hbase
          have hacc' := accS m 0 8 (mid m) (jN m 1 g) (SG m 1 (jN m 1 g)).2.1 (SG m 1 (jN m 1 g)).2.2 hacc rfl hprod
          have hG21 : (G 21).toNat = (chA m).toNat + 16 * (oT 1 + jN m 1 G) := by
            rw [hj1, jN1, e21, ea2, oT1]
            try simp only [oT1] at h21
            omega
          refine ⟨⟨by rw [e18]; exact hK.1, by rw [e19]; exact hK.2.1, by rw [e20]; exact hK.2.2⟩, hW', hG21, ?_,
            ?_, ?_⟩
          · rw [hj1]; exact hlt2
          · rw [hj1, e22, e23]; exact hacc'
          · rw [hj1, e24, e25]
            show _ = sqn 8 (stg m 0 8 (mid m) (jN m 1 g)).2
            show _ = sqP (sqn 7 (stg m 0 8 (mid m) (jN m 1 g)).2)
            rw [← hbase']
            exact Prod.ext hz0 hz1
        · conds hc []
          obtain ⟨ea2, ej2, hlt2⟩ := nxt1 hpre hK.1 hh1 hh2 (by assumption)
          exact elC7 (x := (g 18, 256)) rfl (by
            show Within (16#64 + g 21) 16 (g 18) 256
            unfold Within
            rw [ea2]
            omega)),
      c6 => (
        auto_no [FlagOK]
        exact flag0 _ hfl hc.1)])

end

end

end X86.Auto.ApM
