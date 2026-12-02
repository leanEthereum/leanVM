module

public import NativeRustcArm.Code.Xmss.WotsLeaf.Names
public import NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.TopTurn
public import NativeRustcArm.XmssVerify.BotLeaf
meta import NativeRustcArm.Code.Xmss.XmssVerify
public meta import NativeRustcArm.XmssVerify.Parse

/-!
# `xmss_verify`: the top layer

Block 12: `wots_leaf` of the bottom root on layer `1` with the leaf index shifted by 16
(`lsr w19, w19, #16`); block 13: its tag, to the rejection if `0`; block 14: the leaf into `x9`,
`x8`, the path loop's registers. The path loop (`topLoop`: 16 turns of `topTurn`). `top`: from
block 12 with the bottom root to the rejection if the top layer has no root, else to block 22 with
its root.
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym NativeRustcArm LeanVM.Protocol.KeccakHash NativeRustc NativeRustc.Xmss

set_option Elab.async false

@[expose] public section

/-- The registers block 12 knows. -/
def known12 : List (XReg × Sym) := [(.X21, .ptr 0 0), (.X24, .ptr 0 2448)]

sym_block b12_exec := exec b12 (stF0 known12)

/-- The symbolic state after block 12. -/
def st12 : SState := ((exec b12 (stF0 known12)).getD (stF0 [], .fall)).1

theorem b12_exec' : exec b12 (stF0 known12) = some (st12, .call NativeRustcArm.Xmss.WotsLeaf.entryLabel) := by
  rw [b12_exec]
  rfl

/-- The top layer's key index: bits 16 to 31 of the leaf index in `x19`. -/
def li1Sym : Sym := .un (.ubfm 16 31) .W32 (.reg .X19)

theorem st12_facts : st12.reg .X0 = some (.ptr 0 2960) ∧ st12.reg .X1 = some (.ptr 0 16) ∧
    st12.reg .X2 = some (.lit 1) ∧ st12.reg .X3 = some li1Sym ∧
    st12.reg .X4 = some (.ptr 0 2506) ∧ st12.reg .X5 = some (.lit 16) ∧
    st12.reg .X6 = some (.ptr 0 2428) ∧ st12.reg .X7 = some (.ptr 0 1500) ∧
    st12.reg .X19 = some li1Sym ∧ st12.sp = .ptr 0 0 ∧ st12.reg .X29 = some (.reg .X29) ∧
    st12.mem = [] ∧ st12.reg .X21 = some (.ptr 0 0) ∧ st12.reg .X22 = some (.reg .X22) := by
  decide +kernel

sym_block b13_exec := exec b13 (stF0 [])

/-- The symbolic state after block 13. -/
def st13 : SState := ((exec b13 (stF0 [])).getD (stF0 [], .fall)).1

theorem b13_exec' : exec b13 (stF0 []) =
    some (st13, .cond (.cmp .eq .W32 (.load 0 2960 1) (.lit 0)) NativeRustcArm.Xmss.XmssVerify.label_7) := by
  rw [b13_exec]
  rfl

theorem st13_facts : st13.mem = [] ∧ st13.sp = .ptr 0 0 ∧ st13.reg .X29 = some (.reg .X29) ∧
    (∀ r ∈ [XReg.X19, .X21, .X22], st13.reg r = some (.reg r)) := by
  decide +kernel

sym_block b14_exec := exec b14 (stF0 [])

/-- The symbolic state after block 14. -/
def st14 : SState := ((exec b14 (stF0 [])).getD (stF0 [], .fall)).1

theorem b14_exec' : exec b14 (stF0 []) = some (st14, .fall) := by
  rw [b14_exec]
  rfl

/-- The registers block 14 sets for the top path loop. -/
def known14 : List (XReg × Sym) :=
  [(.X20, .ptr 0 2568), (.X23, .lit 1), (.X24, .ptr 0 2528), (.X25, .lit 3), (.X26, .lit 1)]

theorem st14_facts : st14.sp = .ptr 0 0 ∧ st14.reg .X29 = some (.reg .X29) ∧ st14.mem = [] ∧
    (∀ p ∈ known14, st14.reg p.1 = some p.2) ∧
    (∀ r ∈ [XReg.X21, .X22], st14.reg r = some (.reg r)) ∧
    st14.reg .X19 = some (.un .trunc .W32 (.reg .X19)) ∧
    st14.reg .X9 = some (.load 0 3019 8) ∧ st14.reg .X8 = some (.load 0 3027 8) := by
  decide +kernel

end

public section

variable [ElfHost] {w : XmssInput} {m₀ : MachineData}

/-- **The top path loop**: from its head with the leaf, after 16 turns at block 22 with the
root. -/
theorem topLoop {sec k : Nat} (hp : PlacedIn code sec k) (Cs : Callees) (P : Pre w m₀) {st : MachineState}
    (hpc : st.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b15Offset)) {lf : List UInt8} (hl : lf.length = 16)
    (h : TopAt w m₀ st.data 0 lf) :
    Eventually (elfStep1 ElfHost.exe) (fun st' => st'.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b22Offset) ∧
      TopAt w m₀ st'.data 16 (fold (pp w) 1 (li1 w).toNat (topL w).path lf 16)) st :=
  Sym.loop (I := fun n s => ∃ z, z + n = 16 ∧ 0 < n ∧ s.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b15Offset) ∧
      TopAt w m₀ s.data z (fold (pp w) 1 (li1 w).toNat (topL w).path lf z))
    (fun n s ⟨z, hn, hn0, hpc, h⟩ => NativeRustcArm.Eventually.mono_elf
      (topTurn hp Cs P (by omega) hpc (length_fold hl z) h) fun s' h' => by
        rcases h' with ⟨hlt, hpc', h'⟩ | ⟨heq, hpc', h'⟩
        · exact Or.inr ⟨n - 1, by omega, z + 1, by omega, by omega, hpc', by
            rw [fold_succ]; exact h'⟩
        · refine Or.inl ⟨hpc', ?_⟩
          obtain rfl : z = 15 := by omega
          rw [show fold (pp w) 1 (li1 w).toNat (topL w).path lf 16 =
            topStep w (fold (pp w) 1 (li1 w).toNat (topL w).path lf 15) 15 from fold_succ 15]
          exact h')
    (n := 16) ⟨0, rfl, by decide, hpc, h⟩

omit [ElfHost] in
theorem regBytes_inj {a b : BitVec 64} (h : regBytes a = regBytes b) : a = b := by
  rw [← ofBytes_regBytes a, h, ofBytes_regBytes]

/-- **The top layer**: from block 12 with the bottom root, the rejection if the top layer has no
root, else block 22 with the root. -/
theorem top {sec k : Nat} (hp : PlacedIn code sec k) (Cs : Callees) (P : Pre w m₀) {st : MachineState}
    (hpc : st.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b12Offset)) {r0 : List UInt8} (hl0 : r0.length = 16)
    (h : BotAt w m₀ st.data 16 r0) {R : MachineState → Prop}
    (hnone : layerRoot (pp w) 1 (li1 w) r0 (topL w) = none →
      ∀ st' : MachineState, st'.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b23Offset) → Common m₀ st'.data →
        Eventually (elfStep1 ElfHost.exe) R st')
    (hsome : ∀ x r, layerRoot (pp w) 1 (li1 w) r0 (topL w) = some (x, r) →
      ∀ st' : MachineState, st'.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b22Offset) → TopAt w m₀ st'.data 16 r →
        Eventually (elfStep1 ElfHost.exe) R st') :
    Eventually (elfStep1 ElfHost.exe) R st := by
  have C := h.common
  -- Block 12.
  have hwf := frame_wf P C
  have hm := match_stF0 P C (known := known12) ⟨h.x21.trans (eval_ptr0 _).symm,
    h.x24.trans (eval_ptr0 _).symm, trivial⟩
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g19, gsp, g29, gmem, g21, g22⟩ := st12_facts
  refine call_step_elf (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) b12_exec' hwf hpc hm
    fun t1 hpc1 hm1 => ?_
  change Match _ st12 t1.data at hm1
  have C1 := Common.block P C hwf hm hm1 (by rw [gsp]; rfl) rfl g29 (by simp [writesIn, gmem])
    (fun x _ _ => by rw [gmem]; rfl)
  have hd1 : t1.data.dmem = st.data.dmem := hm1.dmem_eq hwf gmem
  have hreg1 : ∀ {r : XReg} {v : Sym}, st12.reg r = some v →
      (t1.data.regs.getXReg r).toBitVec = v.eval (Env.ofMachine st.data [(ad m₀ fb, 3424)]) :=
    fun hr => hm1.regs _ _ hr
  have hli1 : (li1Sym.eval (Env.ofMachine st.data [(ad m₀ fb, 3424)])).toNat = (li1 w).toNat := by
    rw [li1_toNat]
    show (UnOp.apply (.ubfm 16 31) .W32 (st.data.regs.getXReg .X19).toBitVec).toNat = _
    rw [ubfm16_toNat, h.x19, BitVec.toNat_ofNat]
    have := (li w).toNat_lt
    omega
  have h3 : t1.data.regs.X3.toUInt32 = li1 w := by
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32,
      show t1.data.regs.X3.toNat = (t1.data.regs.getXReg .X3).toBitVec.toNat from rfl,
      hreg1 g3, hli1]
    have := (li1 w).toNat_lt
    omega
  have hrand : BytesAt t1.data.dmem (ad m₀ (fb + 2428)) (topL w).randomizer := by
    have := layer_rand (w := w) (c := 1204) (by decide) h.layers.right
    rw [bottomL_memBytes, ad_add, ad_add] at this
    rw [hd1]
    exact this
  have hvals := layer_values (w := w) (c := 1204) (by decide) h.layers.right
  rw [bottomL_memBytes, ad_add, ad_add,
    show fb + 44 + 1200 + 256 = fb + 1500 by rw [Nat.add_assoc, Nat.add_assoc]] at hvals
  change _ = (topL w).chainValues at hvals
  rw [← hd1] at hvals
  -- `wots_leaf` of the bottom root.
  refine wotsCall Cs P hpc1.1 hpc1.2 C1 (o6 := 2428) (o7 := 1500)
    ((hreg1 g0).trans (eval_ptr0 _)) ((hreg1 g1).trans (eval_ptr0 _))
    (toNat_lit (hreg1 g2) (by decide)) h3 ((hreg1 g4).trans (eval_ptr0 _))
    (toNat_lit (hreg1 g5) (by decide)) ((hreg1 g6).trans (eval_ptr0 _))
    ((hreg1 g7).trans (eval_ptr0 _)) (wotsInput P C1 rfl (by omega) (by fbo) (by decide))
    (by decide) (by decide)
    (hd1 ▸ pp_at h.pk) (length_pp w) (hd1 ▸ h.cur) hl0 hrand
    (length_rand (by decide)) hvals fun t2 hpc2 C2 hs2 hout hsm2 => ?_
  have k2 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2960 →
      BytesAt t1.data.dmem (ad m₀ (fb + o)) bs → BytesAt t2.data.dmem (ad m₀ (fb + o)) bs :=
    fun ho hb => keep_callR P C1 le_rfl (by decide) hsm2 hb (by omega) (Or.inl ho)
  have hreg2 : ∀ {r : XReg}, r ∈ [XReg.X19, .X21, .X22] →
      t2.data.regs.getXReg r = t1.data.regs.getXReg r := fun hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact hs2.1 _ rfl
  -- Block 13: the tag.
  have hmap : Mapped t2.data.dmem (ad m₀ (fb + 2960)) 75 := C2.mapped P (by fbo)
  obtain ⟨m6, sp6, z6, sr⟩ := st13_facts
  cases hW : wotsLeaf (pp w) 1 (li1 w) r0 (topL w).randomizer (topL w).chainValues with
  | none =>
    rw [hW] at hout
    obtain ⟨rest, hb⟩ := out_none hmap hout
    refine tagBlock P (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) b13_exec' m6 sp6 z6 rfl
      (hpc2.trans rfl) C2 trivial hb fun t3 hpc3 C3 _ _ => ?_
    simp only [ite_true] at hpc3
    exact hnone (by rw [layerRoot_eq, hW]; rfl) t3
      (hpc3.trans (hp.label NativeRustcArm.Xmss.XmssVerify.label_7_at)) C3
  | some xl =>
    obtain ⟨x, lf⟩ := xl
    rw [hW] at hout
    obtain ⟨hxl, hll⟩ := wotsLeaf_some hW
    obtain ⟨tag, htag, hb⟩ := out_some hmap hout
    refine tagBlock P (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) b13_exec' m6 sp6 z6 rfl
      (hpc2.trans rfl) C2 trivial hb fun t3 hpc3 C3 hd3 hr3 => ?_
    simp only [htag, ite_false] at hpc3
    have hleaf : BytesAt t3.data.dmem (ad m₀ (fb + 3019)) lf := by
      have h1 : BytesAt t2.data.dmem (ad m₀ (fb + 2961)) (x ++ lf) := by
        have := hb.drop (n := 1) (by simp)
        rwa [ad_add] at this
      have h2 := h1.drop (n := 58) (by simp [hxl])
      rw [List.drop_left' hxl, ad_add] at h2
      rw [hd3]
      exact h2
    -- Block 14.
    have hwf3 := frame_wf P C3
    have hm3 := match_stF0 P C3 (known := []) trivial
    obtain ⟨f_sp, f29, fmem, fk, fr, f19, f9, f8⟩ := st14_facts
    refine fall_step_elf (b14_in_code.trans hp.1 (List.cons_ne_nil _ _)) b14_exec' hwf3
      (hpc3.trans rfl) hm3 fun t4 hpc4 hm4 => ?_
    change Match _ st14 t4.data at hm4
    have C4 := Common.block P C3 hwf3 hm3 hm4 (by rw [f_sp]; rfl) rfl f29
      (by simp [writesIn, fmem]) (fun x _ _ => by rw [fmem]; rfl)
    have hd4 : t4.data.dmem = t3.data.dmem := hm4.dmem_eq hwf3 fmem
    have hk14 : ∀ {p : XReg × Sym}, p ∈ known14 →
        (t4.data.regs.getXReg p.1).toBitVec = p.2.eval (Env.ofMachine t3.data [(ad m₀ fb, 3424)]) :=
      fun hp' => hm4.regs _ _ (fk _ hp')
    have hold : ∀ {r : XReg}, r ∈ [XReg.X21, .X22] →
        t4.data.regs.getXReg r = t3.data.regs.getXReg r := fun hr =>
      UInt64.toBitVec_inj.mp (hm4.regs _ _ (fr _ hr))
    have hl3 : ∀ {r : XReg}, r ∈ [XReg.X19, .X21, .X22] →
        t3.data.regs.getXReg r = t2.data.regs.getXReg r := fun hr =>
      UInt64.toBitVec_inj.mp (hr3 _ _ (sr _ hr))
    have B : TopAt w m₀ t4.data 0 lf := by
      refine ⟨C4, ?_, hk14 (p := (.X26, .lit 1)) (by simp [known14]), ?_,
        (hk14 (p := (.X20, .ptr 0 2568)) (by simp [known14])).trans (eval_ptr0 _),
        hk14 (p := (.X23, .lit 1)) (by simp [known14]),
        (hk14 (p := (.X24, .ptr 0 2528)) (by simp [known14])).trans (eval_ptr0 _),
        hk14 (p := (.X25, .lit 3)) (by simp [known14]), ?_, ?_, ?_, ?_⟩
      · have := hm4.regs _ _ f19
        simp only [Sym.eval, UnOp.apply, low_W32, ext_W32, Env.ofMachine_regs] at this
        apply BitVec.eq_of_toNat_eq
        rw [this, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hl3 (by simp), hreg2 (by simp),
          hreg1 g19, hli1, BitVec.toNat_ofNat]
        have := (li1 w).toNat_lt
        omega
      · rw [hold (by simp), hl3 (by simp), hreg2 (by simp), hreg1 g22]
        exact h.x22
      · rw [hold (by simp), hl3 (by simp), hreg2 (by simp)]
        exact (hreg1 g21).trans (eval_ptr0 _)
      · rw [hm4.regs _ _ f9, hm4.regs _ _ f8]
        show regBytes ((Env.ofMachine t3.data [(ad m₀ fb, 3424)]).load 0 3019 8) ++
          regBytes ((Env.ofMachine t3.data [(ad m₀ fb, 3424)]).load 0 3027 8) = lf
        rw [regBytes_frame (bs := lf.take 8) (by rw [List.length_take, hll]; rfl) (hleaf.take 8),
          regBytes_frame (bs := lf.drop 8) (by rw [List.length_drop, hll])
            (by have := hleaf.drop (n := 8) (by omega); rwa [ad_add] at this),
          List.take_append_drop]
      · rw [hd4, hd3]
        exact k2 (by rw [length_pkB]; decide) (hd1 ▸ h.pk)
      · rw [hd4, hd3]
        have := h.layers.right
        rw [bottomL_memBytes, ad_add] at this
        exact k2 (by rw [topL_memBytes]; decide) (hd1 ▸ this)
    refine NativeRustcArm.Eventually.bind_elf (topLoop hp Cs P (hpc4.trans rfl) hll B)
      fun s ⟨hpcs, hs⟩ => hsome x _ ?_ s hpcs hs
    rw [layerRoot_eq, hW]
    simp only [Option.map_some]
    rw [show (topL w).path.length = 16 from length_path w 1204]

end

end NativeRustcArm.Xmss.XmssVerify
