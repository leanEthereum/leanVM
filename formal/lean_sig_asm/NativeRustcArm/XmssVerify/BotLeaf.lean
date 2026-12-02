module

public import NativeRustcArm.Code.Xmss.WotsLeaf.Names
public import NativeRustcArm.Code.Xmss.XmssVerify.Names

public import NativeRustcArm.XmssVerify.BotTurn
public import NativeRustcArm.XmssVerify.Leaf
meta import NativeRustcArm.Code.Xmss.XmssVerify
public meta import NativeRustcArm.XmssVerify.Parse

/-!
# `xmss_verify`: the bottom layer

Block 2: `wots_leaf` of the caller's message (its address in `x20`: the message is not copied) on
layer `0` with the leaf index (`x19`); block 3: its tag, to the rejection if `0`; block 4: the leaf
to `2506`, the path loop's registers. The path loop (`botLoop`: 16 turns of `botTurn`). `bottom`:
from `Parsed` at block 2 to the rejection if the bottom layer has no root, else to block 12 with
its root at `2506`.
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym NativeRustcArm LeanVM.Protocol.KeccakHash NativeRustc NativeRustc.Xmss

set_option Elab.async false

@[expose] public section

/-- The registers block 2 knows. -/
def known2 : List (XReg × Sym) := [(.X21, .ptr 0 0), (.X23, .ptr 0 44)]

sym_block b2_exec := exec b2 (stF0 known2)

/-- The symbolic state after block 2. -/
def st2 : SState := ((exec b2 (stF0 known2)).getD (stF0 [], .fall)).1

theorem b2_exec' : exec b2 (stF0 known2) = some (st2, .call NativeRustcArm.Xmss.WotsLeaf.entryLabel) := by
  rw [b2_exec]
  rfl

theorem st2_facts : st2.reg .X0 = some (.ptr 0 2960) ∧ st2.reg .X1 = some (.ptr 0 16) ∧
    st2.reg .X2 = some (.lit 0) ∧ st2.reg .X3 = some (.un .trunc .W32 (.reg .X19)) ∧
    st2.reg .X4 = some (.reg .X20) ∧ st2.reg .X5 = some (.lit 32) ∧
    st2.reg .X6 = some (.ptr 0 1228) ∧ st2.reg .X7 = some (.ptr 0 300) ∧ st2.sp = .ptr 0 0 ∧
    st2.reg .X29 = some (.reg .X29) ∧ writesIn st2 [0] = true ∧
    (∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x st2.mem = none) ∧
    (∀ r ∈ [XReg.X19, .X22], st2.reg r = some (.reg r)) ∧
    st2.reg .X21 = some (.ptr 0 0) ∧
    firstOverlap 0 0 32 st2.mem = none ∧ firstOverlap 0 44 2400 st2.mem = none := by
  decide +kernel

sym_block b3_exec := exec b3 (stF0 [])

/-- The symbolic state after block 3. -/
def st3 : SState := ((exec b3 (stF0 [])).getD (stF0 [], .fall)).1

theorem b3_exec' : exec b3 (stF0 []) =
    some (st3, .cond (.cmp .eq .W32 (.load 0 2960 1) (.lit 0)) NativeRustcArm.Xmss.XmssVerify.label_7) := by
  rw [b3_exec]
  rfl

theorem st3_facts : st3.mem = [] ∧ st3.sp = .ptr 0 0 ∧ st3.reg .X29 = some (.reg .X29) ∧
    (∀ r ∈ [XReg.X19, .X21, .X22], st3.reg r = some (.reg r)) := by
  decide +kernel

sym_block b4_exec := exec b4 (stF0 [])

/-- The symbolic state after block 4. -/
def st4 : SState := ((exec b4 (stF0 [])).getD (stF0 [], .fall)).1

theorem b4_exec' : exec b4 (stF0 []) = some (st4, .fall) := by
  rw [b4_exec]
  rfl

/-- The registers block 4 sets for the bottom path loop. -/
def known4 : List (XReg × Sym) :=
  [(.X28, .ptr 0 2528), (.X20, .lit 3), (.X23, .lit 0), (.X24, .ptr 0 2448),
    (.X25, .ptr 0 2568), (.X26, .ptr 0 44), (.X27, .lit 1)]

theorem st4_facts : st4.sp = .ptr 0 0 ∧ st4.reg .X29 = some (.reg .X29) ∧
    writesIn st4 [0] = true ∧ (∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x st4.mem = none) ∧
    (∀ p ∈ known4, st4.reg p.1 = some p.2) ∧
    (∀ r ∈ [XReg.X19, .X21, .X22], st4.reg r = some (.reg r)) ∧
    (∀ i < 16, copiedFrom (2506 + i) st4.mem = some (3019 + i)) ∧
    firstOverlap 0 0 32 st4.mem = none ∧ firstOverlap 0 44 2400 st4.mem = none := by
  decide +kernel

end

public section

variable [ElfHost] {w : XmssInput} {m₀ : MachineData}

/-- **The bottom path loop**: from its head with the leaf, after 16 turns at block 12 with the
root. -/
theorem botLoop {sec k : Nat} (hp : PlacedIn code sec k) (Cs : Callees) (P : Pre w m₀) {st : MachineState}
    (hpc : st.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b5Offset)) {lf : List UInt8} (hl : lf.length = 16)
    (h : BotAt w m₀ st.data 0 lf) :
    Eventually (elfStep1 ElfHost.exe) (fun st' => st'.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b12Offset) ∧
      BotAt w m₀ st'.data 16 (fold (pp w) 0 (li w).toNat (bottomL w).path lf 16)) st :=
  Sym.loop (I := fun n s => ∃ z, z + n = 16 ∧ 0 < n ∧ s.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b5Offset) ∧
      BotAt w m₀ s.data z (fold (pp w) 0 (li w).toNat (bottomL w).path lf z))
    (fun n s ⟨z, hn, hn0, hpc, h⟩ => NativeRustcArm.Eventually.mono_elf
      (botTurn hp Cs P (by omega) hpc (length_fold hl z) h) fun s' h' => by
        rcases h' with ⟨hlt, hpc', h'⟩ | ⟨heq, hpc', h'⟩
        · exact Or.inr ⟨n - 1, by omega, z + 1, by omega, by omega, hpc', by
            rw [fold_succ]; exact h'⟩
        · refine Or.inl ⟨hpc', ?_⟩
          obtain rfl : z = 15 := by omega
          rw [show fold (pp w) 0 (li w).toNat (bottomL w).path lf 16 =
            botStep w (fold (pp w) 0 (li w).toNat (bottomL w).path lf 15) 15 from fold_succ 15]
          exact h')
    (n := 16) ⟨0, rfl, by decide, hpc, h⟩

/-- **The bottom layer**: from block 2, the rejection if the bottom layer has no root, else
block 12 with the root. -/
theorem bottom {sec k : Nat} (hp : PlacedIn code sec k) (Cs : Callees) (P : Pre w m₀) {st : MachineState}
    (hpc : st.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b2Offset)) (h : Parsed w m₀ st.data) {R : MachineState → Prop}
    (hnone : layerRoot (pp w) 0 (li w) (msgB w) (bottomL w) = none →
      ∀ st' : MachineState, st'.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b23Offset) → Common m₀ st'.data →
        Eventually (elfStep1 ElfHost.exe) R st')
    (hsome : ∀ x r0, layerRoot (pp w) 0 (li w) (msgB w) (bottomL w) = some (x, r0) →
      ∀ st' : MachineState, st'.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b12Offset) → BotAt w m₀ st'.data 16 r0 →
        Eventually (elfStep1 ElfHost.exe) R st') :
    Eventually (elfStep1 ElfHost.exe) R st := by
  have C := h.common
  -- Block 2.
  have hwf := frame_wf P C
  have hm := match_stF0 P C (known := known2) ⟨h.x21.trans (eval_ptr0 _).symm,
    h.x23.trans (eval_ptr0 _).symm, trivial⟩
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, gsp, g29, gw, gsave, gr, g21, gk1, gk2⟩ := st2_facts
  refine call_step_elf (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) b2_exec' hwf hpc hm
    fun t1 hpc1 hm1 => ?_
  change Match _ st2 t1.data at hm1
  have C1 := Common.block P C hwf hm hm1 (by rw [gsp]; rfl) rfl g29 gw gsave
  have hreg1 : ∀ {r : XReg} {v : Sym}, st2.reg r = some v →
      (t1.data.regs.getXReg r).toBitVec = v.eval (Env.ofMachine st.data [(ad m₀ fb, 3424)]) :=
    fun hr => hm1.regs _ _ hr
  have k1 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 3424 →
      firstOverlap 0 o bs.length st2.mem = none →
      BytesAt st.data.dmem (ad m₀ (fb + o)) bs → BytesAt t1.data.dmem (ad m₀ (fb + o)) bs :=
    fun ho hc hb => frameKeep hm1 ho hc hb
  have hl2 : ((bottomL w).memBytes ++ (topL w).memBytes).length = 2400 := by
    rw [List.length_append, bottomL_memBytes, topL, length_memBytes (by rw [length_sigB])]
  have hlay : BytesAt st.data.dmem (ad m₀ (fb + 44)) ((bottomL w).memBytes ++ (topL w).memBytes) :=
    BytesAt.append_ad h.bottom (by rw [bottomL_memBytes]; exact h.top)
  have hpk1 := k1 (by rw [length_pkB]; decide) (by rw [length_pkB]; exact gk1) h.pk
  have hlay1 := k1 (by rw [hl2]; decide) (by rw [hl2]; exact gk2) hlay
  -- The message, in the caller's buffer.
  have hmsg1 : BytesAt t1.data.dmem (msgA m₀) (msgB w) := P.msg_at C1.same
  have hI4 : WotsLeafPre.Input t1.data (msgA m₀) 32 := by
    have := wotsInputExt P C1 (bs := w.msg) (by rw [w.hmsg]; exact P.msgExt) P.msg
      (by rw [w.hmsg]; decide)
    rwa [w.hmsg] at this
  have h3 : t1.data.regs.X3.toUInt32 = li w := by
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32]
    have := hreg1 g3
    simp only [Sym.eval, UnOp.apply, low_W32, ext_W32, Env.ofMachine_regs] at this
    rw [show t1.data.regs.X3.toNat = (t1.data.regs.getXReg .X3).toBitVec.toNat from rfl, this,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, h.x19, BitVec.toNat_ofNat]
    have := (li w).toNat_lt
    omega
  have hrand : BytesAt t1.data.dmem (ad m₀ (fb + 1228)) (bottomL w).randomizer := by
    have := layer_rand (w := w) (c := 4) (by decide) hlay1.left
    rwa [ad_add] at this
  have hvals := layer_values (w := w) (c := 4) (by decide) hlay1.left
  rw [ad_add, show fb + 44 + 256 = fb + 300 by rw [Nat.add_assoc]] at hvals
  change _ = (bottomL w).chainValues at hvals
  -- `wots_leaf` of the message.
  refine wotsCall Cs P hpc1.1 hpc1.2 C1 (o6 := 1228) (o7 := 300)
    ((hreg1 g0).trans (eval_ptr0 _)) ((hreg1 g1).trans (eval_ptr0 _))
    (toNat_lit (hreg1 g2) (by decide)) h3 ((hreg1 g4).trans h.x20)
    (toNat_lit (hreg1 g5) (by decide)) ((hreg1 g6).trans (eval_ptr0 _))
    ((hreg1 g7).trans (eval_ptr0 _)) hI4 (by decide) (by decide)
    (pp_at hpk1) (length_pp w) hmsg1 (length_msgB w) hrand (length_rand (by decide)) hvals
    fun t2 hpc2 C2 hs2 hout hsm2 => ?_
  have k2 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2960 →
      BytesAt t1.data.dmem (ad m₀ (fb + o)) bs → BytesAt t2.data.dmem (ad m₀ (fb + o)) bs :=
    fun ho hb => keep_callR P C1 le_rfl (by decide) hsm2 hb (by omega) (Or.inl ho)
  have hreg2 : ∀ {r : XReg}, r ∈ [XReg.X19, .X21, .X22] →
      t2.data.regs.getXReg r = t1.data.regs.getXReg r := fun hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact hs2.1 _ rfl
  have hkept : ∀ {r : XReg}, r ∈ [XReg.X19, .X22] →
      t1.data.regs.getXReg r = st.data.regs.getXReg r := fun hr =>
    UInt64.toBitVec_inj.mp (hreg1 (gr _ hr))
  have x21_1 : (t1.data.regs.getXReg .X21).toBitVec = ad m₀ (fb + 0) :=
    (hreg1 g21).trans (eval_ptr0 _)
  -- Block 3: the tag.
  have hmap : Mapped t2.data.dmem (ad m₀ (fb + 2960)) 75 := C2.mapped P (by fbo)
  obtain ⟨m6, sp6, z6, sr⟩ := st3_facts
  cases hW : wotsLeaf (pp w) 0 (li w) (msgB w) (bottomL w).randomizer (bottomL w).chainValues with
  | none =>
    rw [hW] at hout
    obtain ⟨rest, hb⟩ := out_none hmap hout
    refine tagBlock P (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) b3_exec' m6 sp6 z6 rfl
      (hpc2.trans rfl) C2 trivial hb fun t3 hpc3 C3 _ _ => ?_
    simp only [ite_true] at hpc3
    exact hnone (by rw [layerRoot_eq, hW]; rfl) t3
      (hpc3.trans (hp.label NativeRustcArm.Xmss.XmssVerify.label_7_at)) C3
  | some xl =>
    obtain ⟨x, lf⟩ := xl
    rw [hW] at hout
    obtain ⟨hxl, hll⟩ := wotsLeaf_some hW
    obtain ⟨tag, htag, hb⟩ := out_some hmap hout
    refine tagBlock P (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) b3_exec' m6 sp6 z6 rfl
      (hpc2.trans rfl) C2 trivial hb fun t3 hpc3 C3 hd3 hr3 => ?_
    simp only [htag, ite_false] at hpc3
    have hreg3 : ∀ {r : XReg}, r ∈ [XReg.X19, .X21, .X22] →
        t3.data.regs.getXReg r = t2.data.regs.getXReg r := fun hr =>
      UInt64.toBitVec_inj.mp (hr3 _ _ (sr _ hr))
    have hleaf : BytesAt t3.data.dmem (ad m₀ (fb + 3019)) lf := by
      have h1 : BytesAt t2.data.dmem (ad m₀ (fb + 2961)) (x ++ lf) := by
        have := hb.drop (n := 1) (by simp)
        rwa [ad_add] at this
      have h2 := h1.drop (n := 58) (by simp [hxl])
      rw [List.drop_left' hxl, ad_add] at h2
      rw [hd3]
      exact h2
    -- Block 4.
    have hwf3 := frame_wf P C3
    have hm3 := match_stF0 P C3 (known := []) trivial
    obtain ⟨f_sp, f29, fw, fsave, fk, fr, fleaf, fk1, fk2⟩ := st4_facts
    refine fall_step_elf (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) b4_exec' hwf3
      (hpc3.trans rfl) hm3 fun t4 hpc4 hm4 => ?_
    change Match _ st4 t4.data at hm4
    have C4 := Common.block P C3 hwf3 hm3 hm4 (by rw [f_sp]; rfl) rfl f29 fw fsave
    have hk4 : ∀ {p : XReg × Sym}, p ∈ known4 →
        (t4.data.regs.getXReg p.1).toBitVec = p.2.eval (Env.ofMachine t3.data [(ad m₀ fb, 3424)]) :=
      fun hp' => hm4.regs _ _ (fk _ hp')
    have hold : ∀ {r : XReg}, r ∈ [XReg.X19, .X21, .X22] →
        t4.data.regs.getXReg r = t1.data.regs.getXReg r := fun {r} hr => by
      have h4 : t4.data.regs.getXReg r = t3.data.regs.getXReg r :=
        UInt64.toBitVec_inj.mp (hm4.regs _ _ (fr _ hr))
      rw [h4, hreg3 hr, hreg2 hr]
    have B : BotAt w m₀ t4.data 0 lf := by
      refine ⟨C4, (hk4 (p := (.X28, .ptr 0 2528)) (by simp [known4])).trans (eval_ptr0 _),
        hk4 (p := (.X20, .lit 3)) (by simp [known4]), ?_, ?_, ?_,
        hk4 (p := (.X23, .lit 0)) (by simp [known4]),
        (hk4 (p := (.X24, .ptr 0 2448)) (by simp [known4])).trans (eval_ptr0 _),
        (hk4 (p := (.X25, .ptr 0 2568)) (by simp [known4])).trans (eval_ptr0 _),
        (hk4 (p := (.X26, .ptr 0 44)) (by simp [known4])).trans (eval_ptr0 _),
        hk4 (p := (.X27, .lit 1)) (by simp [known4]), ?_, ?_, ?_⟩
      · rw [hold (by simp)]
        exact x21_1
      · rw [hold (by simp), hkept (by simp)]
        exact h.x22
      · rw [hold (by simp), hkept (by simp)]
        exact h.x19
      · exact bytesAt_copied hm4 (o := 2506) (s := 3019) (by rw [hll]; decide)
          (fun i hi => fleaf i (by rw [hll] at hi; exact hi)) hleaf
      · exact frameKeep hm4 (by rw [length_pkB]; decide) (by rw [length_pkB]; exact fk1)
          (hd3 ▸ k2 (by rw [length_pkB]; decide) hpk1)
      · exact frameKeep hm4 (by rw [hl2]; decide) (by rw [hl2]; exact fk2)
          (hd3 ▸ k2 (by rw [hl2]; decide) hlay1)
    refine NativeRustcArm.Eventually.bind_elf (botLoop hp Cs P (hpc4.trans rfl) hll B)
      fun s ⟨hpcs, hs⟩ => hsome x _ ?_ s hpcs hs
    rw [layerRoot_eq, hW]
    simp only [Option.map_some]
    rw [show (bottomL w).path.length = 16 from length_path w 4]

end

end NativeRustcArm.Xmss.XmssVerify
