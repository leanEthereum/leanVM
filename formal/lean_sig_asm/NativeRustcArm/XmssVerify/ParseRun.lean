module

public import NativeRustcArm.Code.Xmss.LayerRead.Names

public import NativeRustcArm.XmssVerify.Bytes

/-!
# `xmss_verify`: from the entry to the parsed layers

`parse`: block 0 in its three pieces, block 1 and the two calls of `LayerSignature::read`
(`NativeRustcArm.XmssVerify.Parse`), from the entry to `Parsed` at block 2. The reader's input is
the caller's signature buffer itself (`layerReadPre`): it is apart from the stack, hence from the
reader's output and slice descriptor, which are in the frame.
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym NativeRustcArm LeanVM.Protocol.KeccakHash

set_option Elab.async false

section
variable [Labels] {w : XmssInput} {m₀ m : MachineData}

omit [Labels] in
theorem add0 (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by simp

omit [Labels] in
/-- Bytes given `s` at a time. -/
theorem bytesAt_of_pieces {d : DataMem} {a : BitVec 64} {bs : List UInt8} {s : Nat} (hs : 0 < s)
    (n : Nat) (hl : bs.length ≤ s * n)
    (h : ∀ j < n, BytesAt d (a + BitVec.ofNat 64 (s * j)) ((bs.drop (s * j)).take s)) :
    BytesAt d a bs := by
  intro i hi
  have hj : i / s < n := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hi hl)
  have hm := Nat.mod_lt i hs
  have hd := Nat.div_add_mod i s
  have hlt : i % s < ((bs.drop (s * (i / s))).take s).length := by
    rw [List.length_take, List.length_drop]
    omega
  have := h (i / s) hj (i % s) hlt
  rw [addr_add_addr, hd] at this
  rw [this, List.getElem_take, List.getElem_drop]
  simp only [hd]

omit [Labels] in
/-- The leaf index a 4-byte load of the signature's first bytes gives. -/
theorem load_li {env : Env} {r : Nat}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 0) ((sigB w).take 4)) :
    env.load r 0 4 = BitVec.ofNat 64 (li w).toNat := by
  rw [Env.load_of_bytesAt (by rw [List.length_take, length_sigB]; rfl) h, ofBytes_eq_leNat]
  congr 1
  have hlt := Sym.natOfBytes_lt ((sigB w).take 4)
  rw [← leNat_eq_ofBytes, List.length_take, length_sigB] at hlt
  have e : (li w).toNat = NativeRustc.leNat ((sigB w).take 4) % 2 ^ 32 := by
    rw [li, NativeRustc.u32Of, List.take_take, UInt32.toNat_ofNat']
    rfl
  rw [e, Nat.mod_eq_of_lt (by simpa using hlt)]

/-- A reader call may change its output, slice descriptor, and frame. -/
def ReadR (m₀ m : MachineData) (o oc : Nat) (p : BitVec 64) : Prop :=
  InRange (ad m₀ (fb + o)) 1200 p ∨ InRange (ad m₀ (fb + oc)) 16 p ∨
    InRange (stackBelow m layerReadStack) layerReadStack p

theorem readR_lo (P : Pre w m₀) (C : Common m₀ m) {o oc : Nat} (ho : o + 1200 ≤ 3424)
    (hoc : oc + 16 ≤ 3424) : ∀ p, ReadR m₀ m o oc p → InRange (lo m₀) 7344 p := by
  intro p hp
  rcases hp with hp | hp | hp
  · exact P.inRange_lo (by fbo) hp
  · exact P.inRange_lo (by fbo) hp
  · exact inRange_stack P C (by decide) hp

theorem not_readR (P : Pre w m₀) (C : Common m₀ m) {o oc x : Nat} (ho : o + 1200 ≤ 3424)
    (hoc : oc + 16 ≤ 3424) (hx : x < 3424) (h1 : x < o ∨ o + 1200 ≤ x) (h2 : x < oc ∨ oc + 16 ≤ x) :
    ¬ReadR m₀ m o oc (ad m₀ (fb + x)) := by
  intro hp
  rcases hp with hp | hp | hp
  · exact P.not_inRange_ad (by fbo) (by fbo) (by omega) hp
  · exact P.not_inRange_ad (by fbo) (by fbo) (by omega) hp
  · exact not_inRange_stack P C (by decide) (by omega) (by fbo) hp

theorem keep_readR (P : Pre w m₀) (C : Common m₀ m) {o oc : Nat} (ho : o + 1200 ≤ 3424)
    (hoc : oc + 16 ≤ 3424) {d d' : DataMem} (hsame : SameOutside d d' (ReadR m₀ m o oc)) {x : Nat}
    {bs : List UInt8} (h : BytesAt d (ad m₀ (fb + x)) bs) (hx : x + bs.length ≤ 3424)
    (h1 : x + bs.length ≤ o ∨ o + 1200 ≤ x) (h2 : x + bs.length ≤ oc ∨ oc + 16 ≤ x) :
    BytesAt d' (ad m₀ (fb + x)) bs :=
  keep_ad hsame h fun t ht => by
    rw [Nat.add_assoc]
    exact not_readR P C ho hoc (by omega) (by omega) (by omega)

theorem Common.readR (P : Pre w m₀) (C : Common m₀ m) {m' : MachineData} (hs : Saved m m')
    {o oc : Nat} (ho : o + 1200 ≤ 3328) (hoc : oc + 16 ≤ 3328)
    (hsame : SameOutside m.dmem m'.dmem (ReadR m₀ m o oc)) : Common m₀ m' :=
  C.call hs hsame (readR_lo P C (by omega) (by omega)) fun x hx hx' => by
    have := not_readR P C (x := x - fb) (o := o) (oc := oc) (by omega) (by omega) (by fbo)
      (by fbo) (by fbo)
    rwa [show fb + (x - fb) = x by omega] at this

omit [Labels] in
theorem reader_remaining {oc n : Nat} (h1 : m.regs.X1.toBitVec = ad m₀ oc)
    (hl : BytesAt m.dmem (ad m₀ (oc + 8)) (wordBytes n.toUInt64)) (hn : n < 2 ^ 64) :
    LayerReadPre.remaining m = n := by
  unfold LayerReadPre.remaining
  rw [h1]
  change (BitVec.ofNat 64 (NativeRustc.leNat (bytesOf m.dmem (ad m₀ oc + BitVec.ofNat 64 8) 8))).toNat = n
  rw [ad_add, bytesOf_of hl (NativeRustc.length_wordBytes _), leNat_wordBytes]
  simp
  exact hn

omit [Labels] in
theorem reader_data {oc : Nat} {b : BitVec 64} (h1 : m.regs.X1.toBitVec = ad m₀ oc)
    (hd : BytesAt m.dmem (ad m₀ oc) (wordBytes (UInt64.ofBitVec b))) :
    LayerReadPre.data m = b := by
  simp only [LayerReadPre.data, h1, bytesOf_of hd (NativeRustc.length_wordBytes _), leNat_wordBytes]
  simp

/-- The slice reader's precondition: its output and its slice descriptor in the verifier's frame,
its input the 1200 bytes at `c` of the caller's signature buffer. -/
theorem layerReadPre (P : Pre w m₀) (C : Common m₀ m) {o oc c n : Nat}
    (h0 : m.regs.X0.toBitVec = ad m₀ o) (h1 : m.regs.X1.toBitVec = ad m₀ oc)
    (hd : BytesAt m.dmem (ad m₀ oc)
      (wordBytes (UInt64.ofBitVec (sigA m₀ + BitVec.ofNat 64 c))))
    (hl : BytesAt m.dmem (ad m₀ (oc + 8)) (wordBytes n.toUInt64))
    (ho : fb ≤ o) (hoc : fb ≤ oc) (h : o + 1200 ≤ 7344) (hc : oc + 16 ≤ 7344)
    (hcb : c + 1200 ≤ 2404) (hd1 : o + 1200 ≤ oc ∨ oc + 16 ≤ o) (hn : 1200 ≤ n)
    (hn' : n < 2 ^ 64) : LayerReadPre m := by
  have hs : layerReadStack ≤ fb := by decide
  refine ⟨C.stackOk P hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [LayerReadPre.Buf, h0, h1, reader_data h1 hd, reader_remaining h1 hl hn']
  · exact hn
  · exact ⟨C.mapped P h, P.ad_nw h, apart_stack P C hs (by decide) ho h (by omega)⟩
  · exact ⟨C.mapped P hc, P.ad_nw hc, apart_stack P C hs (by decide) hoc hc (by omega)⟩
  · exact ⟨ext_mapped C P.sig (by rw [w.hsig]; exact hcb), P.sigExt.nw.sub hcb,
      ext_apart_stack P C P.sigExt hs (by decide) hcb (by omega)⟩
  · exact P.apart_ad hd1 h hc (by omega) (by omega)
  · exact (P.ext_apart P.sigExt hcb h (by omega) (by omega)).symm
  · exact (P.ext_apart P.sigExt hcb hc (by omega) (by omega)).symm

omit [Labels] in
theorem bytesOf_slice_of {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) {c n : Nat} (hc : c + n ≤ bs.length) :
    bytesOf d (a + BitVec.ofNat 64 c) n = NativeRustc.slice bs c n := by
  apply List.ext_getElem
  · simp [bytesOf, NativeRustc.slice]
    omega
  · intro i hi hj
    have hi' : i < n := by simpa [length_bytesOf] using hi
    simp only [bytesOf, NativeRustc.slice, List.getElem_map, List.getElem_range,
      List.getElem_take, List.getElem_drop, addr_add_addr]
    rw [h (c + i) (by omega)]
    rfl

omit [Labels] in
theorem takeLayer_slice (bs : List UInt8) (c : Nat) :
    (NativeRustc.Xmss.takeLayer (NativeRustc.slice bs c 1200) 0).1 =
      (NativeRustc.Xmss.takeLayer bs c).1 := by
  have hs : ∀ x, x + 16 ≤ 1200 →
      NativeRustc.slice (NativeRustc.slice bs c 1200) x 16 = NativeRustc.slice bs (c + x) 16 := by
    intro x hx
    simp [NativeRustc.slice, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (show 16 ≤ 1200 - x by omega)]
  simp only [NativeRustc.Xmss.takeLayer]
  congr 1
  · simpa using hs 0 (by omega)
  · apply List.map_congr_left
    intro j hj
    have := List.mem_range.mp hj
    simpa [Nat.add_assoc] using hs (16 + 16 * j) (by omega)
  · apply List.map_congr_left
    intro j hj
    have := List.mem_range.mp hj
    simpa [Nat.add_assoc] using hs (944 + 16 * j) (by omega)

end

variable [ElfHost] {w : XmssInput} {m₀ : MachineData}

theorem match_stA (P : Pre w m₀) : Match (Env.ofMachine m₀ (regsX m₀ (pkA m₀) 32)) stA m₀ := by
  unfold stA
  apply match_ofMachine
  · exact And.intro rfl (And.intro (fun _ => frame16 P) (And.intro rfl
      (And.intro (by simp) trivial)))
  · simp only [Sym.eval, Env.base_ofMachine_eq, regsX, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some]
    exact (sp_eq m₀).symm
  · exact ⟨((eval_ptr1 0).trans (add0 _)).symm, trivial⟩
  · exact trivial
  · exact trivial
  · exact trivial

/-- `Common` after the prologue (`b0a`). -/
theorem common_b0 (P : Pre w m₀) {m : MachineData}
    (hwf : (Env.ofMachine m₀ (regsX m₀ (pkA m₀) 32)).WF)
    (hm : Match (Env.ofMachine m₀ (regsX m₀ (pkA m₀) 32)) stA' m) : Common m₀ m := by
  obtain ⟨-, -, -, -, -, -, -, h29, hsp, hw⟩ := stA'_facts
  refine ⟨?_, ?_, fun j hj => ?_, ?_, ?_⟩
  · rw [hm.sp, hsp]
    simp [Sym.eval, regsX]
  · rw [hm.regs .X29 _ h29]
    exact eval_ptr0 _
  · have := hm.bytesAt_write (r := 0) rfl (by omega) (stA'_save j hj)
    rw [show fb + 3328 + 8 * j = fb + (3328 + 8 * j) by omega, ← ad_add]
    exact this
  · refine (hm.sameOutside_in hwf hw).mono fun p ⟨r, hr, b, sz, hb, hin⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    simp only [Env.ofMachine_regions, regsX, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact P.inRange_lo (by fbo) hin
  · exact hm.kept hwf

/-- **The prologue and the parsing**: from the entry to block 2. -/
public theorem parse {sec k : Nat} (hp : PlacedIn code sec k)
    (hfb : ElfSpec (label NativeRustcArm.Xmss.LayerRead.entryLabel) LayerReadPre LayerReadPost)
    (P : Pre w m₀) {R : MachineState → Prop}
    (cont : ∀ st' : MachineState,
      st'.pc = ElfHost.addrOf sec (k + NativeRustcArm.Xmss.XmssVerify.b2Offset) →
      Parsed w m₀ st'.data → Eventually (elfStep1 ElfHost.exe) R st') :
    Eventually (elfStep1 ElfHost.exe) R ⟨m₀, ElfHost.addrOf sec k⟩ := by
  have hpkmap : Mapped m₀.dmem (pkA m₀) 32 := by
    have := P.pk.mapped
    rwa [w.hpk] at this
  have hsigmap : Mapped m₀.dmem (sigA m₀) 2404 := by
    have := P.sig.mapped
    rwa [w.hsig] at this
  -- `b0a`: the prologue, the key's first two words (region 1 the key).
  have hwfA := regsX_wf P (Kept.refl m₀.dmem) P.pkExt hpkmap (k := 32) le_rfl
  have hkA : b0a.IsInfixAt (ElfHost.sectionProg sec) k :=
    (infix_take b0_in_code).trans hp.1 (by decide)
  refine fall_step_elf hkA b0a_exec hwfA rfl (match_stA P) fun st₁ hpc₁ hm₁ => ?_
  change Match _ stA' st₁.data at hm₁
  have C₁ := common_b0 P hwfA hm₁
  obtain ⟨a0, a1, a2, a8, a9, a20, a21, -, -, -⟩ := stA'_facts
  have x0₁ : (st₁.data.regs.getXReg .X0).toBitVec = pkA m₀ :=
    (hm₁.regs .X0 _ a0).trans ((eval_ptr1 0).trans (add0 _))
  have x1₁ : (st₁.data.regs.getXReg .X1).toBitVec = ad m₀ (fb + 2960) :=
    (hm₁.regs .X1 _ a1).trans (eval_ptr0 _)
  have x2₁ : (st₁.data.regs.getXReg .X2).toBitVec = sigA m₀ := hm₁.regs .X2 _ a2
  have x20₁ : (st₁.data.regs.getXReg .X20).toBitVec = msgA m₀ := hm₁.regs .X20 _ a20
  have x21₁ : (st₁.data.regs.getXReg .X21).toBitVec = ad m₀ (fb + 0) :=
    (hm₁.regs .X21 _ a21).trans (eval_ptr0 _)
  have x8₁ : regBytes (st₁.data.regs.getXReg .X8).toBitVec = (pkB w).take 8 := by
    rw [hm₁.regs .X8 _ a8]
    exact regBytes_load (by rw [List.length_take, length_pkB]; rfl) (by
      show BytesAt m₀.dmem (pkA m₀ + BitVec.ofNat 64 0) _
      rw [add0]
      exact P.pk.take 8)
  have x9₁ : regBytes (st₁.data.regs.getXReg .X9).toBitVec = ((pkB w).drop 8).take 8 := by
    rw [hm₁.regs .X9 _ a9]
    exact regBytes_load (by rw [List.length_take, List.length_drop, length_pkB]; rfl)
      ((P.pk.drop (n := 8) (by rw [w.hpk]; decide)).take 8)
  -- `b0b`: the leaf index, the slice descriptor's pointer (region 1 the signature).
  have hwfB := regsX_wf P C₁.kept P.sigExt hsigmap (k := 4) (by decide)
  have hkB : b0b.IsInfixAt (ElfHost.sectionProg sec) (k + 14) :=
    (infix_take (infix_drop b0_in_code (n := 14) (by decide))).trans hp.1 (by decide)
  have hmB : Match (Env.ofMachine st₁.data (regsX m₀ (sigA m₀) 4)) stB st₁.data := by
    unfold stB
    apply match_ofMachine
    · exact And.intro rfl (And.intro (fun _ => frame16 P) (And.intro rfl
        (And.intro (by simp) trivial)))
    · rw [C₁.sp]
      simp [Sym.eval, regsX]
    · exact ⟨x2₁.trans ((eval_ptr1 0).trans (add0 _)).symm, trivial⟩
    · exact trivial
    · exact trivial
    · exact trivial
  refine fall_step_elf hkB b0b_exec hwfB (hpc₁.trans rfl) hmB fun st₂ hpc₂ hm₂ => ?_
  change Match _ stB' st₂.data at hm₂
  obtain ⟨bsp, b29, bw, bsave, bk, b19, bdesc⟩ := stB'_facts
  have C₂ := Common.block P C₁ hwfB hmB hm₂ (by rw [bsp]; rfl) rfl b29 bw bsave
  have hk₂ : ∀ {r : XReg}, r ∈ [XReg.X0, .X1, .X8, .X9, .X20, .X21] →
      st₂.data.regs.getXReg r = st₁.data.regs.getXReg r := fun hr =>
    UInt64.toBitVec_inj.mp (hm₂.regs _ _ (bk _ hr))
  have x19₂ : (st₂.data.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 (li w).toNat := by
    rw [hm₂.regs .X19 _ b19]
    exact load_li (by
      show BytesAt st₁.data.dmem (sigA m₀ + BitVec.ofNat 64 0) _
      rw [add0]
      exact (P.sig_at C₁.same).take 4)
  have hdata₂ : BytesAt st₂.data.dmem (ad m₀ (fb + 2960))
      (wordBytes (UInt64.ofBitVec (sigA m₀ + BitVec.ofNat 64 4))) := by
    have := frameWrite hm₂ (o := 2960) (by omega) bdesc
    rwa [show (Sym.ptr 1 4).eval (Env.ofMachine st₁.data [(ad m₀ fb, 3424), (sigA m₀, 4)]) =
      sigA m₀ + BitVec.ofNat 64 4 from eval_ptr1 4, regBytes_eq_wordBytes] at this
  -- `b0c`: the key to the frame, the descriptor's length (region 1 the key).
  have hwfC := regsX_wf P C₂.kept P.pkExt hpkmap (k := 32) le_rfl
  have hkC : b0c.IsInfixAt (ElfHost.sectionProg sec) (k + 16) :=
    (infix_drop b0_in_code (n := 16) (by decide)).trans hp.1 (by decide)
  have hmC : Match (Env.ofMachine st₂.data (regsX m₀ (pkA m₀) 32)) stC st₂.data := by
    unfold stC
    apply match_ofMachine
    · exact And.intro rfl (And.intro (fun _ => frame16 P) (And.intro rfl
        (And.intro (by simp) trivial)))
    · rw [C₂.sp]
      simp [Sym.eval, regsX]
    · exact ⟨((congrArg UInt64.toBitVec (hk₂ (by simp))).trans x0₁).trans
        ((eval_ptr1 0).trans (add0 _)).symm, trivial⟩
    · exact trivial
    · exact trivial
    · exact trivial
  refine call_step_elf hkC b0c_exec hwfC (hpc₂.trans rfl) hmC fun st₃ hpc₃ hm₃ => ?_
  change Match _ stC' st₃.data at hm₃
  obtain ⟨csp, c29, cw, csave, c0, c23, ck, cov, clen⟩ := stC'_facts
  obtain ⟨p0, p1, p2, p3⟩ := stC'_pk
  have C₃ := Common.block P C₂ hwfC hmC hm₃ (by rw [csp]; rfl) rfl c29 cw csave
  have hk₃ : ∀ {r : XReg}, r ∈ [XReg.X1, .X19, .X20, .X21] →
      st₃.data.regs.getXReg r = st₂.data.regs.getXReg r := fun hr =>
    UInt64.toBitVec_inj.mp (hm₃.regs _ _ (ck _ hr))
  have hpk₂ := P.pk_at C₂.same
  have hpk₃ : BytesAt st₃.data.dmem (ad m₀ (fb + 0)) (pkB w) := by
    refine bytesAt_of_pieces (s := 8) (by decide) 4 (by rw [length_pkB]) fun j hj => ?_
    rw [ad_add]
    interval_cases j
    · have := frameWrite hm₃ (o := 0) (by omega) p0
      rw [show (Sym.reg .X8).eval (Env.ofMachine st₂.data [(ad m₀ fb, 3424), (pkA m₀, 32)]) =
        (st₂.data.regs.getXReg .X8).toBitVec from rfl, hk₂ (by simp), x8₁] at this
      exact this
    · have := frameWrite hm₃ (o := 8) (by omega) p1
      rw [show (Sym.reg .X9).eval (Env.ofMachine st₂.data [(ad m₀ fb, 3424), (pkA m₀, 32)]) =
        (st₂.data.regs.getXReg .X9).toBitVec from rfl, hk₂ (by simp), x9₁] at this
      exact this
    · have := frameWrite hm₃ (o := 16) (by omega) p2
      rw [show (Sym.load 1 16 8).eval (Env.ofMachine st₂.data [(ad m₀ fb, 3424), (pkA m₀, 32)]) =
          (Env.ofMachine st₂.data [(ad m₀ fb, 3424), (pkA m₀, 32)]).load 1 16 8 from rfl,
        regBytes_load (bs := ((pkB w).drop 16).take 8)
          (by rw [List.length_take, List.length_drop, length_pkB]; rfl)
          ((hpk₂.drop (n := 16) (by rw [w.hpk]; decide)).take 8)] at this
      exact this
    · have := frameWrite hm₃ (o := 24) (by omega) p3
      rw [show (Sym.load 1 24 8).eval (Env.ofMachine st₂.data [(ad m₀ fb, 3424), (pkA m₀, 32)]) =
          (Env.ofMachine st₂.data [(ad m₀ fb, 3424), (pkA m₀, 32)]).load 1 24 8 from rfl,
        regBytes_load (bs := ((pkB w).drop 24).take 8)
          (by rw [List.length_take, List.length_drop, length_pkB]; rfl)
          ((hpk₂.drop (n := 24) (by rw [w.hpk]; decide)).take 8)] at this
      exact this
  have hdata₃ : BytesAt st₃.data.dmem (ad m₀ (fb + 2960))
      (wordBytes (UInt64.ofBitVec (sigA m₀ + BitVec.ofNat 64 4))) :=
    frameKeep hm₃ (by rw [NativeRustc.length_wordBytes]; omega)
      (by rw [NativeRustc.length_wordBytes]; exact cov) hdata₂
  have hlen₃ : BytesAt st₃.data.dmem (ad m₀ (fb + 2968)) (wordBytes (2400 : Nat).toUInt64) := by
    have := frameWrite hm₃ (o := 2968) (by omega) clen
    rwa [regBytes_eq_wordBytes] at this
  have hsig₃ := P.sig_at C₃.same
  -- Read the bottom layer from the caller's signature.
  have e0 : st₃.data.regs.X0.toBitVec = ad m₀ (fb + 44) := (hm₃.regs _ _ c0).trans (eval_ptr0 _)
  have e1 : st₃.data.regs.X1.toBitVec = ad m₀ (fb + 2960) := by
    show (st₃.data.regs.getXReg .X1).toBitVec = _
    rw [hk₃ (by simp), hk₂ (by simp)]
    exact x1₁
  have hd1 := reader_data e1 hdata₃
  have hl1 := reader_remaining e1 hlen₃ (by decide)
  have hpre₃ : LayerReadPre st₃.data :=
    layerReadPre P C₃ e0 e1 hdata₃ hlen₃ (by fbo) (by fbo) (by fbo) (by fbo) (by decide)
      (by omega) (by decide) (by decide)
  refine call_then_elf hpc₃ hfb hpre₃ fun st₄ hpc₄ hpost₄ => ?_
  obtain ⟨hout₄, hdata₄, hlen₄, hsame₄, hs₄⟩ := hpost₄
  simp only [LayerReadPre.bytes, e0, hd1] at hout₄
  rw [bytesOf_slice_of hsig₃ (c := 4) (n := 1200) (by rw [w.hsig]; decide),
    takeLayer_slice] at hout₄
  simp only [e1, hd1, hl1] at hdata₄ hlen₄
  have ha : sigA m₀ + BitVec.ofNat 64 4 + (1200 : BitVec 64) = sigA m₀ + BitVec.ofNat 64 1204 :=
    addr_add_addr _ 4 1200
  rw [ha] at hdata₄
  change BytesAt st₄.data.dmem (ad m₀ (fb + 2960) + BitVec.ofNat 64 8)
    (wordBytes (1200 : Nat).toUInt64) at hlen₄
  rw [ad_add] at hlen₄
  rw [e0, e1] at hsame₄
  change SameOutside _ _ (ReadR m₀ st₃.data 44 2960) at hsame₄
  have C₄ := C₃.readR P hs₄ (by decide) (by decide) hsame₄
  have hpk₄ := keep_readR P C₃ (by decide) (by decide) hsame₄ hpk₃ (by rw [length_pkB]; decide)
    (by rw [length_pkB]; decide) (by rw [length_pkB]; decide)
  -- Block 1.
  have hwf₅ := frame_wf P C₄
  have x23₄ : (st₄.data.regs.getXReg .X23).toBitVec = ad m₀ (fb + 44) := by
    rw [hs₄.1 .X23 rfl]
    exact (hm₃.regs _ _ c23).trans (eval_ptr0 _)
  have hm₅ := match_stF0 P C₄ (known := [(.X23, .ptr 0 44)])
    ⟨x23₄.trans (eval_ptr0 _).symm, trivial⟩
  obtain ⟨g0, g1, gmem, gsp, g22, g23, gk, gw, gsave⟩ := st1_facts
  refine call_step_elf (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) b1_exec hwf₅ (hpc₄.trans rfl)
    hm₅ fun st₅ hpc₅ hm₅' => ?_
  change Match _ st1 st₅.data at hm₅'
  have C₅ := Common.block P C₄ hwf₅ hm₅ hm₅' gsp rfl (gk .X29 (by simp)) gw gsave
  have hd₅ : st₅.data.dmem = st₄.data.dmem := hm₅'.dmem_eq hwf₅ gmem
  have f0 : st₅.data.regs.X0.toBitVec = ad m₀ (fb + 1244) := (hm₅'.regs _ _ g0).trans (eval_ptr0 _)
  have f1 : st₅.data.regs.X1.toBitVec = ad m₀ (fb + 2960) := (hm₅'.regs _ _ g1).trans (eval_ptr0 _)
  have hdata₅ : BytesAt st₅.data.dmem (ad m₀ (fb + 2960))
      (wordBytes (UInt64.ofBitVec (sigA m₀ + BitVec.ofNat 64 1204))) := by
    rw [hd₅]
    exact hdata₄
  have hlen₅ : BytesAt st₅.data.dmem (ad m₀ (fb + 2968)) (wordBytes (1200 : Nat).toUInt64) := by
    rw [hd₅]
    exact hlen₄
  have hd5 := reader_data f1 hdata₅
  have hpre₅ : LayerReadPre st₅.data :=
    layerReadPre P C₅ f0 f1 hdata₅ hlen₅ (by fbo) (by fbo) (by fbo) (by fbo) (by decide)
      (by omega) (by decide) (by decide)
  refine call_then_elf hpc₅ hfb hpre₅ fun st₆ hpc₆ hpost₆ => cont st₆ (hpc₆.trans rfl) ?_
  obtain ⟨hout₆, -, -, hsame₆, hs₆⟩ := hpost₆
  simp only [LayerReadPre.bytes, f0, hd5] at hout₆
  rw [bytesOf_slice_of (P.sig_at C₅.same) (c := 1204) (n := 1200) (by rw [w.hsig]),
    takeLayer_slice] at hout₆
  rw [f0, f1] at hsame₆
  change SameOutside _ _ (ReadR m₀ st₅.data 1244 2960) at hsame₆
  have C₆ := C₅.readR P hs₆ (by decide) (by decide) hsame₆
  have hkeep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1244 →
      BytesAt st₄.data.dmem (ad m₀ (fb + o)) bs → BytesAt st₆.data.dmem (ad m₀ (fb + o)) bs :=
    fun h2 hb => keep_readR P C₅ (by decide) (by decide) hsame₆ (hd₅ ▸ hb) (by omega)
      (Or.inl h2) (Or.inl (by omega))
  have hreg : ∀ {r : XReg}, r ∈ [XReg.X19, .X20, .X21] →
      st₆.data.regs.getXReg r = st₂.data.regs.getXReg r := by
    intro r hr
    have h5 : st₅.data.regs.getXReg r = st₄.data.regs.getXReg r :=
      UInt64.toBitVec_inj.mp (hm₅'.regs _ _ (gk r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp)))
    have h3 : st₃.data.regs.getXReg r = st₂.data.regs.getXReg r := hk₃ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rw [hs₆.1 _ rfl, h5, hs₄.1 _ rfl, h3]
  refine ⟨C₆, ?_, ?_, ?_, ?_, ?_, hkeep (by rw [length_pkB]; decide) hpk₄,
    hkeep (by rw [bottomL, length_memBytes (by rw [length_sigB]; decide)]) hout₄, hout₆⟩
  · rw [hreg (by simp)]
    exact x19₂
  · rw [hreg (by simp), hk₂ (by simp)]
    exact x20₁
  · rw [hreg (by simp), hk₂ (by simp)]
    exact x21₁
  · rw [hs₆.1 _ rfl]
    exact (hm₅'.regs _ _ g22).trans (eval_ptr0 _)
  · rw [hs₆.1 _ rfl]
    exact (hm₅'.regs _ _ g23).trans (eval_ptr0 _)

end NativeRustcArm.Xmss.XmssVerify
