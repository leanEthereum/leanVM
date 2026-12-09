module

public import NativeRustcX64.Code.Common.Hash.Names
public import NativeRustcX64.Code.Common.KeccakF.Names
public import NativeRustcX64.Code.Common.Memcpy.Names
public import NativeRustcX64.Code.Common.Memset.Names

public import NativeRustcX64.Hasher.HashInv
public import NativeRustc.Keccak.Buffer

/-!
# `keccak256::hash` on x86-64

**`hash_spec`**: rustc's `keccak256::hash`, specialized to an input shorter than a block and
placed anywhere in the program, meets its contract (`HashPre`, `HashPost`) given the contracts of
`memcpy`, `memset` and `keccak_f`. The prologue (`b0`) pushes the callee-saved registers, zeroes
the state's last 64 bytes and zeroes the block's tail (`memset`); `b1` copies the input to the
block's head (`memcpy`): `Stage2`, `stage2_spec`. `b2a` XORs `PAD_FIRST` after the input
(`Stage3`, `stage3_spec`); `b2b` XORs `PAD_LAST` into the block's last byte, copies the block into
the state's rate and calls `keccak_f` (`Stage4`, `stage4_spec`: the state is the padded block
absorbed into the zero state). Then `b3` copies the state's first 32 bytes to the output, Keccak-256
of the input (`Keccak.hashBytes_short`), pops the callee-saved registers and returns.
-/

namespace NativeRustcX64.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcX64.Sym NativeRustcX64.Common.Hash

@[expose] public section

/-- After `memcpy`: the input and zeros in the block, the state's capacity's last 64 bytes zero. -/
structure Stage2 (m0 m1 m : MachineData) : Prop where
  fr : Fr m0 m1 m
  rsp : m.regs.get64 .rsp = frAt m0 + 8#64
  blk : ∀ i < 136, frByte m0 m (8 + i) = if i < nOf m0 then (input m0).getD i 0 else 0
  zero : ∀ j < 64, frByte m0 m (280 + j) = 0

/-- After `PAD_FIRST`. -/
structure Stage3 (m0 m1 m : MachineData) : Prop where
  fr : Fr m0 m1 m
  rsp : m.regs.get64 .rsp = frAt m0 + 8#64
  blk : ∀ i < 136, frByte m0 m (8 + i) =
    (if i < nOf m0 then (input m0).getD i 0 else 0) ^^^ (if i = nOf m0 then 1 else 0)
  zero : ∀ j < 64, frByte m0 m (280 + j) = 0

/-- After `keccak_f`: the padded input absorbed into the zero state. -/
structure Stage4 (m0 m1 m : MachineData) : Prop where
  fr : Fr m0 m1 m
  rsp : m.regs.get64 .rsp = frAt m0 + 8#64
  state : bytesOf m.dmem (frAt m0 + BitVec.ofNat 64 144) 200 =
    absorb (List.replicate 200 0) (finalBlock (input m0))

end

public section

open NativeRustcX64.Hasher.Finalize (getD_finalBlock byteOf_xorW8 byteOf_ofNat_lt)

theorem length_input (m0 : MachineData) : (input m0).length = nOf m0 := length_bytesOf ..

variable [Host] {k : Nat}

/-- **The prologue and the copies to the block.** -/
theorem stage2_spec (hp : Placed code k)
    (hmemcpy : Spec (Labels.label NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost)
    {m0 : MachineData} (hpre : HashPre m0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b2Offset) ∧ ∃ m1, Pro m0 m1 ∧ Stage2 m0 m1 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hs8 := g.s8
  have hn := g.n
  have hf := frAt_toNat g
  have hmapF := mapped_frame hpre
  have hFnw : (frAt m0).toNat + 376 ≤ 2 ^ 64 := by rw [hf]; omega
  have hFo : ∀ o, o < 376 → (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
    fun o ho => toNat_add_ofNat' (by omega)
  have hN : reg m0 .rdx = BitVec.ofNat 64 (nOf m0) := by
    apply BitVec.eq_of_toNat_eq
    simp [nOf]
  -- The prologue.
  let env0 := Env.ofMachine m0 (gotRegions m0 "memset") (fun _ => 0)
    (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hwf0 : env0.WF := wf_got hpre (fun _ h => h) (by simp)
  have hbF0 : env0.base 0 = frAt m0 := rfl
  have hknown0 : ∀ i < 8, env0.mem0.get? (env0.base 1 + BitVec.ofNat 64 (0 + i)) =
      some (byteOf ((Sym.label "memset").eval env0) i) := by
    intro i hi
    simp only [Nat.zero_add]
    exact (got_of hpre).byte (l := "memset") (by simp) hi
  have hm0base := match_ofMachine (m := m0) (regions := gotRegions m0 "memset")
    (vars := fun _ => 0) (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
    (sregions := [376, 8]) (known := [(.rsp, .ptr 0 368)])
    (labels := []) (bounds := []) (aliases := [(.gotSlot "memset", 1, 0)])
    ⟨rfl, rfl, trivial⟩
    ⟨by
      simp only [Sym.eval]
      show spAt m0 = spAt m0 - 368#64 + 368#64
      exact (BitVec.sub_add_cancel _ _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  have hm0 : Match env0 entryS m0 := hm0base.withKnownBytes hknown0
  refine exec_then (hb0 hp) run_b0 hwf0 (fun _ _ => rfl) hm0 fun st1 hm1 hpc1 => ?_
  have hl0 := b0_mem
  rw [after_eq run_b0] at hl0
  have hsl0 := b0_slots
  rw [after_eq run_b0] at hsl0
  have hz0 := b0_zero
  rw [after_eq run_b0] at hz0
  have h01 : SameOutside m0.dmem st1.data.dmem (InRange (frAt m0) 368) := fun p hp =>
    hm1.get?_mem0 hwf0 fun hw => hp ((inRange_iff (by omega)).mpr
      (written_lim (r := 0) (lim := 368) rfl (fun w hw =>
        ⟨(hl0 w hw).1, by rcases (hl0 w hw).2 with h | h <;> omega⟩) hw))
  have hX : ∀ r v, (after b0 entryS).reg r = some v → reg st1.data r = v.eval env0 :=
    fun r v h => by
      rw [after_eq run_b0] at h
      exact hm1.regs r v h
  have hpro : Pro m0 st1.data :=
    { same := h01
      slots := fun p hpm => hm1.bytesAt_write (r := 0) (o := p.1) (n := 8) (sz := 376) rfl (by
        simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
        rcases hpm with h | h | h <;> rw [h] <;> decide) (hsl0 p hpm)
      rbx := hX .rbx (.reg .rdi) (by rw [after_eq run_b0]; rfl)
      r14 := hX .r14 (.reg .rdx) (by rw [after_eq run_b0]; rfl)
      r15 := hX .r15 (.reg .rsi) (by rw [after_eq run_b0]; rfl)
      saved := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hX .rbp (.reg .rbp) (by rw [after_eq run_b0]; rfl)
        · exact hX .r12 (.reg .r12) (by rw [after_eq run_b0]; rfl)
        · exact hX .r13 (.reg .r13) (by rw [after_eq run_b0]; rfl) }
  have hz1 : ∀ j < 64, frByte m0 st1.data (280 + j) = 0 := fun j hj => by
    unfold frByte
    rw [hm1.mem 0 (frAt m0) 376 rfl (280 + j) (by omega)]
    unfold memByte
    rw [hz0 j hj]
    simp [Sym.eval, byteOf]
  have hrdi1 : reg st1.data .rdi = frAt m0 + BitVec.ofNat 64 (8 + nOf m0) := by
    rw [hX .rdi _ (by rw [after_eq run_b0]; rfl)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hbF0]
    rw [show env0.regs .rdx = reg m0 .rdx from rfl, hN, ← add_ofNat_add]
    rfl
  have hrsi1 : reg st1.data .rsi = 0#64 := hX .rsi (.lit 0) (by rw [after_eq run_b0]; rfl)
  have hrdx1 : (reg st1.data .rdx).toNat = 136 - nOf m0 := by
    rw [hX .rdx _ (by rw [after_eq run_b0]; rfl)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env0.regs .rdx = reg m0 .rdx from rfl, hN, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hrsp1 : st1.data.regs.get64 .rsp = frAt m0 := by
    show reg st1.data .rsp = _
    rw [hX .rsp _ (by rw [after_eq run_b0]; rfl)]; simp only [Sym.eval, hbF0]; simp
  have hk1 : Kept m0.dmem st1.data.dmem := hm1.kept hwf0
  -- `memset`: the block's tail zeroed.
  refine call_then hpc1 hmemset ?pre1 fun st2 hpc2 hrsp2 hpost2 => ?_
  case pre1 =>
    refine ⟨⟨Nat.zero_le _, by rw [rspOf, hrsp1]; omega, fun i hi => ?_⟩, fun i hi => ?_, ?_, ?_⟩
    · rw [rspOf, hrsp1, BitVec.sub_zero]
      exact hk1 _ (hmapF i (by omega))
    · rw [hrdi1, add_ofNat_add]; rw [hrdx1] at hi
      exact hk1 _ (hmapF _ (by omega))
    · show (reg st1.data .rdi).toNat + (reg st1.data .rdx).toNat ≤ _
      rw [hrdi1, hrdx1, hFo _ (by omega)]; omega
    · show (reg st1.data .rdi).toNat + (reg st1.data .rdx).toNat ≤ (rspOf st1.data).toNat ∨
        (rspOf st1.data).toNat + 8 ≤ (reg st1.data .rdi).toNat
      rw [rspOf, hrsp1, hrdi1, hrdx1, hFo _ (by omega)]; omega
  obtain ⟨-, hbytes2, hsame2, hsaved2⟩ := hpost2
  rw [hrdi1, hrsi1, hrdx1] at hbytes2
  rw [hrdi1, hrdx1] at hsame2
  have hfr2 : Fr m0 st1.data st2.data := (Fr.init hk1).call hsaved2 hsame2 fun p h => by
    rw [inRange_iff (by rw [hFo _ (by omega)]; omega), hFo _ (by omega)] at h
    exact chg_of_frame g (o := 8 + nOf m0) (n := 136 - nOf m0) (by omega) h
  have hrsp2' : st2.data.regs.get64 .rsp = frAt m0 + 8#64 := by
    rw [show st2.data.regs.get64 .rsp = rspOf st2.data from rfl, hrsp2, rspOf, hrsp1]
  -- `b1`, and `memcpy`: the input.
  obtain ⟨d2, pc2⟩ := st2
  have hpc2' : pc2 = Host.addrOf (k + b1Offset) := by rw [show pc2 = _ from hpc2]; rfl
  subst hpc2'
  let env2 := Env.ofMachine d2 (gotRegions m0 "memcpy") (fun _ => 0)
    (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf2 : env2.WF := wf_got hpre hfr2.kept (by simp)
  have hknown2 : ∀ i < 8, env2.mem0.get? (env2.base 1 + BitVec.ofNat 64 (0 + i)) =
      some (byteOf ((Sym.label "memcpy").eval env2) i) := by
    intro i hi
    simp only [Nat.zero_add]
    change d2.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) = _
    rw [got_same hpre hfr2 hpro (l := "memcpy") (by simp) hi]
    exact (got_of hpre).byte (l := "memcpy") (by simp) hi
  have hm2base := match_ofMachine (m := d2) (regions := gotRegions m0 "memcpy")
    (vars := fun _ => 0) (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec)
    (sregions := [376, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
    (bounds := []) (aliases := [(.gotSlot "memcpy", 1, 0)]) ⟨rfl, rfl, trivial⟩
    ⟨by simp only [Sym.eval]; exact hrsp2', trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  have hm2 : Match env2 setS d2 := hm2base.withKnownBytes hknown2
  refine exec_then (hb1 hp) run_b1 hwf2 (fun _ _ => rfl) hm2 fun st3 hm3 hpc3 => ?_
  have hl1 := b1_mem
  rw [after_eq run_b1] at hl1
  have hw1 : ∀ p, Written env2 (after b1 setS) p →
      (frAt m0).toNat ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + 8 := by
    rw [after_eq run_b1]
    exact fun p hw => written_lim (r := 0) (h := frAt m0) (sz := 376) rfl (lim := 8)
      (fun w hw => by rw [hl1] at hw; simp only [List.mem_singleton] at hw; subst hw; decide) hw
  have hmem3 : ∀ p, ¬((frAt m0).toNat ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + 8) →
      st3.data.dmem.get? p = d2.dmem.get? p := fun p hp =>
    hm3.get?_mem0 hwf2 fun hw => hp (hw1 p (by rw [after_eq run_b1]; exact hw))
  have hfr3 : Fr m0 st1.data st3.data := hfr2.block hm3 hwf2
    (fun r hr => by
      simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun p hw => chg_of_frame g (o := 0) (n := 8) (by decide)
      (by have := hw1 p (by rw [after_eq run_b1]; exact hw); omega))
  have hrdi3 : reg st3.data .rdi = frAt m0 + BitVec.ofNat 64 8 := by
    unfold reg; rw [hm3.regs .rdi _ rfl]; rfl
  have hrsi3 : reg st3.data .rsi = dAt m0 := by
    unfold reg; rw [hm3.regs .rsi _ rfl]
    exact (hfr2.regs .r15 (by simp [savedRegs])).trans hpro.r15
  have hrdx3 : (reg st3.data .rdx).toNat = nOf m0 := by
    unfold reg; rw [hm3.regs .rdx _ rfl]
    show (reg d2 .r14).toNat = _
    rw [hfr2.regs .r14 (by simp [savedRegs]), hpro.r14]
    rfl
  have hrsp3 : st3.data.regs.get64 .rsp = frAt m0 := by
    rw [hm3.regs .rsp _ rfl]; simp only [Sym.eval]; simp; rfl
  refine call_then hpc3 hmemcpy ?pre3 fun st4 hpc4 hrsp4 hpost4 => ?_
  case pre3 =>
    have hd := g.ds
    refine ⟨⟨Nat.zero_le _, by rw [rspOf, hrsp3]; omega, fun i hi => ?_⟩, fun i hi => ?_,
      fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · rw [rspOf, hrsp3, BitVec.sub_zero]
      exact hfr3.kept _ (hmapF i (by omega))
    · rw [hrdi3, add_ofNat_add]; rw [hrdx3] at hi
      exact hfr3.kept _ (hmapF _ (by omega))
    · rw [hrsi3]; rw [hrdx3] at hi
      exact hfr3.kept _ (hpre.2.2.2.1 i hi)
    · show (reg st3.data .rdi).toNat + (reg st3.data .rdx).toNat ≤ _
      rw [hrdi3, hrdx3, hFo _ (by omega)]; omega
    · show (reg st3.data .rsi).toNat + (reg st3.data .rdx).toNat ≤ _
      rw [hrsi3, hrdx3]; exact g.d
    · show (reg st3.data .rdi).toNat + (reg st3.data .rdx).toNat ≤ (reg st3.data .rsi).toNat ∨
        (reg st3.data .rsi).toNat + (reg st3.data .rdx).toNat ≤ (reg st3.data .rdi).toNat
      rw [hrdi3, hrsi3, hrdx3, hFo _ (by omega), hf]; omega
    · show (reg st3.data .rdi).toNat + (reg st3.data .rdx).toNat ≤ (rspOf st3.data).toNat ∨
        (rspOf st3.data).toNat + 8 ≤ (reg st3.data .rdi).toNat
      rw [rspOf, hrsp3, hrdi3, hrdx3, hFo _ (by omega)]; omega
  obtain ⟨-, hbytes4, hsame4, hsaved4⟩ := hpost4
  rw [hrdi3, hrsi3, hrdx3] at hbytes4
  rw [hrdi3, hrdx3] at hsame4
  have hsrc : bytesOf st3.data.dmem (dAt m0) (nOf m0) = input m0 :=
    bytesOf_congr fun i hi => input_same g hfr3 hpro hi
  rw [hsrc] at hbytes4
  have hfr4 : Fr m0 st1.data st4.data := hfr3.call hsaved4 hsame4 fun p h => by
    rw [inRange_iff (by rw [hFo _ (by omega)]; omega), hFo _ (by omega)] at h
    exact chg_of_frame g (o := 8) (n := nOf m0) (by omega) h
  refine Eventually.done _ ⟨by rw [hpc4]; rfl, st1.data, hpro, hfr4, ?_, fun i hi => ?_,
    fun j hj => ?_⟩
  · rw [show st4.data.regs.get64 .rsp = rspOf st4.data from rfl, hrsp4, rspOf, hrsp3]
  · -- The block: the input, then `memset`'s zeros.
    unfold frByte
    have hp8 : (frAt m0 + BitVec.ofNat 64 (8 + i)).toNat = (frAt m0).toNat + 8 + i := by
      rw [hFo _ (by omega)]; omega
    by_cases h1 : i < nOf m0
    · rw [ite_pos' h1, ← add_ofNat_add, hbytes4 i (by rw [length_input]; exact h1),
        Option.getD_some, getElem_eq_getD]
    · rw [ite_neg' h1, hsame4 _ (fun h => by
          rw [inRange_iff (by rw [hFo _ (by omega)]; omega), hFo _ (by omega), hp8] at h
          omega),
        hmem3 _ (by rw [hp8]; omega),
        show frAt m0 + BitVec.ofNat 64 (8 + i) =
          frAt m0 + BitVec.ofNat 64 (8 + nOf m0) + BitVec.ofNat 64 (i - nOf m0) by
          rw [add_ofNat_add]; congr 2; omega,
        hbytes2 (i - nOf m0) (by simp; omega)]
      simp
  · -- The state's last 64 bytes: as after the prologue.
    unfold frByte
    have hp : (frAt m0 + BitVec.ofNat 64 (280 + j)).toNat = (frAt m0).toNat + 280 + j := by
      rw [hFo _ (by omega)]; omega
    rw [hsame4 _ (fun h => by
        rw [inRange_iff (by rw [hFo _ (by omega)]; omega), hFo _ (by omega), hp] at h
        omega),
      hmem3 _ (by rw [hp]; omega),
      hsame2 _ (fun h => by
        rw [inRange_iff (by rw [hFo _ (by omega)]; omega), hFo _ (by omega), hp] at h
        omega)]
    exact hz1 j hj

/-- **`PAD_FIRST`.** -/
theorem stage3_spec (hp : Placed code k) {m0 m1 m : MachineData} (hpre : HashPre m0)
    (hpro : Pro m0 m1) (hs2 : Stage2 m0 m1 m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + (b2Offset + b2a.length)) ∧ Stage3 m0 m1 st.data)
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hn := g.n
  have hfr := hs2.fr
  have hmapF : Mapped m.dmem (frAt m0) 376 := fun i hi => hfr.kept _ (mapped_frame hpre i hi)
  have hFnw : (frAt m0).toNat + 376 ≤ 2 ^ 64 := by rw [hf]; omega
  have hpos : (frAt m0 + BitVec.ofNat 64 (8 + nOf m0)).toNat = (frAt m0).toNat + 8 + nOf m0 :=
    by rw [toNat_add_ofNat' (by omega)]; omega
  have hwf : (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (8 + nOf m0), 1)]).WF :=
    Env.wf_of ⟨⟨fun i hi => by rw [add_ofNat_add]; exact hmapF _ (by omega),
      by show _ + 1 ≤ _; rw [hpos]; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb : (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (8 + nOf m0), 1)]).base 0 =
      frAt m0 + BitVec.ofNat 64 (8 + nOf m0) := Env.base_ofMachine m _ _ _ rfl
  have hr14 : m.regs.get64 .r14 = BitVec.ofNat 64 (nOf m0) := by
    show reg m .r14 = _
    rw [hfr.regs .r14 (by simp [savedRegs]), hpro.r14]
    apply BitVec.eq_of_toNat_eq
    simp [nOf]
  have hma : Match (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (8 + nOf m0), 1)]) padS m :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      simp only [padAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hb]
      rw [hs2.rsp, hr14, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        add_ofNat_add], trivial⟩
  refine exec_then (hb2a hp) run_b2a hwf (fun _ h => nomatch h) hma fun st hm' hpc => ?_
  have hl := b2a_mem
  rw [after_eq run_b2a] at hl
  have hmem : ∀ p, ¬p = frAt m0 + BitVec.ofNat 64 (8 + nOf m0) →
      st.data.dmem.get? p = m.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf fun hw => hp (by
      have := written_lim (r := 0) (h := frAt m0 + BitVec.ofNat 64 (8 + nOf m0)) (sz := 1)
        rfl (lim := 1) (fun w hw => by
          rw [hl] at hw; simp only [List.mem_singleton] at hw; subst hw; decide) hw
      apply BitVec.eq_of_toNat_eq
      omega)
  have hpad : st.data.dmem.get? (frAt m0 + BitVec.ofNat 64 (8 + nOf m0)) =
      some ((m.dmem.get? (frAt m0 + BitVec.ofNat 64 (8 + nOf m0))).getD 0 ^^^ 1) := by
    have := hm'.mem 0 _ 1 rfl 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this, hl]
    simp only [memByte, findWrite, Nat.le_refl, Nat.zero_add, Nat.zero_lt_one, and_self,
      ↓reduceIte, Nat.sub_zero, Sym.eval]
    rw [byteOf_xorW8, byteOf_load (by omega) (by omega), hb, Env.ofMachine_mem0,
      Nat.add_zero, BitVec.add_zero, byteOf_ofNat_lt 1 (by omega)]
    rfl
  have hfr' : Fr m0 m1 st.data := hfr.block hm' hwf
    (fun r hr => by
      have h5 := after_eq run_b2a
      simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (by rw [← h5]; rfl))
    (fun p hw => by
      have := written_lim (r := 0) (h := frAt m0 + BitVec.ofNat 64 (8 + nOf m0)) (sz := 1)
        rfl (lim := 1) (fun w hw => by
          rw [hl] at hw; simp only [List.mem_singleton] at hw; subst hw; decide) hw
      exact chg_of_frame g (o := 8 + nOf m0) (n := 1) (by omega) (by omega))
  have hne : ∀ i, i ≠ nOf m0 → i < 368 →
      ¬frAt m0 + BitVec.ofNat 64 (8 + i) = frAt m0 + BitVec.ofNat 64 (8 + nOf m0) :=
    fun i hi hi' h => hi (by
      have := congrArg BitVec.toNat h
      rw [hpos, toNat_add_ofNat' (by omega)] at this
      omega)
  refine Eventually.done _ ⟨by rw [hpc]; rfl, hfr', ?_, fun i hi => ?_, fun j hj => ?_⟩
  · rw [Match.reg_atom hm' rfl]
    exact hs2.rsp
  · have hget := hs2.blk i hi
    unfold frByte at hget ⊢
    by_cases hi2 : i = nOf m0
    · subst hi2
      rw [hpad, Option.getD_some, hget, ite_pos' rfl]
    · rw [hmem _ (hne i hi2 (by omega)), hget, ite_neg' hi2, UInt8.xor_zero]
  · have := hs2.zero j hj
    unfold frByte at this ⊢
    rw [hmem _ (by
      rw [show 280 + j = 8 + (272 + j) by omega]
      exact hne _ (by omega) (by omega))]
    exact this

/-- **The padded block absorbed.** -/
theorem stage4_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m1 m : MachineData} (hpre : HashPre m0) (hpro : Pro m0 m1) (hs3 : Stage3 m0 m1 m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b3Offset) ∧ Stage4 m0 m1 st.data)
      ⟨m, Host.addrOf (k + (b2Offset + b2a.length))⟩ := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hn := g.n
  have hfr := hs3.fr
  have hFnw : (frAt m0).toNat + 376 ≤ 2 ^ 64 := by rw [hf]; omega
  have hFo : ∀ o, o < 376 → (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
    fun o ho => toNat_add_ofNat' (by omega)
  have hmapF : Mapped m.dmem (frAt m0) 376 := fun i hi => hfr.kept _ (mapped_frame hpre i hi)
  have hwf : (Env.ofMachine m [(frAt m0, 376)] (fun _ => 0)
      (Host.addrOf (k + (b2Offset + b2a.length) + b2b.length)).toBitVec).WF :=
    Env.wf_of ⟨⟨hmapF, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hbF : (Env.ofMachine m [(frAt m0, 376)] (fun _ => 0)
      (Host.addrOf (k + (b2Offset + b2a.length) + b2b.length)).toBitVec).base 0 = frAt m0 :=
    Env.base_ofMachine m _ _ _ rfl
  have hmx := match_ofMachine (m := m) (regions := [(frAt m0, 376)]) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + (b2Offset + b2a.length) + b2b.length)).toBitVec)
    (sregions := [376]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
    (aliases := []) ⟨rfl, trivial⟩
    ⟨by simp only [Sym.eval, hbF]; exact hs3.rsp, trivial⟩ trivial trivial trivial
  refine exec_then (hb2b hp) run_b2b hwf (fun _ _ => rfl) hmx fun st5 hm5 hpc5 => ?_
  have hl := b2b_mem
  rw [after_eq run_b2b] at hl
  -- The zero state XOR the padded block.
  have hxor : bytesOf st5.data.dmem (frAt m0 + BitVec.ofNat 64 144) 200 =
      xorBlock (List.replicate 200 0) (finalBlock (input m0)) := by
    refine ext_getD (by simp [length_bytesOf, xorBlock, length_stateBytes]) fun j hj => ?_
    rw [length_bytesOf] at hj
    rw [getD_bytesOf _ _ hj, add_ofNat_add, b2b_byte hm5 hwf rfl hl hj, getD_xorBlock _ _ hj]
    simp only [Env.ofMachine_mem0]
    have hz : (List.replicate 200 (0 : UInt8)).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_pos' (by omega)]
      rfl
    rw [hz]
    by_cases h1 : j < 136
    · have hB := hs3.blk j h1
      unfold frByte at hB
      rw [ite_pos' h1, ite_pos' h1, hB, getD_finalBlock (by rw [length_input]; omega) h1,
        length_input, UInt8.zero_xor]
    · rw [ite_neg' h1, ite_neg' h1]
      have hZ := hs3.zero (j - 136) (by omega)
      unfold frByte at hZ
      rw [show 280 + (j - 136) = 144 + j by omega] at hZ
      exact hZ
  -- `keccak_f`.
  have hrsp5 : st5.data.regs.get64 .rsp = frAt m0 := by
    rw [hm5.regs .rsp _ rfl]; simp only [Sym.eval, hbF]; simp
  have hspN : (rspOf st5.data).toNat = (spAt m0).toNat - 368 := by rw [rspOf, hrsp5, hf]
  have hsb : stackBelow st5.data keccakFStack = frAt m0 - 288#64 := by
    rw [stackBelow, rspOf, hrsp5]; rfl
  have hS288 : (frAt m0 - 288#64).toNat = (spAt m0).toNat - 656 := chg_base g
  have hrdi : reg st5.data .rdi = frAt m0 + BitVec.ofNat 64 144 := by
    unfold reg; rw [hm5.regs .rdi _ rfl]; simp only [Sym.eval, hbF]; rfl
  have hmapS : Mapped m0.dmem (frAt m0 - 288#64) 664 := fun i hi => by
    have := hpre.1.2.2 i (by show i < 656 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 hashStack = frAt m0 - 288#64 by
      apply BitVec.eq_of_toNat_eq
      rw [hashStack_eq, Finalize.toNat_sub_ofNat' (by unfold spAt at hs; omega), hS288]
      rfl] at this
  have hk5 : Kept m.dmem st5.data.dmem := hm5.kept hwf
  refine call_then hpc5 hkf ?pre fun st6 hpc6 hrsp6 hpost6 => ?_
  case pre =>
    simp only [KeccakFPre, keccakFStack]
    refine ⟨⟨by rw [hspN]; omega, by rw [hspN]; omega, fun i hi => ?_⟩,
      ⟨fun i hi => ?_, gr.nw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
    · rw [show rspOf st5.data - BitVec.ofNat 64 288 = frAt m0 - 288#64 by
        rw [rspOf, hrsp5]]
      exact hk5 _ (hfr.kept _ (hmapS i (by omega)))
    · have hrcl : rcBytes.length = 192 := by
        rw [rcBytes, List.length_flatMap]
        simp only [length_wordBytes]
        rfl
      rw [hrcl] at hi
      rw [hm5.get?_mem0 hwf (fun hw => by
          have := written_lim (r := 0) (h := frAt m0) (sz := 376) rfl (lim := 280)
            (fun w hw => by rw [hl] at hw; exact hashMem_bounds w hw) hw
          rw [toNat_add_ofNat' (by have := gr.nw; omega), hf] at this
          have := gr.rs
          omega),
        Env.ofMachine_mem0, rc_same g gr hfr hpro hi]
      exact hpre.2.1.1 i (by rw [hrcl]; exact hi)
    · show _ + 192 ≤ (stackBelow st5.data 288).toNat ∨ (stackBelow st5.data 288).toNat + 296 ≤ _
      rw [show stackBelow st5.data 288 = frAt m0 - 288#64 from hsb, hS288]
      have := gr.rs
      omega
    · rw [hrdi, add_ofNat_add]
      exact hk5 _ (hfr.kept _ (mapped_frame hpre _ (by omega)))
    · show (reg st5.data .rdi).toNat + 200 ≤ _
      rw [hrdi, hFo _ (by omega)]; omega
    · show (reg st5.data .rdi).toNat + 200 ≤ (stackBelow st5.data 288).toNat ∨
        (stackBelow st5.data 288).toNat + 296 ≤ (reg st5.data .rdi).toNat
      rw [hrdi, show stackBelow st5.data 288 = frAt m0 - 288#64 from hsb, hS288, hFo _ (by omega),
        hf]
      omega
    · show (reg st5.data .rdi).toNat + 200 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ (reg st5.data .rdi).toNat
      rw [hrdi, hFo _ (by omega), hf]
      have := gr.rs
      omega
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost6
  have hrdi' : reg st5.data .rdi = _ := hrdi
  rw [hrdi', hxor] at hbytesK
  rw [hrdi', hsb, show keccakFStack = 288 from rfl] at hsameK
  have hw5 : ∀ p, Written (Env.ofMachine m [(frAt m0, 376)] (fun _ => 0)
      (Host.addrOf (k + (b2Offset + b2a.length) + b2b.length)).toBitVec) (after b2b copyS) p →
      ChgF m0 p := fun p hw => by
    rw [after_eq run_b2b] at hw
    have := written_lim (r := 0) (h := frAt m0) (sz := 376) rfl (lim := 280)
      (fun w hw => by rw [hl] at hw; exact hashMem_bounds w hw) hw
    exact chg_of_frame g (o := 0) (n := 280) (by decide) ⟨by simpa using this.1, by simpa using this.2⟩
  have hfr6 : Fr m0 m1 st6.data := (hfr.block hm5 hwf (fun r hr => by
      simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun p hw => hw5 p (by rw [after_eq run_b2b]; exact hw))).call hsavedK hsameK
    fun p h => by
      rcases h with h | h
      · rw [inRange_iff (by rw [hFo _ (by omega)]; omega), hFo _ (by omega)] at h
        exact chg_of_frame g (o := 144) (n := 200) (by decide) h
      · unfold ChgF
        rw [inRange_iff (by rw [hS288]; omega), hS288] at h
        rw [inRange_iff (by rw [hS288]; omega), hS288]
        omega
  refine Eventually.done _ ⟨by rw [hpc6]; rfl, hfr6, ?_, ?_⟩
  · rw [show st6.data.regs.get64 .rsp = rspOf st6.data from rfl, hrsp6, rspOf, hrsp5]
  · have := bytesOf_of_bytesAt hbytesK
    rwa [keccakF, length_stateBytes, ← keccakF] at this

/-- **`keccak256::hash` meets its contract.** -/
theorem hash_spec (hp : Placed code k)
    (hmemcpy : Spec (Labels.label NativeRustcX64.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Labels.label NativeRustcX64.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label NativeRustcX64.Common.Hash.entryLabel) HashPre HashPost := by
  intro m0 hpre
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hn := g.n
  have hFnw : (frAt m0).toNat + 376 ≤ 2 ^ 64 := by rw [hf]; omega
  rw [lbl_entry hp]
  refine NativeRustcX64.Eventually.bind (stage2_spec hp hmemcpy hmemset hpre)
    fun st ⟨hpc, m1, hpro, hs2⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine NativeRustcX64.Eventually.bind (stage3_spec hp hpre hpro hs2) fun st ⟨hpc, hs3⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine NativeRustcX64.Eventually.bind (stage4_spec hp hkf hpre hpro hs3)
    fun st ⟨hpc, hs4⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  -- The epilogue.
  have hfr := hs4.fr
  have hmapF : Mapped d.dmem (frAt m0) 376 := fun i hi => hfr.kept _ (mapped_frame hpre i hi)
  have hmapO : Mapped d.dmem (oAt m0) 32 := fun i hi => hfr.kept _ (hpre.2.2.2.2.2.1 i hi)
  have hwf : (Env.ofMachine d [(frAt m0, 376), (oAt m0, 32)]).WF :=
    Env.wf_of ⟨⟨hmapF, hFnw⟩, ⟨hmapO, g.o⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (frAt m0).toNat + 376 ≤ (oAt m0).toNat ∨ (oAt m0).toNat + 32 ≤ (frAt m0).toNat
        rw [hf]; have := g.os; omega))
  have hbF : (Env.ofMachine d [(frAt m0, 376), (oAt m0, 32)]).base 0 = frAt m0 :=
    Env.base_ofMachine d _ _ _ rfl
  have hbO : (Env.ofMachine d [(frAt m0, 376), (oAt m0, 32)]).base 1 = oAt m0 :=
    Env.base_ofMachine d _ _ _ rfl
  have hrbx : d.regs.get64 .rbx = oAt m0 :=
    (hfr.regs .rbx (by simp [savedRegs])).trans hpro.rbx
  have hm := match_ofMachine (m := d) (regions := [(frAt m0, 376), (oAt m0, 32)])
    (vars := fun _ => 0) (ret := 0) (sregions := [376, 32])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
    ⟨rfl, rfl, trivial⟩
    ⟨by simp only [Sym.eval, hbF]; exact hs4.rsp,
      by
        simp only [Sym.eval, hbO]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hrbx, trivial⟩ trivial trivial trivial
  -- The bytes from the frame's 344th are as after the prologue.
  have hhi : ∀ i < 376, 344 ≤ i → d.dmem.get? (frAt m0 + BitVec.ofNat 64 i) =
      m1.dmem.get? (frAt m0 + BitVec.ofNat 64 i) := fun i hi h344 =>
    hfr.same _ (by
      rw [chgF_iff g, toNat_add_ofNat' (by omega), hf]
      omega)
  have hslot : ∀ p ∈ slots, (Env.ofMachine d [(frAt m0, 376), (oAt m0, 32)]).load 0 p.1 8 =
      reg m0 p.2 := by
    intro p hpm
    have hle : 344 ≤ p.1 ∧ p.1 + 8 ≤ 368 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h <;> rw [h] <;> decide
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (reg m0 p.2)))
      (by simp) ?_, ofInt_ofBytes_byteOf]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbF, add_ofNat_add, Env.ofMachine_mem0, hhi _ (by omega) (by omega), ← add_ofNat_add,
      hpro.slots p hpm i (by simp [hi])]
  refine exec_then (hb3 hp) run_b3 hwf (fun _ h => nomatch h) hm fun st hm' hpc' => ?_
  have hl := b3_mem
  rw [after_eq run_b3] at hl
  have hlo := b3_out
  rw [after_eq run_b3] at hlo
  have hreg : ∀ p ∈ slots, reg st.data p.2 = reg m0 p.2 := by
    intro p hpm
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl | rfl
    · unfold reg; rw [hm'.regs .rbx _ rfl]; exact hslot (344, .rbx) (by simp [slots])
    · unfold reg; rw [hm'.regs .r14 _ rfl]; exact hslot (352, .r14) (by simp [slots])
    · unfold reg; rw [hm'.regs .r15 _ rfl]; exact hslot (360, .r15) (by simp [slots])
  have hmem' : ∀ p, ¬((oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 32) →
      st.data.dmem.get? p = d.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf fun hw => hp (written_in (r := 1) rfl hl hw)
  -- The return address.
  have hmapR : Mapped m0.dmem (spAt m0) 8 := fun i hi => by
    have := mapped_frame hpre (368 + i) (by omega)
    rwa [frAt, frame_top] at this
  have hret : ∀ i < 8, d.dmem.get? (frAt m0 + BitVec.ofNat 64 (368 + i)) =
      m0.dmem.get? (spAt m0 + BitVec.ofNat 64 i) := fun i hi => by
    rw [hhi _ (by omega) (by omega), hpro.same _ (by
      rw [frame_iff g, toNat_add_ofNat' (by omega), hf]; omega), frAt, frame_top]
  have hpcR : st.pc = retOf m0 := by
    simp only [PcOk, Sym.eval] at hpc'
    rw [hpc', retOf, loadInt_of_get? _ _ 8
      (fun i => (m0.dmem.get? (spAt m0 + BitVec.ofNat 64 i)).getD 0)
      (fun i hi => by
        have := hmapR i hi
        revert this
        cases h : m0.dmem.get? (spAt m0 + BitVec.ofNat 64 i) with
        | none => simp
        | some v => intro _; exact h)]
    unfold Env.load
    rw [hbF]
    simp only [Env.ofMachine_mem0, Option.getD_some]
    congr 3
    apply List.map_congr_left
    intro i hi
    rw [hret i (List.mem_range.mp hi)]
  have hs656 : (stackBelow m0 hashStack).toNat = (spAt m0).toNat - 656 :=
    Finalize.stackBelow_toNat (by show 656 ≤ (spAt m0).toNat; omega)
  have hhash : hashBytes (input m0) = (absorb (List.replicate 200 0) (finalBlock (input m0))).take 32 :=
    hashBytes_short (by rw [length_input]; exact hn)
  refine Eventually.done _ ⟨hpcR, ?_, ?_, ?_, ?_⟩
  · -- RSP 8 above.
    show st.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ rfl]
    simp only [Sym.eval, hbF]
    show frAt m0 + BitVec.ofInt 64 376 = spAt m0 + 8#64
    apply BitVec.eq_of_toNat_eq
    simp only [frAt, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show BitVec.ofInt 64 376 = 376#64 from rfl]
    simp only [BitVec.toNat_ofNat]
    omega
  · -- The digest.
    intro j hj
    have hlen : (hashBytes (bytesOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat)).length = 32 := by
      rw [show bytesOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat = input m0 from rfl, hhash,
        List.length_take, absorb, keccakF, length_stateBytes]
      rfl
    rw [hlen] at hj
    show st.data.dmem.get? (oAt m0 + BitVec.ofNat 64 j) = _
    rw [hm'.mem 1 (oAt m0) 32 rfl j hj]
    unfold memByte
    rw [hlo j hj]
    simp only [Sym.eval]
    rw [byteOf_load (by omega) (by omega), hbF, Env.ofMachine_mem0,
      show 144 + 8 * (j / 8) + j % 8 = 144 + j by omega]
    have hget := congrArg (·.getD j 0) hs4.state
    simp only at hget
    rw [getD_bytesOf _ _ (show j < 200 by omega), add_ofNat_add] at hget
    rw [hget, getElem_eq_getD]
    rw [show bytesOf m0.dmem (reg m0 .rsi) (reg m0 .rdx).toNat = input m0 from rfl, hhash,
      Native.Keccak.Proof.getD_take, ite_pos' hj]
  · -- Memory outside the output and the stack.
    intro p hp
    change ¬(InRange (oAt m0) 32 p ∨ InRange (stackBelow m0 hashStack) 656 p) at hp
    rw [inRange_iff g.o, inRange_iff (by rw [hs656]; omega), hs656] at hp
    rw [hmem' p (by omega), hfr.same p (by rw [chgF_iff g]; omega),
      hpro.same p (by rw [frame_iff g]; omega)]
  · -- The registers kept.
    refine ⟨fun r hr => ?_, fun p hp => ?_⟩
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hreg (344, .rbx) (by simp [slots])
      · exact (Match.reg_atom hm' rfl).trans
          ((hfr.regs .rbp (by simp [savedRegs])).trans (hpro.saved .rbp (by simp)))
      · exact (Match.reg_atom hm' rfl).trans
          ((hfr.regs .r12 (by simp [savedRegs])).trans (hpro.saved .r12 (by simp)))
      · exact (Match.reg_atom hm' rfl).trans
          ((hfr.regs .r13 (by simp [savedRegs])).trans (hpro.saved .r13 (by simp)))
      · exact hreg (352, .r14) (by simp [slots])
      · exact hreg (360, .r15) (by simp [slots])
    · by_cases hpo : (oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 32
      · exact hm'.kept hwf p (hfr.kept p hp)
      · rw [hmem' p hpo]
        exact hfr.kept p hp

end

end NativeRustcX64.Hasher.Hash
