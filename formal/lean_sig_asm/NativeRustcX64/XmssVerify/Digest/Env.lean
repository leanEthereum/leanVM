module

public import NativeRustcX64.XmssVerify.Digest.State

/-!
# `b4`'s environment and what its writes leave (x86-64)

- `envIn`: the frame's regions (`Run.frameRegs`) and the input buffers, region 4 the public key,
  region 5 the raw signature, region 6 the message, read-only with the GOT slots (`wfIn`); `inS`
  describes a state of the frame there (`match_in`). After the block: at a call (`atCall_in`), the
  frame's bytes it does not write (`bytesAt_in`), a register it set to a frame pointer
  (`regIs_in`).
- Bytes stored: the framed context's four immediates (`frame_lits`); the leaf index
  byte-swapped and stored by `movl` is `be32` (`be32_bswap`).
-/

namespace NativeRustcX64.XmssVerifyProof.Digest

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym

@[expose] public section

/-- The frame's regions and the input buffers: the public key, the raw signature, the message. -/
abbrev regsIn (r : Run) [Labels] : List (BitVec 64 × Nat) :=
  r.frameRegs ++ [(r.pkPtr, 40), (r.sigPtr, 2260), (r.msgPtr, 40)]

/-- The environment of the frame and the input buffers, regions 2 to 6 read-only. -/
abbrev envIn (r : Run) [Labels] (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m (regsIn r) (fun _ ↦ 0) ret with roRegions := [2, 3, 4, 5, 6] }

end

public section

section
variable (r : Run) [Labels]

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
theorem wfIn (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) (ret : BitVec 64) :
    (envIn r m ret).WFRo := by
  have hw := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) ret
  obtain ⟨-, hpw, hpA⟩ := r.pk_pre hpre
  obtain ⟨-, hsw, hsA⟩ := r.sig_pre hpre
  obtain ⟨-, hmw, hmA⟩ := r.msg_pre hpre
  have hpm : Mapped m.dmem r.pkPtr 40 := fun i hi ↦ by
    rw [r.pk_at hpre hF.2.2.1 i (by rw [r.hpk]; exact hi)]
    rfl
  have hsm : Mapped m.dmem r.sigPtr 2260 := fun i hi ↦ by
    rw [r.sig_at hpre hF.2.2.1 i (by rw [r.hsig]; exact hi)]
    rfl
  have hmm : Mapped m.dmem r.msgPtr 40 := fun i hi ↦ by
    rw [r.msg_at hpre hF.2.2.1 i (by rw [r.hmsg]; exact hi)]
    rfl
  have ⟨p0, p1⟩ := apart_in r hpre hpA
  have ⟨s0, s1⟩ := apart_in r hpre hsA
  have ⟨g0, g1⟩ := apart_in r hpre hmA
  refine Sym.Env.wf_of_ro ⟨⟨hw.mapped 0 _ _ rfl, hw.noWrap 0 _ _ rfl⟩,
    ⟨hw.mapped 1 _ _ rfl, hw.noWrap 1 _ _ rfl⟩, ⟨hw.mapped 2 _ _ rfl, hw.noWrap 2 _ _ rfl⟩,
    ⟨hw.mapped 3 _ _ rfl, hw.noWrap 3 _ _ rfl⟩, ⟨hpm, hpw⟩, ⟨hsm, hsw⟩, ⟨hmm, hmw⟩, trivial⟩ ?_
  intro i j b b' n n' hro hne hi hj
  have hj7 : j < 7 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simpa using this
  have hi2 : i < 2 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp at this hro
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

/-- **A state of the frame at `b4`** in the frame's and the input buffers' environment: R12 the
key, R13 the signature, RBX the message, R14 `memcpy`. -/
theorem match_in (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) (ret : BitVec 64)
    (h12 : Run.RegIs m .r12 r.pkPtr) (h13 : Run.RegIs m .r13 r.sigPtr)
    (hbx : Run.RegIs m .rbx r.msgPtr)
    (h14 : Run.RegIs m .r14 (Labels.label "memcpy").toBitVec) : Match (envIn r m ret) inS m := by
  have got : ∀ {l : Label}, l ∈ ["memcpy", "memset"] → ∀ {k : Nat},
      (envIn r m ret).base k = gotAddr l → ∀ i < 8, (envIn r m ret).mem0.get?
        ((envIn r m ret).base k + BitVec.ofNat 64 (0 + i)) =
        some (byteOf ((Sym.label l).eval (envIn r m ret)) i) := by
    intro l hl k hk i hi
    rw [hk, Nat.zero_add]
    simpa [Sym.eval] using r.got_byte hpre hF.2.2.1 hl hi
  apply Match.withKnownBytes _ (got (by simp) rfl)
  apply Match.withKnownBytes _ (got (by simp) rfl)
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨?_, ?_, ?_, ?_, h14, trivial⟩ trivial trivial ⟨r.alias8, ?_, ?_, ?_, trivial⟩
  · show rspOf m = r.base + BitVec.ofInt 64 0
    simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hF.1
  · show reg m .r12 = r.pkPtr + BitVec.ofInt 64 0
    rw [show reg m .r12 = r.pkPtr from h12]
    simp
  · show reg m .r13 = r.sigPtr + BitVec.ofInt 64 0
    rw [show reg m .r13 = r.sigPtr from h13]
    simp
  · show reg m .rbx = r.msgPtr + BitVec.ofInt 64 0
    rw [show reg m .rbx = r.msgPtr from hbx]
    simp
  · show r.base + BitVec.ofInt 64 (-16) = (r.base - 16#64) + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 (-16) = -16#64 by decide, show BitVec.ofInt 64 0 = 0#64 by decide]
    bv_omega
  · simp [Sym.eval, Env.base, gotAddr]
  · simp [Sym.eval, Env.base, gotAddr]

/-- The frame's pointer `o` in `envIn`. -/
theorem eval_in {m : MachineData} {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 o).eval (envIn r m ret) = r.off o := by
  simp only [Sym.eval, Run.off, BitVec.ofInt_natCast]
  rfl

/-- **A register `b4` sets to the frame's byte `o`.** -/
theorem regIs_in {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (envIn r m ret) S m') {y : Reg64} {o : Nat} (h : S.reg y = some (.ptr 0 o)) :
    Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs reg
  rw [hm.regs y _ h, eval_in]

/-- The places `b4`'s writes cover (`Run.frameWrites`): in the stack area, off the saved
registers. -/
theorem written_in (hpre : r.Pre) {m : MachineData} {ret : BitVec 64} {S : SState}
    (hw : Run.frameWrites S = true) :
    ∀ p, Sym.Written (envIn r m ret) S p → r.StackArea p ∧ ¬InRange (r.off 6600) 48 p := by
  have hb := r.base_toNat hpre
  rintro p ⟨w, hwm, b, sz, hr, h1', h2⟩
  simp only [Run.frameWrites, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  have hs := r.off_toNat hpre (a := 6600) (by decide)
  rw [r.stackArea_iff hpre, Sym.inRange_iff (by rw [hs]; omega), hs]
  rcases hw w hwm with ⟨hw0, hwn⟩ | ⟨hw1, hwn⟩
  · rw [hw0, show (envIn r m ret).regions[0]? = some (r.base, frameRegion) from rfl] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    omega
  · rw [hw1, show (envIn r m ret).regions[1]? = some (r.base - 16#64, 16) from rfl] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    omega

/-- **At a call after `b4`**: RSP 8 below the base. -/
theorem atCall_in (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) {ret : BitVec 64}
    {S : SState} (hm : Match (envIn r m ret) S m') (hwf : (envIn r m ret).WFRo)
    (hsp : S.reg .rsp = some (.ptr 0 (-8))) (hw : Run.frameWrites S = true) : r.AtCall m' := by
  have hF' := Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 (m' := { m' with regs := m.regs })
    hF.1 (hm.sameOutside_ro hwf) (written_in r hpre hw) (hm.kept_ro hwf)
  refine ⟨?_, hF'.2.1, hF'.2.2.1, hF'.2.2.2⟩
  rw [rspOf, hm.regs .rsp _ hsp]
  show r.base + BitVec.ofInt 64 (-8) + 8#64 = r.base
  rw [show BitVec.ofInt 64 (-8) = -8#64 by decide]
  bv_omega

/-- **Frame bytes `b4` does not write** (`Run.noWriteIn`) are kept. -/
theorem bytesAt_in (hpre : r.Pre) {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (envIn r m ret) S m') (hwf : (envIn r m ret).WFRo) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ 6648) (h : BytesAt m.dmem (r.off o) bs)
    (hn : Run.noWriteIn S o bs.length = true) : BytesAt m'.dmem (r.off o) bs := by
  have hb := r.base_toNat hpre
  have hoff := r.off_toNat hpre (a := o) (by omega)
  refine bytesAt_of_sameOutside h (hm.sameOutside_ro hwf)
    fun i hi ⟨w, hwm, b, sz, hr, hl1, hl2⟩ ↦ ?_
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hn
  rw [Sym.toNat_add_ofNat _ _ (by omega), hoff] at hl1 hl2
  rcases hn w hwm with ⟨hr', hw⟩ | ⟨hr', hw⟩
  · rw [hr'] at hr
    cases hr
    omega
  · rw [hr'] at hr
    cases hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    rw [hlo] at hl1 hl2
    omega

end

/-! ## Bytes stored -/

/-- **The framed context**: the bytes of `b4`'s three immediates at `1196`, `1204`, `1212`. -/
theorem frame_lits :
    (List.range 8).map (byteOf (BitVec.ofNat 64 5573325903463453184)) ++
        (List.range 8).map (byteOf (BitVec.ofNat 64 3780545608574194515)) ++
        (List.range 4).map (byteOf (BitVec.ofNat 64 808857940)) = frame := by
  decide

/-- A value's byte `t`: its bits `8 t .. 8 t + 8`. -/
theorem byteOf_shift (v : BitVec 64) (t : Nat) :
    (byteOf v t).toNat = ((v >>> (8 * t)).setWidth 8).toNat := by
  simp [byteOf, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `bswapl` then `movl`: the 4 low bytes reversed. -/
theorem bswap_bytes (y : BitVec 64) :
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 0).setWidth 8 = (y >>> 24).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 8).setWidth 8 = (y >>> 16).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 16).setWidth 8 = (y >>> 8).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 24).setWidth 8 = (y >>> 0).setWidth 8 := by
  simp only [UnOp.apply, bswapW, ext, Sym.low, bswap32, BitVec.take, BitVec.drop]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight] <;> simp [Width.bits]

/-- **The leaf index stored by `movl`** is its little-endian bytes. -/
theorem u32_trunc (x : UInt32) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.toNat))) =
      u32Bytes x := by
  apply List.ext_getElem (by simp [u32Bytes, leBytes])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, u32Bytes, leBytes]
  have hv : (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.toNat)).toNat = x.toNat := by
    have hx := x.toNat_lt
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    show x.toNat % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = _
    omega
  rw [byteOf, hv, Nat.pow_mul]

/-- **The leaf index byte-swapped and stored by `movl`** is `be32(e)`. -/
theorem be32_bswap (e : UInt32) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (bswapW .W32 (BitVec.ofNat 64 e.toNat)))) =
      be32 e := by
  obtain ⟨h0, h1, h2, h3⟩ := bswap_bytes (BitVec.ofNat 64 e.toNat)
  apply List.ext_getElem (by simp [be32, u32Bytes, leBytes])
  intro t ht _
  simp only [List.length_map, List.length_range] at ht
  simp only [List.getElem_map, List.getElem_range, be32, u32Bytes, leBytes, List.getElem_reverse]
  apply UInt8.toNat.inj
  rw [byteOf_shift, UInt8.toNat_ofNat']
  interval_cases t
  · rw [show 8 * 0 = 0 from rfl, h0]
    simp [Nat.shiftRight_eq_div_pow]
  · rw [show 8 * 1 = 8 from rfl, h1]
    simp [Nat.shiftRight_eq_div_pow]
  · rw [show 8 * 2 = 16 from rfl, h2]
    simp [Nat.shiftRight_eq_div_pow]
  · rw [show 8 * 3 = 24 from rfl, h3]
    simp

end

end NativeRustcX64.XmssVerifyProof.Digest
