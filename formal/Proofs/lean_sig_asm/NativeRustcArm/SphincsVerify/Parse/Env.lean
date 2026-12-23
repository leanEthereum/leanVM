module

public import NativeRustcArm.SphincsVerify.Glue

/-!
# The parse's environments: the frame and one input buffer

`Run.envG m rs`: region 0 the frame, then the regions `rs` (the raw signature, 6772 bytes at
`r.sigPtr`: `Run.envSig`; the key, `Run.envPk`). A block run in it that writes only the frame
(`frameWrites`) keeps the frame's invariant (`Frame.of_matchG`) and the frame bytes it does not
write (`bytesAt_keptG`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustcArm.Sym

public section

namespace Run

variable (r : Run) [Labels]

/-- The environment: region 0 the frame, then `rs`. -/
abbrev envG (m : MachineData) (rs : List (BitVec 64 × Nat)) (vars : Nat → BitVec 64 := fun _ ↦ 0) :
    Sym.Env :=
  Sym.Env.ofMachine m ((r.base, 16960) :: rs) vars

/-- The environment of the frame and the raw signature. -/
abbrev envSig (m : MachineData) : Sym.Env := r.envG m [(r.sigPtr, 6772)]

/-- The environment of the frame and the raw key. -/
abbrev envPk (m : MachineData) : Sym.Env := r.envG m [(r.pkPtr, 40)]

/-- **The frame and an input buffer apart from the stack form a well-formed environment.** -/
theorem envG_wf (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {p : BitVec 64} {n : Nat}
    (hmap : Mapped m.dmem p n) (hnw : NoWrap p n)
    (hA : Apart p n (stackBelow r.m0 sphincsStack) sphincsStack) :
    (r.envG m [(p, n)]).WF := by
  have h := r.frame_mapped hpre hF (a := 0) (n := 16960) (by native_decide)
  rw [off_zero] at h
  refine Sym.Env.wf_of ⟨h, ⟨hmap, hnw⟩, trivial⟩ ?_
  refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at he
  subst he
  have := r.apart_off_ext hpre (a := 0) (n := 16960) (by native_decide) hA
  rwa [off_zero] at this

/-- A pointer into the frame. -/
theorem eval_ptr0G {m : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    (o : Nat) : (Sym.ptr 0 (o : Int)).eval (r.envG m rs vars) = r.off o := by
  show (r.envG m rs vars).base 0 + BitVec.ofInt 64 (o : Int) = _
  have : (r.envG m rs vars).base 0 = r.base := rfl
  rw [this, BitVec.ofInt_natCast]
  rfl

/-- A pointer into the input buffer. -/
theorem eval_ptr1G {m : MachineData} {vars : Nat → BitVec 64} {p : BitVec 64} {n : Nat}
    (o : Nat) : (Sym.ptr 1 (o : Int)).eval (r.envG m [(p, n)] vars) = p + BitVec.ofNat 64 o := by
  show (r.envG m [(p, n)] vars).base 1 + BitVec.ofInt 64 (o : Int) = _
  have : (r.envG m [(p, n)] vars).base 1 = p := rfl
  rw [this, BitVec.ofInt_natCast]

omit [Labels] in
/-- The bytes of a load from the input buffer of known bytes. -/
theorem bytes_load1 {m : MachineData} {vars : Nat → BitVec 64} {p : BitVec 64} {sz o n : Nat}
    {bs : List UInt8} (h : BytesAt m.dmem (p + BitVec.ofNat 64 o) bs) (hl : bs.length = n)
    (hn : n ≤ 8) :
    (List.range n).map (byteOf ((r.envG m [(p, sz)] vars).load 1 o n)) = bs := by
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load h2 hn]
  show (m.dmem.get? (p + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [show p + BitVec.ofNat 64 (o + t) = p + BitVec.ofNat 64 o + BitVec.ofNat 64 t by
    rw [BitVec.add_assoc, BitVec.ofNat_add]]
  rw [h t h2]
  rfl

/-- **A fresh symbolic state** for a state of the frame and an input buffer (region 1). -/
theorem match_frameG (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {p : BitVec 64} {n : Nat}
    {vars : Nat → BitVec 64} {known : List (XReg × Sym)} {labels : List (Label × Nat)}
    {bounds : List (Sym × Nat)} {aliases : List (Sym × Nat × Int)}
    (hknown : Sym.AllOf (fun q ↦ (m.regs.getXReg q.1).toBitVec = q.2.eval (r.envG m [(p, n)] vars))
      known)
    (hlabels : Sym.AllOf (fun q ↦ (r.envG m [(p, n)] vars).base q.2 = (Labels.label q.1).toBitVec) labels)
    (hbounds : Sym.AllOf (fun q ↦ (q.1.eval (r.envG m [(p, n)] vars)).toNat < q.2) bounds)
    (haliases : Sym.AllOf (fun q ↦ q.1.eval (r.envG m [(p, n)] vars) =
      (r.envG m [(p, n)] vars).base q.2.1 + BitVec.ofInt 64 q.2.2) aliases) :
    Sym.Match (r.envG m [(p, n)] vars)
      (Sym.init [(16960, true), (n, false)] (.ptr 0 0) known labels bounds aliases) m :=
  Sym.match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
    (by show m.regs.SP.toBitVec = r.base + BitVec.ofInt 64 0; simp only [BitVec.ofInt_ofNat,
      BitVec.add_zero]; exact hF.1)
    hknown hlabels hbounds haliases

/-- **The frame's bytes a block does not write are kept** (all its writes in region 0). -/
theorem bytesAt_keptG (hpre : r.Pre) {m m' : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {S : SState} (hm : Sym.Match (r.envG m rs vars) S m')
    (hwf : (r.envG m rs vars).WF) {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 16960)
    (h : BytesAt m.dmem (r.off o) bs) (hfw : S.mem.all (·.r == 0) = true)
    (hn : noWriteIn S o bs.length = true) : BytesAt m'.dmem (r.off o) bs := by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have hoff := r.off_toNat hpre (a := o) (by omega)
  refine bytesAt_of_sameOutside h (hm.sameOutside hwf) fun i hi ⟨w, hwm, b, sz, hr, h1, h2⟩ ↦ ?_
  simp only [noWriteIn, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hn
  simp only [List.all_eq_true, beq_iff_eq] at hfw
  have hw := hn w hwm
  have hw0 := hfw w hwm
  rw [Sym.toNat_add_ofNat _ _ (by omega), hoff] at h1 h2
  rw [hw0] at hr
  have hrb : (r.envG m rs vars).regions[0]? = some (r.base, 16960) := rfl
  rw [hrb] at hr
  cases hr
  rw [hw0] at hw
  omega

/-- **The invariant after a block** run in the frame and an input buffer. -/
theorem Frame.of_matchG (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {S : SState}
    (hm : Sym.Match (r.envG m rs vars) S m') (hwf : (r.envG m rs vars).WF)
    (hsp : S.sp = .ptr 0 0) (hx29 : S.reg .X29 = some (.ptr 0 16864))
    (hw : frameWrites S = true) : r.Frame m' := by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  refine hF.of_block ?_ ?_ (hm.sameOutside hwf) ?_ (hm.kept hwf)
  · rw [hm.sp, hsp]
    show r.base + BitVec.ofInt 64 0 = r.base
    simp
  · rw [hm.regs .X29 _ hx29]
    show r.base + BitVec.ofInt 64 16864 = r.off 16864
    simp [off]
  · rintro p ⟨w, hwm, b, sz, hr, h1, h2⟩
    simp only [frameWrites, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hw
    obtain ⟨hw0, hwn⟩ := hw w hwm
    rw [hw0] at hr
    have hrb : (r.envG m rs vars).regions[0]? = some (r.base, 16960) := rfl
    rw [hrb] at hr
    cases hr
    exact r.inRange_off hpre (a := 0) (n := 16864) (by native_decide) (by
      rw [off_zero, Sym.inRange_iff (by omega)]
      omega)

end Run

end

end NativeRustcArm.SphincsVerifyProof
