module

public import NativeRustcArm.SphincsVerify.Parse.L2
public import NativeRustcArm.SphincsVerify.Rev
public import NativeRustcArm.Hasher.Bytes
public meta import NativeRustcArm.SphincsVerify.Parse.L2
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part0
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part1
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part2
public meta import NativeRustcArm.Code.Sphincs.SphincsVerify.Part3

/-!
# The parse's assembly

The randomizer's copy, the openings' copy to `92`, the three layers' chain values and counters
(stored as `rev`), the paths' copy to `9536`: the parsed signature in the frame.
-/

-- The fact lists' side conditions share one simp set.
set_option linter.unusedSimpArgs false

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

variable (r : Run)

/-- The randomizer's copy at `10004`. -/
def rcp : Fact := ⟨10004, 18, r.sig.randomizer, r.length_randomizer⟩

/-- The openings' copy at `92`. -/
def fors1 : Fact := ⟨92, 5544, r.openPre 28, length_open28 r⟩

/-- The layers' chain values at their places in the parsed signature. -/
def fch0 : Fact := ⟨5636, 1296, cs0 r, length_cs0 r⟩
def fch1 : Fact := ⟨6936, 1296, cs1 r, length_cs1 r⟩
def fch2 : Fact := ⟨8236, 1296, cs2 r, length_cs2 r⟩

/-- The layers' counters, as a layer's frame bytes end with them. -/
def fct0 : Fact := ⟨6932, 4, (slice r.sigBytes 5562 4).reverse, by simp [slice, r.hsig]⟩
def fct1 : Fact := ⟨8232, 4, (slice r.sigBytes 7006 4).reverse, by simp [slice, r.hsig]⟩
def fct2 : Fact := ⟨9532, 4, (slice r.sigBytes 8450 4).reverse, by simp [slice, r.hsig]⟩

/-- The paths' copy at `9536`. -/
def pthp : Fact := ⟨9536, 468, ParseMem.pbytesB r.sigBytes, ParseMem.length_pbytesB r.hsig⟩

/-- The facts at `b31`. -/
def GA : List Fact := (F1 r ++ [ctr2 r, ptr16 r, pa2 r]) ++ [ch2 r]

/-- The registers after `b31`, X22 `v`. -/
def c4 (v : BitVec 64) : List (XReg × BitVec 64) :=
  [(.X25, r.off 92), (.X24, BitVec.ofNat 64 5544), (.X21, r.off 10004), (.X23, r.off 92),
    (.X22, v), (.X26, rv (slice r.sigBytes 7006 4)), (.X19, rv (slice r.sigBytes 8450 4)),
    (.X27, r.off 10048), (.X20, r.off 22544)]

/-- `b31`: the frame, the pointers it stores through. -/
def s31 : SState := init [(25776, true)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X24, .ptr 0 10024), (.X23, .ptr 0 92), (.X21, .lit 9912)]

/-- `b32`: the frame, the pointers it reads. -/
def s32 : SState := init [(25776, true)] (.ptr 0 0)
  [(.X29, .ptr 0 25680), (.X25, .ptr 0 92), (.X24, .lit 5544)]

/-- `b33` and `b34`: the frame, the pointer it reads. -/
def s33 : SState := init [(25776, true)] (.ptr 0 0) [(.X29, .ptr 0 25680), (.X25, .ptr 0 92)]

/-- `b35`: the frame, the pointer it reads. -/
def s35 : SState := init [(25776, true)] (.ptr 0 0) [(.X29, .ptr 0 25680), (.X22, .ptr 0 92)]

end

set_option Elab.async false

sym_block run_b31 := exec b31 s31
sym_block run_b32 := exec b32 s32
sym_block run_b33 := exec b33 s33
sym_block run_b34 := exec b34 s33
sym_block run_b35 := exec b35 s35

public section

variable (r : Run) [NativeRustcArm.Host]

omit [NativeRustcArm.Host] in
theorem RegsAre.mono {m : MachineData} {kn kn' : List (XReg × BitVec 64)} (h : RegsAre m kn)
    (hs : ∀ p ∈ kn', p ∈ kn) : RegsAre m kn' := fun p hp ↦ h p (hs p hp)

omit [NativeRustcArm.Host] in
/-- **Registers after a block and a call**: kept atoms `kn`, set callee-saved registers `kn'`. -/
theorem RegsAre.after_set [Labels] {env : Env} {S : SState} {m m₁ m₂ : MachineData}
    {kn kn' : List (XReg × BitVec 64)} (hm : Match env S m₁) (hS : Saved m₁ m₂)
    (hat : ∀ y ∈ kn.map Prod.fst, S.reg y = some (.reg y) ∧ calleeSaved y = true)
    (henv : ∀ y, env.regs y = (m.regs.getXReg y).toBitVec) (h : RegsAre m kn)
    (hset : RegsAre m₁ kn') (hcs' : ∀ y ∈ kn'.map Prod.fst, calleeSaved y = true) :
    RegsAre m₂ (kn ++ kn') := by
  have k1 := RegsAre.after hm hS hat henv h
  have k2 : RegsAre m₂ kn' := by
    intro p hp
    have := hset p hp
    unfold Run.RegIs at *
    rw [hS.1 p.1 (hcs' p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))]
    exact this
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact k1 p hp
  · exact k2 p hp

omit [NativeRustcArm.Host] in
/-- **A partial store of a value** (its low bytes): where the newest write of the `n` bytes at `o` of
region `r` is `v`'s. -/
def partWrite (ws : List Write) (r o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ decide (findWrite r (o + i) ws = some (v, i))

omit [NativeRustcArm.Host] in
theorem bytesAt_part {env : Env} {S : SState} {m : MachineData} [Labels] (hm : Match env S m)
    {r o n : Nat} {B : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (B, sz)) (hle : o + n ≤ sz)
    {v : Sym} (hc : partWrite S.mem r o n v = true) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) := by
  intro i hi
  have hi' : i < n := by simpa using hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr hi')
  simp only [decide_eq_true_eq] at hc
  rw [addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  rw [hc]
  simp

omit [NativeRustcArm.Host] in
/-- **A counter stored as `rev`**: its four raw bytes, reversed. -/
theorem bytes_ctr {bs : List UInt8} (hl : bs.length = 4) :
    (List.range 4).map (byteOf (rv bs)) = bs.reverse := by
  apply List.ext_getElem (by simp [hl])
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse]
  have ht : t < 4 := by simpa using h1
  rw [rv, byteOf_rev32 _ ht, NativeRustcArm.Hasher.byteOf_ofBytes_of_le bs (by omega)]
  have h3 : 3 - t < bs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, Option.getD_some]
  congr 1
  omega

/-- The facts after `b31`. -/
def GB : List Fact := (GA r ++ [rcp r]) ++ [fors1 r]

/-- **After `b31`**: the randomizer and the openings copied. -/
@[expose] def LF1 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (GB r) ∧ RegsAre m (c4 r (rv (slice r.sigBytes 5562 4)))

/-- **`b31`**: the randomizer's copy, the openings' copy to `92`. -/
theorem lf1 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LD2 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b32Offset ∧ LF1 r st.data) ⟨m, r.pc b31Offset⟩ := by
  obtain ⟨hF, hFacts, hk⟩ := h
  have hkk : RegsAre m [(.X22, rv (slice r.sigBytes 5562 4)), (.X23, r.off 92), (.X24, r.off 10024),
      (.X26, rv (slice r.sigBytes 7006 4)), (.X19, rv (slice r.sigBytes 8450 4)),
      (.X27, r.off 10048), (.X20, r.off 22544), (.X21, BitVec.ofNat 64 9912)] :=
    hk.mono (by simp [c3r])
  have k22 := hkk.head
  have k23 := hkk.tail.head
  have k24 := hkk.tail.tail.head
  have k21 := hkk.tail.tail.tail.tail.tail.tail.tail.head
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hb0 : (r.envG m []).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m []) s31 m :=
    r.match_frame hpre hF (known := [(.X29, .ptr 0 25680), (.X24, .ptr 0 10024), (.X23, .ptr 0 92),
      (.X21, .lit 9912)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r (m := m) (rs := []) 25680).symm, by
        show _ = Sym.eval _ (.ptr 0 ((10024 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact k24, by
        show _ = Sym.eval _ (.ptr 0 ((92 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact k23, k21, trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) b31_in_code b31_next run_b31 hF hwf hm
    (by decide) (by decide) (by decide) (a := 92) (b := 10520) (n := 5544)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 10520))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hRsrc : BytesAt m.dmem (r.off 10024) r.sig.randomizer :=
    hFacts ⟨10024, 18, r.sig.randomizer, r.length_randomizer⟩ (by simp [GA, F1, F0, Base])
  have hR : BytesAt m₁.dmem (r.off 10004) r.sig.randomizer := by
    have := copy hm₁ hb0 (o := 10004) (r' := 0) (o' := 10024) (n := 18) (by decide) (by decide)
      (bs := r.sig.randomizer) r.length_randomizer (by
        show BytesAt m.dmem (r.base + BitVec.ofNat 64 10024) _
        exact hRsrc)
    exact this
  have hL₁ : Facts r m₁ (GA r) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, GA, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1, fch0, fch1, fch2,
        fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc, List.map_cons,
        List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, GA, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1, fch0, fch1, fch2,
        fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc, List.map_cons,
        List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]; decide) hFacts
  have hL₂ : Facts r m₁ (GA r ++ [rcp r]) :=
    Facts.append r hL₁ (Facts.cons r (f := rcp r) hR (Facts.nil r m₁))
  have hL₃ : Facts r m₂ (GA r ++ [rcp r]) :=
    Facts.of_range r hpre (a := 92) (n := 5544)
      (by simp only [InFrame, rng, GA, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1, fch0, fch1, fch2,
        fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc, List.map_cons,
        List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, GA, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1, fch0, fch1, fch2,
        fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc, List.map_cons,
        List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]; decide) hout hL₂
  have hsrc₁ : BytesAt m₁.dmem (r.off 10520) (r.openPre 28) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [length_open28]; omega)
      (hFacts (Base r |>.getLast (by simp [Base])) (by simp [GA, F1, F0, Base])) (by decide)
      (by rw [length_open28]; decide)
  rw [bytesOf_eq hsrc₁ (length_open28 r)] at hB
  refine .done _ ⟨rfl, hF₂, Facts.append r hL₃ (Facts.cons r (f := fors1 r) hB (Facts.nil r m₂)), ?_⟩
  refine RegsAre.mono (RegsAre.after_set hm₁ hS (kn := [(.X22, rv (slice r.sigBytes 5562 4)),
    (.X26, rv (slice r.sigBytes 7006 4)), (.X19, rv (slice r.sigBytes 8450 4)),
    (.X27, r.off 10048), (.X20, r.off 22544)]) (kn' := [(.X23, r.off 92), (.X21, r.off 10004),
    (.X24, BitVec.ofNat 64 5544), (.X25, r.off 92)]) (by simp only [List.map_cons, List.map_nil]; decide) (fun _ ↦ rfl)
    (hkk.mono (by simp)) ?_ (by simp only [List.map_cons, List.map_nil]; decide)) (by simp [c4])
  refine RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.nil m₁))))
  · exact (hm₁.regs .X23 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92)
  · exact (hm₁.regs .X21 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 10004)
  · exact hm₁.regs .X24 _ rfl
  · exact (hm₁.regs .X25 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92)

/-- The facts after `b32` to `b35`. -/
def GC : List Fact := GB r ++ [fch0 r]
def GD : List Fact := (GC r ++ [fct0 r]) ++ [fch1 r]
def GE : List Fact := (GD r ++ [fct1 r]) ++ [fch2 r]
def GF : List Fact := (GE r ++ [fct2 r]) ++ [pthp r]

/-- **After `b32`**: the first layer's chain values at `5636`. -/
@[expose] def LF2 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (GC r) ∧ RegsAre m (c4 r (rv (slice r.sigBytes 5562 4)))

/-- **`b32`**: the first layer's chain values copied to `5636`. -/
theorem lf2 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LF1 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b33Offset ∧ LF2 r st.data) ⟨m, r.pc b32Offset⟩ := by
  obtain ⟨hF, hFacts, hk⟩ := h
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hX25 : Run.RegIs m .X25 (r.off 92) := hk (.X25, r.off 92) (by simp [c4])
  have hX24 : Run.RegIs m .X24 (BitVec.ofNat 64 5544) := hk (.X24, BitVec.ofNat 64 5544) (by simp [c4])
  have hm : Match (r.envG m []) s32 m :=
    r.match_frame hpre hF (known := [(.X29, .ptr 0 25680), (.X25, .ptr 0 92), (.X24, .lit 5544)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r (m := m) (rs := []) 25680).symm, by
        show _ = Sym.eval _ (.ptr 0 ((92 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact hX25, hX24, trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) b32_in_code b32_next run_b32 hF hwf hm
    (by decide) (by decide) (by decide) (a := 5636) (b := 17360) (n := 1296)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 5636))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 17360))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hL₁ : Facts r m₁ (GB r) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hFacts
  have hL₃ : Facts r m₂ (GB r) :=
    Facts.of_range r hpre (a := 5636) (n := 1296)
      (by simp only [InFrame, rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hout hL₁
  have hsrc₁ : BytesAt m₁.dmem (r.off 17360) (cs0 r) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [length_cs0]; omega)
      (hFacts (ch0 r) (by simp [GB, GA, F1, F0])) (by decide) (by rw [length_cs0]; decide)
  rw [bytesOf_eq hsrc₁ (length_cs0 r)] at hB
  refine .done _ ⟨rfl, hF₂, Facts.append r hL₃ (Facts.cons r (f := fch0 r) hB (Facts.nil r m₂)), ?_⟩
  refine RegsAre.mono (RegsAre.after_set hm₁ hS (kn := [(.X21, r.off 10004), (.X23, r.off 92),
    (.X22, rv (slice r.sigBytes 5562 4)), (.X26, rv (slice r.sigBytes 7006 4)),
    (.X19, rv (slice r.sigBytes 8450 4)), (.X27, r.off 10048), (.X20, r.off 22544)])
    (kn' := [(.X25, r.off 92), (.X24, BitVec.ofNat 64 5544)])
    (by simp only [List.map_cons, List.map_nil]; decide) (fun _ ↦ rfl)
    (hk.mono (by simp [c4])) ?_ (by simp only [List.map_cons, List.map_nil]; decide)) (by simp [c4])
  refine RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.nil m₁))
  · exact (hm₁.regs .X25 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92)
  · exact hm₁.regs .X24 _ rfl

/-- **After `b33`**: the first counter, the second layer's chain values placed. -/
@[expose] def LF3 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (GD r) ∧ RegsAre m (c4 r (rv (slice r.sigBytes 5562 4)))

/-- **After `b34`**: the second counter, the third layer's chain values placed. -/
@[expose] def LF4 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (GE r) ∧ RegsAre m (c4 r (r.off 92))

/-- **After `b35`**: the third counter, the paths placed. -/
@[expose] def LF5 (m : MachineData) : Prop :=
  r.Frame m ∧ Facts r m (GF r) ∧ RegsAre m (c4 r (r.off 92))

/-- **`b33`**. -/
theorem lf3 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LF2 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b34Offset ∧ LF3 r st.data) ⟨m, r.pc b33Offset⟩ := by
  obtain ⟨hF, hFacts, hk⟩ := h
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hb0 : (r.envG m []).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m []) s33 m :=
    r.match_frame hpre hF (known := [(.X29, .ptr 0 25680), (.X25, .ptr 0 92)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r (m := m) (rs := []) 25680).symm, by
        show _ = Sym.eval _ (.ptr 0 ((92 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact hk (.X25, r.off 92) (by simp [c4]), trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) b33_in_code b33_next run_b33 hF hwf hm
    (by decide) (by decide) (by decide) (a := 6936) (b := 16064) (n := 1296)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 6936))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 16064))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hctr : BytesAt m₁.dmem (r.off 6932) (slice r.sigBytes 5562 4).reverse := by
    have := bytesAt_part hm₁ hb0 (o := 6932) (n := 4) (by decide) (v := .reg .X22) (by decide)
    rw [show (Sym.reg XReg.X22).eval (r.envG m []) = rv (slice r.sigBytes 5562 4) from
      hk (.X22, rv (slice r.sigBytes 5562 4)) (by simp [c4]),
      bytes_ctr (by simp [slice, r.hsig])] at this
    exact this
  have hL₁ : Facts r m₁ (GC r) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hFacts
  have hL₂ : Facts r m₁ (GC r ++ [fct0 r]) :=
    Facts.append r hL₁ (Facts.cons r (f := fct0 r) hctr (Facts.nil r m₁))
  have hL₃ : Facts r m₂ (GC r ++ [fct0 r]) :=
    Facts.of_range r hpre (a := 6936) (n := 1296)
      (by simp only [InFrame, rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hout hL₂
  have hsrc₁ : BytesAt m₁.dmem (r.off 16064) (cs1 r) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [length_cs1]; omega)
      (hFacts (ch1 r) (by simp [GC, GB, GA, F1, F0])) (by decide) (by rw [length_cs1]; decide)
  rw [bytesOf_eq hsrc₁ (length_cs1 r)] at hB
  refine .done _ ⟨rfl, hF₂, Facts.append r hL₃ (Facts.cons r (f := fch1 r) hB (Facts.nil r m₂)), ?_⟩
  refine RegsAre.mono (RegsAre.after_set hm₁ hS (kn := [(.X24, BitVec.ofNat 64 5544), (.X21, r.off 10004),
    (.X23, r.off 92), (.X22, rv (slice r.sigBytes 5562 4)), (.X26, rv (slice r.sigBytes 7006 4)), (.X19, rv (slice r.sigBytes 8450 4)), (.X27, r.off 10048),
    (.X20, r.off 22544)]) (kn' := [(.X25, r.off 92)])
    (by simp only [List.map_cons, List.map_nil]; decide) (fun _ ↦ rfl)
    (hk.mono (by simp [c4])) ?_ (by simp only [List.map_cons, List.map_nil]; decide)) (by simp [c4])
  exact RegsAre.cons ((hm₁.regs .X25 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92))
    (RegsAre.nil m₁)
/-- **`b34`**. -/
theorem lf4 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LF3 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b35Offset ∧ LF4 r st.data) ⟨m, r.pc b34Offset⟩ := by
  obtain ⟨hF, hFacts, hk⟩ := h
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hb0 : (r.envG m []).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m []) s33 m :=
    r.match_frame hpre hF (known := [(.X29, .ptr 0 25680), (.X25, .ptr 0 92)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r (m := m) (rs := []) 25680).symm, by
        show _ = Sym.eval _ (.ptr 0 ((92 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact hk (.X25, r.off 92) (by simp [c4]), trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) b34_in_code b34_next run_b34 hF hwf hm
    (by decide) (by decide) (by decide) (a := 8236) (b := 22544) (n := 1296)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 8236))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 22544))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hctr : BytesAt m₁.dmem (r.off 8232) (slice r.sigBytes 7006 4).reverse := by
    have := bytesAt_part hm₁ hb0 (o := 8232) (n := 4) (by decide) (v := .reg .X26) (by decide)
    rw [show (Sym.reg XReg.X26).eval (r.envG m []) = rv (slice r.sigBytes 7006 4) from
      hk (.X26, rv (slice r.sigBytes 7006 4)) (by simp [c4]),
      bytes_ctr (by simp [slice, r.hsig])] at this
    exact this
  have hL₁ : Facts r m₁ (GD r) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hFacts
  have hL₂ : Facts r m₁ (GD r ++ [fct1 r]) :=
    Facts.append r hL₁ (Facts.cons r (f := fct1 r) hctr (Facts.nil r m₁))
  have hL₃ : Facts r m₂ (GD r ++ [fct1 r]) :=
    Facts.of_range r hpre (a := 8236) (n := 1296)
      (by simp only [InFrame, rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hout hL₂
  have hsrc₁ : BytesAt m₁.dmem (r.off 22544) (cs2 r) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [length_cs2]; omega)
      (hFacts (ch2 r) (by simp [GD, GC, GB, GA, F1, F0])) (by decide) (by rw [length_cs2]; decide)
  rw [bytesOf_eq hsrc₁ (length_cs2 r)] at hB
  refine .done _ ⟨rfl, hF₂, Facts.append r hL₃ (Facts.cons r (f := fch2 r) hB (Facts.nil r m₂)), ?_⟩
  refine RegsAre.mono (RegsAre.after_set hm₁ hS (kn := [(.X24, BitVec.ofNat 64 5544), (.X21, r.off 10004),
    (.X23, r.off 92), (.X26, rv (slice r.sigBytes 7006 4)), (.X19, rv (slice r.sigBytes 8450 4)), (.X27, r.off 10048), (.X20, r.off 22544)])
    (kn' := [(.X25, r.off 92), (.X22, r.off 92)])
    (by simp only [List.map_cons, List.map_nil]; decide) (fun _ ↦ rfl)
    (hk.mono (by simp [c4])) ?_ (by simp only [List.map_cons, List.map_nil]; decide)) (by simp [c4])
  refine RegsAre.cons ?_ (RegsAre.cons ?_ (RegsAre.nil m₁))
  · exact (hm₁.regs .X25 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92)
  · exact (hm₁.regs .X22 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92)
/-- **`b35`**. -/
theorem lf5 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LF4 r m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = r.pc b36Offset ∧ LF5 r st.data) ⟨m, r.pc b35Offset⟩ := by
  obtain ⟨hF, hFacts, hk⟩ := h
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hb0 : (r.envG m []).regions[0]? = some (r.base, 25776) := rfl
  have hm : Match (r.envG m []) s35 m :=
    r.match_frame hpre hF (known := [(.X29, .ptr 0 25680), (.X22, .ptr 0 92)])
      ⟨hF.2.1.trans (Run.eval_ptr0G r (m := m) (rs := []) 25680).symm, by
        show _ = Sym.eval _ (.ptr 0 ((92 : Nat) : Int))
        rw [Run.eval_ptr0G]; exact hk (.X22, r.off 92) (by simp [c4]), trivial⟩ trivial trivial trivial
  refine r.pmemcpy hp hpre hc (rs := []) b35_in_code b35_next run_b35 hF hwf hm
    (by decide) (by decide) (by decide) (a := 9536) (b := 10048) (n := 468)
    (fun m₁ hm₁ ↦ (hm₁.regs .X0 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 9536))
    (fun m₁ hm₁ ↦ (hm₁.regs .X1 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 10048))
    (fun m₁ hm₁ ↦ x2_lit hm₁ rfl (by omega)) (by omega) (by omega) (by omega) ?_
  intro m₁ m₂ hm₁ hF₁ hF₂ hS hB hout
  have hctr : BytesAt m₁.dmem (r.off 9532) (slice r.sigBytes 8450 4).reverse := by
    have := bytesAt_part hm₁ hb0 (o := 9532) (n := 4) (by decide) (v := .reg .X19) (by decide)
    rw [show (Sym.reg XReg.X19).eval (r.envG m []) = rv (slice r.sigBytes 8450 4) from
      hk (.X19, rv (slice r.sigBytes 8450 4)) (by simp [c4]),
      bytes_ctr (by simp [slice, r.hsig])] at this
    exact this
  have hL₁ : Facts r m₁ (GE r) :=
    Facts.of_block r hpre hm₁ hwf (by decide)
      (by simp only [InFrame, rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide)
      (by simp only [rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hFacts
  have hL₂ : Facts r m₁ (GE r ++ [fct2 r]) :=
    Facts.append r hL₁ (Facts.cons r (f := fct2 r) hctr (Facts.nil r m₁))
  have hL₃ : Facts r m₂ (GE r ++ [fct2 r]) :=
    Facts.of_range r hpre (a := 9536) (n := 468)
      (by simp only [InFrame, rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) (by omega)
      (by simp only [Apart', rng, GA, GB, GC, GD, GE, GF, F1, F0, Base, ctr0, pa0, ch0, ctr1, pa1, ch1, ctr2, ptr16, pa2, ch2, rcp, fors1,
        fch0, fch1, fch2, fct0, fct1, fct2, pthp, List.cons_append, List.nil_append, List.append_assoc,
        List.map_cons, List.map_nil, List.map_append, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; decide) hout hL₂
  have hpa : BytesAt m.dmem (r.off 10048) (ParseMem.pbytesB r.sigBytes) := by
    have h0 : BytesAt m.dmem (r.off 10048) (slice r.sigBytes 6862 144) :=
      hFacts (pa0 r) (by simp [GE, GD, GC, GB, GA, F1, F0])
    have h1 : BytesAt m.dmem (r.off 10192) (slice r.sigBytes 8306 144) :=
      hFacts (pa1 r) (by simp [GE, GD, GC, GB, GA, F1, F0])
    have h2 : BytesAt m.dmem (r.off 10336) (slice r.sigBytes 9750 180) :=
      hFacts (pa2 r) (by simp [GE, GD, GC, GB, GA, F1, F0])
    have l0 : (slice r.sigBytes 6862 144).length = 144 := by simp [slice, r.hsig]
    have l1 : (slice r.sigBytes 8306 144).length = 144 := by simp [slice, r.hsig]
    unfold ParseMem.pbytesB
    refine BytesAt.append h0 ?_
    rw [l0, Run.off_add]
    refine BytesAt.append h1 ?_
    rw [l1, Run.off_add]
    exact h2
  have hsrc₁ : BytesAt m₁.dmem (r.off 10048) (ParseMem.pbytesB r.sigBytes) :=
    r.bytesAt_keptG hpre hm₁ hwf (by rw [ParseMem.length_pbytesB r.hsig]; omega) hpa (by decide)
      (by rw [ParseMem.length_pbytesB r.hsig]; decide)
  rw [bytesOf_eq hsrc₁ (ParseMem.length_pbytesB r.hsig)] at hB
  refine .done _ ⟨rfl, hF₂, Facts.append r hL₃ (Facts.cons r (f := pthp r) hB (Facts.nil r m₂)), ?_⟩
  refine RegsAre.mono (RegsAre.after_set hm₁ hS (kn := [(.X25, r.off 92), (.X24, BitVec.ofNat 64 5544),
    (.X21, r.off 10004), (.X23, r.off 92), (.X26, rv (slice r.sigBytes 7006 4)), (.X19, rv (slice r.sigBytes 8450 4)), (.X27, r.off 10048),
    (.X20, r.off 22544)]) (kn' := [(.X22, r.off 92)])
    (by simp only [List.map_cons, List.map_nil]; decide) (fun _ ↦ rfl)
    (hk.mono (by simp [c4])) ?_ (by simp only [List.map_cons, List.map_nil]; decide)) (by simp [c4])
  exact RegsAre.cons ((hm₁.regs .X22 _ rfl).trans (Run.eval_ptr0G r (m := m) (rs := []) 92))
    (RegsAre.nil m₁)
omit [NativeRustcArm.Host] in
theorem forsMem_eq : r.forsMem = r.openPre 28 := by
  show ((sigOfBytes r.sigBytes).fors.map openingMem).flatten = _
  rw [SigMemBytes.sig_fors, List.map_map]
  refine congrArg List.flatten (List.map_congr_left fun c _ ↦ ?_)
  simp only [Function.comp, openingMem, ParseMem.obytesB]
  rw [flatten_slices]

omit [NativeRustcArm.Host] in
theorem pathsMem_eq : r.pathsMem = ParseMem.pbytesB r.sigBytes := by
  show (sigOfBytes r.sigBytes).paths.flatten = _
  simp only [SigMemBytes.sig_paths, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatten_append, ParseMem.pbytesB]
  rw [flatten_slices, flatten_slices, flatten_slices]
  rfl

omit [NativeRustcArm.Host] in
theorem layerBytes_eq {l : Nat} (hl : l < 3) : r.layerBytes l = ParseMem.lbytesB r.sigBytes l := by
  have hle : sigLayerOff l + 4 ≤ r.sigBytes.length := by rw [r.hsig]; interval_cases l <;> decide
  rw [Run.layerBytes, r.layerSig_eq hl, layerMem, ParseMem.lbytesB, le32,
    le32_be32Of (slice r.sigBytes (sigLayerOff l) 4) (length_slice hle)]
  simp only
  rw [flatten_slices]

omit [NativeRustcArm.Host] in
/-- **The parse's end**: the parsed signature in the frame. -/
theorem atDigest_of {m : MachineData} (h : LF5 r m) : r.AtDigest m := by
  obtain ⟨hF, hFacts, hk⟩ := h
  have mem : ∀ f, f ∈ GF r → BytesAt m.dmem (r.off f.o) f.bs := hFacts
  have hpk : BytesAt m.dmem (r.off 56) r.pkBytes :=
    mem ⟨56, 36, r.pkBytes, r.hpk⟩ (by simp [GF, GE, GD, GC, GB, GA, F1, F0, Base])
  have hmsg : r.WordAt m 48 (UInt64.ofBitVec r.msgPtr) :=
    mem ⟨48, 8, wordBytes (UInt64.ofBitVec r.msgPtr), length_wordBytes _⟩
      (by simp [GF, GE, GD, GC, GB, GA, F1, F0, Base])
  have hfors : BytesAt m.dmem (r.off 92) r.forsMem := by
    rw [forsMem_eq]
    exact mem (fors1 r) (by simp [GF, GE, GD, GC, GB])
  have hlay : ∀ (o s : Nat) (cs : List UInt8) (hcs : cs.length = 1296) (f g : Fact), f = ⟨o, 1296, cs, hcs⟩ →
      g.o = o + 1296 → g.n = 4 → BytesAt m.dmem (r.off o) cs → BytesAt m.dmem (r.off g.o) g.bs →
      BytesAt m.dmem (r.off o) (cs ++ g.bs) := by
    intro o s cs hcs f g _ hg _ h1 h2
    refine BytesAt.append h1 ?_
    rw [hcs, Run.off_add, ← hg]
    exact h2
  have l0 : BytesAt m.dmem (r.off 5636) (r.layerBytes 0) := by
    rw [layerBytes_eq r (by decide)]
    exact hlay 5636 0 (cs0 r) (length_cs0 r) (fch0 r) (fct0 r) rfl rfl rfl
      (mem (fch0 r) (by simp [GF, GE, GD, GC, GB])) (mem (fct0 r) (by simp [GF, GE, GD]))
  have l1 : BytesAt m.dmem (r.off 6936) (r.layerBytes 1) := by
    rw [layerBytes_eq r (by decide)]
    exact hlay 6936 0 (cs1 r) (length_cs1 r) (fch1 r) (fct1 r) rfl rfl rfl
      (mem (fch1 r) (by simp [GF, GE, GD])) (mem (fct1 r) (by simp [GF, GE]))
  have l2 : BytesAt m.dmem (r.off 8236) (r.layerBytes 2) := by
    rw [layerBytes_eq r (by decide)]
    exact hlay 8236 0 (cs2 r) (length_cs2 r) (fch2 r) (fct2 r) rfl rfl rfl
      (mem (fch2 r) (by simp [GF, GE])) (mem (fct2 r) (by simp [GF]))
  have hpth : BytesAt m.dmem (r.off 9536) r.pathsMem := by
    rw [pathsMem_eq]
    exact mem (pthp r) (by simp [GF])
  have hrand : BytesAt m.dmem (r.off 10004) r.sig.randomizer :=
    mem (rcp r) (by simp [GF, GE, GD, GC, GB])
  have hx : ∀ p ∈ c4 r (r.off 92), Run.RegIs m p.1 p.2 := hk
  exact ⟨hF, ⟨hpk, hfors, l0, l1, l2, hpth, hrand⟩, hmsg, hx (.X23, r.off 92) (by simp [c4]),
    hx (.X21, r.off 10004) (by simp [c4]), hx (.X27, r.off 10048) (by simp [c4]),
    hx (.X20, r.off 22544) (by simp [c4])⟩

end

end NativeRustcArm.SphincsVerifyProof.Parse
