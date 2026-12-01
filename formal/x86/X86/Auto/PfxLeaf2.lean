module

public import X86.Auto.PfxLeaf

/-!
# `path_fold`: the hash input from the leaf's state

`inpEq`'s hypotheses, from the walk's symbolic memory (decided shapes) and the invariant at the carved cut.
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot

@[expose] public section

/-- The turn's bit test, as the walk's condition: bit `z` of `e` clear. -/
def cnd : SBool :=
  .not (.cmp .bit .W64 (.var 3) (.un (.zext .W8) .W32 (.un .trunc .W32 (.bin .add .W64 (.var 18) (.lit 0)))))

theorem byteEq (v : BitVec 64) {i : Nat} (hi : i < 4) :
    (UnOp.apply (.bytes i 1) .W64 (UnOp.apply .trunc .W32 v)).toNat = v.toNat / 256 ^ i % 256 := by
  have h : (UnOp.apply .trunc .W32 v).toNat = v.toNat % 2 ^ 32 := by
    simp only [UnOp.apply, low, ext, Width.bits]
    simp
    omega
  have h2 : (ext Width.W32 (low Width.W32 v)).toNat = v.toNat % 2 ^ 32 := h
  simp only [UnOp.apply, Sym.bytesOf]
  rw [BitVec.toNat_ofNat, h2]
  have : 2 ^ (8 * i) = 256 ^ i := by rw [Nat.pow_mul]
  rw [this]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals omega

theorem apShr (x y : BitVec 64) (hy : y.toNat < 64) :
    (BinOp.apply .shr .W64 x y).toNat = x.toNat >>> y.toNat := by
  have h : shiftCount .W64 y = y.toNat := by
    unfold shiftCount
    have e : shiftMask .W64 = 2 ^ 6 - 1 := by decide
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
    simp only [low, Width.bits]
    simp
    omega
  simp only [BinOp.apply, low_W64, ext_W64, h]
  exact BitVec.toNat_ushiftRight x y.toNat

section
variable [XHostV]

theorem cnd_eval {env : Env} (h18 : (env.vars 18).toNat < 16) :
    cnd.eval env = !((env.vars 3).toNat.testBit (env.vars 18).toNat) := by
  unfold cnd
  simp only [sev_not, sev_cmp, ev_var, ev_un, ev_bin, ev_lit]
  rw [evBit _ _ h18]

end

section
variable [XHostV] [AllocModel] {k : Nat} {m d : MachineData} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- The children in order: the right child's bit decides. -/
def kids (e z : Nat) (cur sib : Dg) : Dg × Dg := if e.testBit z then (sib, cur) else (cur, sib)

omit [XHostV] [AllocModel] in
theorem stepH_kids (pp : List UInt8) (e z : Nat) (cur sib : Dg) :
    stepH pp e z cur sib = nodeH pp (z + 1) (e >>> (z + 1)) (kids e z cur sib).1 (kids e z cur sib).2 := by
  unfold stepH kids
  split <;> rfl

/-- **`th`'s input at the call**: the walk's memory (decided shapes) and the carved cut's invariant. -/
theorem facts (hpre : PreV m) (hS : At2H k m 168 [(Wb m, 1288)] cS (InvS m) g st) (hV : VP m d.dmem)
    (hm : Match (cS.envAt k g st.data) S d)
    (hsi : d.regs.get64 .rsi = ppOf m) (hdx : d.regs.get64 .rdx = b0 m + BitVec.ofNat 64 28)
    (hcx : d.regs.get64 .rcx = b0 m + BitVec.ofNat 64 48) (hr8 : d.regs.get64 .r8 = BitVec.ofNat 64 32)
    (hs28 : ∀ i < 4, loadSym S.mem 0 (28 + i) 1 =
      .un (.bytes i 1) .W64 (.un .trunc .W32 (.bin .add .W64 (.var 18) (.lit 1))))
    (hs32 : ∀ i < 4, loadSym S.mem 0 (32 + i) 1 =
      .un (.bytes i 1) .W64 (.un .trunc .W32 (.bin .shr .W64 (.var 3) (.bin .add .W64 (.var 18) (.lit 1)))))
    (hs36 : loadSym S.mem 0 36 1 = .lit 3) (hs37 : loadSym S.mem 0 37 1 = .lit 0)
    (hs48 : loadSym S.mem 0 48 8 = .ite cnd (.load 1 0 8) (.load 3 0 8))
    (hs56 : loadSym S.mem 0 56 8 = .ite cnd (.load 1 8 8) (.load 3 8 8))
    (hs64 : loadSym S.mem 0 64 8 = .ite cnd (.load 3 0 8) (.load 1 0 8))
    (hs72 : loadSym S.mem 0 72 8 = .ite cnd (.load 3 8 8) (.load 1 8 8)) :
    XmssTh.inp d = ppB m ++ addrNode ((g 18).toNat + 1) (eOf m >>> ((g 18).toNat + 1)) ++
      dgB (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).1 ++
      dgB (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).2 := by
  have hz : (g 18).toNat < 16 := hS.p.1.1
  have hV0 : VP m st.data.dmem := hS.p.1.2.1
  have h3 : g 3 = m.regs.get64 .rdx := Fixed.rdx hS.fixed
  have h4 : g 4 = curOf m := Fixed.rsi hS.fixed
  have h19 : g 19 = pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat) := hS.p.2
  have hg1 : (g 18 + BitVec.ofNat 64 1).toNat = (g 18).toNat + 1 := by
    have := (g 18).isLt
    exact toNat_add_ofNat _ _ (by omega)
  have hb1 : ((cS.envAt k g st.data).regions)[1]? = some (g 4, 16) := by
    show (cS.regions g)[1]? = _
    rw [Cut.regions_get, show cS.rs[1]? = some (4, 16) from rfl]
    rfl
  have hb3 : ((cS.envAt k g st.data).regions)[3]? = some (g 19, 16) := by
    show (cS.regions g)[3]? = _
    rw [Cut.regions_get, show cS.rs[3]? = some (19, 16) from rfl]
    rfl
  have hcm : Mapped st.data.dmem (g 4) 16 := by
    rw [h4]; exact hV0.sep.map (curOf m, 16) (List.mem_append_left _ (by simp [ownP]))
  have hpm : Mapped st.data.dmem (g 19) 16 := by
    rw [h19]
    have := hV0.sep.map (pathOf m, 256) (List.mem_append_right _ (by simp [roP]))
    exact this.shift (o := 16 * (g 18).toNat) (n' := 16) (by omega)
  have hcnd : cnd.eval (cS.envAt k g st.data) = !((eOf m).testBit (g 18).toNat) := by
    rw [cnd_eval (by rw [vars_envAt]; exact hz)]
    simp only [vars_envAt, h3]
    rfl
  have ldA : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval (cS.envAt k g st.data) =
      word st.data.dmem (curOf m + BitVec.ofNat 64 o) := fun o ho => by
    rw [V.ev_loadN (k := k) (c := cS.toCut) hb1 hcm ho, h4]
    rfl
  have ldB : ∀ o, o + 8 ≤ 16 → (Sym.load 3 o 8).eval (cS.envAt k g st.data) =
      word m.dmem (pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat + o)) := fun o ho => by
    rw [V.ev_loadN (k := k) (c := cS.toCut) hb3 hpm ho, h19, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hn := hpre.sep.nw (pathOf m, 256) (List.mem_append_right _ (by simp [roP]))
    exact (hV0.ro (pathOf m, 256) (by simp [roP])).word hn (o := 16 * (g 18).toNat + o) (by dsimp only; omega)
  have hhi : ∀ i < 4, (d.dmem.get? (b0 m + BitVec.ofNat 64 (28 + i))).getD 0 =
      UInt8.ofNat (((g 18).toNat + 1) / 256 ^ i) := by
    intro i hi
    rw [byte_of_wordN1 (mapB hpre hV (by omega)), leafMem hS hm (o := 28 + i) (n := 1) (by omega) (by omega),
      hs28 i hi]
    simp only [ev_un, ev_bin, ev_var, ev_lit, vars_envAt, ap_add]
    apply uint8_congr
    rw [byteEq _ hi, hg1, Nat.mod_mod]
  have hlo : ∀ i < 4, (d.dmem.get? (b0 m + BitVec.ofNat 64 (32 + i))).getD 0 =
      UInt8.ofNat (eOf m >>> ((g 18).toNat + 1) / 256 ^ i) := by
    intro i hi
    rw [byte_of_wordN1 (mapB hpre hV (by omega)), leafMem hS hm (o := 32 + i) (n := 1) (by omega) (by omega),
      hs32 i hi]
    simp only [ev_un, ev_bin, ev_var, ev_lit, vars_envAt, ap_add]
    apply uint8_congr
    rw [byteEq _ hi, apShr _ _ (by rw [hg1]; omega), hg1, h3, Nat.mod_mod]
    rfl
  have ht : (d.dmem.get? (b0 m + BitVec.ofNat 64 36)).getD 0 = 3 := by
    rw [byte_of_wordN1 (mapB hpre hV (o := 36) (n := 1) (by omega)),
      leafMem hS hm (o := 36) (n := 1) (by omega) (by omega), hs36]
    rfl
  have hs : (d.dmem.get? (b0 m + BitVec.ofNat 64 37)).getD 0 = 0 := by
    rw [byte_of_wordN1 (mapB hpre hV (o := 37) (n := 1) (by omega)),
      leafMem hS hm (o := 37) (n := 1) (by omega) (by omega), hs37]
    rfl
  have w48 : word d.dmem (b0 m + BitVec.ofNat 64 48) = (loadSym S.mem 0 48 8).eval (cS.envAt k g st.data) :=
    leafMem hS hm (o := 48) (n := 8) (by omega) (by omega)
  have w56 : word d.dmem (b0 m + BitVec.ofNat 64 48 + BitVec.ofNat 64 8) =
      (loadSym S.mem 0 56 8).eval (cS.envAt k g st.data) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact leafMem hS hm (o := 56) (n := 8) (by omega) (by omega)
  have w64 : word d.dmem (b0 m + BitVec.ofNat 64 64) = (loadSym S.mem 0 64 8).eval (cS.envAt k g st.data) :=
    leafMem hS hm (o := 64) (n := 8) (by omega) (by omega)
  have w72 : word d.dmem (b0 m + BitVec.ofNat 64 64 + BitVec.ofNat 64 8) =
      (loadSym S.mem 0 72 8).eval (cS.envAt k g st.data) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact leafMem hS hm (o := 72) (n := 8) (by omega) (by omega)
  have hsib : sibOf m (g 18).toNat = (word m.dmem (pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat + 0)),
      word m.dmem (pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat + 8))) := by
    unfold sibOf dgAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have evIte : ∀ (c : SBool) (a b : Sym) (env : Env), (Sym.ite c a b).eval env =
      if c.eval env then a.eval env else b.eval env := fun _ _ _ _ => rfl
  refine inpEq (l := (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).1)
    (r := (kids (eOf m) (g 18).toNat (dgAt st.data.dmem (curOf m)) (sibOf m (g 18).toNat)).2)
    (by omega) (by
      have := (g 3).isLt
      rw [h3] at this
      unfold eOf
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (m.regs.get64 .rdx).isLt) hpre hV hsi hdx hcx hr8 hhi hlo ht hs
    ?_ ?_
  · unfold dgAt
    rw [w48, w56, hs48, hs56]
    simp only [evIte, hcnd, ldA 0 (by omega), ldA 8 (by omega), ldB 0 (by omega), ldB 8 (by omega), hsib,
      kids]
    by_cases hb : (eOf m).testBit (g 18).toNat <;> simp [hb]
  · unfold dgAt
    rw [w64, w72, hs64, hs72]
    simp only [evIte, hcnd, ldA 0 (by omega), ldA 8 (by omega), ldB 0 (by omega), ldB 8 (by omega), hsib,
      kids]
    by_cases hb : (eOf m).testBit (g 18).toNat <;> simp [hb]

end

/-- **The call leaf's state**: its writes, registers and memory words (each decided by the kernel on the walk's
state). -/
structure Shapes (S : SState) : Prop where
  lim : limOf S = [(0, 8, 16), (0, 32, 36), (0, 28, 32), (0, 36, 38), (0, 72, 80), (0, 64, 72), (0, 56, 64),
    (0, 48, 56), (0, 88, 96), (0, 80, 88)]
  rsp : S.reg .rsp = some (.ptr 0 (8 : Nat))
  rdi : S.reg .rdi = some (.ptr 1 (0 : Nat))
  rsi : (S.reg .rsi).any (fun u => linEq u (.var 8)) = true
  rdx : S.reg .rdx = some (.ptr 0 (28 : Nat))
  rcx : S.reg .rcx = some (.ptr 0 (48 : Nat))
  r8 : S.reg .r8 = some (.lit 32)
  s28 : ∀ i < 4, loadSym S.mem 0 (28 + i) 1 =
    .un (.bytes i 1) .W64 (.un .trunc .W32 (.bin .add .W64 (.var 18) (.lit 1)))
  s32 : ∀ i < 4, loadSym S.mem 0 (32 + i) 1 =
    .un (.bytes i 1) .W64 (.un .trunc .W32 (.bin .shr .W64 (.var 3) (.bin .add .W64 (.var 18) (.lit 1))))
  s36 : loadSym S.mem 0 36 1 = .lit 3
  s37 : loadSym S.mem 0 37 1 = .lit 0
  s48 : loadSym S.mem 0 48 8 = .ite cnd (.load 1 0 8) (.load 3 0 8)
  s56 : loadSym S.mem 0 56 8 = .ite cnd (.load 1 8 8) (.load 3 8 8)
  s64 : loadSym S.mem 0 64 8 = .ite cnd (.load 3 0 8) (.load 1 0 8)
  s72 : loadSym S.mem 0 72 8 = .ite cnd (.load 3 8 8) (.load 1 8 8)

theorem shapesS : Shapes wS.S0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end

end X86.Auto.Pfx
