module

public import X86.Pilot.ExecGrowDefs
public import X86.Pilot.ExecAtWalks
public meta import X86.Code.F.At_69501356
public meta import X86.Sym

/-!
# `cpu::execute::Mem::at`: the contract and the index

`at(&mut self, c: u32) -> &mut Cell` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `grow(c)` unless
`c < used`, then the address of cell `c & 0xffff` of page `c >> 16`. `L2` is the point `.LAt_69501356_2` both paths reach;
`index` is the walk from there to the return (the two bound traps refuted by `PagesAt`).
-/

namespace X86.Pilot.ExecAt

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecAtWalks X86.Code.F.At_69501356

@[expose] public section

def MOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- The cell, a `u32`. -/
def cOf (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32
/-- The frame: 32 bytes below the return address, then it. -/
def F (m : MachineData) : BitVec 64 := R 32 m
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r14), (32, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The precondition: the stack `grow` needs below the frame, aligned as at a call; the struct's 144 bytes data
memory, not wrapping, apart from the registry and the stack; the pages, `used` within them, the array and the pages
apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 328 m
  al : (rspOf m).toNat % 16 = 8
  mM : Mapped m.dmem (MOf m) 144
  mN : NoWrap (MOf m) 144
  mG : Apart (MOf m) 144 base size
  mW : Apart (MOf m) 144 (W 328 m) (stack + 336)
  pg : PagesAt m.dmem (MOf m)
  used : UsedOk m.dmem (MOf m)
  aW : capAt m.dmem (MOf m) ≠ 0 → Apart (ptrAt m.dmem (MOf m)) (capAt m.dmem (MOf m) * 24) (W 328 m) (stack + 336)
  pW : ∀ j < lenAt m.dmem (MOf m), Apart (pptr m.dmem (MOf m) j) 1572864 (W 328 m) (stack + 336)

/-- The bytes `at` may change: `grow`'s, the stack below the return address. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (MOf m) 24 q ∨ InRange (MOf m + BitVec.ofNat 64 128) 8 q ∨ InArr m.dmem (MOf m) q ∨ InRange base size q ∨
    InRange (W 328 m) (stack + 328) q

/-- The postcondition: the pages grown, `used` at least `c + 1` and within them, page `c >> 16` there, RAX cell
`c`'s address; data memory outside `Fr` kept; the callee-saved registers kept, data memory outside the old array
still data memory. -/
def Post (m m' : MachineData) : Prop :=
  Grown m.dmem m'.dmem (MOf m) ∧ usedAt m'.dmem (MOf m) = max (usedAt m.dmem (MOf m)) (cOf m + 1) ∧
    UsedOk m'.dmem (MOf m) ∧ cOf m / 65536 < lenAt m'.dmem (MOf m) ∧ reg m' .rax = cellAddr m'.dmem (MOf m) (cOf m) ∧
    Ext m.dmem m'.dmem (Fr m) ∧ SavedOut m m' (InArr m.dmem (MOf m))

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At `.LAt_69501356_2`. -/
structure L2 (m d : MachineData) : Prop where
  rbx : reg d .rbx = BitVec.ofNat 64 (cOf m)
  r14 : reg d .r14 = MOf m
  cs : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r15], reg d q = reg m q
  rsp : rspOf d = F m + BitVec.ofNat 64 8
  words : WordsAt d.dmem (F m) (ws m)
  df : d.df = m.df
  lt : cOf m / 65536 < lenAt d.dmem (MOf m)
  gr : Grown m.dmem d.dmem (MOf m)
  used : usedAt d.dmem (MOf m) = max (usedAt m.dmem (MOf m)) (cOf m + 1)
  uok : UsedOk d.dmem (MOf m)
  ext : Ext m.dmem d.dmem (Fr m)
  fM : Mapped d.dmem (F m) 40
  mM : Mapped d.dmem (MOf m) 144
  aF : Apart (ptrAt d.dmem (MOf m)) (capAt d.dmem (MOf m) * 24) (F m) 40

theorem fN {m : MachineData} (hpre : Pre m) : (F m).toNat = (rspOf m).toNat - 32 ∧ 32 ≤ (rspOf m).toNat ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.stk.sp
  have w := hpre.stk.wNw
  unfold NoWrap at w
  have e : (W 328 m).toNat = (rspOf m).toNat - (stack + 328) := by
    have e : W 328 m = rspOf m - BitVec.ofNat 64 (stack + 328) := rfl
    rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega
  refine ⟨by unfold F R; exact toNat_below (by omega), by omega, by omega⟩

omit [AllocModel] in
theorem shr16w (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (x.toNat / 65536) := by
  simp only [BinOp.apply, UnOp.apply, show shiftCount .W32 (BitVec.ofNat 64 16) = 16 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [show ∀ y : BitVec 32, y.ushiftRight 16 = y >>> 16 from fun _ => rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_setWidth]
  omega

omit [AllocModel] in
theorem zext16w (x : BitVec 64) :
    UnOp.apply (.zext .W16) .W32 x = BitVec.ofNat 64 (x.toNat % 65536) := by
  simp only [UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

variable [XHostV]

omit [AllocModel] [XHostV] in
theorem off24 (o : Nat) (ho : o < 65536) :
    BinOp.apply .shl .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 o) (BinOp.apply .mul .W64 (BitVec.ofNat 64 o)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (24 * o) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W32 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  rw [show o % 2 ^ 64 = o from Nat.mod_eq_of_lt (by omega), show (2 : Nat) % 2 ^ 64 = 2 from rfl,
    show o * 2 % 2 ^ 64 = o * 2 from Nat.mod_eq_of_lt (by omega),
    show (o + o * 2) % 2 ^ 64 = o + o * 2 from Nat.mod_eq_of_lt (by omega),
    show (o + o * 2) % 2 ^ 32 = o + o * 2 from Nat.mod_eq_of_lt (by omega),
    show (o + o * 2) * 2 ^ 3 % 2 ^ 32 = (o + o * 2) * 2 ^ 3 from Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHostV] in
/-- The stack facts as numbers. -/
theorem geoAt {m : MachineData} (hpre : Pre m) :
    (F m).toNat = (rspOf m).toNat - 32 ∧ (W 328 m).toNat = (rspOf m).toNat - (stack + 328) ∧
      stack + 328 ≤ (rspOf m).toNat ∧ (W 328 m).toNat + stack + 336 ≤ 2 ^ 64 ∧
      ((MOf m).toNat + 144 ≤ (W 328 m).toNat ∨ (W 328 m).toNat + stack + 336 ≤ (MOf m).toNat) := by
  have h := hpre.stk.sp
  have w := hpre.stk.wNw
  have mW := hpre.mW
  unfold NoWrap at w
  unfold Apart at mW
  simp only [← Nat.add_assoc] at w mW
  have e : (W 328 m).toNat = (rspOf m).toNat - (stack + 328) := by
    have e : W 328 m = rspOf m - BitVec.ofNat 64 (stack + 328) := rfl
    rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega
  exact ⟨by unfold F R; exact toNat_below (by omega), e, h, w, mW⟩

/-- **The index**: from `.LAt_69501356_2`, page `c >> 16`'s descriptor, the cell's address, the return. -/
theorem index {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 11)) (hL : L2 m st.data) :
    Eventually (stepX) (Ret m) st := by
  obtain ⟨hF, hW, h0, w0, mW⟩ := geoAt hpre
  have hpg := hL.gr.pages
  have hlenB := hpg.len
  have hc32 : cOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hlt := hL.lt
  have hle := hpg.vec.le
  have c0 : capAt st.data.dmem (MOf m) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, o5, o6⟩ := hpg.vec.own c0
  have am := hpg.am c0
  have hcap := hpg.cap
  have hmN := hpre.mN
  have aF := hL.aF
  unfold NoWrap at o4 hmN
  unfold Apart at am aF
  have hdM : Mapped st.data.dmem (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * (cOf m / 65536))) 24 :=
    mapped_sub o3 (by unfold NoWrap; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hdv : (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * (cOf m / 65536))).toNat =
      (ptrAt st.data.dmem (MOf m)).toNat + 24 * (cOf m / 65536) := toNat_add_ofNat _ _ (by omega)
  have hMm : Mapped st.data.dmem (MOf m) 24 := hL.mM.mono (by decide)
  have hFM : Apart (F m) 40 (MOf m) 24 := by unfold Apart; exec_omega
  have hFD : Apart (F m) 40 (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * (cOf m / 65536))) 24 := by
    unfold Apart; rw [hdv]; omega
  have hMD : Apart (MOf m) 24 (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * (cOf m / 65536))) 24 := by
    unfold Apart; rw [hdv]; omega
  have hFn : NoWrap (F m) 40 := by unfold NoWrap; exec_omega
  have hMn : NoWrap (MOf m) 24 := by unfold NoWrap; omega
  have hDn : NoWrap (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * (cOf m / 65536))) 24 := by
    unfold NoWrap; rw [hdv]; omega
  let E := Env.ofMachine st.data [(F m, 40), (MOf m, 24),
    (ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * (cOf m / 65536)), 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hL.fM, hFn⟩, ⟨hMm, hMn⟩, ⟨hdM, hDn⟩, trivial⟩ (by simp [E, hFM, hFD, hMD])
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (cOf m) := hL.rbx
  have hbxN : (st.data.regs.get64 .rbx).toNat = cOf m := by
    rw [hbx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hc32 (by decide))
  have hX : (Sym.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)).eval E = BitVec.ofNat 64 (cOf m / 65536) := by
    show BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbx)) (BitVec.ofNat 64 16) = _
    rw [shr16w _ (by omega), hbxN]
  have hptr : E.load 1 8 8 = ptrAt st.data.dmem (MOf m) := load_eq (r := 1) rfl hMm (by decide)
  have hm : Match E S11 st.data := by
    have h0 : Match E (init [40, 24, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hL.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias (r := 1) (o := 0) ?_).withAlias ?_
    · show st.data.regs.get64 .r14 = _
      rw [Env.base_eq (b := MOf m) (n := 24) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hL.r14
    · show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        ((Sym.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)).eval E) (BinOp.apply .mul .W64
        ((Sym.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 16)).eval E) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = _
      rw [hX, show (Sym.load 1 8 8).eval E = E.load 1 8 8 from rfl, hptr,
        Env.base_eq (b := ptrAt st.data.dmem (MOf m) + BitVec.ofNat 64 (24 * (cOf m / 65536))) (n := 24) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
      omega
  ok_split w11_ok with hcs0 hk0 hcx0 hsp0 hmem0 hr0 hcs1 hk1 hax1 hcx1 hdx1 hsp1 hmem1 hr1 hk2 hax2 hbx2 hdx2 hsp2
    h142 hmem2 hr2
  have hL16 : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 (lenAt st.data.dmem (MOf m)) := by
    show E.load 1 16 8 = _
    rw [load_eq (r := 1) rfl hMm (by decide)]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdesc := hpg.desc (cOf m / 65536) hlt
  have hD16 : (Sym.load 2 16 8).eval E = BitVec.ofNat 64 65536 := by
    show E.load 2 16 8 = _
    rw [load_eq (r := 2) rfl hdM (by decide), ← add_ofNat_add]
    exact hdesc.2
  have hD8 : (Sym.load 2 8 8).eval E = pptr st.data.dmem (MOf m) (cOf m / 65536) := by
    show E.load 2 8 8 = _
    rw [load_eq (r := 2) rfl hdM (by decide), ← add_ofNat_add]
    rfl
  have hdx : (Sym.un (.zext .W16) .W32 (.reg .rbx)).eval E = BitVec.ofNat 64 (cOf m % 65536) := by
    show UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .rbx) = _
    rw [zext16w, hbxN]
  walk_leaves hp w11 hwf hpc hm []
  · exfalso
    have h1 := hc
    simp only [CondsOk, AllOf, and_true, SBool.eval, hX, hL16, CmpOp.apply, low_W64, BitVec.ult,
      BitVec.toNat_ofNat] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Width.bits] at h1
    omega
  · exfalso
    have h1 := hc
    simp only [CondsOk, AllOf, and_true, SBool.eval, hX, hL16, hdx, hD16, CmpOp.apply, low_W64, BitVec.ult,
      BitVec.toNat_ofNat] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Width.bits] at h1
    omega
  · have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem2
    have hw := hL.words
    refine .done _ ⟨exit_ret (r := 0) (o := 32) rfl hL.fM (by decide) (hw (32, word m.dmem (rspOf m))
      (by simp [ws])) hpc', (reg_of hm' hsp2).trans ((eval_ptr rfl 40).trans ?_), by rw [hd]; exact hL.gr,
      by rw [hd]; exact hL.used, by rw [hd]; exact hL.uok, by rw [hd]; exact hL.lt, ?_, by rw [hd]; exact hL.ext,
      fun q hq => ?_, by rw [hd]; exact hL.gr.kept, hm'.df.trans hL.df⟩
    · unfold F R
      rw [show BitVec.ofNat 64 40 = BitVec.ofNat 64 32 + 8#64 from rfl, ← BitVec.add_assoc, below_add]
    · refine (reg_of hm' hax2).trans ?_
      show BinOp.apply .add .W64 ((Sym.load 2 8 8).eval E) (BinOp.apply .shl .W32 (BinOp.apply .add .W64
        ((Sym.un (.zext .W16) .W32 (.reg .rbx)).eval E) (BinOp.apply .mul .W64
        ((Sym.un (.zext .W16) .W32 (.reg .rbx)).eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _
      rw [hD8, hdx, off24 _ (Nat.mod_lt _ (by decide)), hd]
      rfl
    · have hq' := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · refine (reg_of hm' hbx2).trans ?_
        show E.load 0 16 8 = _
        rw [load_eq (r := 0) rfl hL.fM (by decide)]
        exact hw (16, reg m .rbx) (by simp [ws])
      · exact (reg_all hm' hk2 (q := .rbp) (by simp)).trans (hL.cs .rbp (by simp))
      · exact (reg_all hm' hk2 (q := .r12) (by simp)).trans (hL.cs .r12 (by simp))
      · exact (reg_all hm' hk2 (q := .r13) (by simp)).trans (hL.cs .r13 (by simp))
      · refine (reg_of hm' h142).trans ?_
        show E.load 0 24 8 = _
        rw [load_eq (r := 0) rfl hL.fM (by decide)]
        exact hw (24, reg m .r14) (by simp [ws])
      · exact (reg_all hm' hk2 (q := .r15) (by simp)).trans (hL.cs .r15 (by simp))

end

end

end X86.Pilot.ExecAt
