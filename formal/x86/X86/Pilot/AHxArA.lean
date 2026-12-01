module

public import X86.Pilot.AHxArT
public import X86.Pilot.AHxWit

/-!
# `cpu::execute::apply_hint`, arm 2 (`Alloc`)

`RHint::Alloc { ptr, size }` (the `u32`s at `h + 4`, `h + 8`): `alloc(m, g, &advice.next_free, fp, ptr, size)` as a
tail call. `tm2 m`: the machine at `alloc`'s entry the arm makes, `BP`: the hint and `alloc`'s precondition there;
`Q`: `alloc`'s postcondition at the machine of the jump (its arguments `tm2 m`'s, memory changed in the window only).
-/

namespace X86.Pilot.AHxAr

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsMemSpec X86.Cfg X86.Pilot.ExecScalarsCuts
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)

@[expose] public section

/-- The hint's `ptr` and `size`. -/
def ptW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 4) 4
def szW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4

/-- `alloc`'s arguments from the entry `m` of `apply_hint` with `ptr` and `size` in R8, R9. -/
def tmA (m : MachineData) (p s : BitVec 64) : MachineData :=
  { m with regs := (((((m.regs.set64 .rdi (reg m .rdx)).set64 .rsi (reg m .rcx)).set64 .rdx
    (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg m .r8))).set64 .rcx
    (UnOp.apply .trunc .W32 (UnOp.apply .trunc .W32 (reg m .rsi)))).set64 .r8 p).set64 .r9 s }

/-- Arm 2's `alloc` entry. -/
def tm2 (m : MachineData) : MachineData := tmA m (ptW m) (szW m)

section
variable [AllocModel]

/-- The arm's own precondition: the hint, `alloc`'s precondition at `tm2 m`. -/
structure BP2 (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 12
  hNw : NoWrap (reg m .rdi) 12
  fh : Apart (R 208 m) 216 (reg m .rdi) 12
  pre : AHxAl.Pre (tm2 m)

/-- `alloc`'s postcondition at a machine with `p`, `s` in R8, R9, memory changed in the window only. -/
def AQ (m : MachineData) (p s : BitVec 64) (m' : MachineData) : Prop :=
  ∃ t, AHxAl.SameArgs (tmA m p s) t ∧ SameOutside m.dmem t.dmem (WinN N m) ∧ Kept m.dmem t.dmem ∧
    AHxAl.Post t m'

/-- The postcondition: `alloc`'s, the callee-saved registers. -/
def Q2 (m m' : MachineData) : Prop := AQ m (ptW m) (szW m) m' ∧ Regs m m'

end

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- The machine of the jump to `alloc` meets its precondition when `tmA m p s` does. -/
theorem tailPre {m : MachineData} {p s : BitVec 64} (hpre : AHxAl.Pre (tmA m p s)) {d : MachineData}
    (hd8 : reg d .r8 = p) (hd9 : reg d .r9 = s) (hdi : reg d .rdi = reg m .rdx) (hsi : reg d .rsi = reg m .rcx)
    (hdx : reg d .rdx = BinOp.apply .add .W64 (BitVec.ofNat 64 40) (reg m .r8))
    (hcx : reg d .rcx = UnOp.apply .trunc .W32 (UnOp.apply .trunc .W32 (reg m .rsi)))
    (hf : SameOutside m.dmem d.dmem (WinN N m)) (hk : Kept m.dmem d.dmem) {t : MachineData} (ht : At m d t) :
    AHxAl.Pre t ∧ AHxAl.SameArgs (tmA m p s) t ∧ SameOutside m.dmem t.dmem (WinN N m) ∧ Kept m.dmem t.dmem := by
  have ha : AHxAl.SameArgs (tmA m p s) t := ⟨ht.rdi.trans hdi, ht.rsi.trans hsi, ht.rdx.trans hdx,
    ht.rcx.trans hcx, ht.r8.trans hd8, ht.r9.trans hd9, ht.rsp, ht.df⟩
  have hf' : SameOutside m.dmem t.dmem (WinN N m) := (hf.trans ht.so).mono fun q h => h.elim id False.elim
  have hk' : Kept m.dmem t.dmem := hk.trans ht.kp
  exact ⟨AHxAl.pre_congr hpre ha hf' hk', ha, hf', hk'⟩


/-- **Arm 2 (`Alloc`)**: its body. -/
theorem body2 {k : Nat} (hp : Placed code k) (halloc : Spec (Labels.label allocL) AHxAl.Pre AHxAl.Post) :
    BodyOk k 2 BP2 Q2 := fun m hpre hb st ha => by
  have hs := hpre.stk
  obtain ⟨fM0, fN⟩ := frame_ok hs
  have fM : Mapped st.data.dmem (R 208 m) 216 := fM0.of_kept ha.cf.kept
  have hM : Mapped st.data.dmem (reg m .rdi) 12 := hb.hMap.of_kept ha.cf.kept
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 12)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨hM, hb.hNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hb.fh)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E S303 st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨ha.rsp.trans (eval_ptr rfl 8).symm, ha.r13.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hS : Stk N m := (AHxAl.memAt_congr (m' := m) hb.pre.mem rfl rfl rfl).stk
  have hfm : SameOutside m.dmem st.data.dmem (WinN N m) :=
    ha.frame.mono fun q h => AHxWit.push_win hS (by unfold N cStk; omega) h
  have hl : ∀ o, o + 4 ≤ 12 → E.load 1 o 4 = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 := fun o ho => by
    rw [load_eqN (r := 1) rfl hM ho]
    exact ha.frame.wordN fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact not_inRange_of_apart hb.fh.symm hb.hNw fN (by omega)
        ((hx.widen (by decide) fN (by decide)))
  ok_split w303_ok with sp1 di1 si1 dx1 cx1 r81 r91 kp1 ww1 rg1
  walk_open hp w303 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
    ⟨fun p hp => (hf1.word fun _ _ h => h).trans (ha.cf.words p hp), hm1.df.trans ha.cf.df,
      ha.cf.kept.trans (hm1.kept hwf)⟩
  have hfm1 : SameOutside m.dmem st1.data.dmem (WinN N m) := (hfm.trans hf1).mono fun q h => h.elim id False.elim
  have hkm1 : Kept m.dmem st1.data.dmem := ha.cf.kept.trans (hm1.kept hwf)
  have hT := fun t (ht : At m st1.data t) => tailPre hb.pre ((hm1.regs .r8 _ r81).trans (hl 4 (by decide)))
    ((hm1.regs .r9 _ r91).trans (hl 8 (by decide))) ((hm1.regs .rdi _ di1).trans ha.rbp)
    ((hm1.regs .rsi _ si1).trans (ha.kept .rcx (by simp [keptE])))
    ((hm1.regs .rdx _ dx1).trans (by show BinOp.apply .add .W64 _ (reg st.data .r12) = _; rw [ha.r12]; rfl))
    ((hm1.regs .rcx _ cx1).trans (by show UnOp.apply .trunc .W32 (reg st.data .r14) = _; rw [ha.r14])) hfm1 hkm1 ht
  exact (tail343 hp halloc hs hpc1 ((hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8)) hcf1 fun t ht => (hT t ht).1).mono
    fun s ⟨h1, h2, ⟨t, ht, hq⟩, hr⟩ =>
      ⟨h1, h2, ⟨t, (hT t ht).2.1, (hT t ht).2.2.1, (hT t ht).2.2.2, hq⟩, hr⟩

end

end X86.Pilot.AHxAr
