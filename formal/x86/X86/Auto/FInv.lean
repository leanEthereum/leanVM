module

public import X86.Auto.FInvWalks
public import X86.Auto.FInvDefs
public import X86.Auto.CarveOff
public meta import X86.Auto.FInvWalks
public meta import X86.Sym

/-!
# `gf2_64x2::F128::inv` by autoproof

Three cuts: the entry, back from `mul` (`InvN`: the norm), back from `F64::inv` (`InvI`: its inverse); the last walk
runs both two-turn loops to the return over a 16-byte aligned frame (`At2H.walkAl16`), its one-turn exits refuted.
-/

namespace X86.Auto.FInv

open X86 X86.Sym X86.Cfg X86.Code.F.Inv_26c87f07 X86.Pilot X86.Pilot.F128Inv
open X86.Pilot.XmulXAt (mulF64)
open X86.Pilot.F64Inv (invM)
open X86.Pilot.ReduceMap (add_self_shl)

@[expose] public section

/-- The conjugate's `c0` as the templates keep it, over the entry's RSI and RDI. -/
def conjS : Sym := .bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.var 4) (.var 4)) (.var 5))
  (.bin .and .W32 (.bin .sar .W64 (.var 4) (.lit 63)) (.lit 27))

theorem conjS_eval [Labels] (E : Env) : conjS.eval E = conj0 (E.vars 5) (E.vars 4) := by
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .add .W64 (E.vars 4) (E.vars 4))
    (E.vars 5)) (BinOp.apply .and .W32 (BinOp.apply .sar .W64 (E.vars 4) (BitVec.ofNat 64 63))
    (BitVec.ofNat 64 27)) = _
  rw [gmask]
  simp only [BinOp.apply, low_W64, ext_W64, conj0, mulByG]
  rw [add_self_shl]
  ac_rfl

/-- The loops' flag is set on the first turn: an exit after it is infeasible. -/
theorem flag_ne [Labels] (x : Sym) (E : Env) : (flagS x).eval E ≠ false := by
  rw [flag_one]
  decide

section
variable [XHostV] {k : Nat} {m : MachineData}

/-- Back from `mul`: the norm; `c1` kept. -/
def InvN (m : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  g 19 = c1Of m ∧ g 20 = normOf (c0Of m) (c1Of m)

/-- Back from `F64::inv`: the norm's inverse; `c1` kept. -/
def InvI (m : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  g 19 = c1Of m ∧ g 21 = invM (normOf (c0Of m) (c1Of m))

/-- `mul` on the stack: it writes nothing. -/
theorem mulS (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post) :
    StackSpec X86.Code.F.X86_mul_b93ad682.sym FieldMul.Pre FieldMul.Post 0 :=
  ⟨hmul, fun _ _ h => ⟨SameOutside.of_eq h.2.2.1 _, h.2.2.2⟩⟩

/-- `F64::inv` on the stack: its 72-byte red zone. -/
theorem invS (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post) : StackSpec invL F64Inv.Pre F64Inv.Post 72 :=
  ⟨hinv, fun _ _ h => ⟨h.2.1, h.2.2⟩⟩

/-- The frame's footprint misses `G_SPILL`'s copy and `STEPS`. -/
theorem foot_mt (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Foot m 184 [] [])) :
    word128 d FieldMul.tableAddr = word128 m.dmem FieldMul.tableAddr ∧
      BytesAt d F64Inv.T F64Inv.stepBytes := by
  have hf' : SameOutside m.dmem d (InRange (W m + BitVec.ofNat 64 0) 184) :=
    hf.mono fun _ h => by rw [BitVec.add_zero]; exact foot_nil h
  refine ⟨hf'.word128 fun i hi h => ?_, steps_keep hpre.old (by decide) hf'⟩
  have h1 := hpre.mNw
  have h2 := hpre.old.wNw
  have h3 := hpre.mW
  unfold NoWrap Apart at *
  rw [BitVec.add_zero, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

/-! ## The steps -/

/-- **The entry**: `mul(self, conjugate)`; back with the norm. -/
theorem entry (hp : Placed code k) (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre
    FieldMul.Post) (hpre : Pre m) :
    Eventually (stepX) (fun st => ∃ g, At2H k m 184 [] cN (InvN m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE : At2H k m 184 [] cE _ _ _ := entryO (Env.wf_of ⟨⟨hpre.old.wMap, hpre.old.wNw⟩, trivial⟩
    (List.pairwise_singleton _ _)) (fun _ _ _ _ _ ho => absurd ho List.not_mem_nil)
    (fun _ ho => absurd ho List.not_mem_nil)
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callStack hE (mulS hmul) (res := [(.rax, 20)]) (B := cN) (P' := InvN m)
       (by decide +kernel) rfl (fun st1 hm hk1 hf _ _ hw _ => ?_) (fun st1 st2 hm hf hq _ => ?_) st1 hl).mono
       fun st2 h => ⟨_, h⟩
     · have hw' : Within (rspOf st1.data) 8 (W m) 192 := by
         unfold Within at hw ⊢
         simpa [W] using hw
       exact ⟨hpre.mMap.of_kept hk1, hpre.mNw, hpre.mAl, mapped_within hw' hpre.old.wNw
         (hpre.old.wMap.of_kept hk1), nowrap_within hw' hpre.old.wNw, (apart_within hw' hpre.mW.symm).symm⟩
     · have ht := (foot_mt hpre hf).1
       obtain ⟨hr20, -, -, -⟩ := hq
       have hp1 : (FieldMul.prod st1.data).extractLsb' 0 64 = normOf (c0Of m) (c1Of m) := by
         unfold FieldMul.prod FieldMul.a FieldMul.b
         rw [ht, hpre.mAt, reg, reg, reg, reg, hm.regs .rdi (.var 5) (by decide +kernel),
           hm.regs .rsi (.var 4) (by decide +kernel), hm.regs .rdx conjS (by decide +kernel),
           hm.regs .rcx (.var 4) (by decide +kernel), conjS_eval]
         exact norm_eq _ _
       auto_vc [InvN, hr20, hp1, c1Of])

/-- **Back from `mul`**: `F64::inv(norm)`; back with its inverse. -/
theorem normStep (hp : Placed code k) (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post) (hpre : Pre m)
    {g : Nat → BitVec 64} {st : MachineState} (hN : At2H k m 184 [] cN (InvN m) g st) :
    Eventually (stepX) (fun st2 => ∃ g', At2H k m 184 [] cI (InvI m) g' st2) st := by
  obtain ⟨h19, h20⟩ := hN.p
  refine hN.walk hp wN (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callStack hN (invS hinv) (res := [(.rax, 21)]) (B := cI) (P' := InvI m)
       (by decide +kernel) rfl (fun st1 hm hk1 hf _ _ hw _ => ?_) (fun st1 st2 hm hf hq _ => ?_) st1 hl).mono
       fun st2 h => ⟨_, h⟩
     · have hw' : Within (F64Inv.Fk st1.data) 80 (W m) 192 := by
         unfold Within at hw ⊢
         simpa [W, F64Inv.Fk] using hw
       exact ⟨mapped_within hw' hpre.old.wNw (hpre.old.wMap.of_kept hk1), nowrap_within hw' hpre.old.wNw,
         (foot_mt hpre hf).2, hpre.old.tNw, apart_within hw' hpre.old.tW.symm |>.symm⟩
     · have hr21 := hq.1
       unfold F64Inv.xOf at hr21
       rw [hm.regs .rdi (.var 20) (by decide +kernel), ev_var, vars_envAt, show g 20 = _ from h20] at hr21
       unfold InvI
       auto_ghosts
       exact ⟨h19, hr21⟩)

/-- **Back from `F64::inv`**: the conjugate times the inverse, the return. -/
theorem invStep (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hI : At2H k m 184 [] cI (InvI m) g st) : Eventually (stepX) (Ret m) st := by
  obtain ⟨h19, h21⟩ := hI.p
  have hal : (g 17).toNat % 2 ^ 4 = 0 := by
    rw [Fixed.frame hI.fixed]
    have := hpre.old.al
    have := hpre.old.sp
    show (rspOf m - BitVec.ofNat 64 184).toNat % 16 = 0
    rw [toNat_below (by omega)]
    omega
  refine At2H.walkAl16 hp hI hal wI (by walk_ret) ?_ rfl
  auto_leaves
    (first
      | (refine leafNo fun hc => ?_
         first | exact flag_ne _ _ hc.1 | exact flag_ne _ _ hc.2.1)
      | (auto_ret hI
         refine ⟨h1, h2, ?_, ?_, h4.mono fun _ h => foot_nil h, h3⟩
         · rw [hm.regs .rax (redB conjS (.var 21)) (by decide +kernel), redB_eval, conjS_eval, ev_var,
             vars_envAt, Fixed.rdi hI.fixed, Fixed.rsi hI.fixed, h21]
           rfl
         · rw [hm.regs .rdx (redB (.var 19) (.var 21)) (by decide +kernel)]
           simp only [redB_eval, ev_var, vars_envAt, h19, h21]
           rfl))
    (fail "no cut") (fail "no call")


/-- **The contract**: `F128Inv.Post` (the inverse, the 184 bytes below the return address, `Saved`) from `Pre`. -/
theorem spec (hp : Placed code k)
    (hmul : Spec (Labels.label X86.Code.F.X86_mul_b93ad682.sym) FieldMul.Pre FieldMul.Post)
    (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post) : Spec (Host.addrOf k) Pre F128Inv.Post :=
  fun _ hpre => (entry hp hmul hpre).bind fun _ ⟨_, hN⟩ => (normStep hp hinv hpre hN).bind fun _ ⟨_, hI⟩ =>
    invStep hp hpre hI

end

end

end X86.Auto.FInv
