module

public import X86.Pilot.StackOpenBasis331
public import X86.Pilot.StackOpenBasis309Fam

/-!
# `stack_open::open`'s basis: the walk to the claim blocks' `dispatch` (309 to 330)

`w309b`: RBX the block (RAX), R15 `n + 1`; the null block's panic refuted by `At309.nz`; the closure at frame 1264
(`&captures` frame 39, the claims' `Vec<&StackClaim>` pointer from frame 296, `n + 1`, `&lane_vars` frame 624, the
block), R12 frame 624, R13 `n`, RDI `n + 1`, ESI the task's label. `C309`: the machine at the call.
-/

namespace X86.Pilot.StackOpenBasis309

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The machine at `dispatch`'s call** from cut 309's state `st`. -/
structure C309 (K : Nat) (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = G m + BitVec.ofNat 64 24
  rdi : reg d .rdi = BitVec.ofNat 64 (clN m + 1)
  rsi : Int64.ofBitVec (reg d .rsi) = Labels.label X86.Code.F.New_call_260288c3.sym
  rdx : reg d .rdx = at' (B m) 1264
  rbx : reg d .rbx = reg st.data .rax
  r12 : reg d .r12 = at' (B m) 624
  r13 : reg d .r13 = BitVec.ofNat 64 (clN m)
  r14 : reg d .r14 = reg st.data .r14
  r15 : reg d .r15 = BitVec.ofNat 64 (clN m + 1)
  cf : CallFrame (mE m) (B m) (svWs m) d
  kp : Kept st.data.dmem d.dmem
  fr : SameOutside st.data.dmem d.dmem (InStk K m)
  lv : ∀ q, live d.dmem q = live st.data.dmem q
  kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 1264 ∨ 1304 ≤ o) → word d.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o)
  fb : ∀ q, ¬InRange (G m + BitVec.ofNat 64 24) 8 q → ¬InRange (at' (B m) 1264) 40 q →
    d.dmem.get? q = st.data.dmem.get? q
  c0 : word d.dmem (at' (B m) 1264) = at' (B m) 39
  c8 : word d.dmem (at' (B m) 1264 + BitVec.ofNat 64 8) = word st.data.dmem (at' (B m) 296)
  c16 : word d.dmem (at' (B m) 1264 + BitVec.ofNat 64 16) = BitVec.ofNat 64 (clN m + 1)
  c24 : word d.dmem (at' (B m) 1264 + BitVec.ofNat 64 24) = at' (B m) 624
  c32 : word d.dmem (at' (B m) 1264 + BitVec.ofNat 64 32) = reg st.data .rax

omit [AllocModel] in
/-- The task's label, zero-extended from 32 bits. -/
theorem callE (hz : (Labels.label X86.Code.F.New_call_260288c3.sym).toBitVec.toNat < 2 ^ 32) (E : Env) :
    Int64.ofBitVec ((Sym.un .trunc .W32 (.label
      "_RINvNvMCs6Asrera4wPK_15stable_parallelNtB5_4Task3new4callNCINvB5_8for_eachNCINvB5_11map_c\
        ollectNtNtNtCs7AEUeLLfiuW_10stable_pcs10stack_open5basis11ClaimBlocksNCNvB1x_13initial_bas\
        iss_0E0E0EB1B_")).eval E) = Labels.label X86.Code.F.New_call_260288c3.sym := by
  have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_260288c3.sym)).eval E =
      (Labels.label X86.Code.F.New_call_260288c3.sym).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_260288c3.sym).toBitVec).toNat = _
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  exact (congrArg Int64.ofBitVec e).trans rfl

end

end

end X86.Pilot.StackOpenBasis309
