module

public import X86.Pilot.LeafHashDefs
public import X86.Code.F.Call_once_shim_vtable_0_5b770d18
public meta import X86.Code.F.Call_once_shim_vtable_0_5b770d18
public import X86.Code.F.Commit_words_closure_0_6eccea46
public meta import X86.Code.F.Commit_words_closure_0_6eccea46
public meta import X86.Sym

/-!
# `whir::commit_words`'s closure and its `FnOnce` shim

Both are `movq (%rdi), %rdi; jmp LeafHasher::hash`: the closure holds `&LeafHasher`. The contract is `hash`'s over
`self` loaded from the closure (`PreV`, `PostV`). One walk each, its `.out` leaf composed with `hash`'s contract.
-/

namespace X86.Pilot.LeafHashShim

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.LeafHash X86.Cfg

@[expose] public section

def hashL : Label := "_RNvMNtCs7AEUeLLfiuW_10stable_pcs6merkleNtB2_10LeafHasher4hash"

/-- The closure, region 0. -/
def SC : SState := init [8] [(.rdi, .ptr 0 0)]

sym_walk wS := run X86.Code.F.Call_once_shim_vtable_0_5b770d18.code X86.Code.F.Call_once_shim_vtable_0_5b770d18.jumps [] 0 SC
sym_walk wC := run X86.Code.F.Commit_words_closure_0_6eccea46.code X86.Code.F.Commit_words_closure_0_6eccea46.jumps [] 0 SC

/-- The registers but RDI kept, RDI the closure's word. -/
def keepsAll (S : SState) : Bool :=
  [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .rsp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].all fun q =>
    S.reg q == some (.reg q)

theorem wS_ok : (keepsAll wS.S0 && wS.S0.reg .rdi == some (.load 0 0 8) && wS.S0.mem == []) = true := by
  decide +kernel
theorem wC_ok : (keepsAll wC.S0 && wC.S0.reg .rdi == some (.load 0 0 8) && wC.S0.mem == []) = true := by
  decide +kernel

section
variable [AllocModel] [XHostV]

/-- The closure's precondition: its word data memory, not wrapping; `hash`'s precondition with `self` that word. -/
def Pre (m : MachineData) : Prop :=
  Mapped m.dmem (m.regs.get64 .rdi) 8 ∧ NoWrap (m.regs.get64 .rdi) 8 ∧
    PreV (word m.dmem (m.regs.get64 .rdi)) (rwOf m) (nwOf m) (otOf m) (nOf m) (rspOf m) m.dmem m.df

/-- `hash`'s postcondition with `self` the closure's word. -/
def Post (m m' : MachineData) : Prop :=
  PostV (word m.dmem (m.regs.get64 .rdi)) (rwOf m) (otOf m) (nOf m) (rspOf m) m.dmem m' ∧ Saved m m'

/-- From the leaf at `hash`'s label: its contract, the closure's. -/
theorem leaf {m d : MachineData} (hfc : Spec (Labels.label hashL) LeafHash.Pre LeafHash.Post) (hpre : Pre m)
    (hdi : d.regs.get64 .rdi = word m.dmem (m.regs.get64 .rdi)) (hsi : d.regs.get64 .rsi = m.regs.get64 .rsi)
    (hdx : d.regs.get64 .rdx = m.regs.get64 .rdx) (hcx : d.regs.get64 .rcx = m.regs.get64 .rcx)
    (h8 : d.regs.get64 .r8 = m.regs.get64 .r8) (hsp : rspOf d = rspOf m)
    (hcs : ∀ q, calleeSaved q = true → d.regs.get64 q = m.regs.get64 q) (hd : d.dmem = m.dmem) (hdf : d.df = m.df) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
      ⟨d, Labels.label hashL⟩ := by
  have hret : retOf d = retOf m := by simp only [retOf, hd, hsp]
  have hP : LeafHash.Pre d := by
    unfold LeafHash.Pre sfOf rwOf nwOf otOf nOf
    rw [hdi, hsi, hdx, hcx, h8, hsp, hd, hdf]
    exact hpre.2.2
  refine Eventually.mono (hfc d hP) fun st ⟨hpc, hsp2, hq, hsv⟩ => ⟨hpc.trans hret, hsp2.trans (by rw [hsp]), ?_,
    fun q hq' => (hsv.1 q hq').trans (hcs q hq'), hd ▸ hsv.2.1, hsv.2.2.trans hdf⟩
  unfold sfOf rwOf otOf nOf at hq
  rw [hdi, hsi, hcx, h8, hsp, hd] at hq
  exact hq

/-- The walk's leaf: RDI the closure's word, every other register and memory kept. -/
theorem run_leaf {m d : MachineData} {S : SState} (hpre : Pre m)
    (hm : Match (Env.ofMachine m [(m.regs.get64 .rdi, 8)] (fun _ => 0) 0) S d)
    (hwf : (Env.ofMachine m [(m.regs.get64 .rdi, 8)] (fun _ => 0) 0).WF)
    (hok : (keepsAll S && S.reg .rdi == some (.load 0 0 8) && S.mem == []) = true) :
    d.regs.get64 .rdi = word m.dmem (m.regs.get64 .rdi) ∧ d.regs.get64 .rsi = m.regs.get64 .rsi ∧
      d.regs.get64 .rdx = m.regs.get64 .rdx ∧ d.regs.get64 .rcx = m.regs.get64 .rcx ∧
      d.regs.get64 .r8 = m.regs.get64 .r8 ∧ rspOf d = rspOf m ∧
      (∀ q, calleeSaved q = true → d.regs.get64 q = m.regs.get64 q) ∧ d.dmem = m.dmem ∧ d.df = m.df := by
  ok_split hok with hk hdi hmem
  have hdi' : d.regs.get64 .rdi = word m.dmem (m.regs.get64 .rdi) := by
    rw [reg_of hm hdi]
    exact (load_eq (r := 0) rfl hpre.1 (by decide)).trans (by rw [BitVec.add_zero])
  refine ⟨hdi', reg_all hm hk (by simp), reg_all hm hk (by simp), reg_all hm hk (by simp), reg_all hm hk (by simp),
    reg_all hm hk (q := .rsp) (by simp), fun q hq => ?_, Match.dmem_eq hm hwf hmem, hm.df⟩
  have h := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm hk (by simp)

theorem env_ok {m : MachineData} (hpre : Pre m) :
    (Env.ofMachine m [(m.regs.get64 .rdi, 8)] (fun _ => 0) 0).WF ∧
      Match (Env.ofMachine m [(m.regs.get64 .rdi, 8)] (fun _ => 0) 0) SC m :=
  ⟨Env.wf_of ⟨⟨hpre.1, hpre.2.1⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨(ptr0 rfl).symm, trivial⟩ trivial trivial trivial⟩

/-- **The `FnOnce` shim**: `hash` over the closure's `self`. -/
theorem specShim {k : Nat} (hp : Placed X86.Code.F.Call_once_shim_vtable_0_5b770d18.code k)
    (hfc : Spec (Labels.label hashL) LeafHash.Pre LeafHash.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hwf, hm⟩ := env_ok hpre
  refine walk_then hp wS hwf (by walk_ret) rfl hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨a, b, c, e, f, g, h, i, j⟩ := run_leaf hpre hm1 hwf wS_ok
  exact leaf hfc hpre a b c e f g h i j

/-- **`commit_words`'s closure**: `hash` over the closure's `self`. -/
theorem specClosure {k : Nat} (hp : Placed X86.Code.F.Commit_words_closure_0_6eccea46.code k)
    (hfc : Spec (Labels.label hashL) LeafHash.Pre LeafHash.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hwf, hm⟩ := env_ok hpre
  refine walk_then hp wC hwf (by walk_ret) rfl hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨a, b, c, e, f, g, h, i, j⟩ := run_leaf hpre hm1 hwf wC_ok
  exact leaf hfc hpre a b c e f g h i j

end

end

end X86.Pilot.LeafHashShim
