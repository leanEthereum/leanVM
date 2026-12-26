module

public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# Blocks run by the symbolic executor, around calls of `free`

Two shapes recur in the drops of `keccak_gkr`'s heap objects, each a block the symbolic executor
runs from a state `S0` that describes the machine in an environment `env` of the machine's own
memory (`env.mem0 = st.data.dmem`):

- `test_block`: a block without writes that ends in a conditional branch; memory unchanged, the
  callee-saved registers kept.
- `block_call_free`: a block whose only write is the return address of its `call free`, RDI a
  live block of `σ`: `free` takes it back and returns past the call, RSP and the callee-saved
  registers as before the block, and the effect a `Frame` from the block's start that writes only
  the call's stack (`scratch st.data (S + 8)`) and gives the block back.

And on the live blocks:

- `eraseAll`: the live blocks after freeing a list of blocks in order, `mem_eraseAll` a block that
  is not among them still live;
- `apart_of_pairwise`: two different live blocks are apart (`LiveDisjoint`).
-/

namespace ProverX64V3Clmul.KeccakGkr

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- The live blocks `l` after freeing `ds` in order. -/
def eraseAll (ds l : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  ds.foldl (fun l b ↦ l.erase b) l

/-- The byte `a` is in one of the blocks `ds`. -/
def InBlocks (ds : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop := ∃ b ∈ ds, InRange b.1 b.2 a

end

public section

theorem eraseAll_append (ds ds' l : List (BitVec 64 × Nat)) :
    eraseAll (ds ++ ds') l = eraseAll ds' (eraseAll ds l) := by
  simp [eraseAll, List.foldl_append]

theorem mem_eraseAll {b : BitVec 64 × Nat} : ∀ {ds l : List (BitVec 64 × Nat)}, b ∈ l → b ∉ ds →
    b ∈ eraseAll ds l
  | [], _, h, _ => h
  | d :: ds, l, h, hn => by
    have hne : b ≠ d := fun e ↦ hn (e ▸ List.mem_cons_self)
    exact mem_eraseAll (ds := ds) ((List.mem_erase_of_ne hne).mpr h)
      fun h' ↦ hn (List.mem_cons_of_mem _ h')

theorem eraseAll_concat (ds : List (BitVec 64 × Nat)) (b : BitVec 64 × Nat) (l : List (BitVec 64 × Nat)) :
    eraseAll (ds ++ [b]) l = (eraseAll ds l).erase b := by
  rw [eraseAll_append]
  rfl

theorem InBlocks.concat {ds : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} {a : BitVec 64}
    (h : InBlocks ds a ∨ InRange b.1 b.2 a) : InBlocks (ds ++ [b]) a := by
  rcases h with ⟨d, hd, h⟩ | h
  · exact ⟨d, List.mem_append_left _ hd, h⟩
  · exact ⟨b, List.mem_append_right _ List.mem_cons_self, h⟩

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

/-- **Two different live blocks are apart.** -/
theorem apart_of_pairwise : ∀ {l : List (BitVec 64 × Nat)},
    l.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) → ∀ {a b : BitVec 64 × Nat}, a ∈ l → b ∈ l →
    a ≠ b → Apart a.1 a.2 b.1 b.2
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hne
    · subst ha'
      exact h.1 _ hb'
    · subst hb'
      exact apart_symm (h.1 _ ha')
    · exact apart_of_pairwise h.2 ha' hb' hne

/-- Bytes of two apart blocks that do not wrap are different. -/
theorem not_inRange_of_apart' {a b q : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m)
    (h : Apart a n b m) (hq : InRange a n q) : ¬ InRange b m q := by
  unfold NoWrap at ha hb
  rw [Runtime.inRange_iff ha] at hq
  rw [Runtime.inRange_iff hb]
  unfold Apart at h
  omega

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **A block without writes ending in a conditional branch.** -/
theorem test_block (hdk : DfKept) {env : Env} {S0 S' : SState} {bt : List Directive} {kt : Nat}
    {c : SBool} {l : Label} {st : MachineState} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', .cond c l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmem : S'.mem = [])
    (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Match env S' st'.data → st'.data.dmem = st.data.dmem →
      st'.pc = (if c.eval env then Kraken.label! l else Host.addrOf (kt + bt.length)) →
      st'.data.df = st.data.df → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  df_then hdk (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env (.cond c l) (Host.addrOf (kt + bt.length)) st') hk hx hwf (fun _ h ↦ by cases h) hpc
    hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨hm', hpc'⟩ hdf ↦
    cont st' hm' ((hm'.dmem_eq hwf hmem).trans hd.symm) hpc' hdf

/-- **A block without writes ending in a jump.** -/
theorem jump_block (hdk : DfKept) {env : Env} {S0 S' : SState} {bt : List Directive} {kt : Nat}
    {l : Label} {st : MachineState} {R : MachineState → Prop}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt S0 = some (S', .jump l)) (hwf : env.WF)
    (hm : Match env S0 st.data) (hd : st.data.dmem = env.mem0) (hmem : S'.mem = [])
    (hpc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Match env S' st'.data → st'.data.dmem = st.data.dmem →
      st'.pc = Kraken.label! l → st'.data.df = st.data.df → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  df_then hdk (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env (.jump l) (Host.addrOf (kt + bt.length)) st') hk hx hwf (fun _ h ↦ by cases h) hpc
    hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨hm', hpc'⟩ hdf ↦
    cont st' hm' ((hm'.dmem_eq hwf hmem).trans hd.symm) hpc' hdf

omit [Host] in
/-- A register a block leaves as it found it. -/
theorem reg_kept [Kraken.Labels] {env : Env} {S0 S' : SState} {m m' : MachineData} {r : Reg64}
    (hm : Match env S0 m) (hm' : Match env S' m') (h : S'.reg r = S0.reg r)
    (hs : (S0.reg r).isSome = true) : m'.regs.get64 r = m.regs.get64 r := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  exact Match.reg_eq hm hm' hv (h.trans hv)

/-- **A block that calls `free` on a live block**: its only write the call's return address, RDI the
block; the hole left alone (`HoleKept`). -/
theorem block_call_free_hole (hdk : DfKept) (hfree : FreeSpec rt S) {env : Env} {S0 S' : SState}
    {bc : List Directive} {kc : Nat} {st : MachineState} {σ : RtState} {r d : Sym}
    {buf : BitVec 64} {n : Nat} {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call "free")) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (hrsp : S'.reg .rsp = some r)
    (hr : r.eval env = rspOf st.data - 8#64)
    (hw : ∀ a, Written env S' a → InRange (rspOf st.data - 8#64) 8 a)
    (hkeep : keeps S0 S' = true) (hrdi : S'.reg .rdi = some d) (hdv : d.eval env = buf)
    (hpc : st.pc = Host.addrOf kc) (hpre : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false)
    (hl : (buf, n) ∈ σ.live)
    (hoff : ∀ i < n, ¬ scratchRet st.data (S + 8) (buf + BitVec.ofNat 64 i))
    (cont : ∀ st3 σ', st3.pc = Host.addrOf (kc + bc.length) → rspOf st3.data = rspOf st.data →
      (∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r) → st3.data.df = false →
      Frame rt σ σ' (scratch st.data (S + 8)) (InRange buf n) st.data st3.data →
      σ'.live = σ.live.erase (buf, n) → HoleKept st.data st3.data → Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st := by
  refine df_then hdk (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env (.call "free") (Host.addrOf (kc + bc.length)) st') hk hx hwf (fun _ _ ↦ hret) hpc
    hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hsv := hm.saved hm2 hwf hd hkeep
  have hrsp2 : rspOf st2.data = rspOf st.data - 8#64 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp, hr]
  have hrdi2 : reg st2.data .rdi = buf := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi, hdv]
  have hso : SameOutside st.data.dmem st2.data.dmem (InRange (rspOf st.data - 8#64) 8) := by
    intro q hq
    rw [hd]
    exact hm2.get?_mem0 hwf fun h ↦ hq (hw q h)
  have h1 := hpre.1.1
  have h2 := hpre.1.2.1
  have hpre2 : RtPre rt S σ st2.data := RtPre.of_push (j := 8) hpre hrsp2 hsv.2 hso
  have hf1 : Frame rt σ σ (InRange (rspOf st.data - 8#64) 8) (fun _ ↦ False) st.data st2.data :=
    Frame.of_writes hpre hsv.2 hso fun q hq ↦ by
      rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff h1 h2]
      omega
  have hk2 : HoleKept st.data st2.data := HoleKept.of_sameOutside hso fun q hq ↦
    stackOk_mapped hpre.1 (by
      rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff h1 h2]
      omega)
  have e2 : (rspOf st2.data).toNat = (rspOf st.data).toNat - 8 := by
    rw [hrsp2, toNat_sub_of_le (by omega)]
  refine free_call_off (n := n) hfree hpc2.1 hpre2 (hdf2.trans hdf) (by rw [hrdi2]; exact hl)
    (fun i hi h ↦ hoff i hi (by
      rw [hrdi2, scratchRet_iff (by omega) (by omega), e2] at h
      rw [scratchRet_iff h1 h2]
      omega))
    fun st3 σ' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 hk3 ↦ cont st3 σ' (by rw [hpc3, hpc2.2])
      (by rw [hrsp3, hrsp2]; exact BitVec.sub_add_cancel _ _) (fun r hr ↦ (hsv3 r hr).trans (hsv.1 r hr)) hdf3
      ((hf1.trans hf3).mono (fun q hq ↦ ?_) fun q hq ↦ ?_) (by rw [hl3, hrdi2]) (hk2.trans hk3)
  · rcases hq with hq | hq
    · rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratch_iff h1]
      omega
    · rw [scratch_iff (by omega), e2] at hq
      rw [scratch_iff h1]
      omega
  · rcases hq with hq | hq
    · exact hq.elim
    · rwa [hrdi2] at hq

/-- **A block that calls `free` on a live block**: `block_call_free_hole` without the hole. -/
theorem block_call_free (hdk : DfKept) (hfree : FreeSpec rt S) {env : Env} {S0 S' : SState}
    {bc : List Directive} {kc : Nat} {st : MachineState} {σ : RtState} {r d : Sym}
    {buf : BitVec 64} {n : Nat} {R : MachineState → Prop}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc S0 = some (S', .call "free")) (hwf : env.WF)
    (hret : env.ret = (Host.addrOf (kc + bc.length)).toBitVec) (hm : Match env S0 st.data)
    (hd : st.data.dmem = env.mem0) (hrsp : S'.reg .rsp = some r)
    (hr : r.eval env = rspOf st.data - 8#64)
    (hw : ∀ a, Written env S' a → InRange (rspOf st.data - 8#64) 8 a)
    (hkeep : keeps S0 S' = true) (hrdi : S'.reg .rdi = some d) (hdv : d.eval env = buf)
    (hpc : st.pc = Host.addrOf kc) (hpre : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false)
    (hl : (buf, n) ∈ σ.live)
    (hoff : ∀ i < n, ¬ scratchRet st.data (S + 8) (buf + BitVec.ofNat 64 i))
    (cont : ∀ st3 σ', st3.pc = Host.addrOf (kc + bc.length) → rspOf st3.data = rspOf st.data →
      (∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r) → st3.data.df = false →
      Frame rt σ σ' (scratch st.data (S + 8)) (InRange buf n) st.data st3.data →
      σ'.live = σ.live.erase (buf, n) → Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st :=
  block_call_free_hole hdk hfree hk hx hwf hret hm hd hrsp hr hw hkeep hrdi hdv hpc hpre hdf hl hoff
    fun st3 σ' h1 h2 h3 h4 h5 h6 _ ↦ cont st3 σ' h1 h2 h3 h4 h5 h6

end

end

end ProverX64V3Clmul.KeccakGkr
