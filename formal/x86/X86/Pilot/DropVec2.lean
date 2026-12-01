module

public import X86.Pilot.DropKit
public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Spec.Kit
public import X86.Code.F.Ptr_drop_glue_b5b0efbc
public import X86.Code.F.Ptr_drop_glue_93b5a979
public import X86.Code.F.Ptr_drop_glue_5ec22824
public import X86.Code.F.Ptr_drop_glue_be10d26f
public meta import X86.Code.F.Ptr_drop_glue_b5b0efbc
public meta import X86.Code.F.Ptr_drop_glue_93b5a979
public meta import X86.Code.F.Ptr_drop_glue_5ec22824
public meta import X86.Code.F.Ptr_drop_glue_be10d26f
public meta import X86.Sym

/-!
# Pilot: the drop glue of a struct of two vectors

Dropping a value whose first two fields are vectors (capacity at 0, pointer at 8; capacity at 24, pointer at 32) frees
each nonzero capacity's buffer: `free` called for the first, then a tail jump to `free` for the second. Four copies in
the binary (`(Vec<F128>, Vec<Range>)`, `WhirConfig`, `Summary`, `AggregateClaims`) have the same code up to their labels:
one proof (`spec`) over any code whose two walks are the reference copy's, each copy's walks decided equal to them.
-/

namespace X86.Pilot.DropVec2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit

@[expose] public section

/-- `self` (region 0); the push slot, `free`'s return address and the return address (region 1, from RSP - 16). -/
def SA : SState := init [40, 24] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 16)]
/-- Back from the first `free`. -/
def SB : SState := init [40, 24] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8)]

/-- The reference copy. -/
abbrev rc := X86.Code.F.Ptr_drop_glue_b5b0efbc.code
abbrev rj := X86.Code.F.Ptr_drop_glue_b5b0efbc.jumps

sym_walk wA := run rc rj [] 0 SA
sym_walk wB := run rc rj [] 7 SB

def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 1 24) && csOk wA.S0 && writesWithin wA.S0 [(1, 0, 16)] &&
    wA.S0.regions == [40, 24] &&
    wA.S1.reg .rdi == some (.load 0 32 8) && wA.S1.reg .rsp == some (.ptr 1 16) && csOk wA.S1 &&
    writesWithin wA.S1 [(1, 0, 16)] && wA.S1.regions == [40, 24] &&
    wA.S2.reg .rdi == some (.load 0 8 8) && wA.S2.reg .rbx == some (.ptr 0 0) && wA.S2.reg .rsp == some (.ptr 1 0) &&
    kept5.all (fun q => wA.S2.reg q == some (.reg q)) && loadSym wA.S2.mem 1 8 8 == .reg .rbx &&
    writesWithin wA.S2 [(1, 0, 16)] && wA.S2.regions == [40, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 1 24) && wB.S0.reg .rbx == some (.load 1 8 8) &&
    kept5.all (fun q => wB.S0.reg q == some (.reg q)) && wB.S0.mem == [] &&
    wB.S1.reg .rdi == some (.load 0 32 8) && wB.S1.reg .rsp == some (.ptr 1 16) &&
    wB.S1.reg .rbx == some (.load 1 8 8) && kept5.all (fun q => wB.S1.reg q == some (.reg q)) &&
    wB.S1.mem == []) = true := by decide +kernel

theorem a22 : run X86.Code.F.Ptr_drop_glue_93b5a979.code X86.Code.F.Ptr_drop_glue_93b5a979.jumps [] 0 SA = run rc rj [] 0 SA := by
  decide +kernel
theorem b22 : run X86.Code.F.Ptr_drop_glue_93b5a979.code X86.Code.F.Ptr_drop_glue_93b5a979.jumps [] 7 SB = run rc rj [] 7 SB := by
  decide +kernel
theorem a3 : run X86.Code.F.Ptr_drop_glue_5ec22824.code X86.Code.F.Ptr_drop_glue_5ec22824.jumps [] 0 SA = run rc rj [] 0 SA := by
  decide +kernel
theorem b3 : run X86.Code.F.Ptr_drop_glue_5ec22824.code X86.Code.F.Ptr_drop_glue_5ec22824.jumps [] 7 SB = run rc rj [] 7 SB := by
  decide +kernel
theorem a8 : run X86.Code.F.Ptr_drop_glue_be10d26f.code X86.Code.F.Ptr_drop_glue_be10d26f.jumps [] 0 SA = run rc rj [] 0 SA := by
  decide +kernel
theorem b8 : run X86.Code.F.Ptr_drop_glue_be10d26f.code X86.Code.F.Ptr_drop_glue_be10d26f.jumps [] 7 SB = run rc rj [] 7 SB := by
  decide +kernel

theorem kept5_cs : ∀ r ∈ kept5, calleeSaved r = true := by
  intro r hr
  simp only [kept5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

section
variable [AllocModel]

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def wOf (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)
/-- The push slot, 16 below RSP. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 16
/-- The stack the function and its `free` calls use. -/
def W (m : MachineData) : BitVec 64 := F m - BitVec.ofNat 64 stack
/-- A block's registered size. -/
def sz (m : MachineData) (p : BitVec 64) : Nat := (live m.dmem p).getD 0

/-- The blocks freed: each vector's buffer when its capacity is nonzero. -/
def blocks (m : MachineData) : List (BitVec 64 × Nat) :=
  (if wOf m 0 = 0 then [] else [(wOf m 8, sz m (wOf m 8))]) ++
    (if wOf m 24 = 0 then [] else [(wOf m 32, sz m (wOf m 32))])

/-- A buffer the value owns: a live nonnull block, data memory, apart from the registry, the stack and `self`. -/
def Own (m : MachineData) (p : BitVec 64) : Prop :=
  p ≠ 0 ∧ ∃ n, live m.dmem p = some n ∧ Mapped m.dmem p n ∧ NoWrap p n ∧ Apart p n base size ∧
    Apart p n (W m) (stack + 24) ∧ Apart p n (selfOf m) 40

/-- The precondition: `self`'s 40 bytes and the stack data memory, not wrapping, apart from each other and the
registry; DF clear; each nonzero capacity's buffer owned, the two buffers distinct and apart. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 40
  sNw : NoWrap (selfOf m) 40
  sp : stack + 16 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W m) (stack + 24)
  wNw : NoWrap (W m) (stack + 24)
  wG : Apart (W m) (stack + 24) base size
  sW : Apart (selfOf m) 40 (W m) (stack + 24)
  sG : Apart (selfOf m) 40 base size
  df : m.df = false
  own1 : wOf m 0 ≠ 0 → Own m (wOf m 8)
  own2 : wOf m 24 ≠ 0 → Own m (wOf m 32)
  dist : wOf m 0 ≠ 0 → wOf m 24 ≠ 0 → wOf m 8 ≠ wOf m 32 ∧ Apart (wOf m 8) (sz m (wOf m 8)) (wOf m 32) (sz m (wOf m 32))

/-- The postcondition: the owned buffers freed (`Eff`), the function's stack below RSP the only other change; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Eff m m' (blocks m) (W m) (stack + 16) ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r

omit [AllocModel] in
theorem f16 (m : MachineData) : F m + BitVec.ofNat 64 16 = rspOf m := BitVec.sub_add_cancel _ _
theorem wF (m : MachineData) : W m + BitVec.ofNat 64 stack = F m := BitVec.sub_add_cancel _ _

theorem nat_of {m : MachineData} (hpre : Pre m) :
    (F m).toNat = (rspOf m).toNat - 16 ∧ (W m).toNat = (rspOf m).toNat - 16 - stack := by
  have h := hpre.sp
  constructor
  · unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · unfold W F; rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega

/-- A buffer's facts after a change that keeps it and the registry. -/
theorem own_of_eff {m d : MachineData} {bs : List (BitVec 64 × Nat)} {WB : BitVec 64} {WN : Nat} {p : BitVec 64}
    {n : Nat} (he : Eff m d bs WB WN) (hl : live m.dmem p = some n) (hmap : Mapped m.dmem p n) (hnw : NoWrap p n)
    (hg : Apart p n base size) (hw : Apart p n WB WN) (hwn : NoWrap WB WN)
    (hd : ∀ b ∈ bs, p ≠ b.1 ∧ NoWrap b.1 b.2 ∧ Apart p n b.1 b.2) :
    live d.dmem p = some n ∧ Mapped d.dmem p n := by
  refine ⟨(he.2.1 p fun b hb => (hd b hb).1).trans hl, fun i hi => ?_⟩
  rw [he.2.2.1 _ fun h => ?_]
  · exact hmap i hi
  · rcases h with ⟨b, hb, h⟩ | h | h
    · obtain ⟨_, hn, hap⟩ := hd b hb
      exact notIn_of_apart hap hnw hn hi h
    · exact notIn_of_apart hg hnw base_nw hi h
    · exact notIn_of_apart hw hnw hwn hi h

variable [XHostV]

omit [AllocModel] [XHostV] in
theorem retOf_eq {d d' : MachineData} (hr : rspOf d' = rspOf d)
    (hb : ∀ i < 8, d'.dmem.get? (rspOf d + BitVec.ofNat 64 i) = d.dmem.get? (rspOf d + BitVec.ofNat 64 i)) :
    retOf d' = retOf d := by
  unfold retOf
  rw [hr, loadInt_congr hb]


/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [XHostV] in
/-- `free`'s precondition at a call (`o = 0`) or a tail jump (`o = 16`): its stack is ours from `o`. -/
theorem freePre {m d : MachineData} (hpre : Pre m) (o : Nat) (ho : o ≤ 16) (hr : rspOf d = F m + BitVec.ofNat 64 o)
    (hwm : Mapped d.dmem (W m + BitVec.ofNat 64 o) (stack + 8)) (hdf : d.df = false) {n : Nat}
    (hl : live d.dmem (reg d .rdi) = some n) (hmap : Mapped d.dmem (reg d .rdi) n) (hnw : NoWrap (reg d .rdi) n)
    (hg : Apart (reg d .rdi) n base size) (hw : Apart (reg d .rdi) n (W m) (stack + 24)) : FreePre d := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw
  have wg := hpre.wG
  have hsp := hpre.sp
  have hl64 := (rspOf m).isLt
  unfold NoWrap at w0
  unfold Apart at wg hw
  have hwin : win d = W m + BitVec.ofNat 64 o := by
    apply BitVec.eq_of_toNat_eq
    unfold win
    rw [hr, toNat_add_ofNat _ _ (by omega), BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), hF, hW]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, hdf⟩, .inr ⟨n, hl, hmap, hnw, hg, ?_⟩⟩
  · rw [hr, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hwin]; exact hwm
  · rw [hwin]; exact hpre.wNw.shift (by omega) (by omega)
  · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- **The tail jump to `free`** on the second buffer, after an effect `bs` from the entry. -/
theorem tailFree (hfree : Spec (Labels.label "free") FreePre FreePost) {m d : MachineData} (hpre : Pre m)
    {bs : List (BitVec 64 × Nat)} (he : Eff m d bs (W m) (stack + 16))
    (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r) (hr : rspOf d = rspOf m) (hret : retOf d = retOf m)
    (hc2 : wOf m 24 ≠ 0) (hdi : reg d .rdi = wOf m 32) (hbl : blocks m = bs ++ [(wOf m 32, sz m (wOf m 32))])
    (hcl : ∀ b ∈ bs, NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧ Apart b.1 b.2 (W m) (stack + 24) ∧
      wOf m 32 ≠ b.1 ∧ Apart (wOf m 32) (sz m (wOf m 32)) b.1 b.2) :
    Eventually (stepX) (Ret m) ⟨d, Labels.label "free"⟩ := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw
  unfold NoWrap at w0
  obtain ⟨hp0, n, hl, hmap, hnw, hg, hw, -⟩ := hpre.own2 hc2
  have hsz : sz m (wOf m 32) = n := by unfold sz; rw [hl]; rfl
  rw [hsz] at hbl hcl
  have hw16 : NoWrap (W m) (stack + 16) := hpre.wNw.mono (by omega)
  obtain ⟨hl', hmap'⟩ := own_of_eff he hl hmap hnw hg (hw.mono (Nat.le_refl _) (by omega)) hw16
    fun b hb => ⟨(hcl b hb).2.2.2.1, (hcl b hb).1, (hcl b hb).2.2.2.2⟩
  have hwm : Mapped d.dmem (W m + BitVec.ofNat 64 16) (stack + 8) :=
    he.mapped (hpre.wMap.shift (by omega)) (hpre.wNw.shift (by omega) (by omega)) fun b hb => ⟨(hcl b hb).1, by
      have h := (hcl b hb).2.2.1
      unfold Apart at h ⊢
      rw [toNat_add_ofNat _ _ (by omega)]
      omega⟩
  have hr' : rspOf d = F m + BitVec.ofNat 64 16 := hr.trans (f16 m).symm
  have hnw0 := hnw
  rw [← hdi] at hl' hmap' hnw hg hw
  have hpreF := freePre hpre 16 (by decide) hr' hwm (he.2.2.2.2.trans hpre.df) hl' hmap' hnw hg hw
  refine Eventually.bind (hfree d hpreF) fun st ⟨hpc, hsp, hq⟩ => .done _ ⟨hpc.trans hret, hsp.trans (by rw [hr]), ?_⟩
  have h0 : reg d .rdi ≠ 0 := by rw [hdi]; exact hp0
  have hef := (Eff.ofFree hq hl' h0).widen fun q hq => by
    have hwin : win d = W m + BitVec.ofNat 64 16 := by
      apply BitVec.eq_of_toNat_eq
      have hl64 := (rspOf m).isLt
      unfold win
      rw [hr, toNat_add_ofNat _ _ (by omega), BitVec.toNat_sub, hW]
      simp only [BitVec.toNat_ofNat]
      have := hpre.sp
      omega
    rw [hwin] at hq
    rcases Nat.eq_zero_or_pos stack with h0 | hpos
    · unfold InRange at hq; omega
    · exact hq.widen (by omega) hw16 hpos
  rw [hdi] at hef
  refine ⟨hbl ▸ he.trans hef hw16 (fun b hb => ⟨(hcl b hb).1, (hcl b hb).2.1,
    (hcl b hb).2.2.1.mono (Nat.le_refl _) (by omega)⟩) fun b hb b2 hb2 => ?_, fun r hr => ?_⟩
  · rw [List.mem_singleton] at hb2
    subst hb2
    exact ⟨Ne.symm (hcl b hb).2.2.2.1, hnw0, (hcl b hb).2.2.2.2.symm⟩
  · exact (hq.2 n hl' h0).2.2.2.2.1 r hr |>.trans (hcs r hr)

omit [AllocModel] [XHostV] in
theorem kept5_split (r : Reg64) (hr : calleeSaved r = true) : r = .rbx ∨ r ∈ kept5 := by
  cases r <;> simp_all [calleeSaved, kept5]

/-- **Back from the first `free`**: the second vector's capacity test, then the return or the tail jump. -/
theorem afterFree1 {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hB : run c jt [] 7 SB = run rc rj [] 7 SB) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (h0 : wOf m 0 ≠ 0) {n1 : Nat} (hl1 : live m.dmem (wOf m 8) = some n1)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + 7))
    (hE : Eff m st2.data [(wOf m 8, n1)] (W m) (stack + 16)) (hrbx : reg st2.data .rbx = selfOf m)
    (hk5 : ∀ q ∈ kept5, reg st2.data q = reg m q) (hsp : rspOf st2.data = F m + BitVec.ofNat 64 8)
    (hself : ∀ i < 40, st2.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) = m.dmem.get? (selfOf m + BitVec.ofNat 64 i))
    (hF8 : word st2.data.dmem (F m + BitVec.ofNat 64 8) = reg m .rbx)
    (hF16 : ∀ i < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hFm2 : Mapped st2.data.dmem (F m) 24) :
    Eventually (stepX) (Ret m) st2 := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp' := hpre.sp
  unfold NoWrap at s0 w0; unfold Apart at sW
  obtain ⟨hp0, n1', hl1', hmap1, hnw1, hg1, hw1, -⟩ := hpre.own1 h0
  rw [hl1] at hl1'
  obtain rfl : n1 = n1' := Option.some.inj hl1'
  have hFn : NoWrap (F m) 24 := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hsF : Apart (selfOf m) 40 (F m) 24 := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  have hsm : Mapped st2.data.dmem (selfOf m) 40 := fun i hi => by rw [hself i hi]; exact hpre.sMap i hi
  let E := Env.ofMachine st2.data [(selfOf m, 40), (F m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hsm, hpre.sNw⟩, ⟨hFm2, hFn⟩, trivial⟩ (by simp [E, hsF])
  have hm : Match E SB st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hrbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hsp.trans (eval_ptr rfl 8).symm, trivial⟩
    trivial trivial trivial
  have hw : ∀ o, o + 8 ≤ 40 → (Sym.load 0 o 8).eval E = wOf m o := fun o ho => by
    show E.load 0 o 8 = _
    rw [load_eq (r := 0) rfl hsm ho]
    exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
  have hL : ∀ o, o + 8 ≤ 24 → (Sym.load 1 o 8).eval E = word st2.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl hFm2 ho
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.load 0 24 8) (.lit 0)).eval E = b → (b = true ↔ wOf m 24 = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [hw 24 (by decide)] at hb
    rw [← hb, beq_iff_eq]
    rfl
  have hsz : sz m (wOf m 8) = n1 := by unfold sz; rw [hl1]; rfl
  have hcs : ∀ (S : SState) (d : MachineData), Match E S d → S.reg .rbx = some (.load 1 8 8) →
      kept5.all (fun q => S.reg q == some (.reg q)) = true → ∀ r, calleeSaved r = true → reg d r = reg m r := by
    intro S d hm' hbx hk r hr
    rcases kept5_split r hr with rfl | hmem
    · rw [show reg d .rbx = _ from hm'.regs .rbx _ hbx, hL 8 (by decide), hF8]
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk r hmem))).trans (hk5 r hmem)
  have hret : (Sym.load 1 16 8).eval E = word m.dmem (rspOf m) := by
    rw [hL 16 (by decide), f16]
    exact word_congr fun i hi => hF16 i hi
  ok_split wB_ok with hsp0 hbx0 hk0 hm0 hdi1 hsp1 hbx1 hk1 hm1
  refine walk_then hp (hB.trans wB) hwf (by walk_ret) hpc2 hm ⟨fun st ⟨hm', hc, hpc⟩ => .done _ ?_,
    fun ⟨d, pc⟩ ⟨hm', hc, hpc⟩ => ?_, trivial⟩
  · have h24 := (hz _ hc.1).mp rfl
    have hd : st.data.dmem = st2.data.dmem := Match.dmem_eq hm' hwf hm0
    have he3 : Eff st2.data st.data [] (W m) (stack + 16) :=
      Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (fun q _ => by rw [hd])
        (hd ▸ Kept.refl _) hm'.df
    have hbl : blocks m = [(wOf m 8, n1)] := by simp only [blocks, h0, h24, hsz, ↓reduceIte, List.append_nil]
    refine ⟨?_, ?_, ⟨?_, hcs _ _ hm' hbx0 hk0⟩⟩
    · have hpc' : st.pc = Int64.ofBitVec ((Sym.load 1 16 8).eval E) := hpc
      rw [hpc', hret]; rfl
    · rw [show rspOf st.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (r := 1) (sz := 24) rfl 24).trans ?_
      rw [← f16 m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · have h := hE.trans he3 (hpre.wNw.mono (by omega)) (fun b hb => by
        rw [List.mem_singleton] at hb; subst hb
        exact ⟨hnw1, hg1, hw1.mono (Nat.le_refl _) (by omega)⟩) fun _ _ b2 hb2 => absurd hb2 (List.not_mem_nil)
      rw [List.append_nil] at h
      rw [hbl]; exact h
  · have h24 : wOf m 24 ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    simp only [Stop.Ok] at hpc
    subst hpc
    have hd : d.dmem = st2.data.dmem := Match.dmem_eq hm' hwf hm1
    have he3 : Eff st2.data d [] (W m) (stack + 16) :=
      Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (fun q _ => by rw [hd])
        (hd ▸ Kept.refl _) hm'.df
    have h := hE.trans he3 (hpre.wNw.mono (by omega)) (fun b hb => by
      rw [List.mem_singleton] at hb; subst hb
      exact ⟨hnw1, hg1, hw1.mono (Nat.le_refl _) (by omega)⟩) fun _ _ b2 hb2 => absurd hb2 (List.not_mem_nil)
    rw [List.append_nil] at h
    have hr : rspOf d = rspOf m := (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 16).trans (f16 m))
    obtain ⟨hne, hap⟩ := hpre.dist h0 h24
    rw [hsz] at hap
    refine tailFree hfree hpre h (hcs _ _ hm' hbx1 hk1) hr (retOf_eq hr fun i hi => by rw [hd]; exact hF16 i hi) h24
      ((hm'.regs .rdi _ hdi1).trans (hw 32 (by decide))) (by simp only [blocks, h0, h24, hsz, ↓reduceIte, List.singleton_append]) fun b hb => ?_
    rw [List.mem_singleton] at hb
    subst hb
    exact ⟨hnw1, hg1, hw1, Ne.symm hne, hap.symm⟩

omit [XHostV] in
/-- Bytes apart from the freed block, the registry and `free`'s stack survive the call. -/
theorem keepA {d d' : MachineData} {p a WB : BitVec 64} {n L : Nat} (haf : AFrame d d' (InRange p n))
    (hwin : win d = WB) (hna : NoWrap a L) (hnp : NoWrap p n) (hnw : NoWrap WB stack) (h1 : Apart a L p n)
    (h2 : Apart a L base size) (h3 : Apart a L WB stack) :
    ∀ i < L, d'.dmem.get? (a + BitVec.ofNat 64 i) = d.dmem.get? (a + BitVec.ofNat 64 i) := fun i hi =>
  haf _ fun h => by
    rcases h with h | h | h
    · exact notIn_of_apart h1 hna hnp hi h
    · exact notIn_of_apart h2 hna base_nw hi h
    · rw [hwin] at h; exact notIn_of_apart h3 hna hnw hi h

/-- **The contract**: placed anywhere, a code whose walks are the reference copy's frees each owned buffer. -/
theorem spec {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hA : run c jt [] 0 SA = run rc rj [] 0 SA) (hB : run c jt [] 7 SB = run rc rj [] 7 SB)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have sG := hpre.sG; have wG := hpre.wG
  have hsp := hpre.sp
  unfold NoWrap at s0 w0; unfold Apart at sW sG wG
  have hFm : Mapped m.dmem (F m) 24 := by rw [← wF]; exact hpre.wMap.shift (by omega)
  have hFn : NoWrap (F m) 24 := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hsF : Apart (selfOf m) 40 (F m) 24 := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  have hw16 : NoWrap (W m) (stack + 16) := hpre.wNw.mono (by omega)
  let E := Env.ofMachine m [(selfOf m, 40), (F m, 24)] (fun _ => 0) (Host.addrOf (k + 7)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hFm, hFn⟩, trivial⟩ (by simp [E, hsF])
  have hm : Match E SA m := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
    ((eval_ptr rfl 16).trans (f16 m)).symm, trivial⟩ trivial trivial trivial
  have hw : ∀ o, o + 8 ≤ 40 → (Sym.load 0 o 8).eval E = wOf m o := fun o ho => load_eq (r := 0) rfl hpre.sMap ho
  have hz : ∀ o, o + 8 ≤ 40 → ∀ b : Bool, (SBool.cmp .eq .W64 (.load 0 o 8) (.lit 0)).eval E = b →
      (b = true ↔ wOf m o = 0) := by
    intro o ho b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [hw o ho] at hb
    rw [← hb, beq_iff_eq]
    rfl
  have hframe : ∀ (S : SState) (st : MachineState), Match E S st.data → writesWithin S [(1, 0, 16)] = true →
      S.regions = [40, 24] → SameOutside m.dmem st.data.dmem (InRange (W m) (stack + 16)) ∧
        Eff m st.data [] (W m) (stack + 16) := by
    intro S st hm' hww hr
    have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 24) (lo := 0) (hi := 16) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    have h' : SameOutside m.dmem st.data.dmem (InRange (W m) (stack + 16)) := h.mono fun q hq => by
      rw [← wF] at hq; exact hq.widen (by omega) hw16 (by decide)
    exact ⟨h', Eff.none hw16 (hpre.wG.mono (by omega) (Nat.le_refl _)) h' (hm'.kept hwf) hm'.df⟩
  have hret : ∀ d : MachineData, SameOutside m.dmem d.dmem (InRange (W m) (stack + 16)) →
      ∀ i < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) :=
    fun d h i hi => h _ (by range_omega)
  ok_split wA_ok with hsp0 hcs0 hww0 hr0 hdi1 hsp1 hcs1 hww1 hr1 hdi2 hbx2 hsp2 hk2 hwb2 hww2 hr2
  refine walk_then hp (hA.trans wA) hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', hc, hpc⟩ => .done _ ?_,
    fun ⟨d, pc⟩ ⟨hm', hc, hpc⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- Both capacities zero.
    have h24 := (hz 24 (by decide) _ hc.1).mp rfl
    have h0 := (hz 0 (by decide) _ hc.2.1).mp rfl
    obtain ⟨-, he⟩ := hframe _ st hm' hww0 hr0
    have hbl : blocks m = [] := by simp only [blocks, h0, h24, ↓reduceIte, List.append_nil]
    refine ⟨?_, ?_, hbl ▸ he, hm'.calleeSaved hcs0⟩
    · have hpc' : st.pc = Int64.ofBitVec ((Sym.load 1 16 8).eval E) := hpc
      rw [hpc', show (Sym.load 1 16 8).eval E = E.load 1 16 8 from rfl, load_eq (r := 1) rfl hFm (by decide), f16]
      rfl
    · rw [show rspOf st.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (r := 1) (sz := 24) rfl 24).trans ?_
      rw [← f16 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · -- The first capacity zero: the tail jump on the second.
    have h24 : wOf m 24 ≠ 0 := fun h => absurd ((hz 24 (by decide) _ hc.1).mpr h) (by decide)
    have h0 := (hz 0 (by decide) _ hc.2.1).mp rfl
    simp only [Stop.Ok] at hpc
    subst hpc
    obtain ⟨hs, he⟩ := hframe _ ⟨d, _⟩ hm' hww1 hr1
    have hr : rspOf d = rspOf m := (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 16).trans (f16 m))
    exact tailFree hfree hpre he (hm'.calleeSaved hcs1) hr (retOf_eq hr (hret d hs)) h24
      ((hm'.regs .rdi _ hdi1).trans (hw 32 (by decide)))
      (by simp only [blocks, h0, h24, ↓reduceIte, List.nil_append]) fun b hb => absurd hb (List.not_mem_nil)
  · -- The first capacity nonzero: `free`, then the second.
    have h0 : wOf m 0 ≠ 0 := fun h => absurd ((hz 0 (by decide) _ hc1.1).mpr h) (by decide)
    obtain ⟨hp0, n1, hl1, hmap1, hnw1, hg1, hw1, hs1⟩ := hpre.own1 h0
    obtain ⟨hs, he⟩ := hframe _ st1 hm1 hww2 hr2
    have hdi : reg st1.data .rdi = wOf m 8 := (hm1.regs .rdi _ hdi2).trans (hw 8 (by decide))
    have hsp1' : rspOf st1.data = F m + BitVec.ofNat 64 0 := (hm1.regs .rsp _ hsp2).trans (eval_ptr rfl 0)
    obtain ⟨hl1', hmap1'⟩ := own_of_eff he hl1 hmap1 hnw1 hg1 (hw1.mono (Nat.le_refl _) (by omega)) hw16
      fun b hb => absurd hb (List.not_mem_nil)
    have hwm : Mapped st1.data.dmem (W m + BitVec.ofNat 64 0) (stack + 8) := by
      rw [BitVec.add_zero]
      exact he.mapped (hpre.wMap.mono (by omega)) (hpre.wNw.mono (by omega)) fun b hb => absurd hb (List.not_mem_nil)
    have hnw1' := hnw1
    have hg1' := hg1
    have hw1' := hw1
    rw [← hdi] at hl1' hmap1' hnw1' hg1' hw1'
    have hpreF := freePre hpre 0 (by decide) hsp1' hwm (hm1.df.trans hpre.df) hl1' hmap1' hnw1' hg1' hw1'
    refine call_leaf hpc1 hfree hpreF fun st2 hpc2 hsp2 hq => ?_
    have h0' : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hp0
    have hwin : win st1.data = W m := by unfold win; rw [hsp1', BitVec.add_zero]; rfl
    obtain ⟨-, -, -, haf, ⟨hcsF, -, -⟩⟩ := hq.2 n1 hl1' h0'
    have hef := Eff.ofFree hq hl1' h0'
    rw [hwin, hdi] at hef
    rw [hdi] at haf
    have hE : Eff m st2.data [(wOf m 8, n1)] (W m) (stack + 16) :=
      he.trans (hef.widen fun q hq => hq.mono (by omega)) hw16 (fun b hb => absurd hb (List.not_mem_nil))
        fun b hb => absurd hb (List.not_mem_nil)
    have hwS : NoWrap (W m) stack := hpre.wNw.mono (by omega)
    have hkS := keepA haf hwin hpre.sNw hnw1 hwS hs1.symm hpre.sG (hpre.sW.mono (Nat.le_refl _) (by omega))
    have hFk : ∀ i < 24, st2.data.dmem.get? (F m + BitVec.ofNat 64 i) = st1.data.dmem.get? (F m + BitVec.ofNat 64 i) :=
      keepA haf hwin hFn hnw1 hwS (by unfold Apart at hw1 ⊢; rw [hF]; rw [hW] at hw1; omega)
        (by unfold Apart; rw [hF]; rw [hW] at wG; omega) (by unfold Apart; rw [hF, hW]; omega)
    refine afterFree1 hp hB hfree hpre h0 hl1 hpc2 hE ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hcsF .rbx rfl, show reg st1.data .rbx = _ from hm1.regs .rbx _ hbx2]
      exact (eval_ptr rfl 0).trans (BitVec.add_zero _)
    · intro q hq
      rw [hcsF q (kept5_cs q hq)]
      exact hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 q hq))
    · rw [hsp2, hsp1', BitVec.add_zero]
    · intro i hi
      rw [hkS i hi]
      exact hs _ (by range_omega)
    · rw [word_congr (d := st1.data.dmem) fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hFk _ (by omega)]
      rw [hm1.word hwf (r := 1) (o := 8) (sz := 24) (by rw [hr2]; rfl) rfl (by decide), hwb2]
      rfl
    · intro i hi
      have := hFk (16 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, f16] at this
      rw [this]
      exact hs _ (by range_omega)
    · intro i hi
      rw [hFk i hi]
      exact hm1.kept hwf _ (hFm i hi)

end

end

end X86.Pilot.DropVec2
