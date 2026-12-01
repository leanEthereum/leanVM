module

public import X86.Pilot.SampleVecWalks
public import X86.Pilot.SampleVecModel
public import X86.Pilot.RustAllocKit
public import X86.Pilot.FromElemUsize

/-!
# Pilot: `ProverState::sample_vec`

`sample_vec(n)` (`crates/fiat_shamir_prover/src/transcript.rs`): `n` challenges in order, as a `Vec<F128>`. A trap
when `16 n` exceeds `isize::MAX - 7`; for `n = 0` the dangling `Vec { cap: 0, ptr: 8, len: 0 }`; else
`__rust_alloc(16 n, 8)`, a trap on null, and a loop calling `ProverState::sample` and storing each challenge. `out` at
RDI, `self` at RSI, `n` in RDX. The state is the model's (`SampleVecModel`): afterwards `iter n` of the one before, slot
`t` the `t`-th challenge. Points: the loop's head `Head`, back from `sample` `After`, both over `Inv`.
-/

namespace X86.Pilot.SampleVec

open X86.Sym X86.Model.Keccak X86.Code.F.Sample_vec_3beaba58 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.RustAllocKit X86.Pilot.SampleVecModel
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"
def smpL : Label := X86.Code.F.Sample_373eccbb.sym

section
variable [AllocModel] [XHostV]

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def sfOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- `sample`'s stack: 304 bytes below its return address, at the frame's base, and the frame. -/
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 384
/-- The state at the entry. -/
def s0 (m : MachineData) : Fs := fsOf m.dmem (sfOf m)
/-- The vector's pointer, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, reg m .rbx), (48, reg m .r12), (56, reg m .r13), (64, reg m .r14), (72, reg m .r15),
    (80, word m.dmem (rspOf m))]

/-- The precondition: `16 n ≤ isize::MAX - 7` (the Rust panics otherwise); the stack `__rust_alloc` and the frame use
(`RStk 80`) and the stack `sample` uses (`T`); `out`'s 24 bytes and `self`'s 232 data memory, not wrapping, apart from
the stacks, the registry and each other; `keccak_f`'s round constants apart from the stacks, `self` and the registry. -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 80 m
  n16 : 16 * nOf m ≤ 9223372036854775800
  tSp : 384 ≤ (rspOf m).toNat
  tMap : Mapped m.dmem (T m) 392
  tNw : NoWrap (T m) 392
  tG : Apart (T m) 392 base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (WR 80 m) (stack + 120)
  oT : Apart (outOf m) 24 (T m) 392
  oG : Apart (outOf m) 24 base size
  sMap : Mapped m.dmem (sfOf m) 232
  sNw : NoWrap (sfOf m) 232
  sW : Apart (sfOf m) 232 (WR 80 m) (stack + 120)
  sT : Apart (sfOf m) 232 (T m) 392
  sG : Apart (sfOf m) 232 base size
  sO : Apart (sfOf m) 232 (outOf m) 24
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcW : Apart (tbl rcL) 192 (WR 80 m) (stack + 120)
  rcT : Apart (tbl rcL) 192 (T m) 392
  rcS : Apart (tbl rcL) 192 (sfOf m) 232
  rcG : Apart (tbl rcL) 192 base size

/-- What the loop may write: the block, the registry, the stacks, `self`. -/
def Fr (m : MachineData) (q a : BitVec 64) : Prop :=
  InRange q (16 * nOf m) a ∨ InRange base size a ∨ InRange (WR 80 m) (stack + 112) a ∨ InRange (T m) 384 a ∨
    InRange (sfOf m) 232 a

/-- The postcondition: `out` is `Vec { cap: n, ptr, len: n }`, `ptr` dangling (8) for `n = 0`, else a fresh 8-byte
aligned block in the registry whose slot `t` holds the `t`-th challenge; the state `n` samples on; every byte outside
`out`, the block, the registry, `self` and the stacks below the return address as it was; the callee-saved registers
kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = reg m .rdx ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rdx ∧
    fsOf m'.dmem (sfOf m) = iter (nOf m) (s0 m) ∧
    (nOf m = 0 → blk m m' = BitVec.ofNat 64 8 ∧ Same m.dmem m'.dmem) ∧
    (nOf m ≠ 0 → blk m m' ≠ 0 ∧ (blk m m').toNat % 8 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (16 * nOf m) ∧
      (∀ t < nOf m, word m'.dmem (blk m m' + BitVec.ofNat 64 (16 * t)) = (chal (s0 m) t).1 ∧
        word m'.dmem (blk m m' + BitVec.ofNat 64 (16 * t + 8)) = (chal (s0 m) t).2) ∧
      Adds m.dmem m'.dmem (blk m m') (16 * nOf m)) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 24 a ∨ Fr m (blk m m') a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

theorem Pre.nat {m : MachineData} (hpre : Pre m) : (WR 80 m).toNat = (rspOf m).toNat - (stack + 32 + 80) ∧
    (R 80 m).toNat = (rspOf m).toNat - 80 ∧ (T m).toNat = (rspOf m).toNat - 384 := by
  obtain ⟨h1, h2⟩ := hpre.stk.nat
  exact ⟨h1, h2, toNat_below hpre.tSp⟩

omit [AllocModel] [XHostV] in
/-- `sample`'s stack at its call, RSP at the frame's base. -/
theorem f_eq {m d : MachineData} (hsp : rspOf d = R 80 m) : Sample.F d = T m := by
  unfold Sample.F T
  rw [hsp]
  unfold R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

/-- What every point of the loop holds: `i` slots written, the registers and locals, the block. -/
structure Inv (m : MachineData) (q : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  lt : i < nOf m
  r12 : reg d .r12 = q + BitVec.ofNat 64 (16 * i + 8)
  r13 : reg d .r13 = BitVec.ofNat 64 (nOf m - i)
  r14 : reg d .r14 = reg m .rdx
  r15 : reg d .r15 = sfOf m
  rbx : reg d .rbx = outOf m
  rbp : reg d .rbp = reg m .rbp
  rsp : rspOf d = R 80 m + BitVec.ofNat 64 8
  cf : CallFrame m (R 80 m) (ws m) d
  l16 : word d.dmem (R 80 m + BitVec.ofNat 64 16) = reg m .rdx
  l24 : word d.dmem (R 80 m + BitVec.ofNat 64 24) = q
  l32 : word d.dmem (R 80 m + BitVec.ofNat 64 32) = 0
  q0 : q ≠ 0
  al : q.toNat % 8 = 0
  fresh : Fresh m.dmem d.dmem q (16 * nOf m)
  adds : Adds m.dmem d.dmem q (16 * nOf m)
  done : ∀ t < i, word d.dmem (q + BitVec.ofNat 64 (16 * t)) = (chal (s0 m) t).1 ∧
    word d.dmem (q + BitVec.ofNat 64 (16 * t + 8)) = (chal (s0 m) t).2
  frame : SameOutside m.dmem d.dmem (Fr m q)

/-- At the loop's head. -/
structure Head (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  inv : Inv m q i st.data
  pc : st.pc = Host.addrOf (k + 43)
  fs : fsOf st.data.dmem (sfOf m) = iter i (s0 m)

/-- Back from `sample`: the `i`-th challenge in RAX:RDX. -/
structure After (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  inv : Inv m q i st.data
  pc : st.pc = Host.addrOf (k + 46)
  fs : fsOf st.data.dmem (sfOf m) = iter (i + 1) (s0 m)
  rax : reg st.data .rax = (chal (s0 m) i).1
  rdx : reg st.data .rdx = (chal (s0 m) i).2

/-- The invariant through a change of `self` and `sample`'s stack with the frame's return slot. -/
theorem Inv.keep {m : MachineData} {q : BitVec 64} {i : Nat} {d d' : MachineData} (hpre : Pre m)
    (hI : Inv m q i d) (hreg : ∀ r, calleeSaved r = true → reg d' r = reg d r) (hsp : rspOf d' = rspOf d)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem)
    (hf : SameOutside d.dmem d'.dmem (fun a => InRange (sfOf m) 232 a ∨ InRange (T m) 312 a)) : Inv m q i d' := by
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  have tSp := hpre.tSp
  have t0 := hpre.tNw
  have s0 := hpre.sNw
  have sT := hpre.sT
  have sG := hpre.sG
  have tG := hpre.tG
  have b0 := base_nw (self := ‹AllocModel›)
  have hF := hI.fresh
  have hlt := hI.lt
  have hn : 0 < 16 * nOf m := by omega
  have aqS : Apart q (16 * nOf m) (sfOf m) 232 := AllocZeroed.fresh_apart hF hn hpre.sMap (by decide) hpre.sNw
  have aqT : Apart q (16 * nOf m) (T m) 392 := AllocZeroed.fresh_apart hF hn hpre.tMap (by decide) hpre.tNw
  have hFn := hF.1
  unfold NoWrap at t0 s0 b0 hFn
  unfold Apart at sT sG tG aqS aqT
  have hRw : ∀ o, 16 ≤ o → o + 8 ≤ 88 →
      word d'.dmem (R 80 m + BitVec.ofNat 64 o) = word d.dmem (R 80 m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word fun j hj => by rintro (h | h) <;> revert h <;> range_omega
  have hlv : ∀ a, live d'.dmem a = live d.dmem a := live_eq hf fun j hj h => by
    rcases h with h | h <;> revert h <;> range_omega
  refine ⟨hI.lt, (hreg .r12 rfl).trans hI.r12, (hreg .r13 rfl).trans hI.r13, (hreg .r14 rfl).trans hI.r14,
    (hreg .r15 rfl).trans hI.r15, (hreg .rbx rfl).trans hI.rbx, (hreg .rbp rfl).trans hI.rbp, hsp.trans hI.rsp,
    hI.cf.keep hf (fun p hp j hj => ?_) hdf hk, (hRw 16 (by decide) (by decide)).trans hI.l16,
    (hRw 24 (by decide) (by decide)).trans hI.l24, (hRw 32 (by decide) (by decide)).trans hI.l32, hI.q0, hI.al,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hI.adds.1, fun a ha => (hlv a).trans (hI.adds.2 a ha), hI.adds.3⟩, fun t ht => ?_, ?_⟩
  · have ho : 40 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rintro (h | h) <;> revert h <;> range_omega
  · obtain ⟨h0, h8⟩ := hI.done t ht
    refine ⟨(hf.word fun j hj => ?_).trans h0, (hf.word fun j hj => ?_).trans h8⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rintro (h | h) <;> revert h <;> range_omega
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rintro (h | h) <;> revert h <;> range_omega
  · exact (hI.frame.trans hf).mono fun a h => h.elim id fun h =>
      h.elim (fun h => .inr (.inr (.inr (.inr h)))) fun h => .inr (.inr (.inr (.inl (h.mono (by decide)))))

omit [AllocModel] [XHostV] in
/-- `sample` writes only `self` and its stack. -/
theorem smp_frame {d d' : MachineData} (hq : Sample.Post d d') :
    SameOutside d.dmem d'.dmem (fun p => InRange (Sample.selfOf d) 232 p ∨ InRange (Sample.F d) 304 p) := by
  obtain ⟨-, hodd, heven, -⟩ := hq
  rcases Nat.mod_two_eq_zero_or_one (Sample.tagOf d) with ht | ht
  · exact (heven ht).2.2.2.2.2
  · exact (hodd ht).2.2.mono fun p h => .inl (h.mono (by decide))

/-- **The call**: from the head, `sample`. -/
theorem callStep {k : Nat} (hp : Placed code k) (hsmp : Spec (Labels.label smpL) Sample.Pre Sample.Post)
    {m : MachineData} (hpre : Pre m) {q : BitVec 64} {i : Nat} (st : MachineState) (hH : Head k m q i st) :
    Eventually (stepX) (After k m q i) st := by
  have hI := hH.inv
  obtain ⟨hRm, hRn, -⟩ := hpre.stk.frame
  obtain ⟨hW, hR, hT⟩ := hpre.nat
  have tSp := hpre.tSp
  have t0 := hpre.tNw
  have s0 := hpre.sNw
  have r0 := hRn
  unfold NoWrap at t0 s0 r0
  have hRm1 : Mapped st.data.dmem (R 80 m) 88 := hRm.of_kept hI.cf.kept
  let E := Env.ofMachine st.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 46)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hRm1, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with hcs hdi hsp hww hr
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 80 m) 8) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hI.cf.kept.trans hk1
  have hreg1 : ∀ r, calleeSaved r = true → reg st1.data r = reg st.data r := fun r hr => hm1.calleeSaved hcs r hr
  have hs1 : Sample.selfOf st1.data = sfOf m := (hm1.regs .rdi _ hdi).trans hI.r15
  have hF1 : Sample.F st1.data = T m := f_eq hsp1
  have hrc : BytesAt st1.data.dmem (tbl rcL) rcBytes := by
    have rcW := hpre.rcW
    have rcT := hpre.rcT
    have rcS := hpre.rcS
    have rcG := hpre.rcG
    have rc0 := hpre.rcNw
    have b0 := base_nw (self := ‹AllocModel›)
    have w0 := hpre.stk.wNw
    unfold NoWrap at rc0 b0 w0
    unfold Apart at rcW rcT rcS rcG
    refine hpre.rcAt.of_sameOutside (hI.frame.trans hf1) fun j hj hx => ?_
    rw [rcBytes_length] at hj
    rcases hx with (hx | hx | hx | hx | hx) | hx
    · exact RustAlloc.not_fresh hI.fresh (by rw [hpre.rcAt j (by rw [rcBytes_length]; exact hj)]; rfl) hx
    all_goals revert hx; range_omega
  have hP : Sample.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrc, hpre.rcNw, ?_, ?_⟩
    · rw [hs1]; exact hpre.sMap.of_kept hkm1
    · rw [hs1]; exact hpre.sNw
    · rw [hsp1, hR]; omega
    · rw [hF1]; exact (hpre.tMap.mono (by omega)).of_kept hkm1
    · rw [hF1]; exact hpre.tNw.mono (by omega)
    · rw [hs1, hF1]; exact hpre.sT.mono (Nat.le_refl _) (by omega)
    · rw [hs1]; exact hpre.rcS
    · rw [hF1]; exact hpre.rcT.mono (Nat.le_refl _) (by omega)
  refine CallFrame.step (hI.cf.walk hm1 hwf hww (r := 0) (sz := 88) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne) hpc1 hsmp hP
    (X := fun a => InRange (sfOf m) 232 a ∨ InRange (T m) 304 a)
    (fun d' hq => ⟨by have h := smp_frame hq; rw [hs1, hF1] at h; exact h, hq.2.2.2⟩)
    (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have sT := hpre.sT
    unfold Apart at sT
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rintro (h | h) <;> revert h <;> range_omega
  have hsm := sample_spec hP hq
  rw [hs1] at hsm
  have hfs1 : fsOf st1.data.dmem (sfOf m) = fsOf st.data.dmem (sfOf m) := by
    have sT := hpre.sT
    unfold Apart at sT
    exact fsOf_congr fun j hj => hf1 _ (by range_omega)
  rw [hfs1, hH.fs] at hsm
  obtain ⟨hfs2, hrr⟩ := hsm
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun a => InRange (sfOf m) 232 a ∨ InRange (T m) 312 a) := by
    have h := smp_frame hq
    rw [hs1, hF1] at h
    exact (hf1.trans h).mono fun a h => by
      rcases h with h | h | h
      · exact .inr (by revert h; range_omega)
      · exact .inl h
      · exact .inr (h.mono (by decide))
  refine ⟨hI.keep hpre (fun r hr => (hcs2 r hr).trans (hreg1 r hr)) (hsp2.trans (by rw [hsp1, hI.rsp]))
    (hq.2.2.2.2.2.trans (hm1.df)) (hk1.trans hq.2.2.2.2.1) hf2, hpc2, hfs2, ?_, ?_⟩
  · exact (Prod.mk.inj hrr).1
  · exact (Prod.mk.inj hrr).2

end

end

end X86.Pilot.SampleVec
