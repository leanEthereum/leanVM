module

public import X86.Pilot.RustAlloc
public import X86.Pilot.Memset
public import X86.Spec.Kit
public import X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa
public meta import X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa
public meta import X86.Sym

/-!
# Pilot: `__rust_alloc_zeroed`, the global allocator's `alloc_zeroed`

`__rust_alloc_zeroed(size, align)` (std's `System` allocator on Unix): `calloc(size, 1)` when `align` is at most 16
and at most `size` (a tail jump after the pops), else `posix_memalign` with `max(align, 8)` then `memset` of the block
to zero, null on failure. The frame is `__rust_alloc`'s (`RustAlloc.R`, the libc calls' window `RustAlloc.W`); `memset`
also writes the 40 bytes below its return address (`Z`).
-/

namespace X86.Pilot.AllocZeroed

open X86.Sym X86.Code.F.Rustc_rust_alloc_zeroed_9edba4aa X86.Alloc X86.AllocModel
open X86.Pilot.RustAlloc (W R nat_W r_eq r32 win_eq live_of none_of not_fresh wide w_of_r al8 pow2_dvd flags)

@[expose] public section

/-- The frame from the callees' return address up (region 0): that slot, `memptr`, the pushes, the return address. -/
def SA : SState := init [40] [(.rsp, .ptr 0 32)]
def SB : SState := init [40] [(.rsp, .ptr 0 8), (.r14, .ptr 0 8)]
def SC : SState := init [40] [(.rsp, .ptr 0 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 27 SB
sym_walk wC := run code jumps [] 41 SC

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 0 8) && wA.S0.reg .rdx == some (.reg .rdi) &&
    wA.S0.reg .rsi == some (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.lit 9))) (.reg .rsi) (.lit 8)) &&
    wA.S0.reg .rsp == some (.ptr 0 0) && wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r14 == some (.ptr 0 8) &&
    kept4.all (fun q => wA.S0.reg q == some (.reg q)) && loadSym wA.S0.mem 0 8 8 == .lit 0 &&
    loadSym wA.S0.mem 0 16 8 == .reg .rbx && loadSym wA.S0.mem 0 24 8 == .reg .r14 &&
    writesWithin wA.S0 [(0, 0, 32)] && wA.S0.regions == [40] &&
    wA.S1.reg .rdi == some (.reg .rdi) && wA.S1.reg .rsi == some (.lit 1) && wA.S1.reg .rsp == some (.ptr 0 32) &&
    wA.S1.reg .rbx == some (.reg .rbx) && wA.S1.reg .r14 == some (.reg .r14) &&
    kept4.all (fun q => wA.S1.reg q == some (.reg q)) && writesWithin wA.S1 [(0, 8, 32)] &&
    wA.S1.regions == [40]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rdi == some (.load 0 8 8) && wB.S0.reg .rsi == some (.lit 0) &&
    wB.S0.reg .rdx == some (.reg .rbx) && wB.S0.reg .rsp == some (.ptr 0 0) && wB.S0.reg .rbx == some (.reg .rbx) &&
    wB.S0.reg .r14 == some (.load 0 8 8) && kept4.all (fun q => wB.S0.reg q == some (.reg q)) &&
    writesWithin wB.S0 [(0, 0, 8)] && wB.S0.regions == [40] &&
    wB.S1.reg .rax == some (.lit 0) && wB.S1.reg .rsp == some (.ptr 0 40) && wB.S1.reg .rbx == some (.load 0 16 8) &&
    wB.S1.reg .r14 == some (.load 0 24 8) && kept4.all (fun q => wB.S1.reg q == some (.reg q)) &&
    wB.S1.mem == []) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rax == some (.reg .r14) && wC.S0.reg .rsp == some (.ptr 0 40) &&
    wC.S0.reg .rbx == some (.load 0 16 8) && wC.S0.reg .r14 == some (.load 0 24 8) &&
    kept4.all (fun q => wC.S0.reg q == some (.reg q)) && wC.S0.mem == []) = true := by decide +kernel

theorem kept4_cs : ∀ r ∈ kept4, calleeSaved r = true := by
  intro r hr
  simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

theorem cs_cases : ∀ r, calleeSaved r = true → r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by
  intro r h; cases r <;> simp_all [calleeSaved, kept4]

/-- Two byte flags ORed and tested, as the binary decides `posix_memalign`'s success. -/
theorem orflags (x y : BitVec 64) (u v : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if v then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = (!u && !v) := by
  cases u <;> cases v <;> simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow] <;> decide

def sizeOf (m : MachineData) : Nat := (reg m .rdi).toNat
def alignOf (m : MachineData) : Nat := (reg m .rsi).toNat

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A fresh nonempty block is apart from data memory. -/
theorem fresh_apart {d d' : DataMem} {p a : BitVec 64} {n k : Nat} (hF : Fresh d d' p n) (hn : 0 < n)
    (hm : Mapped d a k) (hk : 0 < k) (ha : NoWrap a k) : Apart p n a k := by
  have hp := hF.1
  unfold NoWrap at hp ha
  unfold Apart
  rcases Nat.lt_or_ge (p.toNat + n) (a.toNat + 1) with h1 | h1
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (a.toNat + k) (p.toNat + 1) with h2 | h2
  · exact .inr (by omega)
  exfalso
  rcases Nat.lt_or_ge a.toNat p.toNat with h | h
  · refine not_fresh hF (hm (p.toNat - a.toNat) (by omega)) ?_
    rw [inRange_iff hF.1, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine not_fresh hF (hm 0 (by omega)) ?_
    rw [inRange_iff hF.1, BitVec.add_zero]
    omega

/-- `memset`'s red zone: 72 bytes below the return address. -/
def Z (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 72

/-- The precondition: `__rust_alloc`'s; a nonzero size (`GlobalAlloc::alloc_zeroed`'s safety contract); the stack
aligned as at a call; `memset`'s red zone data memory, not wrapping, apart from the registry. -/
structure Pre (m : MachineData) : Prop where
  ra : RustAlloc.Pre m
  sz : sizeOf m ≠ 0
  al : (rspOf m).toNat % 16 = 8
  zLo : 72 ≤ (rspOf m).toNat
  zMap : Mapped m.dmem (Z m) 48
  zNw : NoWrap (Z m) 48
  zG : Apart (Z m) 48 base size

/-- The postcondition: null with the registry unchanged, or a fresh block of `size` zero bytes aligned to `align`, in
the registry; every byte outside the block, the registry, the window and `memset`'s red zone as it was; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (reg m' .rax = 0 → Same m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun q => InRange base size q ∨ InRange (W m) (stack + 32) q)) ∧
  (reg m' .rax ≠ 0 → Fresh m.dmem m'.dmem (reg m' .rax) (sizeOf m) ∧ (reg m' .rax).toNat % alignOf m = 0 ∧
    (∀ i < sizeOf m, m'.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = some 0) ∧
    Adds m.dmem m'.dmem (reg m' .rax) (sizeOf m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (reg m' .rax) (sizeOf m) q ∨ InRange base size q ∨
      InRange (W m) (stack + 32) q ∨ InRange (Z m) 40 q)) ∧
  Saved m m'

omit [XHostV] [AllocModel] in
theorem z_eq (m : MachineData) : R m - BitVec.ofNat 64 40 = Z m := by
  unfold R Z
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

/-- The walk's environment: the frame, region 0. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(R m, 40)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec

/-- **The `calloc` path**: a tail jump after the pops. -/
theorem calloc_path {k : Nat} (hmc : Spec (Labels.label "calloc") CallocPre CallocPost) {m : MachineData}
    (hpre : Pre m) {d1 : MachineData} (hmo : Match (EA k m) wA.S1 d1) (hal17 : alignOf m < 17) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
      ⟨d1, Labels.label "calloc"⟩ := by
  have hp := hpre.ra
  obtain ⟨hW, hR⟩ := nat_W hp
  have hsp := hp.sp
  have w0 := hp.wNw
  unfold NoWrap at w0
  have hRm : Mapped m.dmem (R m) 40 := by rw [r_eq]; exact hp.wMap.shift (by omega)
  have hRn : NoWrap (R m) 40 := by rw [r_eq]; exact hp.wNw.shift (by omega) (by omega)
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split wA_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hdi1 hsi1 hsp1 hbx1 h141 hk41 hww1 hr1
  have hf1 : SameOutside m.dmem d1.dmem (InRange (R m + BitVec.ofNat 64 8) 24) :=
    hmo.sameOutside_range hwf hww1 (r := 0) (sz := 40) (lo := 8) (hi := 32) rfl (hRn.mono (by decide)) (by decide)
  have hfW : SameOutside m.dmem d1.dmem (fun q => InRange (W m) (stack + 40) q) := hf1.mono fun q h => by
    rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact h.widen (by omega) hp.wNw (by decide)
  have hk1 : Kept m.dmem d1.dmem := hmo.kept hwf
  have hsp1' : rspOf d1 = rspOf m := (hmo.regs .rsp _ hsp1).trans ((eval_ptr rfl 32).trans (r32 m))
  have hdi1' : reg d1 .rdi = reg m .rdi := hmo.regs .rdi _ hdi1
  have hsi1' : reg d1 .rsi = BitVec.ofNat 64 1 := hmo.regs .rsi _ hsi1
  have hwin : win d1 = W m + BitVec.ofNat 64 32 := by
    rw [show win d1 = win m by unfold win; rw [hsp1'], win_eq]
  have hlive1 := live_of hp hfW
  have hpreC : CallocPre d1 := by
    refine ⟨?_, ?_, ?_, ?_, hmo.df.trans hp.df⟩
    · rw [hsp1']; omega
    · rw [hwin]; exact (hp.wMap.shift (by omega)).of_kept hk1
    · rw [hwin]; exact hp.wNw.shift (by omega) (by omega)
    · rw [hwin]
      have g := hp.wG
      unfold Apart at g ⊢
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hnot : ∀ i < 8, ¬InRange (R m + BitVec.ofNat 64 8) 24 (rspOf m + BitVec.ofNat 64 i) := by
    intro i hi h
    rw [← r32 m, BitVec.add_assoc, ← BitVec.ofNat_add,
      inRange_iff (hRn.shift (o := 8) (n' := 24) (by decide) (by decide)), toNat_add_ofNat (R m) 8 (by omega),
      toNat_add_ofNat (R m) (32 + i) (by omega)] at h
    omega
  have hret : retOf d1 = retOf m := by
    unfold retOf
    rw [hsp1', loadInt_congr fun i hi => hf1 _ (hnot i hi)]
  have hfr : ∀ q, InRange (win d1) stack q → InRange (W m) (stack + 32) q := fun q h => by
    rw [hwin] at h; exact wide hp h
  have hsz : (reg d1 .rdi).toNat * (reg d1 .rsi).toNat = sizeOf m := by
    rw [hdi1', hsi1']; simp [sizeOf]
  refine Eventually.bind (hmc d1 hpreC) fun st2 ⟨hpc2, hsp2, hnull, hok2, hsv2⟩ => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc2, hret]
  · rw [hsp2, hsp1']
  · intro h0
    obtain ⟨hsame, hfr2⟩ := hnull h0
    refine ⟨fun q => by rw [hsame q, hlive1 q], (hf1.trans hfr2).mono fun q h => ?_⟩
    rcases h with h | h | h | h
    · rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact .inr (h.widen (by omega) (hp.wNw.mono (by omega)) (by decide))
    · exact h.elim
    · exact .inl h
    · exact .inr (hfr q h)
  · intro h0
    obtain ⟨_, hF, hz, h16, hadd, hfr2⟩ := hok2 h0
    rw [hsz] at hF hz hadd hfr2
    refine ⟨⟨hF.1, fun i hi => none_of hp hfW hk1 (hF.2.1 i hi), hF.2.2⟩, ?_, hz,
      ⟨hadd.1, fun q hq => (hadd.2 q hq).trans (hlive1 q),
          (hlive1 _).symm.trans hadd.3⟩, (hf1.trans hfr2).mono fun q h => ?_⟩
    · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (pow2_dvd (j := 4) hp.al2 (by omega))
        (Nat.dvd_of_mod_eq_zero h16))
    · rcases h with h | h | h | h
      · rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at h
        exact .inr (.inr (.inl (h.widen (by omega) (hp.wNw.mono (by omega)) (by decide))))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (hfr q h)))
  · refine ⟨fun r hr => ?_, hk1.trans hsv2.2.1, hsv2.2.2.trans hmo.df⟩
    rw [hsv2.1 r hr]
    rcases cs_cases r hr with rfl | rfl | hmem
    · exact hmo.regs .rbx _ hbx1
    · exact hmo.regs .r14 _ h141
    · exact hmo.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk41 r hmem))

omit [XHostV] [AllocModel] in
theorem zero_of_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0 := by
  intro i hi
  have e := congrArg (fun l => l[i]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_replicate, hi,
    ↓reduceIte, Option.some.injEq] at e
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
  rw [hb] at e ⊢
  simp only [Option.getD_some] at e
  rw [e]

/-- After `posix_memalign`, its effect stated over the entry machine. -/
structure AtB (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 27)
  rsp : rspOf st.data = R m + BitVec.ofNat 64 8
  r14 : reg st.data .r14 = R m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rdi
  cs : ∀ r ∈ kept4, reg st.data r = reg m r
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  w16 : word st.data.dmem (R m + BitVec.ofNat 64 16) = reg m .rbx
  w24 : word st.data.dmem (R m + BitVec.ofNat 64 24) = reg m .r14
  w32 : word st.data.dmem (R m + BitVec.ofNat 64 32) = word m.dmem (rspOf m)
  ok : (reg st.data .rax).toNat % 2 ^ 32 = 0 → word st.data.dmem (R m + BitVec.ofNat 64 8) ≠ 0 ∧
    Fresh m.dmem st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 8)) (sizeOf m) ∧
    (word st.data.dmem (R m + BitVec.ofNat 64 8)).toNat % alignOf m = 0 ∧
    Adds m.dmem st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 8)) (sizeOf m) ∧
    SameOutside m.dmem st.data.dmem (fun q => InRange (word st.data.dmem (R m + BitVec.ofNat 64 8)) (sizeOf m) q ∨
      InRange base size q ∨ InRange (W m) (stack + 32) q)
  fail : (reg st.data .rax).toNat % 2 ^ 32 ≠ 0 → Same m.dmem st.data.dmem ∧
    SameOutside m.dmem st.data.dmem (fun q => InRange base size q ∨ InRange (W m) (stack + 32) q)

/-- **To `posix_memalign` and back.** -/
theorem toB {k : Nat} (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre PosixMemalignPost)
    {m : MachineData} (hpre : Pre m) (st1 : MachineState) (hm1' : Match (EA k m) wA.S0 st1.data)
    (hpc1 : Stop.Ok (EA k m) k st1 (.call "posix_memalign" 27)) :
    Eventually (stepX) (AtB k m) st1 := by
  have hp := hpre.ra
  obtain ⟨hW, hR⟩ := nat_W hp
  have hsp := hp.sp
  have w0 := hp.wNw
  unfold NoWrap at w0
  have hRm : Mapped m.dmem (R m) 40 := by rw [r_eq]; exact hp.wMap.shift (by omega)
  have hRn : NoWrap (R m) 40 := by rw [r_eq]; exact hp.wNw.shift (by omega) (by omega)
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have rW32 : ∀ q, InRange (R m) 32 q → InRange (W m) (stack + 32) q := fun q h => by
    rw [r_eq] at h; exact h.widen (by omega) (hp.wNw.mono (by omega)) (by decide)
  ok_split wA_ok with hdi0 hdx0 hsi0 hsp0 hbx0 h140 hk40 hw8 hw16 hw24 hww0 hr0 b0 b1 b2 b3 b4 b5 b6 b7
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R m) 32) := by
    have h := hm1'.sameOutside_range hwf hww0 (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hRn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hfW : SameOutside m.dmem st1.data.dmem (fun q => InRange (W m) (stack + 40) q) :=
    hf1.mono fun q h => by rw [r_eq] at h; exact h.widen (by omega) hp.wNw (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hm1'.kept hwf
  have hsp1' : rspOf st1.data = R m := (hm1'.regs .rsp _ hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdi1' : reg st1.data .rdi = R m + BitVec.ofNat 64 8 := (hm1'.regs .rdi _ hdi0).trans (eval_ptr rfl 8)
  have hdx1' : reg st1.data .rdx = reg m .rdi := hm1'.regs .rdx _ hdx0
  have hsi1' : (reg st1.data .rsi).toNat = if alignOf m < 9 then 8 else alignOf m := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm1'.regs .rsi _ hsi0]
    show (if (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.lit 9))).eval (EA k m) then reg m .rsi
      else BitVec.ofNat 64 8).toNat = _
    have e : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.lit 9))).eval (EA k m) = !decide (alignOf m < 9) := by
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
      rfl
    rw [e]
    unfold alignOf
    by_cases h : (reg m .rsi).toNat < 9 <;> simp [h]
  have hwin1 : win st1.data = W m := by unfold win; rw [hsp1', w_of_r]
  have hpreP : PosixMemalignPre st1.data := by
    refine ⟨⟨?_, ?_, ?_, ?_, hm1'.df.trans hp.df⟩, ?_, ?_, ?_, ?_⟩
    · rw [hsp1']; omega
    · rw [hwin1]; exact (hp.wMap.mono (by omega)).of_kept hk1
    · rw [hwin1]; exact hp.wNw.mono (by omega)
    · rw [hwin1]; exact hp.wG.mono (by omega) (Nat.le_refl _)
    · rw [hdi1']; exact (hRm.shift (by omega)).of_kept hk1
    · rw [hdi1']; exact hRn.shift (by omega) (by decide)
    · rw [hdi1', hwin1]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hdi1', r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      have g := hp.wG
      unfold Apart at g ⊢
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  refine call_leaf hpc1 hpm hpreP fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hok0, hfail, hsv2⟩ := hQ
  rw [hdi1'] at hok0
  have hlive1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_of hp hfW
  have hw1 : ∀ o, o + 8 ≤ 40 →
      word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval (EA k m) :=
    fun o ho => hm1'.word hwf (r := 0) (sz := 40) (by rw [hr0]; rfl) rfl ho
  -- The pushes and the return address survive the call.
  have hst : ∀ o, 16 ≤ o → o + 8 ≤ 40 → ∀ r : BitVec 64 → Prop,
      SameOutside st1.data.dmem st2.data.dmem
        (fun q => r q ∨ InRange base size q ∨ InRange (win st1.data) stack q) →
      (∀ i < 8, ¬r (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) →
      word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o) := by
    intro o h1 h2 r hfr hr
    refine hfr.word fun i hi => ?_
    have b0' := base_nw (self := ‹AllocModel›)
    rintro (h | h | h)
    · exact hr i hi h
    · rw [r_eq, BitVec.add_assoc (W m), ← BitVec.ofNat_add] at h
      exact (hp.wG.symm.notIn b0' hp.wNw (Nat.le_refl _) (by omega) hi) h
    · rw [hwin1, r_eq, BitVec.add_assoc (W m), ← BitVec.ofNat_add, inRange_iff (hp.wNw.mono (by omega)),
        toNat_add_ofNat (W m + BitVec.ofNat 64 (stack + o)) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat (W m) (stack + o) (by omega)] at h
      omega
  have hret1 : word st1.data.dmem (R m + BitVec.ofNat 64 32) = word m.dmem (rspOf m) := by
    have hnot : ∀ i < 8, ¬InRange (R m) 32 (R m + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) := by
      intro i hi h
      rw [inRange_iff (hRn.mono (by decide)),
        toNat_add_ofNat (R m + BitVec.ofNat 64 32) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat (R m) 32 (by omega)] at h
      omega
    rw [hf1.word hnot, r32]
  have mb : ∀ o, o < 40 → (st1.data.dmem.get? (R m + BitVec.ofNat 64 o)).isSome := fun o ho =>
    (hRm.of_kept hk1) o ho
  -- Survival of the stack words through either branch of the call.
  have surv : ∀ o, 16 ≤ o → o + 8 ≤ 40 → word st2.data.dmem (R m + BitVec.ofNat 64 o) =
      word st1.data.dmem (R m + BitVec.ofNat 64 o) := by
    intro o h1 h2
    by_cases hr : (reg st2.data .rax).toNat % 2 ^ 32 = 0
    · obtain ⟨_, hF, _, _, hfr⟩ := hok0 hr
      refine hst o h1 h2 _ hfr fun i hi h => ?_
      rcases h with h | h
      · rw [inRange_iff (hRn.shift (by omega) (by decide)), toNat_add_ofNat (R m) 8 (by omega),
          toNat_add_ofNat (R m + BitVec.ofNat 64 o) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat (R m) o (by omega)] at h
        omega
      · exact not_fresh hF (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact mb (o + i) (by omega)) h
    · exact hst o h1 h2 (fun _ => False) (hfail hr).2 fun _ _ h => h
  have hbx2 : reg st2.data .rbx = reg m .rdi := (hsv2.1 .rbx rfl).trans (hm1'.regs .rbx _ hbx0)
  refine ⟨hpc2, hsp2.trans (by rw [hsp1']), (hsv2.1 .r14 rfl).trans ((hm1'.regs .r14 _ h140).trans (eval_ptr rfl 8)),
    hbx2, fun r hr => (hsv2.1 r (kept4_cs r hr)).trans (hm1'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk40 r hr))),
    hsv2.2.2.trans (hm1'.df), hk1.trans hsv2.2.1, ?_, ?_, ?_, fun hr => ?_, fun hr => ?_⟩
  · rw [surv 16 (by decide) (by decide), hw1 16 (by decide), hw16]; rfl
  · rw [surv 24 (by decide) (by decide), hw1 24 (by decide), hw24]; rfl
  · rw [surv 32 (by decide) (by decide), hret1]
  · obtain ⟨hp0, hF, hal, hadd, hfr⟩ := hok0 hr
    rw [hdx1'] at hF hadd hfr
    obtain ⟨hpw, h8, hdv⟩ := al8 hp.al2
    refine ⟨hp0, ⟨hF.1, fun i hi => none_of hp hfW hk1 (hF.2.1 i hi), hF.2.2.1, hF.2.2.2⟩, ?_,
      ⟨hadd.1, fun q hq => (hadd.2 q hq).trans (hlive1 q),
          (hlive1 _).symm.trans hadd.3⟩, (hf1.trans hfr).mono fun q h => ?_⟩
    · have := hal (hsi1' ▸ hpw) (hsi1' ▸ h8)
      rw [hsi1'] at this
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdv (Nat.dvd_of_mod_eq_zero this))
    · rcases h with h | ((h | h) | h | h)
      · exact .inr (.inr (rW32 q h))
      · exact .inr (.inr (rW32 q ((h.widen (by omega) (hRn.mono (by decide)) (by decide)))))
      · exact .inl h
      · exact .inr (.inl h)
      · rw [hwin1] at h; exact .inr (.inr (h.mono (by omega)))
  · obtain ⟨hsame, hfr⟩ := hfail hr
    refine ⟨fun q => by rw [hsame q, hlive1 q], (hf1.trans hfr).mono fun q h => ?_⟩
    rcases h with h | (h | h | h)
    · exact .inr (rW32 q h)
    · exact h.elim
    · exact .inl h
    · rw [hwin1] at h; exact .inr (h.mono (by omega))

/-- `posix_memalign`'s success test: both flag bytes zero. -/
def okC : SBool := .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.ite (.cmp .eq .W64
  (.bin .and .W64 (.load 0 8 8) (.load 0 8 8)) (.lit 0)) (.lit 1) (.lit 0))) (.bin .merge .W8 (.reg .rax)
  (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)

omit [AllocModel] in
theorem okC_eval (E : Env) : okC.eval E =
    (!(E.load 0 8 8 == 0) && !(!((E.regs .rax).toNat % 2 ^ 32 == 0))) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (E.regs .rcx) (if (SBool.cmp .eq .W64
    (.bin .and .W64 (.load 0 8 8) (.load 0 8 8)) (.lit 0)).eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (E.regs .rax) (if (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax))
    (.lit 0))).eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = _
  rw [orflags]
  congr 2
  · show (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 0 8 8) (E.load 0 8 8)) (BitVec.ofNat 64 0)) = _
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rfl
  · show (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0))) = _
    congr 1
    simp only [CmpOp.apply, BinOp.apply, BitVec.and_self, low, ext, Width.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-- After `posix_memalign`: `memset` and the return, or null. -/
theorem fromB {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) (st2 : MachineState) (hB : AtB k m st2) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
      st2 := by
  have hpr := hpre.ra
  obtain ⟨hW, hR⟩ := nat_W hpr
  have hsp := hpr.sp
  have w0 := hpr.wNw
  have hal := hpre.al
  have hz := hpre.zLo
  unfold NoWrap at w0
  have hRm : Mapped m.dmem (R m) 40 := by rw [r_eq]; exact hpr.wMap.shift (by omega)
  have hRn : NoWrap (R m) 40 := by rw [r_eq]; exact hpr.wNw.shift (by omega) (by omega)
  let EB := Env.ofMachine st2.data [(R m, 40)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec
  have hRm2 : Mapped st2.data.dmem (R m) 40 := hRm.of_kept hB.kept
  have hwf2 : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨hB.rsp.trans (eval_ptr rfl 8).symm, hB.r14.trans (eval_ptr rfl 8).symm, trivial⟩
      trivial trivial trivial
  have hl8 : EB.load 0 8 8 = word st2.data.dmem (R m + BitVec.ofNat 64 8) := load_eq (r := 0) rfl hRm2 (by decide)
  have hlK2 : ∀ o, o + 8 ≤ 40 → (Sym.load 0 o 8).eval EB = word st2.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hRm2 ho
  have hcs4 : ∀ r ∈ kept4, calleeSaved r = true := kept4_cs
  ok_split wB_ok with hdi3 hsi3 hdx3 hsp3 hbx3 h143 hk43 hww3 hr3 hax6 hsp6 hbx6 h146 hk46 hm6
  refine walk_then hp wB hwf2 (by walk_ret) hB.pc hm2 ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => ?_,
    fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_, trivial⟩
  · -- Success: `memset`.
    have hok : okC.eval EB = true := hc3.1
    rw [okC_eval, hl8] at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, Bool.not_not, beq_iff_eq] at hok
    obtain ⟨hp0', hr⟩ := hok
    obtain ⟨hp0, hF, hal2, hadd, hfr⟩ := hB.ok hr
    have hsz := hpre.sz
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (R m) 8) := by
      have h := hm3.sameOutside_range hwf2 hww3 (r := 0) (sz := 40) (lo := 0) (hi := 8) rfl (hRn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
    have hsp3' : rspOf st3.data = R m := (hm3.regs .rsp _ hsp3).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdst : Memset.dst st3.data = word st2.data.dmem (R m + BitVec.ofNat 64 8) :=
      (hm3.regs .rdi _ hdi3).trans hl8
    have hlen : Memset.len st3.data = sizeOf m := by
      show (st3.data.regs.get64 .rdx).toNat = _
      rw [hm3.regs .rdx _ hdx3]
      show (reg st2.data .rbx).toNat = _
      rw [hB.rbx]; rfl
    have hzone : Memset.zone st3.data = Z m := by
      unfold Memset.zone; rw [hsp3', z_eq]
    have hpreM : Memset.Pre st3.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdst, hlen]; exact hF.2.2.1.of_kept hk3
      · rw [hdst, hlen]; exact hF.1
      · rw [hzone]; exact hpre.zMap.of_kept (hB.kept.trans hk3)
      · rw [hzone]; exact hpre.zNw
      · rw [hdst, hlen, hzone]
        exact fresh_apart hF (by unfold sizeOf at hsz ⊢; omega) hpre.zMap (by decide) hpre.zNw
      · rw [hsp3', hR]; omega
      · exact hm3.df.trans (hB.df.trans hpr.df)
    refine call_leaf hpc3 hms hpreM fun st4 hpc4 hsp4 hQ => ?_
    obtain ⟨hbytes, _, hfr4, hsv4⟩ := hQ
    have hbyte : Memset.byte st3.data = 0 := by
      unfold Memset.byte
      rw [show reg st3.data .rsi = BitVec.ofNat 64 0 from hm3.regs .rsi _ hsi3]
      decide
    rw [hdst, hlen, hbyte] at hbytes
    rw [hdst, hlen, hzone] at hfr4
    have hk4 : Kept m.dmem st4.data.dmem := hB.kept.trans (hk3.trans hsv4.2.1)
    have hsp4' : rspOf st4.data = R m + BitVec.ofNat 64 8 := hsp4.trans (by rw [hsp3'])
    let EC := Env.ofMachine st4.data [(R m, 40)] (fun _ => 0) 0
    have hRm4 : Mapped st4.data.dmem (R m) 40 := hRm.of_kept hk4
    have hwf4 : EC.WF := Env.wf_of ⟨⟨hRm4, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm4 : Match EC SC st4.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp4'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    -- The stack words survive `memset` and the call's return address.
    have surv : ∀ o, 16 ≤ o → o + 8 ≤ 40 → word st4.data.dmem (R m + BitVec.ofNat 64 o) =
        word st2.data.dmem (R m + BitVec.ofNat 64 o) := by
      intro o h1 h2
      rw [hfr4.word fun i hi h => ?_, hf3.word fun i hi h => ?_]
      · rw [inRange_iff (hRn.mono (by decide)),
          toNat_add_ofNat (R m + BitVec.ofNat 64 o) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat (R m) o (by omega)] at h
        omega
      · rcases h with h | h
        · exact not_fresh hF (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hRm (o + i) (by omega)) h
        · have hz40 : NoWrap (R m - BitVec.ofNat 64 40) 40 := by
            unfold NoWrap; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          rw [← z_eq, inRange_iff hz40, BitVec.toNat_sub, BitVec.toNat_ofNat,
            toNat_add_ofNat (R m + BitVec.ofNat 64 o) i (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat (R m) o (by omega)] at h
          omega
    have hlK4 : ∀ o, o + 8 ≤ 40 → (Sym.load 0 o 8).eval EC = word st4.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hRm4 ho
    ok_split wC_ok with hax5 hsp5 hbx5 h145 hk45 hm5
    refine walk_then hp wC hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5', _, hpc5⟩ => .done _ ?_, trivial⟩
    have hd5 : st5.data.dmem = st4.data.dmem := Match.dmem_eq hm5' hwf4 hm5
    have hax : reg st5.data .rax = word st2.data.dmem (R m + BitVec.ofNat 64 8) := by
      rw [show reg st5.data .rax = _ from hm5'.regs .rax _ hax5]
      show reg st4.data .r14 = _
      exact (hsv4.1 .r14 rfl).trans ((hm3.regs .r14 _ h143).trans hl8)
    -- The registry is untouched after `posix_memalign`.
    have hlive : ∀ q, live st5.data.dmem q = live st2.data.dmem q := by
      intro q
      have b0' := base_nw (self := ‹AllocModel›)
      rw [hd5, live_congr fun i hi => ?_]
      rw [hfr4 _ fun h => ?_, hf3 _ fun h => ?_]
      · rw [r_eq] at h
        have h' := h.widen (by omega) hpr.wNw (by decide)
        have hn := hpr.wG.notIn hpr.wNw b0' (n := stack + 40) (o := i) (w := 1) (j := 0) (Nat.le_refl _) (by omega)
          (by decide)
        rw [BitVec.add_zero] at hn
        exact hn h'
      · rcases h with h | h
        · have hn := hF.2.2.2.notIn hF.1 b0' (n := sizeOf m) (o := i) (w := 1) (j := 0) (Nat.le_refl _) (by omega)
            (by decide)
          rw [BitVec.add_zero] at hn
          exact hn h
        · have hn := hpre.zG.notIn hpre.zNw b0' (n := 40) (o := i) (w := 1) (j := 0) (by decide) (by omega)
            (by decide)
          rw [BitVec.add_zero] at hn
          exact hn h
    have hpc5' : st5.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval EC) := hpc5
    have hkA : Kept st2.data.dmem st4.data.dmem := hk3.trans hsv4.2.1
    refine ⟨by rw [hpc5', hlK4 32 (by decide), surv 32 (by decide) (by decide), hB.w32]; rfl, ?_,
      ⟨fun h => absurd (hax.symm.trans h) hp0, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · rw [show rspOf st5.data = _ from hm5'.regs .rsp _ hsp5]
      refine (eval_ptr (env := EC) (r := 0) (sz := 40) rfl 40).trans ?_
      rw [← r32 m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hax, hd5]; exact ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hkA, hF.2.2.2⟩
    · rw [hax]; exact hal2
    · rw [hax, hd5]; exact zero_of_bytesOf hbytes (hF.2.2.1.of_kept hkA)
    · rw [hax]; exact ⟨(hlive _).trans hadd.1, fun q hq => (hlive q).trans (hadd.2 q hq), hadd.3⟩
    · rw [hax, hd5]
      refine ((hfr.trans hf3).trans hfr4).mono fun q h => ?_
      rcases h with ((h | h | h) | h) | (h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · rw [r_eq] at h
        exact .inr (.inr (.inl (h.widen (by omega) (hpr.wNw.mono (by omega)) (by decide))))
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · refine ⟨fun r hr => ?_, hd5 ▸ hk4, hm5'.df.trans (hsv4.2.2.trans (hm3.df.trans hB.df))⟩
      rcases cs_cases r hr with rfl | rfl | hmem
      · rw [hm5'.regs .rbx _ hbx5, hlK4 16 (by decide), surv 16 (by decide) (by decide), hB.w16]
      · rw [hm5'.regs .r14 _ h145, hlK4 24 (by decide), surv 24 (by decide) (by decide), hB.w24]
      · exact (hm5'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk45 r hmem))).trans ((hsv4.1 r (hcs4 r hmem)).trans
          ((hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk43 r hmem))).trans (hB.cs r hmem)))
  · -- Failure: null.
    have hno : okC.eval EB = false := hc3.1
    rw [okC_eval, hl8] at hno
    have hr : (reg st2.data .rax).toNat % 2 ^ 32 ≠ 0 := by
      intro hr0
      have h1 := (hB.ok hr0).1
      have h2 : (reg st2.data .rax).toNat % 2 ^ 32 = 0 := hr0
      simp only [show (EB.regs .rax) = reg st2.data .rax from rfl, h2, beq_self_eq_true, Bool.not_true,
        Bool.not_false, Bool.and_true, Bool.not_eq_false', beq_iff_eq] at hno
      exact h1 hno
    obtain ⟨hsame, hfr⟩ := hB.fail hr
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 hm6
    have hpc3' : st3.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval EB) := hpc3
    have hax0 : reg st3.data .rax = 0 := (hm3.regs .rax _ hax6).trans rfl
    refine ⟨by rw [hpc3', hlK2 32 (by decide), hB.w32]; rfl, ?_,
      ⟨fun _ => ⟨fun q => by rw [hd3]; exact hsame q, hd3 ▸ hfr⟩, fun h => absurd hax0 h, ?_⟩⟩
    · rw [show rspOf st3.data = _ from hm3.regs .rsp _ hsp6]
      refine (eval_ptr (env := EB) (r := 0) (sz := 40) rfl 40).trans ?_
      rw [← r32 m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · refine ⟨fun r hr' => ?_, hd3 ▸ hB.kept, hm3.df.trans hB.df⟩
      rcases cs_cases r hr' with rfl | rfl | hmem
      · rw [hm3.regs .rbx _ hbx6, hlK2 16 (by decide), hB.w16]
      · rw [hm3.regs .r14 _ h146, hlK2 24 (by decide), hB.w24]
      · exact (hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk46 r hmem))).trans (hB.cs r hmem)

/-- **The contract**: placed anywhere, `__rust_alloc_zeroed` returns null or a fresh zeroed block aligned to `align`. -/
theorem spec {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "calloc") CallocPre CallocPost)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre PosixMemalignPost)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hpr := hpre.ra
  obtain ⟨hW, hR⟩ := nat_W hpr
  have hsp := hpr.sp
  have w0 := hpr.wNw
  unfold NoWrap at w0
  have hRm : Mapped m.dmem (R m) 40 := by rw [r_eq]; exact hpr.wMap.shift (by omega)
  have hRn : NoWrap (R m) 40 := by rw [r_eq]; exact hpr.wNw.shift (by omega) (by omega)
  have hwf : (EA k m).WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (EA k m) SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (r32 m)).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ =>
    Eventually.bind (toB hpm hpre st1 hm1 hpc1) fun st2 hB => fromB hp hms hpre st2 hB,
    fun ⟨d1, pc1⟩ ⟨hmo, hco, hpco⟩ => ?_, trivial⟩
  have hal17 : alignOf m < 17 := by
    have h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (reg m .rax)
        (if (SBool.cmp .ult .W64 (.reg .rsi) (.lit 17)).eval (EA k m) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BinOp.apply .merge .W8 (reg m .rcx) (if ((SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdi)).or
          (SBool.cmp .eq .W64 (.reg .rsi) (.reg .rdi))).eval (EA k m) then BitVec.ofNat 64 1
          else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = false := hco.1
    rw [flags] at h
    simp only [Bool.not_eq_false', Bool.and_eq_true] at h
    have h1 := h.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h1
    exact h1
  simp only [Stop.Ok] at hpco
  subst hpco
  exact calloc_path hmc hpre hmo hal17

end

end

end X86.Pilot.AllocZeroed
