module

public import ProverAsm.Bus.X64.LayoutTables.Term.Call

/-!
# A function that allocates block after block

The cuts of a function that calls `malloc` several times and keeps every block: at each cut the blocks
it allocated so far, `bs` (base ghost and bytes, newest first), are its regions from `N` on
(`BlkRegs`) and the runtime's newest live blocks, each handed out during the call (`Allocd`); the
regions `xs` only its callees write are as at the entry; the ghosts `fix` keep the values a leaf gave them
(a word it read). After a `malloc` its result is null with the blocks as they were, or one more block
(`AllocdPost`).

The steps: a leaf to a cut (`allocd_next`), a call of `malloc` (`malloc_call_of_rt`), and the null test after it
(`post_blk`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Term

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The blocks `bs` (base ghost, bytes) as the runtime's live blocks. -/
def blkLive (bs : List (Nat × Nat)) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  bs.map fun b => (g b.1, b.2)

/-- The memory of the regions `xs` is as at the entry. -/
def KeptXs (xs : List (BitVec 64 × Nat)) (m0 d : MachineData) : Prop :=
  ∀ a, InRegions xs a → d.dmem.get? a = m0.dmem.get? a

/-- The cut's regions from `N` on are the blocks `bs`, oldest first, all born. -/
def BlkRegs (N : Nat) (bs : List (Nat × Nat)) (c : Cut2) : Bool :=
  c.rs.drop N == bs.reverse && (List.range (c.rs.length - N)).all fun i => c.born.contains (N + i)

/-- The ghosts `js` are kept across an edge that sets `σ` and the results `ex`. -/
def GhostsKept (σ : List (Nat × Sym)) (ex : List Nat) (js : List Nat) : Bool :=
  js.all fun j => !ex.contains j && (σ.lookup j).isNone

section
variable [Kraken.Labels]

/-- **The blocks the function allocated**: the direction flag clear, `xs` as at the entry, the ghosts `fix`
at their values, and the runtime at some `σ`, its live blocks `bs` then the entry's, each handed out during
the call, nonzero, 8-byte aligned. -/
def Allocd (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List (BitVec 64 × Nat))
    (bs : List (Nat × Nat)) (fix : List (Nat × BitVec 64)) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ KeptXs xs m0 d ∧ (∀ p ∈ fix, g p.1 = p.2) ∧ ∃ σ, RtOk rt σ0 m0 σ d ∧
    σ.live = blkLive bs g ++ σ0.live ∧
    ∀ b ∈ bs, g b.1 ≠ 0 ∧ (g b.1).toNat % 8 = 0 ∧ NewBlk σ0 m0 σ d (g b.1) b.2

/-- **After a `malloc` of `n` bytes**, its result ghost `j`: as `Allocd`, and RAX null with the live blocks as
they were, or one more block. -/
def AllocdPost (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs : List (BitVec 64 × Nat))
    (bs : List (Nat × Nat)) (fix : List (Nat × BitVec 64)) (j n : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ KeptXs xs m0 d ∧ (∀ p ∈ fix, g p.1 = p.2) ∧ ∃ σ, RtOk rt σ0 m0 σ d ∧
    (∀ b ∈ bs, g b.1 ≠ 0 ∧ (g b.1).toNat % 8 = 0 ∧ NewBlk σ0 m0 σ d (g b.1) b.2) ∧
    ((g j = 0 ∧ σ.live = blkLive bs g ++ σ0.live) ∨
      (g j ≠ 0 ∧ σ.live = (g j, n) :: (blkLive bs g ++ σ0.live) ∧ NewBlk σ0 m0 σ d (g j) n ∧
        (g j).toNat % 8 = 0))

end

theorem blkRegs_get {N : Nat} {bs : List (Nat × Nat)} {c : Cut2} (h : BlkRegs N bs c = true)
    {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n))
    (hr : N ≤ r) : (∃ bk ∈ bs, b = g bk.1 ∧ n = bk.2) ∧ r ∈ c.born := by
  simp only [BlkRegs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨hd, hborn⟩ := h
  rw [Cut.regions_get] at hb
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb
  have hlt : r < c.rs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hx' : (c.rs.drop N)[r - N]? = some x := by rw [List.getElem?_drop, Nat.add_sub_cancel' hr]; exact hx
  rw [hd] at hx'
  simp only [Prod.mk.injEq] at hxe
  refine ⟨⟨x, List.mem_reverse.mp (List.mem_of_getElem? hx'), hxe.1.symm, hxe.2.symm⟩, ?_⟩
  have := hborn (r - N) (by omega)
  rwa [Nat.add_sub_cancel' hr] at this

theorem ghostsKept_gOf [Kraken.Labels] {σ : List (Nat × Sym)} {js : List Nat} (h : GhostsKept σ [] js = true)
    {env : Env} {j : Nat} (hj : j ∈ js) : gOf σ env j = env.vars j := by
  have := List.all_eq_true.mp h j hj
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_nil, Option.isNone_iff_eq_none] at this
  simp only [gOf, sv, this.2, Option.getD_none]
  rfl

theorem ghostsKept_gC [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} {js : List Nat}
    (h : GhostsKept σ [j] js = true) {env : Env} {d : MachineData} {i : Nat} (hi : i ∈ js) :
    gC σ [(.rax, j)] [] env d i = env.vars i := by
  have := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_cons, List.contains_nil, Bool.or_false,
    beq_eq_false_iff_ne, ne_eq, Option.isNone_iff_eq_none] at this
  have hne : j ≠ i := fun h' => this.1 h'.symm
  simp only [gC, List.find?, show (j == i) = false from beq_false_of_ne hne, sv, this.2, Option.getD_none]
  rfl

/-- **The pinned ghosts after a `malloc`**, kept by its edge. -/
theorem fix_gC [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} {fix : List (Nat × BitVec 64)}
    (h : GhostsKept σ [j] (fix.map (·.1)) = true) {env : Env} (hf : ∀ p ∈ fix, env.vars p.1 = p.2) :
    ∀ p ∈ fix, ∀ d : MachineData, gC σ [(.rax, j)] [] env d p.1 = p.2 := fun p hp _ =>
  (ghostsKept_gC h (List.mem_map.mpr ⟨p, hp, rfl⟩)).trans (hf p hp)

theorem blkLive_ghosts {bs : List (Nat × Nat)} {g g' : Nat → BitVec 64} (h : ∀ b ∈ bs, g' b.1 = g b.1) :
    blkLive bs g' = blkLive bs g :=
  List.map_congr_left fun b hb => by rw [h b hb]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {W : List Nat} {xs : List (BitVec 64 × Nat)}
  {σ0 : RtState} {m0 : MachineData} {c B : Cut2} {bs : List (Nat × Nat)} {fix : List (Nat × BitVec 64)}
  {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- A block the call allocated is no byte of `xs` and none of the stack. -/
theorem NewBlk.facts (hC : Ctx F S xs σ0 m0) {σ : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : NewBlk σ0 m0 σ d b n) {i : Nat} (hi : i < n) :
    ¬InRegions xs (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := by
  refine ⟨fun hx => ?_, newBlk_not_stack hC h hi⟩
  obtain ⟨hm, hno, -⟩ := hC.xs _ hx
  rcases (h.2.2 i hi).1 with h' | h'
  · exact hno h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

/-- **The blocks at a cut**: each region from `N` on is a live block the call allocated, below `2^64` bytes,
apart from the GOT slots, none of the runtime's, none of the stack or `xs`. -/
theorem Allocd.blk (hC : Ctx F S xs σ0 m0) (hreg : BlkRegs N bs c = true)
    (hsz : bs.all (fun b => decide (b.2 < 2 ^ 64)) = true) {σ : RtState} {d d' : MachineData}
    (hrt : RtOk rt σ0 m0 σ d) (hl : σ.live = blkLive bs g ++ σ0.live)
    (hnb : ∀ b ∈ bs, NewBlk σ0 m0 σ d' (g b.1) b.2) :
    ∀ r, N ≤ r → ∀ b n, (c.regions g)[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧
        ¬scratchRet m0 S (b + BitVec.ofNat 64 i) ∧ ¬InRegions xs (b + BitVec.ofNat 64 i) := by
  intro r hr b n hb
  obtain ⟨⟨bk, hbk, rfl, rfl⟩, -⟩ := blkRegs_get hreg hb hr
  have hlive : (g bk.1, bk.2) ∈ σ.live := by
    rw [hl]; exact List.mem_append_left _ (List.mem_map.mpr ⟨bk, hbk, rfl⟩)
  refine ⟨by simpa using List.all_eq_true.mp hsz bk hbk, hrt.1.2.2.2.1 _ hlive, fun i hi =>
    ⟨((hnb bk hbk).2.2 i hi).2, (NewBlk.facts hC (hnb bk hbk) hi).2, (NewBlk.facts hC (hnb bk hbk) hi).1⟩⟩

omit [Host] in
/-- `xs` across writes outside it. -/
theorem KeptXs.frame {d d' : MachineData} (h : KeptXs xs m0 d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ a, R a → ¬InRegions xs a) : KeptXs xs m0 d' :=
  fun a ha => (hs a fun hr => hR a hr ha).trans (h a ha)

/-- A leaf's ranges miss `xs`. -/
theorem lim_not_xs (hC : Ctx F S xs σ0 m0) (hstd : StdCut F N W xs σ0 S m0 c g)
    {lim : List (Nat × Nat × Nat)} (hl : WriteOk N W c lim = true) {d : MachineData}
    (hblk : ∀ r, N ≤ r → ∀ b n, (c.regions g)[r]? = some (b, n) → ∀ i < n,
      ¬InRegions xs (b + BitVec.ofNat 64 i)) :
    ∀ a, InLim (c.envAt k g d) lim a → ¬InRegions xs a := by
  intro a ⟨q, hq, b, sz, hb, h1, h2⟩
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem,
    decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  have hnz : 0 < sz := by omega
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  rcases Nat.lt_or_ge q.1 N with hN | hN
  · have hnw : NoWrap b sz := by
      rcases hstd.cases (k := k) (d := d) hN hb with ⟨-, rfl, rfl⟩ | ⟨-, -, hnw, -⟩
      · unfold NoWrap; rw [rsp_sub (by omega)]; omega
      · exact hnw
    unfold NoWrap at hnw
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hstd.cases (k := k) (d := d) hN hb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
    · exact fun hx => (hC.xs _ hx).2.2 (frame_stack hC (frame_in hC hi).1 (frame_in hC hi).2)
    · exact (hmine i hi).2.2.2
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hblk q.1 hN b sz hb' i hi

/-- **A leaf to a cut** keeps the blocks: `B`'s ghosts of `bs` and `fix` as `A`'s. -/
theorem allocd_next (hC : Ctx F S xs σ0 m0)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c (Allocd rt σ0 m0 xs bs fix) g st rel)
    (hstd : StdCut F N W xs σ0 S m0 c g) (hreg : BlkRegs N bs c = true)
    (hsz : bs.all (fun b => decide (b.2 < 2 ^ 64)) = true)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs c B p Sy lim = true) (hp : B.rs.length ≤ p)
    (hw : writesWithin Sy lim = true) (hl : WriteOk N W c lim = true)
    (hal : B.aliases = [])
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σs (c.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : (c.dirty ++ lim).all (covered σs [] c B) = true)
    (hg : GhostsKept σs [] (bs.map (·.1) ++ fix.map (·.1)) = true) :
    At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) B (Allocd rt σ0 m0 xs bs fix) (gOf σs (c.envAt k g st.data))
      st' rel := by
  obtain ⟨hdf, hkx, hfx, σ, hrt, hl0, hnb⟩ := hA.p
  have hb := Allocd.blk hC hreg hsz hrt hl0 fun b hb => (hnb b hb).2.2
  have hgk : ∀ b ∈ bs, gOf σs (c.envAt k g st.data) b.1 = g b.1 := fun b hb =>
    ghostsKept_gOf hg (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine hA.next hm hpc hok (fresh2_none hp) (by rw [hal]; exact fun q hq => by cases hq) hbd
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr) ?_
  refine ⟨(df_leaf hm).trans hdf,
    hkx.frame (hm.sameOutside_within hA.wf hw)
        (lim_not_xs hC hstd hl fun r hr b n hb' i hi => (hb r hr b n hb').2.2 i hi |>.2.2),
    fun p hp => (ghostsKept_gOf hg (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))).trans (hfx p hp),
    σ, rtOk_leaf hC hA hstd hm hw hl hrt fun r hr b n hb' => ⟨(hb r hr b n hb').1, (hb r hr b n hb').2.1,
      fun i hi => ((hb r hr b n hb').2.2 i hi).1⟩, by rw [blkLive_ghosts hgk, hl0], fun b hbs => ?_⟩
  rw [hgk b hbs]
  exact ⟨(hnb b hbs).1, (hnb b hbs).2.1, (hnb b hbs).2.2.kept hk⟩

omit [Host] in
/-- **What a function that may release `Rel` keeps of the entry's data memory, outside the runtime's**: the
bytes of `Rel` off the runtime's memory lie in blocks live at the entry (`hRl`), and those stay live (`hsub`),
so they are still data memory (`LiveApart`). -/
theorem keptRel_of_rel {Rel : BitVec 64 → Prop} {σ σ' : RtState} {m0 d : MachineData}
    (hk : KeptRel (rtRel Rel) m0.dmem d.dmem)
    (hRl : ∀ a, Rel a → σ.own a ∨ ∃ x ∈ σ.live, InRange x.1 x.2 a)
    (hsub : ∀ x ∈ σ.live, x ∈ σ'.live) (hla : LiveApart σ' d.dmem) :
    KeptRel (rtRel σ.own) m0.dmem d.dmem :=
  hk.shrink_rt fun a ha => (hRl a ha).imp id fun ⟨x, hx, hr⟩ _ => (hla.2.2 x (hsub x hx)).1.isSome_of_inRange hr

/-- **A call of `malloc` from a leaf**, in a function that states what it keeps with `rtRel Rel`: `Rel` holds the
runtime's memory
at the entry (`hRl0`), lies in the outer memory (`hR`) and, off the runtime's memory, in blocks live at the
entry (`hRl`).

**A call of `malloc` from a leaf** of a cut with the blocks `bs`, of `n` bytes (the leaf's RDI): at the cut `B`
it returns to, RAX (ghost `j`) null or one more block of `n` bytes. -/
theorem malloc_call_of_rt {Rel : BitVec 64 → Prop} (hRl0 : ∀ a, σ0.own a → Rel a)
    (hR : ∀ a, Rel a → Out F xs σ0 S m0 a ∨ Unm m0 a)
    (hRl : ∀ a, Rel a → σ0.own a ∨ ∃ x ∈ σ0.live, InRange x.1 x.2 a)
    (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) (hmal : MallocSpec rt Sr)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c (Allocd rt σ0 m0 xs bs fix) g st (rtRel Rel))
    (hstd : StdCut F N W xs σ0 S m0 c g) (hreg : BlkRegs N bs c = true)
    (hsz : bs.all (fun b => decide (b.2 < 2 ^ 64)) = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call "malloc" i)) (hi : B.i = i)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) {n : Nat} (hdi : (reg st1.data .rdi).toNat = n)
    {σs : List (Nat × Sym)} {j p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] c B p Sy lim [] [] = true) (hp : B.rs.length ≤ p)
    (hw : writesWithin Sy lim = true) (hl : WriteOk N W c lim = true) (hal : B.aliases = [])
    (hbd : B.bounds = []) (hcov : (c.dirty ++ lim).all (covered σs (exOf [(.rax, j)] []) c B) = true)
    (hg : GhostsKept σs [j] (bs.map (·.1)) = true) {fix' : List (Nat × BitVec 64)}
    (hfx : ∀ p ∈ fix', ∀ d : MachineData, gC σs [(.rax, j)] [] (c.envAt k g st.data) d p.1 = p.2)
    (h8 : 8 ≤ n) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) B
      (AllocdPost rt σ0 m0 xs bs fix' j n) (gC σs [(.rax, j)] [] (c.envAt k g st.data) st2.data) st2
      (rtRel Rel)) st1 := by
  obtain ⟨hdf, hkx, -, σ1, hrt, hl0, hnb⟩ := hA.p
  have hb := Allocd.blk hC hreg hsz hrt hl0 fun b hb => (hnb b hb).2.2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
    rtOk_leaf hC hA hstd hm hw hl hrt fun r hr b n hb' => ⟨(hb r hr b n hb').1, (hb r hr b n hb').2.1,
      fun i hi => ((hb r hr b n hb').2.2 i hi).1⟩
  have hk0 : KeptRel (rtRel Rel) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hk0s : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem :=
    keptRel_of_rel hk0 hRl (fun x hx => by rw [hl0]; exact List.mem_append_right _ hx) hrt1.1.2.1
  have hkx1 : KeptXs xs m0 st1.data :=
    hkx.frame (hm.sameOutside_within hA.wf hw) (lim_not_xs hC hstd hl fun r hr b n hb' i hi =>
      ((hb r hr b n hb').2.2 i hi).2.2)
  have hPc := callee_rtPre_rt hC hSr hrsp hk0s hrt1
  refine At2.call hA hm hpc (hmal σ1) ⟨hPc, by rw [hdi]; omega, (df_leaf hm).trans hdf⟩ hi hok
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone) ?_
  intro st2 ⟨⟨σ2, hal2⟩, hdf2⟩
  have hpost := hal2.1
  have heff : CallEff (c.envAt k g st.data) (Out F xs σ0 S m0) m0 B
      (gC σs [(.rax, j)] [] (c.envAt k g st.data) st2.data) p [] (fun a => σ1.own a ∨ scratch st1.data Sr a ∨
        False ∨ (st1.data.dmem.get? a).isNone) st1.data st2.data (rtRel Rel) :=
    CallEff.of_rt hpost hk0 (fun a h => (hrt1.2 a h).imp_left (hRl0 a)) hR
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi h => by
        rcases h with h | h | h
        · rcases Nat.lt_or_ge r N with h5 | h5
          · exact reg0_not_own hC hstd hrt1 h5 hr hi h
          · exact ((hb r h5 b n hr).2.2 i hi).1 h
        · exact scratch_miss hC hSr hstd hrsp (fun r h5 b n hr i hi => ((hb r h5 b n hr).2.2 i hi).2.1) hr hi h
        · exact h
  have hrt2 : RtOk rt σ0 m0 σ2 st2.data := RtOk.of_post_rt hk0s hpost hal2.2.2 hrt1
  have hown2 : ∀ a, σ2.own a → σ1.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
    rcases hpost.owns a h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have hgk : ∀ b ∈ bs, gC σs [(.rax, j)] [] (c.envAt k g st.data) st2.data b.1 = g b.1 :=
    fun b hbs => ghostsKept_gC hg (List.mem_map.mpr ⟨b, hbs, rfl⟩)
  have hkx2 : KeptXs xs m0 st2.data := hkx1.frame hpost.frame fun a h hx => by
    obtain ⟨hm0, hno, hns⟩ := hC.xs a hx
    rcases h with h | h | h | h
    · rcases hrt1.2 a h with h' | h'
      · exact hno h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm0; cases hm0
    · exact hns (callee_out hC hSr hrsp h).2.2
    · exact h
    · have h' := Option.isNone_iff_eq_none.mp h
      rw [hkx1 a hx] at h'
      rw [h'] at hm0
      cases hm0
  refine ⟨heff, (fun c hc => by cases hc), fresh2_none hp, (by rw [hal]; exact fun q hq => by cases hq),
    (by rw [hbd]; exact fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, j)] []) (gC_gok _ _ _ _ _) (by
      rw [List.append_nil] at h ⊢; exact hcov) h)) (fun h => .inr (.inl h)),
    hdf2, hkx2, fun p hp => hfx p hp st2.data, σ2, hrt2, fun b hbs => ?_, ?_⟩
  · rw [hgk b hbs]
    have hnbk := (hnb b hbs).2.2.kept hk1
    exact ⟨(hnb b hbs).1, (hnb b hbs).2.1, hnbk.step_rt hpost.keep hown2 fun i hi => (hnbk.2.2 i hi).2⟩
  · have hj : gC σs [(.rax, j)] [] (c.envAt k g st.data) st2.data j = reg st2.data .rax := by
      simp only [gC, List.find?, beq_self_eq_true]
    rw [hj, blkLive_ghosts hgk]
    rcases hal2.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
    · exact .inl ⟨h0, by rw [hl2, hl0]⟩
    · rw [hdi] at hl2 hH hal8
      exact .inr ⟨h0, by rw [hl2, hl0], newBlk_of_handed_rt hk0s hrt1.2 hH, hal8 3 (by decide) (by simpa using h8)⟩

/-- **A `malloc` call from a leaf**, in a function that states what it keeps with `rtRel σ0.own`. -/
theorem malloc_call_rt (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) (hmal : MallocSpec rt Sr)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c (Allocd rt σ0 m0 xs bs fix) g st (rtRel σ0.own))
    (hstd : StdCut F N W xs σ0 S m0 c g) (hreg : BlkRegs N bs c = true)
    (hsz : bs.all (fun b => decide (b.2 < 2 ^ 64)) = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call "malloc" i)) (hi : B.i = i)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) {n : Nat} (hdi : Sy.reg .rdi = some (.lit n))
    {σs : List (Nat × Sym)} {j p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] c B p Sy lim [] [] = true) (hp : B.rs.length ≤ p)
    (hw : writesWithin Sy lim = true) (hl : WriteOk N W c lim = true) (hal : B.aliases = [])
    (hbd : B.bounds = []) (hcov : (c.dirty ++ lim).all (covered σs (exOf [(.rax, j)] []) c B) = true)
    (hg : GhostsKept σs [j] (bs.map (·.1)) = true) {fix' : List (Nat × BitVec 64)}
    (hfx : ∀ p ∈ fix', ∀ d : MachineData, gC σs [(.rax, j)] [] (c.envAt k g st.data) d p.1 = p.2)
    (hn : n < 2 ^ 64) (h8 : 8 ≤ n) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) B
      (AllocdPost rt σ0 m0 xs bs fix' j n) (gC σs [(.rax, j)] [] (c.envAt k g st.data) st2.data) st2
      (rtRel σ0.own)) st1 :=
  malloc_call_of_rt (fun _ h => h) (fun _ h => .inl (.inl h)) (fun _ h => .inl h) hC hSr hmal hA hstd hreg
    hsz hm hpc hi hsp (by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit n) hdi]
      show (BitVec.ofNat 64 n).toNat = n
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]) hok hp hw hl hal hbd hcov hg hfx h8

/-- **After a `malloc`, its result nonzero**: at the cut `B`, whose last region `p` is the new block (base
ghost `j`, `n` bytes, born) and whose others are `c`'s, one more block. -/
theorem post_blk (hC : Ctx F S xs σ0 m0) {j n : Nat}
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c (AllocdPost rt σ0 m0 xs bs fix j n) g st rel)
    (hstd : StdCut F N W xs σ0 S m0 c g) (hreg : BlkRegs N bs c = true)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hnz : g j ≠ 0) (hn0 : 0 < n) {p : Nat}
    (hok : edgeOk2 [] c B p Sy [] = true) (hw : writesWithin Sy [] = true) (hlen : B.rs.length = p + 1)
    (hpB : B.rs[p]? = some (j, n))
    (hborn : p ∈ B.born) (hpre : B.rs.take p = c.rs)
    (hal : B.aliases = [])
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf [] (c.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : (c.dirty ++ []).all (covered [] [] c B) = true) :
    At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) B (Allocd rt σ0 m0 xs ((j, n) :: bs) fix)
      (gOf [] (c.envAt k g st.data)) st' rel := by
  obtain ⟨hdf, hkx, hfx, σ, hrt, hnb, hcase⟩ := hA.p
  obtain ⟨-, hl, hnbj, h8⟩ := hcase.resolve_left fun h => hnz h.1
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
    (hm.sameOutside_within hA.wf hw) a fun ⟨q, hq, _⟩ => by cases hq
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnbj' := hnbj.kept hk
  have hg : gOf [] (c.envAt k g st.data) = g := rfl
  have hreg' : ∀ r2, r2 < p → (B.regions g)[r2]? = (c.regions g)[r2]? := fun r2 hr2 => by
    rw [Cut.regions_get, Cut.regions_get, ← hpre, List.getElem?_take_of_lt hr2]
  refine hA.next (B := B) hm hpc (σ := []) (p := p) (lim := []) hok ?_
    (by rw [hal]; exact fun q hq => by cases hq) hbd
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr)
    ⟨(df_leaf hm).trans hdf, fun a ha => (hsame a).trans (hkx a ha), hfx, σ,
      hrt.frame0 (R := fun _ => False) (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim)
          (fun _ _ _ _ h => h),
      by rw [hg, hl]; rfl, fun b hb => ?_⟩
  · rw [hg]
    refine fresh2_new hlen hborn (b := g j) (n := n) (by rw [Cut.regions_get, hpB]; rfl) hnbj'.1 hnbj'.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
    · have hr2 : r2 < p := by
        have := regions_lt (B := B.toCut) hb2
        omega
      rw [hreg' r2 hr2] at hb2
      rcases Nat.lt_or_ge r2 N with h5 | h5
      · obtain ⟨hn2, he2⟩ := reg0_ok (k := k) (d := st.data) hC hstd h5 hb2
        exact apart_of_new hn0
          (fun i hi => (hnbj'.2.2 i hi).1) hn2 he2
      · obtain ⟨⟨bk, hbk, rfl, rfl⟩, -⟩ := blkRegs_get hreg hb2 h5
        have hd := hrt.1.2.1.2.1
        unfold LiveDisjoint at hd
        rw [hl, List.pairwise_cons] at hd
        exact hd.1 _ (List.mem_append_left _ (List.mem_map.mpr ⟨bk, hbk, rfl⟩))
    · rcases (hnbj'.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)
  · rw [hg]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hnz, h8, hnbj'⟩
    · exact ⟨(hnb b hb).1, (hnb b hb).2.1, (hnb b hb).2.2.kept hk⟩


/-- **A call that may write `xs` and the ranges `clim`** (its gift `G`) from a leaf whose RSP is `F` below the
entry's, its effect on the cut's regions, in a function that states what it keeps with `rtRel Rel` (`Rel` as in
`malloc_call_of_rt`, without
`hRl`). -/
theorem gift_eff_rt {Rel : BitVec 64 → Prop} (hRl0 : ∀ a, σ0.own a → Rel a)
    (hR : ∀ a, Rel a → Out F xs σ0 S m0 a ∨ Unm m0 a)
    (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st (rtRel Rel))
    (hstd : StdCut F N W xs σ0 S m0 c g)
    {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {σ1 σ2 : RtState} (hrt1 : RtOk rt σ0 m0 σ1 d1)
    (hblk : ∀ r, N ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬σ1.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) ∧
        ¬InRegions xs (b + BitVec.ofNat 64 i))
    {G : BitVec 64 → Prop} {clim : List (Nat × Nat × Nat)}
    (hG : ∀ a, G a → InLim (c.envAt k g st.data) clim a ∨ InRegions xs a)
    (hpost : RtPost rt Sr σ1 σ2 G d1 d2) {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (c.envAt k g st.data) (Out F xs σ0 S m0) m0 B g' p clim
      (fun a => σ1.own a ∨ scratch d1 Sr a ∨ InRegions xs a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel Rel) :=
  CallEff.of_rt_mix hpost (hA.kept.trans hk1) (fun a h => (hrt1.2 a h).imp_left (hRl0 a)) hR
    (fun a h => .inl (callee_out hC hSr hrsp h).1) hG (fun a h => .inl (.inr (.inr h)))
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi h => by
      rcases h with h | h | h
      · rcases Nat.lt_or_ge r N with h5 | h5
        · exact reg0_not_own hC hstd hrt1 h5 hr hi h
        · exact (hblk r h5 b n hr i hi).1 h
      · exact scratch_miss hC hSr hstd hrsp (fun r h5 b n hr i hi => (hblk r h5 b n hr i hi).2.1) hr hi h
      · rcases Nat.lt_or_ge r N with h5 | h5
        · rcases hstd.cases h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
          · exact (hC.xs _ h).2.2 (frame_stack hC (frame_in hC hi).1 (frame_in hC hi).2)
          · exact (hmine i hi).2.2.2 h
        · exact (hblk r h5 b n hr i hi).2.2 h

/-- `gift_eff_rt` for a call that gives back the blocks `xs` (`drop_glue`), in a function whose `rtRel Rel` holds
them (`hRx`). -/
theorem gift_eff_free_rt {Rel : BitVec 64 → Prop} (hRl0 : ∀ a, σ0.own a → Rel a)
    (hR : ∀ a, Rel a → Out F xs σ0 S m0 a ∨ Unm m0 a) (hRx : ∀ a, InRegions xs a → Rel a)
    (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st (rtRel Rel))
    (hstd : StdCut F N W xs σ0 S m0 c g)
    {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {σ1 σ2 : RtState} (hrt1 : RtOk rt σ0 m0 σ1 d1)
    (hblk : ∀ r, N ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬σ1.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) ∧
        ¬InRegions xs (b + BitVec.ofNat 64 i))
    (hpost : RtPostFree rt Sr σ1 σ2 (InRegions xs) d1 d2) {g' : Nat → BitVec 64} {p : Nat}
    {clim : List (Nat × Nat × Nat)} :
    CallEff (c.envAt k g st.data) (Out F xs σ0 S m0) m0 B g' p clim
      (fun a => σ1.own a ∨ scratch d1 Sr a ∨ InRegions xs a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel Rel) :=
  CallEff.of_rt_free hpost (hA.kept.trans hk1) (fun a h => (hrt1.2 a h).imp_left (hRl0 a)) hR
    (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => .inl (hRx a h))
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi h => by
      rcases h with h | h | h
      · rcases Nat.lt_or_ge r N with h5 | h5
        · exact reg0_not_own hC hstd hrt1 h5 hr hi h
        · exact (hblk r h5 b n hr i hi).1 h
      · exact scratch_miss hC hSr hstd hrsp (fun r h5 b n hr i hi => (hblk r h5 b n hr i hi).2.1) hr hi h
      · rcases Nat.lt_or_ge r N with h5 | h5
        · rcases hstd.cases h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
          · exact (hC.xs _ h).2.2 (frame_stack hC (frame_in hC hi).1 (frame_in hC hi).2)
          · exact (hmine i hi).2.2.2 h
        · exact (hblk r h5 b n hr i hi).2.2 h

end

end

end ProverAsm.Bus.X64.LayoutTables.Term
