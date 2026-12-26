module

public import ProverAsm.Transcript.X64Tier.Grind.ClaimPoint
public import ProverAsm.Keccak.X64.FirstNonce

/-!
# The grind closure on the pool's machine: its segments

**`seg_run`**: from each point (`AtPt`) but the return, the closure runs to the end of a segment (`Cut`): a point, or an atomic
access to `best` whose step leads to a point. On the way it reads its stack, the job's data and `first_nonce`'s tables (`CR`) and
writes its stack (`CW`), never `best`: the run is one of any step relation that such steps give (`hl`).

The memory at the segment's start is that of a `Call`, whose `b` is what `best` holds there, so the facts of the sequential proof
(`GrindClaim.lean`) on what the closure reads apply.
-/

namespace ProverAsm.Transcript.X64Tier.GrindClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript

@[expose] public section

/-- The entry: the frame, the job's data at RDI. -/
def entS : SState := initRo [1] [72, 16] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)] []

/-- In the loop: the frame, `ctx`, the inner environment, the window, the lane and the bits. -/
def loopS : SState :=
  initRo [1, 2, 3, 4, 5] [72, 16, 24, 8, 8, 1] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)] [] []
    [(.load 1 0 8, 2, 0), (.load 1 8 8, 3, 0), (.load 2 8 8, 4, 0), (.load 2 16 8, 5, 0)]

/-- At a return: each saved register is its word of the frame, and RSP is above the return address. -/
def outMap : List (Reg64 × Sym) :=
  [(.rbx, .load 0 16 8), (.r12, .load 0 24 8), (.r13, .load 0 32 8), (.r14, .load 0 40 8), (.r15, .load 0 48 8),
    (.rbp, .load 0 56 8), (.rsp, .ptr 0 72)]

def outOk (S : SState) : Bool := outMap.all fun p => S.reg p.1 == some p.2

end

@[expose] public section

variable [Host] {k kf : Nat} (c : Call)

/-- What a claim may write: its stack and its return address. -/
def CW (q : BitVec 64) : Prop := InRange c.stk (grindClaimStack + 8) q

/-- What it may read: that, the job's data and `first_nonce`'s tables. -/
def CR (q : BitVec 64) : Prop :=
  CW c q ∨ ∃ r ∈ c.e.reads c.data ++ tableRegions firstNonceTables, InRange r.1 r.2 q

/-- **The end of a segment** that begins at `pt` in the memory of the call `c`: at a point; or at an atomic access to `best` that
leads to a point. -/
def Cut (k : Nat) (ra : BitVec 64) (pt : Pt) (left : Nat) (st1 : MachineState) : Prop :=
  (∃ pt', AtPt k c.e c.m0.regs ra pt' st1 ∧ c.Mem st1.data ∧ Kept c.m0.dmem st1.data.dmem ∧
    Nx c.pred c.start c.stop pt c.b pt' c.b left) ∨
  (AtomicAt Host.exe [(c.e.best, 8)] st1 ∧ step1 Host.exe st1 fun st' => ∃ pt' v', AtPt k c.e c.m0.regs ra pt' st' ∧
    WordAt st'.data.dmem c.e.best 8 v' ∧
    SameOutside c.m0.dmem st'.data.dmem (fun q => InRange c.e.best 8 q ∨ scratch c.m0 grindClaimStack q) ∧
    Kept c.m0.dmem st'.data.dmem ∧ Nx c.pred c.start c.stop pt c.b pt' v' left)

/-- The regions of the loop but the frame. -/
def loopRo : List (BitVec 64 × Nat) := [(c.e.ctx, 16), (c.e.inner, 24), (c.e.window, 8), (c.e.lane, 8), (c.e.bits, 1)]

/-- The loop's environment at `d`. -/
abbrev envL (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d ((fr c.m0.regs, 72) :: loopRo c) (fun _ => 0) ret with roRegions := [1, 2, 3, 4, 5] }

/-- The entry's. -/
abbrev envE (d : MachineData) : Env :=
  { Env.ofMachine d [(fr c.m0.regs, 72), (c.data, 16)] (fun _ => 0) 0 with roRegions := [1] }

/-! ## The regions -/

theorem fr_toNat : (fr c.m0.regs).toNat = c.stk.toNat + firstNonceStack ∧
    c.stk.toNat + 2752 ≤ 2 ^ 64 := by
  have h1 := c.stk_toNat
  have h2 := c.stk_nw
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  have := (rspOf c.m0).isLt
  refine ⟨?_, by omega⟩
  show (rspOf c.m0 - BitVec.ofNat 64 64).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte of the frame is one of the claim's stack. -/
theorem fr_cw {i : Nat} (hi : i < 72) : CW c (fr c.m0.regs + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := fr_toNat c
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  unfold CW InRange
  rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)]
  omega

theorem fr_mapped : Mapped c.m0.dmem (fr c.m0.regs) 72 := by
  obtain ⟨h1, h2⟩ := fr_toNat c
  have hn : firstNonceStack = 2680 := rfl
  have hg : grindClaimStack = 2744 := rfl
  have hs : fr c.m0.regs = c.stk + BitVec.ofNat 64 firstNonceStack := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), h1]
  intro i hi
  have := c.stack.2.2 (firstNonceStack + i) (by omega)
  rwa [hs, addr_add]

omit [Host] in
theorem allOf_of_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, allOf_of_mem fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- Regions that the closure reads are well formed next to the frame, and accesses to them and to the frame are the claim's. -/
theorem env_ok {rs : List (BitVec 64 × Nat)} (h : ∀ p ∈ rs, RegOk c p.1 p.2 ∧ p ∈ c.e.reads c.data) {ro : List Nat}
    (hro : ∀ j < rs.length, j + 1 ∈ ro) {d : MachineData} (hk : Kept c.m0.dmem d.dmem) (ret : BitVec 64) :
    ({ Env.ofMachine d ((fr c.m0.regs, 72) :: rs) (fun _ => 0) ret with roRegions := ro } : Env).WFRo ∧
      (∀ (r : Nat) (b : BitVec 64) (n : Nat), ((fr c.m0.regs, 72) :: rs)[r]? = some (b, n) → ∀ i < n,
        CR c (b + BitVec.ofNat 64 i)) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((fr c.m0.regs, 72) :: rs)[r]? = some (b, n) → r ∉ ro → ∀ i < n,
        CW c (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := fr_toNat c
  have hn : firstNonceStack = 2680 := rfl
  have hg : grindClaimStack = 2744 := rfl
  have hnr : ∀ r b n, r ∉ ro → ((fr c.m0.regs, 72) :: rs)[r]? = some (b, n) → r = 0 ∧ (fr c.m0.regs, 72) = (b, n) := by
    intro r b n hr hb
    cases r with
    | zero => exact ⟨rfl, Option.some.inj hb⟩
    | succ j => exact absurd (hro j (by simpa using (List.getElem?_eq_some_iff.mp hb).1)) hr
  refine ⟨Env.wf_of_ro (allOf_of_mem fun p hp => ?_) fun r r' b b' n n' hr hne hb hb' => ?_, fun r b n hb i hi => ?_,
    fun r b n hb hr i hi => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨fun i hi => hk _ (fr_mapped c i hi), show (fr c.m0.regs).toNat + 72 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi => hk _ ((h p hp).1.mp i hi), (h p hp).1.nw⟩
  · obtain ⟨rfl, he⟩ := hnr r b n hr hb
    cases he
    cases r' with
    | zero => exact absurd rfl hne
    | succ j =>
      have : Apart b' n' c.stk (grindClaimStack + 8) := (h _ (List.mem_of_getElem? hb')).1.ap
      unfold Apart at this ⊢
      omega
  · cases r with
    | zero =>
      cases hb
      exact .inl (fr_cw c hi)
    | succ j => exact .inr ⟨_, List.mem_append_left _ (h _ (List.mem_of_getElem? hb)).2, inRange_base_add hi⟩
  · obtain ⟨-, he⟩ := hnr r b n hr hb
    cases he
    exact fr_cw c hi

theorem loopRo_ok : ∀ p ∈ loopRo c, RegOk c p.1 p.2 ∧ p ∈ c.e.reads c.data := by
  intro p hp
  simp only [loopRo, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨regOk_ctx c, by simp [GrindEnv.reads]⟩
  · exact ⟨regOk_inner c, by simp [GrindEnv.reads]⟩
  · exact ⟨regOk_window c, by simp [GrindEnv.reads]⟩
  · exact ⟨regOk_lane c, by simp [GrindEnv.reads]⟩
  · exact ⟨regOk_bits c, by simp [GrindEnv.reads]⟩

/-- The loop's environment is well formed, and accesses to its regions are the claim's. -/
theorem envL_ok {d : MachineData} (hk : Kept c.m0.dmem d.dmem) (ret : BitVec 64) : (envL c d ret).WFRo ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (envL c d ret).regions[r]? = some (b, n) → ∀ i < n, CR c (b + BitVec.ofNat 64 i)) ∧
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envL c d ret).regions[r]? = some (b, n) → r ∉ (envL c d ret).roRegions → ∀ i < n,
      CW c (b + BitVec.ofNat 64 i) :=
  env_ok c (loopRo_ok c) (ro := [1, 2, 3, 4, 5]) (by decide : ∀ j < 5, j + 1 ∈ [1, 2, 3, 4, 5]) hk ret

/-- The entry's environment is well formed, and accesses to its regions are the claim's. -/
theorem envE_ok {d : MachineData} (hk : Kept c.m0.dmem d.dmem) : (envE c d).WFRo ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (envE c d).regions[r]? = some (b, n) → ∀ i < n, CR c (b + BitVec.ofNat 64 i)) ∧
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envE c d).regions[r]? = some (b, n) → r ∉ (envE c d).roRegions → ∀ i < n,
      CW c (b + BitVec.ofNat 64 i) :=
  env_ok c (rs := [(c.data, 16)]) (fun p hp => by
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨regOk_data c, by simp [GrindEnv.reads]⟩) (ro := [1]) (by decide : ∀ j < 1, j + 1 ∈ [1]) hk 0

/-- **The words the loop loads.** -/
theorem loadsL {d : MachineData} (hM : c.Mem d) (ret : BitVec 64) :
    (envL c d ret).load 1 0 8 = c.e.inner ∧ (envL c d ret).load 1 8 8 = c.e.window ∧
    (envL c d ret).load 2 0 8 = c.e.template ∧ (envL c d ret).load 2 8 8 = c.e.lane ∧
    (envL c d ret).load 2 16 8 = c.e.bits ∧ (envL c d ret).load 3 0 8 = BitVec.ofNat 64 c.w ∧
    (envL c d ret).load 4 0 8 = BitVec.ofNat 64 c.pos ∧ (envL c d ret).load 5 0 1 = BitVec.ofNat 64 c.bits := by
  obtain ⟨-, -, e3, e4, e5, e6, e7, e8, -, e10, e11⟩ := c.envAt hM
  refine ⟨?_, ?_, ?_, ?_, ?_, load8 (w0 e5), load8 (w0 e10), load1 e11⟩
  · exact (load8 (w0 e3)).trans (ofNat_toNat' _)
  · exact (load8 e4).trans (ofNat_toNat' _)
  · exact (load8 (w0 e6)).trans (ofNat_toNat' _)
  · exact (load8 e7).trans (ofNat_toNat' _)
  · exact (load8 e8).trans (ofNat_toNat' _)

/-- The loop's symbolic state describes the machine at each of its points. -/
theorem matchL {d : MachineData} (hM : c.Mem d) (hR : Rg c.e c.m0.regs d) (ret : BitVec 64) : Match (envL c d ret) loopS d := by
  obtain ⟨l1, l2, -, l4, l5, -⟩ := loadsL c hM ret
  exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hR.rsp, hR.ctx.trans (add_ofInt0 _).symm, trivial⟩ trivial trivial
    ⟨l1.trans (add_ofInt0 _).symm, l2.trans (add_ofInt0 _).symm, l4.trans (add_ofInt0 _).symm,
      l5.trans (add_ofInt0 _).symm, trivial⟩

/-! ## The frame -/

omit [Host] in
/-- The frame's words are kept where its bytes are. -/
theorem Fr.of_same {R : Reg64s} {ra : BitVec 64} {d d' : DataMem} (h : Fr R ra d)
    (hs : ∀ i, 16 ≤ i → i < 72 → d'.get? (fr R + BitVec.ofNat 64 i) = d.get? (fr R + BitVec.ofNat 64 i)) : Fr R ra d' := by
  intro p hp
  refine WordAt.of_agree (h p hp) fun i hi => ?_
  have : 16 ≤ p.1 ∧ p.1 ≤ 64 := by
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [addr_add]
  exact hs _ (by omega) (by omega)

/-- The frame's words, as the environment loads them. -/
theorem frame_load {ra ret : BitVec 64} {d : MachineData} (hF : Fr c.m0.regs ra d.dmem) {o : Nat} {x : BitVec 64}
    (h : (o, x) ∈ saves c.m0.regs ra) : (envL c d ret).load 0 o 8 = x := by
  have hw : WordAt (envL c d ret).mem0 ((envL c d ret).base 0 + BitVec.ofNat 64 o) 8 x.toNat := hF (o, x) h
  rw [load8 hw, ofNat_toNat']

/-- **A return leaf** is the return: the saved registers are the entry's. -/
theorem leaf_out {ra ret : BitVec 64} {d : MachineData} {S : SState} {st' : MachineState} (hF : Fr c.m0.regs ra d.dmem)
    (hdf : d.df = false) (hm : Match (envL c d ret) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (envL c d ret))) (hS : outOk S = true) :
    AtPt k c.e c.m0.regs ra .out st' := by
  have hr : ∀ q ∈ outMap, S.reg q.1 = some q.2 := fun q hq => beq_iff_eq.mp (List.all_eq_true.mp hS q hq)
  have G : ∀ r o x, (r, Sym.load 0 o 8) ∈ outMap → (o, x) ∈ saves c.m0.regs ra → st'.data.regs.get64 r = x := by
    intro r o x h1 h2
    rw [hm.regs r _ (hr _ h1)]
    exact frame_load c hF h2
  have h72 : rspOf st'.data = fr c.m0.regs + 72#64 := hm.regs .rsp _ (hr (.rsp, .ptr 0 72) (by simp [outMap]))
  refine ⟨?_, ?_, fun g hg => ?_, hm.df.trans hdf⟩
  · rw [hpc]
    exact congrArg Int64.ofBitVec (frame_load c hF (o := 64) (by simp [saves]))
  · rw [h72]
    unfold fr
    generalize c.m0.regs.get64 .rsp = z
    bv_omega
  · have := calleeSaved_mem hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact G _ 16 _ (by simp [outMap]) (by simp [saves])
    · exact G _ 56 _ (by simp [outMap]) (by simp [saves])
    · exact G _ 24 _ (by simp [outMap]) (by simp [saves])
    · exact G _ 32 _ (by simp [outMap]) (by simp [saves])
    · exact G _ 40 _ (by simp [outMap]) (by simp [saves])
    · exact G _ 48 _ (by simp [outMap]) (by simp [saves])

/-- **A load of `best` ends a segment**: it leads to the point `f u`, `u` the word read. -/
theorem load_cut (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) {ra : BitVec 64} {pt pt' : Pt} {left i : Nat} {st : MachineState} (hi : i = 20 ∨ i = 40)
    (hpc : st.pc = Host.addrOf (k + i)) (hM : c.Mem st.data) (hk : Kept c.m0.dmem st.data.dmem) (hR : Rg c.e c.m0.regs st.data)
    (hto : ∀ st' : MachineState, st'.pc = Host.addrOf (k + i + 1) → Rg c.e c.m0.regs st'.data →
      st'.data.dmem = st.data.dmem → st'.data.regs.get64 .rax = BitVec.ofNat 64 c.b →
      (∀ r, r ≠ .rax → st'.data.regs.get64 r = st.data.regs.get64 r) → AtPt k c.e c.m0.regs ra pt' st')
    (hN : Nx c.pred c.start c.stop pt c.b pt' c.b left) : Cut c k ra pt left st := by
  obtain ⟨ha, hs⟩ := load_step hp hi hpc hR.best (c.bestAt hM) c.best_ok.2
  refine .inr ⟨ha, step1_mono hs fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨pt', c.b, hto st' h1 ?_ h2 h4 h5, ?_, ?_, ?_, hN⟩⟩
  · exact ⟨h3.trans hR.df, (h5 _ (by decide)).trans hR.rsp, (h5 _ (by decide)).trans hR.best, (h5 _ (by decide)).trans hR.ctx,
      (h5 _ (by decide)).trans hR.hi, (h5 _ (by decide)).trans hR.ones⟩
  · rw [h2]; exact c.bestAt hM
  · rw [h2]; exact SameOutside.mono hM fun _ h => .inr h
  · rw [h2]; exact hk

end

end ProverAsm.Transcript.X64Tier.GrindClaim
