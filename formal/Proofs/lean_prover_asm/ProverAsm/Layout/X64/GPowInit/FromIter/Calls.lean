module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Facts

/-!
# `spec_from_iter`: the calls

A callee is entered 96 bytes below the entry's RSP, on the scratch stack below the frame. A cut's regions are the
frame, bytes the function only reads, or blocks the runtime handed out (`RegsOk`): none is a callee's scratch stack
(`not_scratch`), whose bytes the function may write (`scr_wr`). `clmul_step`: a call leaf of `clmul` from a cut, its
contract, then the cut after it; the runtime across it (`rtAt_clmul`).
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Bus.X64.Coarsen (Out Hp Mine Base Wr DirtyOk DirtyIn)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec ClmulPre ClmulPost clmulLabel)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- A byte of the frame: the 96 bytes below the entry's RSP and the return address. -/
def Fr (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - 96 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8

/-- **A cut's regions** are the frame, bytes the function only reads, or the runtime's at the entry or not data
memory then (the blocks it allocates). -/
def RegsOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ i < n,
    Fr m0 (b + BitVec.ofNat 64 i) ∨ Mine σ0 S m0 (b + BitVec.ofNat 64 i) ∨ σ0.own (b + BitVec.ofNat 64 i) ∨
      Unm m0 (b + BitVec.ofNat 64 i)

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 σ : RtState} {m0 d : MachineData} {x s : K} {ps : BitVec 64}
  {n : Nat}

/-- A callee's scratch stack is the entry's stack. -/
theorem scr_stack (hB : Base rt S σ0 m0) (hSc : Sc + 96 ≤ S) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96)
    {a : BitVec 64} (h : scratch d Sc a) : scratchRet m0 S a := by
  refine (ProverAsm.Bus.X64.Coarsen.callee_stack hB hSc hd ?_).1
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- A callee's scratch stack is the function's to write. -/
theorem scr_wr (hB : Base rt S σ0 m0) (hSc : Sc + 96 ≤ S) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96)
    {a : BitVec 64} (h : scratch d Sc a) : Wr S m0 a :=
  .inr (scr_stack hB hSc hd h)

/-- **No byte of a cut's regions is a callee's scratch stack.** -/
theorem not_scratch (hB : Base rt S σ0 m0) (hSc : Sc + 96 ≤ S) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96)
    {a : BitVec 64} (ha : Fr m0 a ∨ Mine σ0 S m0 a ∨ σ0.own a ∨ Unm m0 a) : ¬scratch d Sc a := fun h => by
  obtain ⟨hS0, hS1⟩ := ProverAsm.Bus.X64.Coarsen.stack_facts hB
  have hs := scr_stack hB hSc hd h
  rcases ha with ha | ha | ha | ha
  · unfold scratch at h
    rw [hd] at h
    have h3 : (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 96 - Sc := by
      rw [toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
    rw [inRange_iff (by omega), h3] at h
    unfold Fr at ha
    omega
  · exact ha.2.2 hs
  · exact (ProverAsm.Bus.X64.Coarsen.stack_ok hB hs).2 ha
  · have := (ProverAsm.Bus.X64.Coarsen.stack_ok hB hs).1
    unfold Unm at ha; rw [Option.isNone_iff_eq_none.mp ha] at this; cases this

/-- **The runtime across a callee that writes only its scratch stack.** -/
theorem rtAt_scratch (hB : Base rt S σ0 m0) (hSc : Sc + 96 ≤ S) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 96)
    (hrt : RtAt rt σ0 m0 σ d) {d' : MachineData} (hs : SameOutside d.dmem d'.dmem (scratch d Sc))
    (hk : Kept d.dmem d'.dmem) : RtAt rt σ0 m0 σ d' :=
  hrt.frame hs hk (fun a ha ho => not_scratch hB hSc hd ((hrt.2.2 a ho).elim (fun h => .inr (.inr (.inl h)))
      fun h => .inr (.inr (.inr h))) ha)
    fun _ hl _ hi ha => not_scratch hB hSc hd (.inr (.inl (ProverAsm.Bus.X64.Coarsen.got_mine hB hl hi).1)) ha

variable {k : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {A B : Cut2} {Sy : SState}

/-- **`clmul`'s constants are as at the entry** after a leaf from a cut. -/
theorem tab_leaf (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) A P g st) (hc : DirtyOk A = true)
    (hm : Match (A.envAt k g st.data) Sy d) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : DirtyIn A lim = true) :
    ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ i < t.2.length,
      d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
        m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
  fun _ ht _ hi => ProverAsm.Bus.X64.Coarsen.mine_leaf hpre.base hS hA hc hm hw hl (tab_mine hpre ht hi)

/-- **A call of `clmul`** from cut `A` (its regions `RegsOk`, its dirty ranges and the leaf's writes on the frame or
born regions, RSP the frame's base at the call) to the cut `B` after it: `B`'s facts from `clmul`'s contract, memory
changed only on the scratch stack (so the hole kept), RSP the frame's base. -/
theorem clmul_step (hc : ClmulSpec Sc) (hpre : FromIterPre rt S σ0 x s ps n m0) (hSc : Sc + 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) A P g st) (hd : DirtyOk A = true) (hreg : RegsOk σ0 S m0 A g)
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call clmulLabel i))
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96) (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {p : Nat} {lim : List (Nat × Nat × Nat)} (hl : DirtyIn A lim = true)
    (hok : callOk2 σ res [] A B p Sy lim [] [] = true)
    (hfr : ∀ st2 : MachineState, Saved st1.data st2.data →
      Fresh2 m0 st2.data (Out σ0 S m0) B (gC σ res [] (A.envAt k g st.data) st2.data) p)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : ∀ (d : MachineData) a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ Hp σ0 m0 g a →
      InLim (B.envAt k (gC σ res [] (A.envAt k g st.data) d) d) B.dirty a ∨
        Hp σ0 m0 (gC σ res [] (A.envAt k g st.data) d) a ∨ Out σ0 S m0 a ∨ Unm m0 a)
    (hP : ∀ st2 : MachineState, ClmulPost Sc st1.data st2.data → HoleKept st1.data st2.data →
      P' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) B P' (gC σ res [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hS : 96 ≤ S := by omega
  have hB := hpre.base
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, -⟩, -⟩ := hok'
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hPc : ClmulPre Sc st1.data :=
    ⟨ProverAsm.Bus.X64.Coarsen.callee_stackOk hB hSc hrsp hk1,
      ProverAsm.Bus.X64.LayoutTables.tablesAt_below hpre.2.2.2.2.2.2.2.2.2.2.2.1 hS0 hSc hrsp
        (tab_leaf hpre hS hA hd hm hw hl)⟩
  refine At2.call hA hm hpc hc hPc hi hok (Rc := scratch st1.data Sc) fun st2 hq => ?_
  refine ⟨⟨hq.2.2.2.1.mono fun a h => .inr (.inl h), fun a h => .inl (.inr ?_),
      fun r b nn hr j hj h => not_scratch hB hSc hrsp (hreg r b nn hr j hj) h, hq.1.2, hq.1.1⟩,
    fun c hc => absurd hc List.not_mem_nil, hfr st2 hq.1,
    (by rw [hal]; exact fun q hq => absurd hq List.not_mem_nil),
    (by rw [hbd]; exact fun q hq => absurd hq List.not_mem_nil), hcov st2.data,
    hP st2 hq (HoleKept.of_sameOutside hq.2.2.2.1 fun _ h => hPc.1.isSome_of_scratch le_rfl h)⟩
  have := ProverAsm.Bus.X64.Coarsen.callee_out hB hSc hrsp h
  exact (this.resolve_left fun ho => (ProverAsm.Bus.X64.Coarsen.stack_ok hB (scr_stack hB hSc hrsp h)).2 ho)

/-- Ranges on the frame's 96 bytes below the return address, the result, or region 3 within `nb` bytes. -/
def FrbLim (nb : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q == (0, 0, 96) || q == (1, 0, 24) || (q.1 == 3 && decide (q.2.2 ≤ nb))

omit [Host] in
/-- A byte in region 3. -/
theorem in_region {env : Env} {b b' : BitVec 64} {nb sz o l : Nat} (hb : env.regions[3]? = some (b, nb))
    (hb' : env.regions[3]? = some (b', sz)) (hl : l ≤ nb) {a : BitVec 64}
    (h1 : b'.toNat + o ≤ a.toNat) (h2 : a.toNat < b'.toNat + l) : ∃ i < nb, a = b + BitVec.ofNat 64 i := by
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact addr_of_range (by omega) (by omega)

/-- **A byte of ranges on the frame, the result or region 3**: the frame's 96 bytes, the result's, or the region's.
-/
theorem frb_cases (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) A P g st) (h0 : A.rs[0]? = some (17, 104))
    (h1 : A.rs[1]? = some (5, 24)) {b : BitVec 64} {nb : Nat}
    (hb : (A.envAt k g st.data).regions[3]? = some (b, nb)) {lim : List (Nat × Nat × Nat)}
    (hl : FrbLim nb lim = true) {a : BitVec 64} (h : InLim (A.envAt k g st.data) lim a) :
    InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a ∨ InRange (reg m0 .rdi) 24 a ∨
      ∃ i < nb, a = b + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b', sz, hb', ha1, ha2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hq'
  rcases hq' with (rfl | rfl) | ⟨h3, hle⟩
  · exact (ProverAsm.Bus.X64.Coarsen.inLim_fr hpre.base hS hA h0 h1 (lim := [(0, 0, 96)]) rfl
      ⟨_, List.mem_singleton_self _, b', sz, hb', ha1, ha2⟩).imp_right .inl
  · exact (ProverAsm.Bus.X64.Coarsen.inLim_fr hpre.base hS hA h0 h1 (lim := [(1, 0, 24)]) rfl
      ⟨_, List.mem_singleton_self _, b', sz, hb', ha1, ha2⟩).imp_right .inl
  · rw [h3] at hb'
    exact .inr (.inr (in_region hb hb' hle ha1 ha2))

/-- A byte of the frame's 96 bytes below the return address. -/
theorem fr_of_inRange (hB : Base rt S σ0 m0) (hS : 96 ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a) :
    (rspOf m0).toNat - 96 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨hS0, hS1⟩ := ProverAsm.Bus.X64.Coarsen.stack_facts hB
  have h96 : (rspOf m0 - BitVec.ofNat 64 96).toNat = (rspOf m0).toNat - 96 := toNat_sub_ofNat (by omega)
  rw [inRange_iff (by rw [h96]; omega), h96] at h
  omega

/-- **The runtime at `σ` across a leaf** writing the frame, the result or a block it handed out (region 3). -/
theorem rtAt_frb (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) A P g st) (h0 : A.rs[0]? = some (17, 104))
    (h1 : A.rs[1]? = some (5, 24)) {b : BitVec 64} {nb : Nat}
    (hb : (A.envAt k g st.data).regions[3]? = some (b, nb)) (hnb : NewBlk σ0 m0 σ st.data b nb)
    (hrt : RtAt rt σ0 m0 σ st.data) (hm : Match (A.envAt k g st.data) Sy d) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FrbLim nb lim = true) : RtAt rt σ0 m0 σ d := by
  have hB := hpre.base
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hfr : ∀ {a : BitVec 64}, InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a → scratchRet m0 S a := fun {a} h => by
    rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
    exact ProverAsm.Bus.X64.Coarsen.frame_stack hB hS (by omega) (by omega)
  refine hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha ho => ?_) fun l hl' i hi ha => ?_
  · rcases frb_cases hpre hS hA h0 h1 hb hl ha with h | h | ⟨j, hj, rfl⟩
    · exact (ProverAsm.Bus.X64.Coarsen.Wr.ok hB (.inr (hfr h))).2 ((hrt.2.2 _ ho).resolve_right fun hu => by
        have := (ProverAsm.Bus.X64.Coarsen.Wr.ok hB (.inr (hfr h))).1
        unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this)
    · exact ProverAsm.Bus.X64.Coarsen.mine_not_own hrt (ProverAsm.Bus.X64.Coarsen.res_mine' hB h) ho
    · exact (hnb.2.2 j hj).2 ho
  · have hg := (ProverAsm.Bus.X64.Coarsen.got_mine hB hl' hi)
    rcases frb_cases hpre hS hA h0 h1 hb hl ha with h | h | ⟨j, hj, he⟩
    · exact hg.1.2.2 (hfr h)
    · exact hg.2 h
    · rw [he] at hg
      exact (hnb.2.2 j hj).1.elim hg.1.2.1 hg.1.not_unm

/-- **The return's frame**: a byte the return changed is the frame's, the result's, the runtime's at the entry, not
data memory then, or outer memory; given a block the function allocated at region 3. -/
theorem exit_so (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) A P g st) (h0 : A.rs[0]? = some (17, 104))
    (h1 : A.rs[1]? = some (5, 24)) {b : BitVec 64} {nb : Nat}
    (hb : (A.envAt k g st.data).regions[3]? = some (b, nb))
    (hown : ∀ i < nb, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    {lim : List (Nat × Nat × Nat)} (hl : FrbLim nb (A.dirty ++ lim) = true) {d : MachineData}
    (h : SameOutside m0.dmem d.dmem (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out σ0 S m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem d.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 96) 96 a ∨
      InRange (reg m0 .rdi) 24 a ∨ σ0.own a ∨ Unm m0 a ∨ Out σ0 S m0 a) :=
  h.mono fun a h => by
    rcases h with h | h | h | h
    · rcases frb_cases hpre hS hA h0 h1 hb hl h with h | h | ⟨j, hj, rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact (hown j hj).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h)))
    · exact h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inr (.inl h)))

end

end

end ProverAsm.Layout.X64.GPowInit.FromIter
