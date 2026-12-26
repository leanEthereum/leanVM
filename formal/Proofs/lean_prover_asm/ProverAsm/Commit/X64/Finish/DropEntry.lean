module

public import ProverAsm.Commit.X64.Finish.DropFacts
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Finish.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressProgress

/-!
# `drop_in_place::<Progress>`: the entry and the flags' buffer

The entry cut (`Cut2.entryGot`: the frame, the `Progress`, `free`'s GOT slot) from `DropPre`
(`dentry_at`), and its walk (`dentry_step`): the `Once` word `0` takes the path that frees the flags'
buffer when it is not empty, to `dA`.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Commit.MerkleProgressProgress
open ProverAsm.Bus.X64.Coarsen (load_usize)

set_option Elab.async false

@[expose] public section

sym_walk wdEntry := run code (jumpTable code) dCuts dEntry.i dEntry.S

/-- At `dA`: the flags' buffer given back, the runtime at some `σ`. -/
def PdA [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ups : List (BitVec 64)) (cnt : Nat → Nat)
    (fp : BitVec 64) (n : Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ, RtIn rt σ0 m0 (Xd ups cnt fp n) σ d ∧ LiveIn σ0 σ [(fp, n)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {up fp : BitVec 64}
  {ups : List (BitVec 64)} {cnt : Nat → Nat} {n : Nat} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev dg0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 (gotLabs ["free"])

theorem dg0_17 : dg0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [dg0, entryG_low (by decide)]; rfl

theorem dg0_reg (r : Reg64) : dg0 m0 r.idx = m0.regs.get64 r := by
  rw [dg0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 48 r

theorem dg0_18 : dg0 m0 18 = gotAddr "free" := by
  unfold dg0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

/-- The entry's regions. -/
theorem dentry_regions {d : MachineData} :
    (dEntry.envAt k (dg0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 36), (gotAddr "free", 8)] := by
  show [(dg0 m0 17, 56), (dg0 m0 5, 36), (dg0 m0 18, 8)] = _
  rw [dg0_17, dg0_18, show (5 : Nat) = Reg64.rdi.idx from rfl, dg0_reg]

/-- The entry's regions: the frame, the `Progress`, `free`'s slot. -/
theorem dentry_regOk (hpre : DropPre rt S σ0 up ups cnt fp n m0) {d : MachineData} {r : Nat}
    {b : BitVec 64} {sz : Nat} (h : (dEntry.envAt k (dg0 m0) d).regions[r]? = some (b, sz)) :
    RegOk σ0 S m0 (Xd ups cnt fp n) 48 b sz := by
  rw [dentry_regions] at h
  match r, h with
  | 0, h =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl⟩
  | 1, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr fun i hi => dmine_q hpre hi
  | 2, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr fun i hi => dmine_got hpre hi
  | r + 3, h => simp at h

/-- **The entry's environment is well formed.** -/
theorem dentry_wf (hpre : DropPre rt S σ0 up ups cnt fp n m0) (hS : 48 ≤ S) :
    (dEntry.envAt k (dg0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts (dpre_rt hpre)
  have h48 := toNat_sub_ofNat (x := rspOf m0) (n := 48) (by omega)
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  obtain ⟨⟨hnwq, hapq⟩, -⟩ := dRs_off hpre (r := (reg m0 .rdi, 36)) List.mem_cons_self
  obtain ⟨hgot, -⟩ := dpre_got hpre
  obtain ⟨-, hnwg, hapg, hareas⟩ := hgot.1 "free" List.mem_cons_self
  have hgq := hareas (reg m0 .rdi, 36) (List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true (Nat.succ_pos 35)⟩)
  unfold NoWrap at hnwq hnwg
  unfold Apart at hapq hapg hgq
  rw [hlo] at hapq hapg
  simp only at hapq hgq hnwq
  have hX := fun a h => xd_off (a := a) hpre h
  refine wfro_of (fun x hx => ?_) (fun x hx i hi => ?_) ?_
  · rw [dentry_regions] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · unfold NoWrap; rw [h48]; omega
    · exact hnwq
    · exact hnwg
  · have hx' := hx
    rw [dentry_regions] at hx'
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hx
    exact ((dentry_regOk hpre hr).facts (dpre_rt hpre) hS hX hi).1
  · rw [dentry_regions]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Apart, List.Pairwise.nil, and_true]
    rw [h48]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · exact ⟨by omega, fun _ h => h.elim⟩

/-- **At the entry.** -/
theorem dentry_at (hpre : DropPre rt S σ0 up ups cnt fp n m0) (hS : 48 ≤ S) :
    AtF k m0 48 σ0 S (Xd ups cnt fp n) dEntry (fun _ d => d.df = false) (dg0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hgot, -⟩ := dpre_got hpre
  have hX := fun a h => xd_off (a := a) hpre h
  exact At2.entry2 (dentry_wf hpre hS)
    (entryGot_words (rest := [(5, 36)]) (syms := ["free"]) (ret := 17)
      (fun _ hl _ hi => hgot.byte hl hi))
    (fun r b sz hr i hi => ((dentry_regOk (k := k) (d := m0) hpre hr).facts (dpre_rt hpre) hS hX hi).2) hpre.2.1

/-- The runtime at the entry. -/
theorem rtIn0 (hpre : DropPre rt S σ0 up ups cnt fp n m0) :
    RtIn rt σ0 m0 (Xd ups cnt fp n) σ0 m0 :=
  ⟨(dpre_rt hpre).2.1, (dpre_rt hpre).2.2.1, (dpre_rt hpre).2.2.2.2.1, fun _ h => .inl h⟩

/-- **From the entry to `dA`**: `free` of the flags' buffer when it is not empty. -/
theorem dentry_step (hp : Placed code k) {Sr : Nat} (hfree : FreeSpec rt Sr) (hSr : Sr + 48 ≤ S)
    (hpre : DropPre rt S σ0 up ups cnt fp n m0) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, AtR k m0 48 σ0 S (Xd ups cnt fp n) dA (PdA rt σ0 m0 ups cnt fp n) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 48 ≤ S := by omega
  have hrt := dpre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hA0 := dentry_at (k := k) hpre hS
  have hA := hA0.toRel (rel := RelF σ0 (Xd ups cnt fp n))
  have hX := fun a h => xd_off (a := a) hpre h
  have hreg : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (dEntry.envAt k (dg0 m0) m0).regions[r]? = some (b, sz) → RegOk σ0 S m0 (Xd ups cnt fp n) 48 b sz :=
    fun r b sz h => dentry_regOk hpre h
  obtain ⟨-, hdf, -, -, h16, h24, h32, -⟩ := id hpre
  have hb1 : (dEntry.envAt k (dg0 m0) m0).regions[1]? = some (reg m0 .rdi, 36) := by
    rw [dentry_regions]; rfl
  have hq := Env.base_eq hb1
  have hl32 : (dEntry.envAt k (dg0 m0) m0).load 1 32 4 = 0#64 :=
    load_of_wordAt (by rw [hq]; exact h32)
  have hl24 : (dEntry.envAt k (dg0 m0) m0).load 1 24 8 = BitVec.ofNat 64 n := load_usize hb1 h24
  have hl16 : (dEntry.envAt k (dg0 m0) m0).load 1 16 8 = BitVec.ofNat 64 fp.toNat := load_usize hb1 h16
  refine At2.walk hp hA (cuts := dCuts) (jt := jumpTable code) wdEntry
    ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the `Once` word is 2 or 3: not this one
    have := hc.1
    simp only [SBool.eval, Sym.eval, hl32] at this
    exact absurd this (by decide)
  · -- the `Once` word is not 0: not this one
    have := hc.1
    simp only [SBool.eval, Sym.eval, hl32] at this
    exact absurd this (by decide)
  · -- no flags' buffer
    exact .done _ ⟨_, hA.next (B := dA) hm hpc (σ := []) (p := 3) (lim := [(0, 0, 48)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨hm.df.trans hdf, σ0, rtIn_leaf hrt hS hX hA hreg hm (lim := [(0, 0, 48)]) (by decide +kernel)
        (by decide +kernel) (got_not_frame hrt hS hA rfl (by decide)) (rtIn0 hpre), LiveIn.same (LiveIn.nil σ0) rfl ⟨rfl, rfl⟩ (fp, n)⟩⟩
  · -- `free` of the flags' buffer
    have hn : n ≠ 0 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, hl24, ProverAsm.Bus.X64.Coarsen.eq64, beq_eq_false_iff_ne,
        ne_eq] at this
      intro h0; subst h0; exact this rfl
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hb0 : (dEntry.envAt k (dg0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
      rw [dentry_regions]; rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (dEntry.envAt k (dg0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = fp := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.load 1 16 8) rfl]
      show (dEntry.envAt k (dg0 m0) m0).load 1 16 8 = fp
      rw [hl16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hrt1 : RtIn rt σ0 m0 (Xd ups cnt fp n) σ0 st1.data :=
      rtIn_leaf hrt hS hX hA hreg hm (lim := [(0, 0, 48)]) (by decide +kernel) (by decide +kernel)
        (got_not_frame hrt hS hA rfl (by decide)) (rtIn0 hpre)
    have hPc := callee_rtPre hrt hX hSr hrsp hk1 hrt1
    have hmemD : (fp, n) ∈ dropBlocks up ups cnt fp n := by simp [dropBlocks, innerBlocks]
    have hmemI : (fp, n) ∈ innerBlocks ups cnt fp n := by simp [innerBlocks]
    obtain ⟨hlive, hmap⟩ := dpre_blocks hpre (fp, n) hmemD (Nat.pos_of_ne_zero hn)
    have hnw : NoWrap fp n := (dRs_off hpre (List.mem_cons_of_mem _ hmemD)).1.1
    have hXf : ∀ a, InRange fp n a → Xd ups cnt fp n a := fun a h => ⟨(fp, n), hmemI, h⟩
    refine Eventually.mono (At2.call hA hm hpc (hfree σ0 n)
      ⟨⟨hPc, .inr ⟨hrdi ▸ hlive, hrdi ▸ hmap.of_kept hk1,
        by rw [hrdi]; exact ⟨hnw, fun i hi h => hX _ (hXf _ (inRange_lt hi)) (callee_stack hrt hSr hrsp h).1⟩⟩⟩, hm.df.trans hdf⟩ rfl
      (σ := []) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 48)]) (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ InRange fp n a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    rw [hrdi] at hal
    have hpost : RtPostFree rt Sr σ0 σ1 (InRange fp n) st1.data st2.data ∧
        LiveIn σ0 σ1 [(fp, n)] := by
      rcases hal with ⟨-, hp1, hl⟩ | ⟨-, hp1, hl⟩
      · exact ⟨(hp1.mono_rt fun _ h => h.elim).toFree, LiveIn.same (LiveIn.nil σ0) hl hp1.2.2.2.2.2.2 (fp, n)⟩
      · exact ⟨hp1, LiveIn.erase (LiveIn.nil σ0) (Nat.pos_of_ne_zero hn) hl hp1.2.2.2.2.2.2⟩
    have hk1r : KeptRel (RelF σ0 (Xd ups cnt fp n)) m0.dmem st1.data.dmem := hk1.toRel
    refine ⟨CallEff.of_rt_free hpost.1 hk1r (fun a h => .inl (.inl h)) (fun a h => h.elim (fun h => .inl (.inl h)) (fun h => .inl (.inr (.inr h))))
        (fun a h => .inl (callee_out (X := Xd ups cnt fp n) hrt hSr hrsp h).1)
        (fun a h => .inl (.inr (hXf a h)))
        (fun r b sz hr i hi => hk1 _ (hA.wf.mapped r b sz hr i hi))
        (fun r b sz hr i hi => (hreg r b sz hr).call_apart hrt hSr hX (rtIn0 hpre) hrsp hXf hi),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    refine ⟨hdf2, σ1, ⟨hpost.1.inv, hpost.1.apart, hpost.1.got, fun a h => ?_⟩, hpost.2⟩
    rcases hpost.1.owns a h with h | h | h
    · exact .inl h
    · exact .inr (.inl (unm_of_kept hk1 h))
    · exact .inr (.inr (hXf a h))
end

end

end ProverAsm.Commit.X64.Finish
