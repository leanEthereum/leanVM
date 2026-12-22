module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Entry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal

/-!
# `clone_subtree`: from the entry

The height `0` calls `malloc(544)` for the leaf, whose result is `lm`'s (`Pm`); a positive height
goes to `ie`, the source an internal node of 640 bytes there (`entry_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

/-- After `malloc(544)` for a leaf: the height `0`, the runtime at some `σ1`, and RAX (ghost 20) null
with the live blocks as they were, or the new live block of 544 bytes. -/
def Pm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ h = 0 ∧ ∃ σ1, RtOk rt σ0 m0 σ1 d ∧ ((g 20 = 0 ∧ σ1.live = σ0.live) ∨
    (g 20 ≠ 0 ∧ σ1.live = (g 20, 544) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 20) 544 ∧
      (g 20).toNat % 16 = 0))

/-- Before the first child's clone: a positive height. -/
def Pe [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ 0 < h ∧ RtOk rt σ0 m0 σ0 d

theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

/-- `testq %r, %r` with `je`: the branch is taken when the ghost is zero. -/
theorem zero_test [Kraken.Labels] {env : Env} (j : Nat) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = b) :
    b = true ↔ env.vars j = 0 := by
  rw [← h]
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars j) (env.vars j)) (BitVec.ofNat 64 0) = true ↔ _
  rw [eq64, and64, beq_iff_eq]
  rfl

/-- An internal node's block is 640 bytes. -/
theorem size_internal {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × E)} {edges : List Node} (hn : NodeAt d h par (.mk a keys edges))
    (hh : 0 < h) : Node.size edges = 640 := by
  rw [NodeAt.eq_def] at hn
  have := (hn.2.2.2.2.2 hh).1
  have he : edges ≠ [] := fun he => by simp [he] at this
  simp [Node.size, he]

sym_walk wEntry := run code jt cuts entry.i entry.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData}

/-- **From the entry**: `malloc(544)` for a leaf; `ie` for an internal node. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) :
    Eventually (step1 Host.exe)
      (fun st => (∃ g, At2 k m0 192 (Out σ0 S m0) (Hp σ0 m0) lm (Pm rt σ0 m0 h) g st) ∨
        ∃ g, At2 k m0 192 (Out σ0 S m0) (Hp σ0 m0) ie (Pe rt σ0 m0 h) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 192 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS
  obtain ⟨hrt0, hdf, -, hrsi, hrdx, hn, -⟩ := pre_parts hpre
  have hrt : RtOk rt σ0 m0 σ0 m0 := ⟨⟨hrt0.2.1, hrt0.2.2.1, hrt0.2.2.2.2.1⟩, fun a h => .inl h⟩
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hstd : Std0 entry = true := by decide +kernel
  have h3 : g0 m0 3 = reg m0 .rdx := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 192 .rdx
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEntry ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a leaf: `malloc(544)`
    have hh0 : h = 0 := by
      have := (zero_test 3 hc.1).mp rfl
      rw [envAt_vars', h3] at this
      rw [← hrdx, this]; rfl
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 192 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (kept_frame hA hstd)]
      exact BitVec.add_zero _
    have hrt1 : RtOk rt σ0 m0 σ0 st1.data :=
      rtOk_leaf hpre hS hA hstd hm (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) hrt
        fun r hr b sz hb => absurd (regions_lt (B := entry.toCut) (g' := g0 m0) hb) (by
          simp [entry, Cut2.entryGot, Cut2.entry, Cut.entry, syms, gotLabs]; omega)
    have hPc := callee_rtPre hpre hSr hrsp hk1 hrt1
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, (df_leaf hm).trans hdf⟩ rfl
      (σ := []) (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, 192)])
      (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inl ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨CallEff.of_rtpost hpost hk1 (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_out hpre hSr hrsp h).1) (fun a h => h.elim)
        (fun r b sz hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b sz hr i hi))
        (fun r b sz hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), hdf2, hh0, σ1,
        rtOk_of_alloc hk1 hpost hrt1, ?_⟩
    · have hr4 : r < 4 := by
        have := regions_lt (B := entry.toCut) hr
        simpa [entry, Cut2.entryGot, Cut2.entry, Cut.entry, syms, gotLabs] using this
      have hno := reg0_not_own hpre hS hA hstd hrt hr4 hr hi
      rcases h with h | h | h
      · exact hno h
      · have ho := (callee_out hpre hSr hrsp h).2
        rcases reg0_cases hpre hA hstd hr4 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
        · have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
          have hfr : (rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 i).toNat =
              (rspOf m0).toNat - 192 + i := by rw [toNat_add_ofNat _ _ (by omega), hlo]
          rw [hfr] at ho; omega
        · exact (hmine i hi).2.2 ho.2
      · exact h
    · have h20 : gC [] [(.rax, 20)] [] (entry.envAt k (g0 m0) m0) st2.data 20 = reg st2.data .rax := rfl
      rw [h20]
      have hrdi : (reg st1.data .rdi).toNat = 544 := by
        rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 544) rfl]; rfl
      rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal16, hl⟩
      · exact .inl ⟨h0, hl⟩
      · rw [hrdi] at hl hH hal16
        refine .inr ⟨h0, hl, ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩,
          hal16 4 (by decide) (by decide)⟩
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk1 h)
        · exact h.elim
  · -- an internal node: `ie`, the source a region of 640 bytes
    have hh : 0 < h := by
      have hne : g0 m0 3 ≠ 0 := fun he => by
        have := (zero_test 3 hc.1).mpr (by rw [envAt_vars']; exact he)
        cases this
      rw [h3] at hne
      rw [← hrdx]
      exact Nat.pos_of_ne_zero fun he => hne (BitVec.eq_of_toNat_eq (by rw [he]; rfl))
    obtain ⟨a, keys, edges⟩ := n
    have h640 := size_internal hn hh
    have hblk : (a, 640) ∈ (Node.mk a keys edges).blocks := by
      rw [blocks_mk, h640]; exact List.mem_cons_self
    have h4 : g0 m0 4 = a := by
      rw [g0, entryG_low (by decide)]; exact (fixedG_reg m0 192 .rsi).trans hrsi
    have hk : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hrt1 : RtOk rt σ0 m0 σ0 st1.data :=
      rtOk_leaf hpre hS hA hstd hm (lim := [(0, 0, 192)]) (by decide +kernel) (by decide +kernel) hrt
        fun r hr b sz hb => absurd (regions_lt (B := entry.toCut) (g' := g0 m0) hb) (by
          simp [entry, Cut2.entryGot, Cut2.entry, Cut.entry, syms, gotLabs]; omega)
    refine .done _ (.inr ⟨_, hA.next (B := ie) hm hpc (σ := []) (p := 4) (lim := [(0, 0, 192)])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, hh, hrt1⟩⟩)
    intro r hr b sz hb
    have hr4 : r = 4 := by
      have := regions_lt (B := ie.toCut) hb
      have : ie.rs.length = 5 := rfl
      omega
    subst hr4
    have hb' : b = a ∧ sz = 640 := by
      have hr4 : ∀ x, (ie.regions x)[4]? = some (x 4, 640) := fun _ => rfl
      rw [hr4] at hb
      obtain ⟨hb1, hb2⟩ := Prod.mk.inj (Option.some.inj hb)
      exact ⟨hb1.symm.trans h4, hb2.symm⟩
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨fun i hi => hk _ (src_mapped hpre hblk i hi), ?_, fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ i hi => (src_mine hpre hblk hi).not_out hpre, fun hb => absurd hb (by decide)⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
      exact (hall _ (List.mem_cons_of_mem _ hblk)).1.1
    · have hr2 : r2 < 4 := by
        have := regions_lt (B := ie.toCut) hb2
        have : ie.rs.length = 5 := rfl
        omega
      have hb2' : (entry.envAt k (g0 m0) st1.data).regions[r2]? = some (b2, n2) := by
        rw [← region_same (c := entry) (c' := ie) (d' := st1.data) hstd (by decide +kernel) hr2]
        exact hb2
      have hro2 : r2 ∉ ie.ro := hro.resolve_left (by decide)
      rcases reg0_cases hpre hA hstd hr2 hb2' with ⟨-, rfl, rfl⟩ | ⟨h0, hn2, hnw2, hmine⟩
      · obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
        exact apart_frame hpre hS (hall _ (List.mem_cons_of_mem _ hblk)).1.2
      · have : r2 = 1 := by
          have : r2 ∈ ie.ro → False := hro2
          rcases (by omega : r2 = 1 ∨ r2 = 2 ∨ r2 = 3) with h | h | h
          · exact h
          · exact absurd (by subst h; decide) this
          · exact absurd (by subst h; decide) this
        subst this
        rw [region_get (by decide +kernel) (by decide)] at hb2'
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [(base0 hA hstd).2.1]
        obtain ⟨-, -, -, -, -, -, -, -, -, ⟨-, hpw⟩⟩ := pre_parts hpre
        have := (List.pairwise_cons.mp hpw).1 _ hblk
        unfold Apart at this ⊢
        dsimp only at this
        omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
