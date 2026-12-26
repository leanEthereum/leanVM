module

public import ProverAsm.Commit.X64.StandardWords
public meta import ProverAsm.Commit.X64.StandardWords

/-!
# `standard`'s return

`b127` (`.LBB615_100`), after the tables: the result's 48 bytes (the evaluations' vector, the tables' vector), the
pushed registers restored, then a tail call of `free` on the basis's block, which returns to `standard`'s caller.

- `AtB127`: what the tables' loop leaves;
- `rtPre_top`: `RtPre` at a state whose RSP is the entry's;
- `epilogue_ok`: from `AtB127` to `standard`'s return with `StandardPost`.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverAsm.FieldE

@[expose] public section

/-- At `b127`: the frame, the result's 48 bytes (its address at `200(%rsp)`), `free`'s GOT slot read-only. -/
def epiS : SState :=
  (initRo [2] [6648, 48, 8] [(.rsp, .ptr 0 8)] [(gotLabel "free", 2)] [] [(.load 0 208 8, 1, 0)]).withKnownBytes
    2 0 8 (.label "free")

section
variable [Kraken.Labels]

/-- The environment of `b127`. -/
def epiEnv (m0 d : MachineData) : Env :=
  { Env.ofMachine d [(frameLo m0, 6648), (reg m0 .rdi, 48), (gotAddr "free", 8)] (fun _ => 0) 0 with
    roRegions := [2] }

variable [Host]

/-- **After the tables** (`b127`): the evaluations in the vector `P`, the tables in `T`; the result's address,
the basis's block, the tables' block, the vector's pointer and capacity in the frame; the vector's length in RBX,
`dim` in R9. -/
structure AtB127 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B P T : BitVec 64) (st : MachineState) : Prop extends TabSt rt S σ0 dim m0 σ B P T st.data where
  pc : st.pc = Host.addrOf (k + b127Offset)
  slotB : W st.data.dmem (fbase m0 + BitVec.ofNat 64 8) B
  s88 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 88) T
  s120 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 120) P
  s128 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 128) (BitVec.ofNat 64 (nOf dim))
  s200 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 200) (reg m0 .rdi)
  sc : Scaled st.data.dmem P dim dim 0
  tab : TablesIn st.data.dmem T dim dim
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nOf dim)
  r9 : reg st.data .r9 = BitVec.ofNat 64 dim

end

end

set_option Elab.async false

sym_part e127 := exec b127 epiS

public section

theorem e127_exit : e127.exit = .jump "free" := by decide +kernel
theorem e127_out : e127.out.reg .rbx = some (.load 0 6592 8) ∧ e127.out.reg .rdi = some (.load 0 16 8) ∧
    e127.out.reg .rsp = some (.ptr 0 6640) ∧ e127.out.reg .rbp = some (.load 0 6632 8) ∧
    e127.out.reg .r12 = some (.load 0 6600 8) ∧ e127.out.reg .r13 = some (.load 0 6608 8) ∧
    e127.out.reg .r14 = some (.load 0 6616 8) ∧ e127.out.reg .r15 = some (.load 0 6624 8) ∧
    e127.out.mem = [⟨1, 40, 8, .reg .r9⟩, ⟨1, 32, 8, .load 0 96 8⟩, ⟨1, 24, 8, .reg .r9⟩, ⟨1, 16, 8, .reg .rbx⟩,
      ⟨1, 8, 8, .load 0 128 8⟩, ⟨1, 0, 8, .load 0 136 8⟩] := by decide +kernel

end

/-! ## The result's words -/

public section

/-- A word below `aOf dim n` is an entry of a row below `n`. -/
theorem aOf_decomp (dim : Nat) : ∀ n g, n ≤ dim → g < aOf dim n → ∃ j < n, ∃ u < dim - j, g = aOf dim j + u
  | 0, g, _, hg => absurd hg (by simp [aOf])
  | n + 1, g, hn, hg => by
    rw [aOf_succ] at hg
    rcases Nat.lt_or_ge g (aOf dim n) with h | h
    · obtain ⟨j, hj, u, hu, rfl⟩ := aOf_decomp dim n g (by omega) h
      exact ⟨j, by omega, u, hu, rfl⟩
    · exact ⟨n, by omega, g - aOf dim n, by omega, by omega⟩

theorem length_nttEvals' (dim : Nat) (hd : dim ≤ 63) : (nttEvals dim).length = nOf dim := by
  rw [← map_kOf_evalsW dim hd, List.length_map, length_evalsW, aOf_self dim (by omega)]

theorem length_nttTables' (dim : Nat) (hd : dim ≤ 63) : (nttTables dim).length = 768 * dim := by
  rw [← map_kOf_tablesW dim hd, List.length_map, length_tablesW]

/-- **The evaluations in memory.** -/
theorem ksAt_evals {d : DataMem} {P : BitVec 64} {dim : Nat} (hd : dim ≤ 63) (hnw : NoWrap P (8 * nOf dim))
    (h : Scaled d P dim dim 0) : KsAt d P (nttEvals dim) := by
  rw [← map_kOf_evalsW dim hd]
  refine ksAt_of_words (by rw [length_evalsW, aOf_self dim (by omega)]; exact hnw) fun g hg => ?_
  rw [length_evalsW] at hg
  obtain ⟨j, hj, u, hu, rfl⟩ := aOf_decomp dim dim g (Nat.le_refl _) hg
  have := h j u hj hu
  rwa [scW, ite_eq_left (.inl hj), ← evalsW_getD hj hu] at this

/-- **The tables in memory.** -/
theorem ksAt_tables {d : DataMem} {T : BitVec 64} {dim : Nat} (hd : dim ≤ 63) (hnw : NoWrap T (6144 * dim))
    (h : TablesIn d T dim dim) : KsAt d T (nttTables dim) := by
  rw [← map_kOf_tablesW dim hd]
  refine ksAt_of_words (by rw [length_tablesW]; unfold NoWrap at hnw ⊢; omega) fun g hg => ?_
  rw [length_tablesW] at hg
  have hx : g % 768 < 768 := Nat.mod_lt _ (by decide)
  have hj : g / 768 < dim := by omega
  have := h (g / 768) hj (g % 768) hx
  rwa [← tablesW_getD hj hx, Nat.div_add_mod] at this

end

/-! ## At the entry's RSP -/

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

/-- A byte of the entry's stack or return address is mapped at the entry and not the runtime's along the run. -/
theorem Traj.scratchRet_not_own (c : Env0 rt S σ0 dim m0) {d : DataMem} (ht : Traj rt S σ0 m0 σ d) {p : BitVec 64}
    (hp : scratchRet m0 S p) : ¬ σ.own p := fun ho => by
  rcases ht.own p ho with h | h
  · exact c.pre.1.2.2.2.1 p hp h
  · obtain ⟨i, hi, rfl⟩ := addr_of_inRange hp
    have := c.pre.1.1.2.2 i hi
    simp_all

/-- **`RtPre` at a state whose RSP is the entry's.** -/
theorem rtPre_top (c : Env0 rt S σ0 dim m0) {d : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem)
    (hrsp : rspOf d = rspOf m0) : RtPre rt S σ d := by
  have hS := c.pre.1.1
  refine ⟨⟨by rw [hrsp]; exact hS.1, by rw [hrsp]; exact hS.2.1, fun i hi => ?_⟩,
    ht.inv, ht.live, fun p hp => ht.scratchRet_not_own c (by unfold scratchRet at hp ⊢; rwa [hrsp] at hp), ht.got,
    fun l hl i hi hp => c.pre.1.2.2.2.2.2 l hl i hi (by unfold scratchRet at hp ⊢; rwa [hrsp] at hp)⟩
  rw [hrsp]
  exact ht.kept _ (c.pre.1.2.2.2.1 _ (by
    unfold scratchRet InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi)) (hS.2.2 i hi)

omit [Kraken.Labels] in
/-- A byte the entry had mapped and not the runtime's is none of a fresh block's. -/
theorem fresh_ne {p q : BitVec 64} (hq : σ0.own q ∨ (m0.dmem.get? q).isNone)
    (hp : (m0.dmem.get? p).isSome ∧ ¬ σ0.own p) : q ≠ p := fun he => by
  subst he
  rcases hq with h | h
  · exact hp.2 h
  · simp_all

/-- The result's bytes are none of the entry's stack and return address. -/
theorem out_not_stack (c : Env0 rt S σ0 dim m0) {i : Nat} (hi : i < nttBytes) :
    ¬ scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 i) := by
  have ho := c.entry.out.1
  have hr := c.rsp
  have hS := c.hS
  unfold scratchRet
  refine Apart.not_inRange ho.2 ho.1 (by unfold NoWrap; rw [toNat_sub_of_le hr.1]; omega) hi

end

end

/-! ## The return -/

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

/-- The return address's bytes. -/
theorem ret_scratchRet (c : Env0 rt S σ0 dim m0) {i : Nat} (hi : i < 8) : scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := by
  have hr := c.rsp
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_of_le hr.1]; omega), toNat_sub_of_le hr.1, Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The return address is the entry's** along the run. -/
theorem ret_kept (c : Env0 rt S σ0 dim m0) {d : DataMem} (ht : Traj rt S σ0 m0 σ d) {i : Nat} (hi : i < 8) :
    d.get? (rspOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := by
  have hr := c.rsp
  refine ht.same _ fun hal => ?_
  have hsr := ret_scratchRet c hi
  rcases hal with h | h | h | h
  · exact c.pre.1.2.2.2.1 _ hsr h
  · exact not_scratch_of_ge hr.1 (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) h
  · obtain ⟨t, ht', he⟩ := addr_of_inRange h
    exact out_not_stack c ht' (he ▸ hsr)
  · have := c.pre.1.1.2.2 (S + i) (by omega)
    rw [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) = rspOf m0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (rspOf m0).isLt
      omega] at this
    simp_all

/-- A byte of a fresh block is none of the entry's stack and return address. -/
theorem fresh_not_scratchRet (c : Env0 rt S σ0 dim m0) {q : BitVec 64} (hq : σ0.own q ∨ (m0.dmem.get? q).isNone) :
    ¬ scratchRet m0 S q := fun h => by
  obtain ⟨i, hi, rfl⟩ := addr_of_inRange h
  rcases hq with hq | hq
  · exact c.pre.1.2.2.2.1 _ h hq
  · have := c.pre.1.1.2.2 i hi
    simp_all

/-- A fresh block is none of the entry's live blocks. -/
theorem Blk.not_live0 (c : Env0 rt S σ0 dim m0) {p : BitVec 64} {n : Nat} (hb : Blk σ0 m0 σ p n) : (p, n) ∉ σ0.live :=
  fun hl => by
    have h0 := hb.fresh 0 hb.pos
    have hm := (c.pre.1.2.2.1.2.2 _ hl).1 0 hb.pos
    have ho := c.pre.1.2.2.1.1 _ hl 0 hb.pos
    rcases h0 with h | h
    · exact ho h
    · simp_all

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P T : BitVec 64}

/-- **`standard`'s return**: the result written, the pushed registers restored, `free` on the basis's block. -/
theorem epilogue_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) (hfree : FreeSpec rt S) {st : MachineState}
    (h : AtB127 k rt S σ0 dim m0 σ B P T st) :
    Eventually (step1 Host.exe) (fun s => s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧
      StandardPost rt S σ0 dim m0 s.data) st := by
  have hl := c.dim_le
  have hn := nOf_ge dim (by omega) hl.1
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hfr := c.frame_ok h.traj
  have ho := c.entry.out
  have hoM : Mapped st.data.dmem (reg m0 .rdi) 48 := fun i hi => h.traj.kept _ (ho.2.1 i hi) (c.entry.outMapped i hi)
  have got := h.traj.got.1 "free" (by simp [runtimeSyms])
  have hgo := c.pre.1.2.2.2.2.2 "free" (by simp [runtimeSyms])
  have hgA := ho.2.2 "free" (by simp [runtimeSyms])
  have hFO : Apart (frameLo m0) 6648 (reg m0 .rdi) 48 := by
    have := ho.1.2
    unfold Apart nttBytes at this
    unfold Apart
    rw [toNat_sub_of_le hr.1] at this
    rw [hlo]
    omega
  have hFG : Apart (frameLo m0) 6648 (gotAddr "free") 8 :=
    apart_of_not_inRange hfr.2 got.2.1 (by decide) (by decide) fun i hi hin => hgo i hi (by
      unfold scratchRet
      rw [frameLo] at hin
      exact inRange_sub_mono (by omega) (by omega) (by omega) hin)
  have hOG : Apart (reg m0 .rdi) 48 (gotAddr "free") 8 :=
    apart_of_not_inRange ho.1.1 got.2.1 (by decide) (by decide) fun i hi => hgA i hi
  have hwf : (epiEnv m0 st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨hfr.1, hfr.2⟩, ⟨hoM, ho.1.1⟩, ⟨got.1.1, got.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    match r, r', h1, h2 with
    | 0, 1, h1, h2 =>
      simp only [epiEnv, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hFO
    | 0, 2, h1, h2 =>
      simp only [epiEnv, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hFG
    | 1, 0, h1, h2 =>
      simp only [epiEnv, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.symm hFO
    | 1, 2, h1, h2 =>
      simp only [epiEnv, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      exact hOG
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => exact (hro (by show (2 : Nat) ∈ [2]; decide)).elim
    | 0, _ + 3, _, h2 => simp [epiEnv] at h2
    | 1, _ + 3, _, h2 => simp [epiEnv] at h2
    | _ + 3, _, h1, _ => simp [epiEnv] at h1
  have hm : Match (epiEnv m0 st.data) epiS st.data := by
    refine (match_ofMachine_ro (m := st.data)
      (regions := [(frameLo m0, 6648), (reg m0 .rdi, 48), (gotAddr "free", 8)]) (vars := fun _ => 0) (ret := 0)
      (ro := [2]) (sregions := [6648, 48, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [(gotLabel "free", 2)])
      (bounds := []) (aliases := [(.load 0 208 8, 1, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨h.rsp.trans (by rw [fbase_eq]; rfl), trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩).withKnownBytes ?_
    · show Env.load _ 0 (8 + 200) 8 = reg m0 .rdi + BitVec.ofInt 64 0
      rw [load_frame rfl h.s200, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · intro i hi
      show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! "free").toBitVec i)
      rw [Nat.zero_add]
      exact bytes_of_wordOf got.1.1 got.1.2 i hi
  refine exec_at_ro (b127_in_code.trans hp.1 (by simp [b127])) e127.run hwf (fun _ h => by rw [e127_exit] at h; cases h)
    h.pc hm fun s hm' hpc => ?_
  rw [e127_exit] at hpc
  simp only [PcOk] at hpc
  obtain ⟨hbx, hdi, hsp, hbp, h12, h13, h14, h15, hmem⟩ := e127_out
  set out := reg m0 .rdi with hout
  set E := epiEnv m0 st.data
  have hfl : ∀ o x, o + 8 ≤ 6640 → W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x → E.load 0 (8 + o) 8 = x :=
    fun o x _ hx => load_frame rfl hx
  have hrsp : rspOf s.data = rspOf m0 := (hm'.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 6640 = _
    rw [show BitVec.ofInt 64 6640 = BitVec.ofNat 64 6640 from rfl, frameLo, BitVec.sub_add_cancel])
  have hs := same_region hm' hwf (r := 1) rfl ho.1.1 (by rw [hmem]; decide)
  have ht := traj_write h.traj c.entry hs (hm'.kept_ro hwf) fun p hp => .inr (.inl hp)
  have hdi' : reg s.data .rdi = B := (hm'.regs .rdi _ hdi).trans (hfl 8 _ (by omega) h.slotB)
  have hdf : s.data.df = false := hm'.df.trans h.df
  -- The result's words at `s`.
  have hOW : ∀ (off : Nat) (v : Sym) (x : BitVec 64), off + 8 ≤ 48 →
      (∀ i < 8, findWrite 1 (off + i) e127.out.mem = some (v, i)) → v.eval E = x →
      W s.data.dmem (out + BitVec.ofNat 64 off) x := fun off v x ho' hw hv => by
    have := W_of_findWrite hm' (r := 1) (n := 48) (b := out) rfl ho' hw
    rwa [hv] at this
  have w0 := hOW 0 (.load 0 136 8) _ (by omega) (by rw [hmem]; decide) (hfl 128 _ (by omega) h.s128)
  have w8 := hOW 8 (.load 0 128 8) _ (by omega) (by rw [hmem]; decide) (hfl 120 _ (by omega) h.s120)
  have w16 := hOW 16 (.reg .rbx) _ (by omega) (by rw [hmem]; decide) h.rbx
  have w24 := hOW 24 (.reg .r9) _ (by omega) (by rw [hmem]; decide) h.r9
  have w32 := hOW 32 (.load 0 96 8) _ (by omega) (by rw [hmem]; decide) (hfl 88 _ (by omega) h.s88)
  have w40 := hOW 40 (.reg .r9) _ (by omega) (by rw [hmem]; decide) h.r9
  -- Words of the vector and the tables, kept by `b127`.
  have hOut : ∀ i < 48, (m0.dmem.get? (out + BitVec.ofNat 64 i)).isSome ∧ ¬ σ0.own (out + BitVec.ofNat 64 i) :=
    fun i hi => ⟨c.entry.outMapped i hi, ho.2.1 i hi⟩
  have kb : ∀ {q : BitVec 64}, (σ0.own q ∨ (m0.dmem.get? q).isNone) → ¬ InRange out 48 q := fun hq hin => by
    obtain ⟨t, ht', he⟩ := addr_of_inRange hin
    exact fresh_ne hq (hOut t ht') he
  -- `free` on the basis's block.
  have hpre : FreePre rt S σ (8 * dim) s.data := by
    refine Cfg.freePre_live (rtPre_top c ht hrsp) (by rw [show s.data.regs.get64 .rdi = B from hdi']; exact h.blkB.live)
      fun i hi hsr => ?_
    rw [show s.data.regs.get64 .rdi = B from hdi'] at hsr
    exact fresh_not_scratchRet c (h.blkB.fresh i hi) (by unfold scratchRet at hsr ⊢; rwa [hrsp] at hsr)
  refine (Spec.apply (hfree σ (8 * dim)) hpc ⟨hpre, hdf⟩).mono fun st' ⟨hpc', hrsp', ⟨σf, hpost⟩, hdf'⟩ => ?_
  simp only [hdi'] at hpost
  obtain ⟨-, hrp, hlf⟩ := hpost.1.resolve_left fun h' => h.blkB.ne h'.1
  obtain ⟨⟨hsv, hk⟩, hinv, hlive, hsame, hown, hgot⟩ := hrp
  have fk : ∀ q, ¬ σ.own q → ¬ scratch m0 S q → ¬ InRange B (8 * dim) q → (s.data.dmem.get? q).isSome →
      st'.data.dmem.get? q = s.data.dmem.get? q := fun q h1 h2 h3 h4 => hsame q fun hq => by
    rcases hq with hq | hq | hq | hq
    · exact h1 hq
    · exact h2 (by unfold scratch at hq ⊢; rwa [hrsp] at hq)
    · exact h3 hq
    · simp_all
  have hpw := ht.live.2.1
  unfold LiveDisjoint at hpw
  rw [h.live] at hpw
  have hTB : Apart T (6144 * dim) B (8 * dim) := List.rel_of_pairwise_cons hpw (List.mem_cons_of_mem _ List.mem_cons_self)
  have hPB : Apart P (8 * nOf dim) B (8 * dim) := List.rel_of_pairwise_cons (List.Pairwise.of_cons hpw) List.mem_cons_self
  have kw : ∀ {Q : BitVec 64} {n : Nat}, Blk σ0 m0 σ Q n → Apart Q n B (8 * dim) → ∀ o, o + 8 ≤ n → ∀ x,
      W st.data.dmem (Q + BitVec.ofNat 64 o) x → W st'.data.dmem (Q + BitVec.ofNat 64 o) x := by
    intro Q n hb hap o hon x hx
    have hQw := hb.nowrap
    unfold NoWrap at hQw
    have h1 : W s.data.dmem (Q + BitVec.ofNat 64 o) x :=
      W_keep hx hs fun i hi => by rw [addr_add]; exact kb (hb.fresh _ (by omega))
    refine W_of_get? h1 fun i hi => ?_
    rw [addr_add]
    exact fk _ (ht.live.1 _ hb.live _ (by omega))
      (fun hsc => fresh_not_scratchRet c (hb.fresh _ (by omega)) (scratch_scratchRet hsc))
      (Apart.not_inRange hap hb.nowrap h.blkB.nowrap (by omega)) (hb.mapped ht _ (by omega))
  have ko : ∀ off, off + 8 ≤ 48 → ∀ x, W s.data.dmem (out + BitVec.ofNat 64 off) x →
      W st'.data.dmem (out + BitVec.ofNat 64 off) x := fun off hoff x hx =>
    W_of_get? hx fun i hi => by
      rw [addr_add]
      refine fk _ (fun hq => ?_) (fun hq => out_not_stack c (show off + i < nttBytes by simp only [nttBytes]; omega)
        (scratch_scratchRet hq)) (fun hin => ?_) (ht.kept _ (ho.2.1 (off + i) (by simp only [nttBytes]; omega))
          (c.entry.outMapped (off + i) (by simp only [nttBytes]; omega)))
      · rcases ht.own _ hq with h' | h'
        · exact ho.2.1 _ (by simp only [nttBytes]; omega) h'
        · have := c.entry.outMapped (off + i) (by simp only [nttBytes]; omega)
          simp_all
      · obtain ⟨t, ht', he⟩ := addr_of_inRange hin
        exact fresh_ne (h.blkB.fresh t ht') (hOut _ (by omega)) he.symm
  have hregs : ∀ r, calleeSaved r = true → reg s.data r = reg m0 r := by
    intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs .rbx _ hbx).trans (hfl 6584 _ (by omega) h.pushed.rbx)
    · exact (hm'.regs .rbp _ hbp).trans (hfl 6624 _ (by omega) h.pushed.rbp)
    · exact (hm'.regs .r12 _ h12).trans (hfl 6592 _ (by omega) h.pushed.r12)
    · exact (hm'.regs .r13 _ h13).trans (hfl 6600 _ (by omega) h.pushed.r13)
    · exact (hm'.regs .r14 _ h14).trans (hfl 6608 _ (by omega) h.pushed.r14)
    · exact (hm'.regs .r15 _ h15).trans (hfl 6616 _ (by omega) h.pushed.r15)
  have hPne : (P, 8 * nOf dim) ≠ (B, 8 * dim) := fun he => by
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    unfold Apart at hPB
    omega
  have hTne : (T, 6144 * dim) ≠ (B, 8 * dim) := fun he => by
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    unfold Apart at hTB
    omega
  have hPf : (P, 8 * nOf dim) ∈ σf.live := by rw [hlf]; exact (List.mem_erase_of_ne hPne).2 h.blkP.live
  have hTf : (T, 6144 * dim) ∈ σf.live := by rw [hlf]; exact (List.mem_erase_of_ne hTne).2 h.blkT.live
  have hfresh : ∀ {Q : BitVec 64} {n : Nat}, Blk σ0 m0 σ Q n → (Q, n) ∈ σf.live →
      Fresh S σ0 σf m0 st'.data Q n := fun hb hf =>
    ⟨⟨(hlive.2.2 _ hf).1, hb.nowrap, fun i hi =>
      ⟨(hb.fresh i hi).elim .inl fun h' => .inr (.inl h'), hlive.1 _ hf i hi, fresh_not_scratchRet c (hb.fresh i hi)⟩⟩,
      hf, hb.not_live0 c⟩
  have hd := hl.2
  -- The runtime owns at the return only what it owned or what was unmapped at the entry: `free` takes back the
  -- basis's block, handed out during the run from the runtime's memory or unmapped memory (`NoGift`).
  have hng : NoGift σ0 σf m0 := by
    intro q hq
    rcases hown q hq with h' | h' | h'
    · exact ht.own q h'
    · exact own_or_unmapped ht.kept h'
    · obtain ⟨t, ht', rfl⟩ := addr_of_inRange h'
      exact h.blkB.fresh t ht'
  refine ⟨hpc'.trans ?_, by rw [hrsp', hrsp], σf, P, T, ⟨⟨fun r hr => (hsv r hr).trans (hregs r hr),
    (ht.kept.step hk fun q hq => hq.elim (ht.own q) fun h' => by
      obtain ⟨t, ht', rfl⟩ := addr_of_inRange h'
      exact h.blkB.fresh t ht').mono fun _ => .inl⟩, hinv, hlive, ?_, fun q hq => (hng q hq).elim .inl
        (fun h' => .inr (.inl h')), hgot.1,
    hgot.2.1.trans ht.threads.1, hgot.2.2.trans ht.threads.2⟩,
    hng, hdf', ?_, ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, fun p hp hn => hpost.2 p hp (ht.hole p hp hn)⟩
  · simp only [retOf, hrsp, loadInt_congr fun i hi => ret_kept c ht hi]
  · intro q hq
    have hmq : (m0.dmem.get? q).isSome := by
      cases h0 : m0.dmem.get? q with
      | none => exact (hq (.inr (.inr (.inr (by rw [h0]; rfl))))).elim
      | some _ => rfl
    rw [fk q (fun ho' => (ht.own q ho').elim (fun h' => hq (.inl h')) fun h' => hq (.inr (.inr (.inr h'))))
      (fun h' => hq (.inr (.inl h'))) (fun hin => by
        obtain ⟨t, ht', he⟩ := addr_of_inRange hin
        rcases h.blkB.fresh t ht' with h' | h'
        · exact hq (.inl (he ▸ h'))
        · exact hq (.inr (.inr (.inr (he ▸ h'))))) (ht.kept q (fun ho' => hq (.inl ho')) hmq)]
    exact ht.same q hq
  · exact fun b hb => by
      rw [hlf]
      exact (List.mem_erase_of_ne (a := b) (b := (B, 8 * dim)) fun he => h.blkB.not_live0 c (by rw [← he]; exact hb)).2
        (ht.keeps b hb)
  · -- the blocks live at the return and not at the entry: the tables' and the evaluations' (`free` took the basis's)
    intro b hb hb0
    have hf' : σf.live = (T, 6144 * dim) :: (P, 8 * nOf dim) :: σ0.live := by
      rw [hlf, h.live, List.erase_cons_tail (by simpa using hTne), List.erase_cons_tail (by simpa using hPne),
        List.erase_cons_head]
    rw [hf'] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hfresh h.blkT hTf
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hfresh h.blkP hPf
    · exact absurd hb hb0
  · rw [length_nttEvals' dim hd]
    refine ⟨nOf dim, usizeAt_of_W (by omega) (by simpa using ko 0 (by omega) _ w0),
      usizeAt_of_W P.isLt (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact ko 8 (by omega) _ w8),
      usizeAt_of_W (by omega) (ko 16 (by omega) _ w16), Nat.le_refl _, by omega, h.blkP.ne, h.blkP.align⟩
  · exact ksAt_evals hd h.blkP.nowrap (h.sc.keep (by omega) fun n hn x hx => kw h.blkP hPB (8 * n) (by omega) x hx)
  · refine ⟨dim, usizeAt_of_W (by omega) (ko 24 (by omega) _ w24), ?_, ?_, Nat.le_refl _, by omega, h.blkT.ne,
      h.blkT.align⟩
    · rw [show off (off out 24) 8 = out + BitVec.ofNat 64 32 from addr_add _ _ _]
      exact usizeAt_of_W T.isLt (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact ko 32 (by omega) _ w32)
    · rw [show off (off out 24) 16 = out + BitVec.ofNat 64 40 from addr_add _ _ _]
      exact usizeAt_of_W (by omega) (ko 40 (by omega) _ w40)
  · exact ksAt_tables hd h.blkT.nowrap fun j hj x hx => kw h.blkT hTB _ (by omega) _ (h.tab j hj x hx)
  · rw [length_nttEvals' dim hd]
    exact hfresh h.blkP hPf
  · exact hfresh h.blkT hTf

end

end

end ProverAsm.Commit.X64.Standard
