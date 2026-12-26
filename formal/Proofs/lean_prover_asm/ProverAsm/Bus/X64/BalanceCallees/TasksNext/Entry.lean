module

public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Group
import ProverAsm.Heavy

/-!
# `FlatMap<…build_leaves…>::next` meets `TasksNextSpec`

The walk from the entry (`wE`) tests the shapes' pointer (never null), the front iterator's tag and steps, the zip's
index and the back iterator's tag (always `2`, none). Its leaves: `None` when no group is left and the front
iterator is spent (`None` returns, the front iterator's tag set to `2`); the front iterator's run at `C`
(`c_step`); the next group at `B` (`b_step`). The other leaves are unreachable.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Model.Bus.Leaves hiding off
open ProverAsm.Bus.X64.LayoutTables (usize_leaf wrote wrote_spec untouched edgeOk2_within exitOk_within and64 zero_test)
open ProverAsm.Runtime.X64.FinishGrow (inRange_nat toNat_off rsp_sub)

@[expose] public section

/-- A sub-range of a range apart from another is apart from it. -/
theorem apart_sub {a a' c : BitVec 64} {n n' l : Nat} (h : Apart a n c l) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) : Apart a' n' c l := by
  unfold Apart at h ⊢; omega

/-- `gp + 24 idx + 16`, as the code computes it. -/
theorem addrG_apply (gp : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 gp (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 16) =
      off gp (24 * i + 16) := by
  simp only [BinOp.apply, low_W64, ext_W64, off]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- `sp + 16 idx`, as the code computes it. -/
theorem addrS_apply (sp : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 sp (BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4)) = off sp (16 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64, off]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {shapes : List (Nat × Nat)}
  {groups : List (List LeafBlock)} {it : TasksIt} {m0 : MachineData}

/-- **A word of a buffer** is a new region of `B`: data memory, not wrapping, apart from the frame, the result and the
iterator, none of the outer memory. -/
theorem buf_region (hpre : TasksNextPre rt S σ shapes groups it m0) (hS : 112 ≤ S) {xa : BitVec 64} {xn : Nat}
    (hx : (xa, xn) ∈ [(it.sp, 16 * shapes.length), (it.gp, 24 * groups.length)]) {o : Nat} (ho : o + 8 ≤ xn)
    {d : DataMem} (hk : KeptRel (rtRel σ.own) m0.dmem d) (hu : ∃ v, UsizeAt m0.dmem (off xa o) v) :
    Mapped d (off xa o) 8 ∧ NoWrap (off xa o) 8 ∧
      (∀ y ∈ frameRs 112 objs m0, Apart (off xa o) 8 y.1 y.2) ∧
      ∀ i < 8, ¬Out σ S 112 m0 [] (off xa o + BitVec.ofNat 64 i) := by
  have hx' : (xa, xn) ∈ [(reg m0 .rdi, 32), (reg m0 .rsi, 152), (it.sp, 16 * shapes.length),
      (it.gp, 24 * groups.length)] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  obtain ⟨⟨hnw, hst⟩, hown, -⟩ := regions_mem hpre hx'
  dsimp only at hnw hst hown
  obtain ⟨hS0, hS1, -⟩ := hpre.1.1
  have hpw := hpre.2.2.2.2.2.2.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw
  have hlo := rsp_sub (x := rspOf m0) hS0
  have ht : (off xa o).toNat = xa.toNat + o := toNat_off hnw (by omega)
  have hnw' : NoWrap (off xa o) 8 := by unfold NoWrap at hnw ⊢; omega
  obtain ⟨v, hv⟩ := hu
  have hn : ∀ i < 8, ¬σ.own (off xa o + BitVec.ofNat 64 i) := fun i hi => by
    have h := hown (o + i) (by omega)
    rw [off] at h
    rw [off, addr_add]
    exact h
  refine ⟨fun i hi => hk.getRt (hn i hi) ?_, hnw', fun y hy => ?_, fun i hi hout => ?_⟩
  · have := ProverAsm.Bus.X64.LayoutTables.bytes_of_usizeAt hv i hi
    rw [this]; rfl
  · simp only [frameRs, objAddrs, objs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hy with rfl | rfl | rfl
    · refine apart_sub (a := xa) (n := xn) ?_ (by omega) (by omega)
      unfold Apart at hst ⊢
      rw [hlo] at hst
      rw [rsp_sub (x := rspOf m0) (n := 112) (by omega)]
      omega
    · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact apart_sub hpw.1.2.1.symm (by omega) (by omega)
      · exact apart_sub hpw.1.2.2.symm (by omega) (by omega)
    · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact apart_sub hpw.2.1.1.symm (by omega) (by omega)
      · exact apart_sub hpw.2.1.2.symm (by omega) (by omega)
  · have hti : (off xa o + BitVec.ofNat 64 i).toNat = xa.toNat + (o + i) := by
      rw [off, addr_add, toNat_off hnw (by omega)]
    rcases hout with h | h | ⟨_, hr, _⟩
    · exact hown (o + i) (by omega) (by rw [off, ← addr_add]; exact h)
    · rw [inRange_iff (by rw [hlo]; omega), hlo, hti] at h
      unfold Apart at hst
      rw [hlo] at hst
      omega
    · cases hr

omit [Host] in
theorem eq_ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `B`'s ghosts keep the entry's below `18`. -/
theorem fixedB {g : Nat → BitVec 64} {env : Env} (hf : Fixed m0 112 g) (he : ∀ j < 18, env.vars j = g j) :
    Fixed m0 112 (gOf σB env) :=
  hf.of_low fun j hj => by
    rw [gOf, fixed_sv (by decide) hj]
    exact he j hj

/-- The entry's environment. -/
abbrev envE (k : Nat) (m0 : MachineData) : Env := entry.envAt k (g0 112 m0) m0

theorem envE_regions : (envE k m0).regions = frameRs 112 objs m0 := entry_regions 112 objs 0 [] m0

theorem envE_r1 : (envE k m0).regions[1]? = some (reg m0 .rdi, 32) := by rw [envE_regions]; rfl

theorem envE_r2 : (envE k m0).regions[2]? = some (reg m0 .rsi, 152) := by rw [envE_regions]; rfl

/-- The entry, DF clear. -/
theorem atEntry (hpre : TasksNextPre rt S σ shapes groups it m0) (hS : 112 ≤ S) :
    At2 k m0 112 (Out σ S 112 m0 []) NoH entry (fun _ d => d.df = false) (g0 112 m0) ⟨m0, Host.addrOf k⟩
      (rtRel σ.own) :=
  (entry_at (k := k) (old := []) 0 [] (fpre_of hpre) (oldOk_nil S objs m0) hS).toRel

/-- The runtime at the entry. -/
theorem rt_entry (hpre : TasksNextPre rt S σ shapes groups it m0) : RtAt rt σ m0 [] σ m0 := by
  obtain ⟨-, hinv, hla, -, hg, -⟩ := hpre.1
  exact ⟨hinv, hla, ProverAsm.Runtime.RtTail.refl hg, fun _ h => .inl h⟩

/-- The iterator's words at the entry: the buffers, the zip's index, the shapes' length and the count. -/
theorem entry_loads (hpre : TasksNextPre rt S σ shapes groups it m0) :
    (envE k m0).load 2 0 8 = it.sp ∧ (envE k m0).load 2 16 8 = it.gp ∧
      (envE k m0).load 2 32 8 = BitVec.ofNat 64 it.idx ∧
      (envE k m0).load 2 40 8 = BitVec.ofNat 64 shapes.length ∧ (envE k m0).load 2 48 8 = BitVec.ofNat 64 it.idx := by
  obtain ⟨h0, h16, h32, h40, h48, -⟩ := hpre.2.2.2.2.1
  have h0' : UsizeAt m0.dmem (off (reg m0 .rsi) 0) it.sp.toNat := by rw [off, BitVec.add_zero]; exact h0
  exact ⟨(load_usize envE_r2 h0').trans (eq_ofNat_toNat' _), (load_usize envE_r2 h16).trans (eq_ofNat_toNat' _),
    load_usize envE_r2 h32, load_usize envE_r2 h40, load_usize envE_r2 h48⟩

/-! ### The entry's conditions -/

/-- The shapes' pointer is not null. -/
theorem c_sp (hpre : TasksNextPre rt S σ shapes groups it m0) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)).eval (envE k m0) ≠ true := fun h =>
  hpre.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (((zero_test _ h).mp rfl).symm.trans (entry_loads hpre).1).symm

/-- The back iterator's tag is `2`, none. -/
theorem c_back (hpre : TasksNextPre rt S σ shapes groups it m0) :
    ((SBool.cmp .eq .W8 (.load 2 144 1) (.lit 2)).not).eval (envE k m0) ≠ true := by
  obtain ⟨-, -, -, -, -, -, -, h144, -⟩ := hpre.2.2.2.2.1
  simp only [SBool.eval, Sym.eval, load_byte (envE_r2 (k := k)) h144]
  decide

/-- The zip is spent when its index has reached the shapes' length. -/
theorem c_idx (hpre : TasksNextPre rt S σ shapes groups it m0) {b : Bool}
    (h : ((SBool.cmp .ult .W64 (.load 2 32 8) (.load 2 40 8)).not).eval (envE k m0) = b) :
    b = true ↔ shapes.length ≤ it.idx := by
  obtain ⟨-, -, e32, e40, -⟩ := entry_loads (k := k) hpre
  obtain ⟨-, -, h32, h40, -⟩ := hpre.2.2.2.2.1
  simp only [SBool.eval, Sym.eval, e32, e40, ult_apply h32.1 h40.1] at h
  subst h
  simp

/-- The front iterator's tag is `2` when there is none. -/
theorem c_tag (hpre : TasksNextPre rt S σ shapes groups it m0) {b : Bool}
    (h : (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 2 96 1)) (.lit 2)).eval (envE k m0) = b) :
    b = true ↔ it.front = none := by
  obtain ⟨-, -, -, -, -, -, hfront, -⟩ := hpre.2.2.2.2.1
  subst h
  rcases hfr : it.front with _ | ⟨G, rows, z, n⟩
  · rw [hfr] at hfront
    simp only [SBool.eval, Sym.eval, load_byte (envE_r2 (k := k)) hfront]
    decide
  · rw [hfr] at hfront
    have hne : (some (G, rows, z, n) = none) = False := by simp
    rw [hne]
    rcases hfront.2.2.2.2.2.2.2 with ht | ht <;>
    · simp only [SBool.eval, Sym.eval, load_byte (envE_r2 (k := k)) ht]
      decide

/-- The front iterator has a step left. -/
theorem c_steps (hpre : TasksNextPre rt S σ shapes groups it m0) {G rows z n : Nat}
    (hfr : it.front = some (G, rows, z, n)) {b : Bool}
    (h : ((SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 80 8) (.load 2 80 8)) (.lit 0)).not).eval (envE k m0) = b) :
    b = true ↔ n ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, hf, -⟩ := hpre.2.2.2.2.1
  rw [hfr] at hf
  have e80 : (envE k m0).load 2 80 8 = BitVec.ofNat 64 n := load_usize envE_r2 hf.2.2.2.1
  subst h
  simp only [SBool.eval, Sym.eval, e80, and64, eq_apply (b := 0) hf.2.2.2.1.1 (by decide)]
  simp

/-! ### The leaves -/

/-- The entry's ranges `L` hold only bytes a walk may write. -/
theorem lim_wr (hpre : TasksNextPre rt S σ shapes groups it m0) (hS : 112 ≤ S) {L : List (Nat × Nat × Nat)}
    (hL : L.all (okq 112 objs [1, 2]) = true) : ∀ p, InLim (envE k m0) L p → Wr S m0 p :=
  fun _ hp => inLim_wr hpre hS (fun q _ => by rw [envE_regions]) hL hp

omit [Host] in
/-- No task is left past the last group. -/
theorem tasks_end (hlen : groups.length = shapes.length) (h : shapes.length ≤ it.idx) :
    (tasks (shapes.drop it.idx) (groups.drop it.idx)).map (fun t ↦ (t.1 + it.idx, t.2)) = [] := by
  rw [List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (by omega)]
  simp [tasks]

/-- **The iterator kept** by a leaf that left it alone. -/
theorem it_keep (hpre : TasksNextPre rt S σ shapes groups it m0) (hS : 112 ≤ S) {Sy : SState} {d : MachineData}
    {L : List (Nat × Nat × Nat)} (hm : Match (envE k m0) Sy d) (u : untouched Sy 2 0 152 = true)
    (hL : L.all (okq 112 objs [1, 2]) = true) (hso : SameOutside m0.dmem d.dmem (InLim (envE k m0) L)) :
    TasksItAt d.dmem (reg m0 .rsi) shapes groups it := by
  obtain ⟨h0, h16, h32, h40, h48, hidx, hfront, h144, hsp, hlen, hnws, hnwg, hbs, hbg⟩ := hpre.2.2.2.2.1
  have bufs := bufs_keep hpre (d := m0.dmem) ⟨hbs, hbg⟩ hso (lim_wr hpre hS hL)
  have ku : ∀ {w v : Nat}, w + 8 ≤ 152 → UsizeAt m0.dmem (off (reg m0 .rsi) w) v →
      UsizeAt d.dmem (off (reg m0 .rsi) w) v :=
    fun _ h => usize_untouched hm envE_r2 u (Nat.zero_le _) (by omega) le_rfl h
  have kb : ∀ {w : Nat} {t : UInt8}, w < 152 → BytesAt m0.dmem (off (reg m0 .rsi) w) [t] →
      BytesAt d.dmem (off (reg m0 .rsi) w) [t] :=
    fun _ h => bytes_untouched hm envE_r2 u (Nat.zero_le _) (by simp; omega) le_rfl h
  have h0' : UsizeAt m0.dmem (off (reg m0 .rsi) 0) it.sp.toNat := by rw [off, BitVec.add_zero]; exact h0
  refine ⟨by simpa only [off, BitVec.add_zero] using ku (w := 0) (by omega) h0', ku (by omega) h16,
    ku (by omega) h32, ku (by omega) h40, ku (by omega) h48, hidx, ?_, kb (by omega) h144, hsp, hlen, hnws, hnwg,
    bufs.1, bufs.2⟩
  rcases hfr : it.front with _ | ⟨G, rows, z, n⟩ <;> rw [hfr] at hfront
  · exact kb (by omega) hfront
  · obtain ⟨hG, hrows, hz, hk, hr1, hr0, hlt, htag⟩ := hfront
    exact ⟨ku (by omega) hG, ku (by omega) hrows, ku (by omega) hz, ku (by omega) hk, ku (by omega) hr1, hr0, hlt,
      htag.imp (kb (by omega)) (kb (by omega))⟩

/-- **A return of `None`**, with no task left. -/
theorem to_none (hS : 112 ≤ S) (hpre : TasksNextPre rt S σ shapes groups it m0) {Sy : SState} {st' : MachineState}
    (it' : TasksIt) (hm : Match (envE k m0) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (envE k m0)))
    (hok : exitOk 112 entry.toCut Sy (.var 16) limR = true) (w0 : wrote Sy 1 0 (.lit 0) = true)
    (hit : TasksItAt st'.data.dmem (reg m0 .rsi) shapes groups it') (hr : it.rest shapes groups = [])
    (hr' : it'.rest shapes groups = []) :
    Eventually (step1 Host.exe) (fun s => Done rt S σ shapes groups it m0 s ∨ AtStop s) st' := by
  obtain ⟨h1, h2, hdf', -, hpost, -⟩ := exit_rt_rt (fpre_of hpre) (oldOk_nil _ _ _) hS (atEntry hpre hS)
    (entry_regions 112 objs 0 [] m0) hm hpc hok limE_ok.1 limE_ok.2 hpre.2.1 (rt_entry hpre)
  have hw0 := usize_leaf hm envE_r1 (off := 0) (by decide) (wrote_spec w0)
  rw [BitVec.add_zero] at hw0
  refine .done _ (.inl ⟨h1, h2, hpost.mono_rt fun _ h => wr_post h, hdf', it', hit, ?_⟩)
  rw [hr]
  exact ⟨hw0, hr'⟩

/-- **A return of `None`** that drops a spent front iterator. -/
theorem none_spent (hS : 112 ≤ S) (hpre : TasksNextPre rt S σ shapes groups it m0) {Sy : SState}
    {st' : MachineState} (hm : Match (envE k m0) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (envE k m0)))
    (hok : exitOk 112 entry.toCut Sy (.var 16) limR = true) (w0 : wrote Sy 1 0 (.lit 0) = true)
    (ua : untouched Sy 2 0 96 = true) (ub : untouched Sy 2 97 55 = true)
    (f96 : findWrite 2 96 Sy.mem = some (.lit 2, 0)) {G rows z : Nat} (hfr : it.front = some (G, rows, z, 0))
    (hge : shapes.length ≤ it.idx) :
    Eventually (step1 Host.exe) (fun s => Done rt S σ shapes groups it m0 s ∨ AtStop s) st' := by
  obtain ⟨h0, h16, h32, h40, h48, hidx, -, h144, hsp, hlen, hnws, hnwg, hbs, hbg⟩ := hpre.2.2.2.2.1
  have hso := hm.sameOutside_within (atEntry (k := k) hpre hS).wf (exitOk_within hok)
  have bufs := bufs_keep hpre (d := m0.dmem) ⟨hbs, hbg⟩ hso (lim_wr hpre hS (by decide))
  have ku : ∀ {w v : Nat}, w + 8 ≤ 96 → UsizeAt m0.dmem (off (reg m0 .rsi) w) v →
      UsizeAt st'.data.dmem (off (reg m0 .rsi) w) v :=
    fun _ h => usize_untouched hm envE_r2 ua (Nat.zero_le _) (by omega) (by omega) h
  have h0' : UsizeAt m0.dmem (off (reg m0 .rsi) 0) it.sp.toNat := by rw [off, BitVec.add_zero]; exact h0
  have hit : TasksItAt st'.data.dmem (reg m0 .rsi) shapes groups ⟨it.sp, it.gp, it.idx, none⟩ :=
    ⟨by simpa only [off, BitVec.add_zero] using ku (w := 0) (by omega) h0', ku (by omega) h16, ku (by omega) h32,
      ku (by omega) h40, ku (by omega) h48, hidx, byte_wrote hm envE_r2 f96 (by decide) (by decide),
      bytes_untouched hm envE_r2 ub (by omega) (by simp) (by omega) h144, hsp, hlen, hnws, hnwg, bufs.1, bufs.2⟩
  exact to_none hS hpre _ hm hpc hok w0 hit
    (by simp only [TasksIt.rest, hfr, List.range_zero, List.map_nil, List.nil_append, tasks_end hlen hge])
    (by simp only [TasksIt.rest, List.nil_append, tasks_end hlen hge])

/-- `B`'s new regions are fresh: the group's size word and its shape's `κ` word. -/
theorem fresh_B (hpre : TasksNextPre rt S σ shapes groups it m0) (hS : 112 ≤ S) {d : MachineData}
    (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem) {g : Nat → BitVec 64}
    (hreg : B.regions g =
      frameRs 112 objs m0 ++ [(off it.gp (24 * it.idx + 16), 8), (off it.sp (16 * it.idx), 8)])
    (hi : it.idx < shapes.length) : Fresh2 m0 d (Out σ S 112 m0 []) B g 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hlen, -, -, hbs, hbg⟩ := hpre.2.2.2.2.1
  have hil : it.idx < groups.length := by omega
  have hlenF : (frameRs 112 objs m0).length = 3 := rfl
  have h34 : ∀ {r : Nat} {y : BitVec 64 × Nat}, 3 ≤ r →
      (frameRs 112 objs m0 ++ [(off it.gp (24 * it.idx + 16), 8), (off it.sp (16 * it.idx), 8)])[r]? = some y →
      r = 3 ∨ r = 4 := by
    intro r y h3 hb
    by_contra hc
    rw [List.getElem?_eq_none (by simp only [List.length_append, hlenF, List.length_cons, List.length_nil]; omega)]
      at hb
    cases hb
  intro r hr b n hb
  rw [hreg] at hb
  have hr34 := h34 hr hb
  have hbuf : Mapped d.dmem b n ∧ NoWrap b n ∧ (∀ y ∈ frameRs 112 objs m0, Apart b n y.1 y.2) ∧
      ∀ i < n, ¬Out σ S 112 m0 [] (b + BitVec.ofNat 64 i) := by
    rcases hr34 with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
        (show some (off it.gp (24 * it.idx + 16), 8) = some (b, n) from hb))
      exact buf_region hpre hS (xa := it.gp) (xn := 24 * groups.length) (o := 24 * it.idx + 16) (by simp)
        (by omega) hk ⟨_, hbg it.idx hil⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
        (show some (off it.sp (16 * it.idx), 8) = some (b, n) from hb))
      exact buf_region hpre hS (xa := it.sp) (xn := 16 * shapes.length) (o := 16 * it.idx) (by simp)
        (by omega) hk ⟨_, hbs it.idx hi⟩
  obtain ⟨hmap, hnw, hap, hout⟩ := hbuf
  refine ⟨hmap, hnw, fun r2 b2 n2 _ hb2 hro => ?_, fun _ => hout, fun h => by simp [B] at h⟩
  rw [hreg] at hb2
  rcases Nat.lt_or_ge r2 3 with h3 | h3
  · rw [List.getElem?_append_left (by omega)] at hb2
    exact hap _ (List.mem_of_getElem? hb2)
  · rcases hr34 with rfl | rfl <;> rcases h34 h3 hb2 with rfl | rfl <;> simp [B] at hro

/-- `B`'s aliases: the addresses the code computes are the new regions'. -/
theorem alias_B {d : MachineData} {g : Nat → BitVec 64}
    (hreg : B.regions g =
      frameRs 112 objs m0 ++ [(off it.gp (24 * it.idx + 16), 8), (off it.sp (16 * it.idx), 8)])
    (e22 : g 22 = it.gp) (e23 : g 23 = BitVec.ofNat 64 it.idx) (e24 : g 24 = it.sp) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [Env.base_eq (b := off it.gp (24 * it.idx + 16)) (n := 8)
      (by show (B.regions g)[3]? = _; rw [hreg]; rfl)]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 22) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (g 23) (BinOp.apply .mul .W64 (g 23) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 16) = _
    rw [e22, e23, addrG_apply]
    simp
  · rw [Env.base_eq (b := off it.sp (16 * it.idx)) (n := 8)
      (by show (B.regions g)[4]? = _; rw [hreg]; rfl)]
    show BinOp.apply .add .W64 (g 24) (BinOp.apply .shl .W64 (g 23) (BitVec.ofNat 64 4)) = _
    rw [e24, e23, addrS_apply]
    simp

/-- **The next group**: a leaf at `B`, the zip's index and count stepped, no front iterator. -/
theorem to_B (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k) (hS : 112 ≤ S)
    (hpre : TasksNextPre rt S σ shapes groups it m0) {Sy : SState} {st' : MachineState}
    (hm : Match (envE k m0) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σB entry B 3 Sy limI = true) (u0 : untouched Sy 2 0 32 = true) (u40 : untouched Sy 2 40 8 = true)
    (u144 : untouched Sy 2 144 8 = true) (w32 : wrote Sy 2 32 (.bin .add .W64 (.load 2 32 8) (.lit 1)) = true)
    (w48 : wrote Sy 2 48 (.bin .add .W64 (.load 2 48 8) (.lit 1)) = true)
    (h96 : BytesAt st'.data.dmem (off (reg m0 .rsi) 96) [2]) (hi : it.idx < shapes.length)
    (hrest : (tasks (shapes.drop it.idx) (groups.drop it.idx)).map (fun t ↦ (t.1 + it.idx, t.2)) =
      it.rest shapes groups) :
    Eventually (step1 Host.exe) (fun s => Done rt S σ shapes groups it m0 s ∨ AtStop s) st' := by
  have hA := atEntry (k := k) hpre hS
  obtain ⟨e0, e16, e32, -, e48⟩ := entry_loads (k := k) hpre
  obtain ⟨h0, h16, -, h40, -, -, -, h144, hsp, hlen, hnws, hnwg, hbs, hbg⟩ := hpre.2.2.2.2.1
  have hso := hm.sameOutside_within hA.wf (edgeOk2_within hok)
  have hk := hm.kept_ro hA.wf
  have e20 : gOf σB (envE k m0) 20 = off it.gp (24 * it.idx + 16) := by
    show Sym.eval (envE k m0) (.bin .add .W64 (.bin .add .W64 (.load 2 16 8) (.bin .mul .W64 rbxE (.lit 8))) (.lit 16)) = _
    simp only [Sym.eval, rbxE]
    rw [e16, e32]
    exact addrG_apply _ _
  have e21 : gOf σB (envE k m0) 21 = off it.sp (16 * it.idx) := by
    show Sym.eval (envE k m0) (.bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.load 2 32 8) (.lit 4))) = _
    simp only [Sym.eval]
    rw [e0, e32]
    exact addrS_apply _ _
  have e22 : gOf σB (envE k m0) 22 = it.gp := by show (Sym.load 2 16 8).eval (envE k m0) = _; exact e16
  have e23 : gOf σB (envE k m0) 23 = BitVec.ofNat 64 it.idx := by show (Sym.load 2 32 8).eval (envE k m0) = _; exact e32
  have e24 : gOf σB (envE k m0) 24 = it.sp := by show (Sym.load 2 0 8).eval (envE k m0) = _; exact e0
  have e25 : gOf σB (envE k m0) 25 = BitVec.ofNat 64 it.idx := by show (Sym.load 2 48 8).eval (envE k m0) = _; exact e48
  have hreg : B.regions (gOf σB (envE k m0)) =
      frameRs 112 objs m0 ++ [(off it.gp (24 * it.idx + 16), 8), (off it.sp (16 * it.idx), 8)] := by
    rw [regionsB (fixedB hA.fixed fun _ _ => rfl), e20, e21]
  have bufs := bufs_keep hpre (d := m0.dmem) ⟨hbs, hbg⟩ hso (lim_wr hpre hS (by decide))
  have v1 : ∀ {o : Nat}, (envE k m0).load 2 o 8 = BitVec.ofNat 64 it.idx →
      (Sym.bin .add .W64 (.load 2 o 8) (.lit 1)).eval (envE k m0) = BitVec.ofNat 64 (it.idx + 1) := fun h => by
    show BinOp.apply .add .W64 ((envE k m0).load 2 _ 8) (BitVec.ofNat 64 1) = _
    rw [h, add_apply]
  have h0' : UsizeAt m0.dmem (off (reg m0 .rsi) 0) it.sp.toNat := by rw [off, BitVec.add_zero]; exact h0
  have hl64 := h40.1
  have hit : TasksItAt st'.data.dmem (reg m0 .rsi) shapes groups ⟨it.sp, it.gp, it.idx + 1, none⟩ :=
    ⟨by simpa only [off, BitVec.add_zero] using
        usize_untouched hm envE_r2 u0 (w := 0) (Nat.zero_le _) (by omega) (by omega) h0',
      usize_untouched hm envE_r2 u0 (Nat.zero_le _) (by omega) (by omega) h16,
      usize_wrote hm envE_r2 (v := it.idx + 1) (by decide) w32 (v1 e32) (by omega),
      usize_untouched hm envE_r2 u40 le_rfl (by omega) (by omega) h40,
      usize_wrote hm envE_r2 (v := it.idx + 1) (by decide) w48 (v1 e48) (by omega),
      show it.idx + 1 ≤ shapes.length by omega, h96,
      bytes_untouched hm envE_r2 u144 le_rfl (by simp) (by omega) h144, hsp, hlen, hnws, hnwg, bufs.1, bufs.2⟩
  have hP : PB rt σ shapes groups it m0 (gOf σB (envE k m0)) st'.data :=
    ⟨hm.df.trans hpre.2.1, rtAt_leaf hpre hS (regions_limI (rest := []) (by rw [envE_regions, List.append_nil]))
      (by decide) (rt_entry hpre) hso hk, it.idx, hi, hit, hrest, e20, e21, e25⟩
  exact b_step hp hS hpre (hA.next hm hpc hok (fresh_B hpre hS hk.toRel hreg hi) (alias_B hreg e22 e23 e24)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eB_cov h)) .inr) hP)

/-- **The front iterator's run**: a leaf at `C`, the iterator left alone. -/
theorem to_C (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k) (hS : 112 ≤ S)
    (hpre : TasksNextPre rt S σ shapes groups it m0) {Sy : SState} {st' : MachineState}
    (hm : Match (envE k m0) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + C.i))
    (hok : edgeOk2 σCE entry C 3 Sy limI = true) (u : untouched Sy 2 0 152 = true) {G rows z n : Nat}
    (hfr : it.front = some (G, rows, z, n + 1)) :
    Eventually (step1 Host.exe) (fun s => Done rt S σ shapes groups it m0 s ∨ AtStop s) st' := by
  have hA := atEntry (k := k) hpre hS
  obtain ⟨-, -, -, -, -, -, hf, -⟩ := hpre.2.2.2.2.1
  rw [hfr] at hf
  have hso := hm.sameOutside_within hA.wf (edgeOk2_within hok)
  have g40 : gOf σCE (envE k m0) 40 = BitVec.ofNat 64 (rows - 1) := by
    show (Sym.load 2 88 8).eval (envE k m0) = _
    exact load_usize envE_r2 hf.2.2.2.2.1
  have g41 : gOf σCE (envE k m0) 41 = BitVec.ofNat 64 (n + 1) := by
    show (Sym.load 2 80 8).eval (envE k m0) = _
    exact load_usize envE_r2 hf.2.2.2.1
  have hP : PC rt σ shapes groups it m0 (gOf σCE (envE k m0)) st'.data :=
    ⟨hm.df.trans hpre.2.1, rtAt_leaf hpre hS (regions_limI (rest := []) (by rw [envE_regions, List.append_nil]))
      (by decide) (rt_entry hpre) hso (hm.kept_ro hA.wf), it, G, rows, z, n, hfr, rfl, rfl,
      it_keep hpre hS hm u (by decide) hso, rfl, g40, g41⟩
  exact (c_step hp hS hpre (hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eCE_cov h)) .inr) hP)).mono
    fun _ h => .inl h

/-- **`FlatMap<…build_leaves…>::next` meets `TasksNextSpec`** with `S ≥ 112` bytes of stack. -/
theorem tasksNext_spec (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k) (hS : 112 ≤ S) :
    TasksNextSpec rt S := by
  intro σ shapes groups it m0 hpre
  have hl : Kraken.label! tasksNextLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hA := atEntry (k := k) hpre hS
  obtain ⟨-, -, -, -, -, -, hfront, -, -, hlen, -⟩ := hpre.2.2.2.2.1
  obtain ⟨a0, a96, f15, a40, a144, a32, a48, b0, b40, b144, b32, b48⟩ := wE_B
  refine At2.walk hp hA wE
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals intro st' ⟨hm, hc, hpc⟩
  -- the shapes' pointer null, or a back iterator: unreachable
  · exact absurd hc.2.1 (c_back hpre)
  · exact absurd hc.2.1 (c_back hpre)
  · exact absurd hc.2.2.1 (c_sp hpre)
  · exact absurd hc.2.1 (c_back hpre)
  · exact absurd hc.2.1 (c_back hpre)
  · exact absurd hc.2.2.2.1 (c_sp hpre)
  · exact absurd hc.2.2.1 (c_sp hpre)
  · exact absurd hc.2.1 (c_back hpre)
  · exact absurd hc.2.1 (c_back hpre)
  · -- no front iterator, no group left: `None`
    have hnone : it.front = none := (c_tag hpre hc.2.2.1).mp rfl
    have hr : it.rest shapes groups = [] := by
      simp only [TasksIt.rest, hnone, List.nil_append, tasks_end hlen ((c_idx hpre hc.2.1).mp rfl)]
    exact to_none hS hpre it hm hpc exE.1 wE_none.1
      (it_keep hpre hS hm wE_none.2.1 (by decide) (hm.sameOutside_within hA.wf (exitOk_within exE.1))) hr hr
  · -- no front iterator, a group left: `B`
    have hnone : it.front = none := (c_tag hpre hc.2.1).mp rfl
    rw [hnone] at hfront
    exact to_B hp hS hpre hm hpc eB.1 a0 a40 a144 a32 a48
      (bytes_untouched hm envE_r2 a96 le_rfl (by simp) (by omega) hfront) (by simpa using c_idx hpre hc.1)
      (by simp only [TasksIt.rest, hnone, List.nil_append])
  · -- the front iterator has a step left: `C`
    obtain ⟨⟨G, rows, z, n⟩, hfr⟩ :=
      Option.ne_none_iff_exists'.mp fun hn => Bool.false_ne_true ((c_tag hpre hc.2.1).mpr hn)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := (c_steps hpre hfr hc.1).mp rfl; omega⟩
    exact to_C hp hS hpre hm hpc eCE wE_C hfr
  · exact absurd hc.2.1 (c_back hpre)
  · exact absurd hc.2.1 (c_back hpre)
  · -- a spent front iterator, no group left: `None`, the front iterator dropped
    obtain ⟨⟨G, rows, z, n⟩, hfr⟩ :=
      Option.ne_none_iff_exists'.mp fun hn => Bool.false_ne_true ((c_tag hpre hc.2.2.2.1).mpr hn)
    obtain rfl : n = 0 := by simpa using c_steps hpre hfr hc.2.2.1
    obtain ⟨-, -, w14, ua, ub, f96⟩ := wE_none
    exact none_spent hS hpre hm hpc exE.2 w14 ua ub f96 hfr ((c_idx hpre hc.2.1).mp rfl)
  · -- a spent front iterator, a group left: `B`, the front iterator dropped
    obtain ⟨⟨G, rows, z, n⟩, hfr⟩ :=
      Option.ne_none_iff_exists'.mp fun hn => Bool.false_ne_true ((c_tag hpre hc.2.2.1).mpr hn)
    obtain rfl : n = 0 := by simpa using c_steps hpre hfr hc.2.1
    exact to_B hp hS hpre hm hpc eB.2 b0 b40 b144 b32 b48 (byte_wrote hm envE_r2 f15 (by decide) (by decide))
      (by simpa using c_idx hpre hc.1)
      (by simp only [TasksIt.rest, hfr, List.range_zero, List.map_nil, List.nil_append])

end

#guard_axioms tasksNext_spec

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
